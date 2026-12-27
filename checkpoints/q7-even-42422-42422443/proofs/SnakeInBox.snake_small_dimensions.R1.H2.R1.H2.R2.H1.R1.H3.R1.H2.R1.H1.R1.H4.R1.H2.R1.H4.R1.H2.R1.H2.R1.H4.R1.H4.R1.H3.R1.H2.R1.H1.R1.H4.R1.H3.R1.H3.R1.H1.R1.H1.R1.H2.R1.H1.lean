import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s29487 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 115462277578826) (lf 57349)) (node (lf 778263) (lf 1135030262339436640) (lf 778263) (lf 778263)) (node (lf 58829979639883) (lf 9298239993616737894484) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255266891) (lf 1004423677276291154) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731907717) (lf 3473761) (lf 9731907717) (lf 9731907717)) (node (lf 7046750245) (lf 83570937135128) (lf 7046750245) (lf 7046750245)) (node (lf 51132995624981) (lf 1004400582834143244) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 9003056017858387312648) (lf 7718199347) (lf 7718199347))) (node (node (lf 720655664502898824) (lf 878307490654584856) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852154901) (lf 12482723884) (lf 7852154901) (lf 7852154901)) (node (lf 121510733373595) (lf 115461539381284) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846119099) (lf 801722102901522452) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345582600) (lf 13087752250) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980123835) (lf 119859653066816) (lf 16980123835) (lf 16980123835)) (node (lf 942183) (lf 882803389875388466) (lf 942183) (lf 942183)) (node (lf 17248821441) (lf 1098999263142838308) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204363) (lf 3522881) (lf 129757942218856) (lf 1204363)) (node (lf 1826959) (lf 864770297587662864) (lf 1826959) (lf 1826959)) (node (lf 61028331806795) (lf 129755190755423) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727060930605) (lf 7231754255613330292744) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3309933) (lf 13624270987) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 123155503644696) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832804037) (lf 747678908379611156) (lf 14832804037) (lf 14832804037)) (node (lf 8389599349) (lf 765688907835981836) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013723795) (lf 10469531676) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 16912449580) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 860288695038050342) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050861) (lf 8117513229723985657876) (lf 17249050861) (lf 17249050861))) (node (node (lf 1269787) (lf 1135012670153392192) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 116562057658446) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 945857083193573432) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 828753596270444582) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 9003002001051137835064) (lf 4630814725)) (node (lf 15100813469) (lf 117657408552976) (lf 15100813469) (lf 15100813469)) (node (lf 62128917192783) (lf 1004403881100640264) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 1062924286098178056) (lf 7584211023) (lf 7584211023))) (node (node (lf 702640716170477700) (lf 3187075) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11142328850567594852366) (lf 864776894657429532) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248573974) (lf 105013293219860) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147495) (lf 9002956940865608237068) (lf 8121147495) (lf 8121147495))) (node (node (lf 83418980732527781374738436) (lf 107214597963820) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8120639543) (lf 138546787581996) (lf 8120639543) (lf 8120639543)) (node (lf 139103322218709) (lf 105014769614890) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105595) (lf 13556596772) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521685) (lf 16107724912) (lf 51129505521685) (lf 51129505521685)) (node (lf 1663171) (lf 14362280022) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1062972120760156228) (lf 15638241477) (lf 15638241477)) (node (lf 3244315) (lf 8707809052178392956970) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 1098989367538090058) (lf 11208302727)) (node (lf 368677) (lf 9298113855443775946768) (lf 368677) (lf 368677)) (node (lf 102158438020455122562727954) (lf 1062972116733624328) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129856913489) (lf 115457848393736) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745239183) (lf 89619861700624) (lf 11745239183) (lf 11745239183)) (node (lf 63225610002451) (lf 7896134290838605381660) (lf 63225610002451) (lf 63225610002451)) (node (lf 1843413) (lf 778276) (lf 1843413) (lf 1843413)) (node (lf 13872528070710259417144) (lf 93468420816916) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 5838921751) (lf 13087211564) (lf 5838921751) (lf 5838921751)) (node (lf 12416630936) (lf 117659958689846) (lf 12416630936) (lf 12416630936)) (node (lf 1827035) (lf 778320) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 1062957271447273508) (lf 2105473) (lf 2105473))) (node (node (lf 14832378013) (lf 116561319755860) (lf 14832378013) (lf 14832378013)) (node (lf 12027736550504384708614) (lf 954876378753957966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781959) (lf 945866978798223434) (lf 16577781959) (lf 16577781959)) (node (lf 3506473) (lf 127555697705016) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 134153975529546) (lf 155659)) (node (lf 1319063) (lf 6715299469142098378768) (lf 1319063) (lf 1319063)) (node (lf 12175256455500754599946) (lf 1008923972329013334) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726091) (lf 1098993765584617535) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 3825508361) (lf 7600878297068635340824) (lf 3825508361) (lf 3825508361)) (node (lf 64327672045637) (lf 909804096918732812) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 7748299120674179547148) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662154376) (lf 963859940656201752) (lf 87970662154376) (lf 87970662154376)) (node (lf 7852040213) (lf 954868679756480556) (lf 7852040213) (lf 7852040213)) (node (lf 138003407855771) (lf 120952655151140) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 8117396136133673811988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268893321) (lf 981891933633462330) (lf 10268893321) (lf 10268893321)) (node (lf 16913006778) (lf 138551351017536) (lf 16913006778) (lf 16913006778)) (node (lf 1892581) (lf 909824987639660594) (lf 1892581) (lf 1892581)) (node (lf 3195139) (lf 8560054953404329705510) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3227973) (lf 9002902918560800620594) (lf 1597587)) (node (lf 2214830097) (lf 1080943082922672144) (lf 2214830097) (lf 2214830097)) (node (lf 43435743043599) (lf 105012487553032) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314407980) (lf 8559955857719852957704) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053937981793255562) (lf 7896134288639582126104) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14295802005) (lf 860285395295158292) (lf 14295802005) (lf 14295802005)) (node (lf 8389566549) (lf 108861046964236) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161436819) (lf 954870333855924252) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 981901273039798316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556701) (lf 1004413778718703654) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980484317) (lf 765703198936973348) (lf 16980484317) (lf 16980484317))) (node (node (lf 85232590957988797898440714) (lf 14228414548) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11806492703664705568800) (lf 131955220676686) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 1098983324787834936) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 101166478721066) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 8117477227315245695044) (lf 10000375941)) (node (lf 12953329809) (lf 9664659472) (lf 12953329809) (lf 12953329809)) (node (lf 1513271053890756686) (lf 891817738707189768) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7449731119) (lf 7231871349203642138632) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771370446980) (lf 3416479) (lf 85771370446980) (lf 85771370446980)) (node (lf 131403384971407) (lf 100066027552796) (lf 131403384971407) (lf 131403384971407)) (node (lf 16577650887) (lf 990873288258060308) (lf 16577650887) (lf 16577650887)) (node (lf 16577880279) (lf 9932406804) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525703317) (lf 1335340) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120705081) (lf 119858445107246) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232520916) (lf 12819251250) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105535) (lf 15570108452) (lf 2105535) (lf 2105535))) (node (node (lf 10478164982626875817996) (lf 16913031292) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1459221259480481796) (lf 14630715482) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1099008067021611204) (lf 108864469598278) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440925) (lf 111062620389426) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 990907372917112912) (lf 11208417415)) (node (lf 3154436103) (lf 1080943083460100112) (lf 3154436103) (lf 3154436103)) (node (lf 120410819158163) (lf 666609717040283660) (lf 120410819158163) (lf 120410819158163)) (node (lf 13577380161132323209296) (lf 134149546344456) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11745222791) (lf 13087408144) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 837765192095219756) (lf 133603213631667) (lf 133603213631667)) (node (lf 123159665344664) (lf 105015708942372) (lf 123159665344664) (lf 123159665344664)) (node (lf 8389615707) (lf 107762072190996) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429659287) (lf 13087653934) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751532957909034) (lf 927841586850152502) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332555735073) (lf 14764728412) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658067521) (lf 111056043720740) (lf 8658067521) (lf 8658067521))) (node (node (lf 14832345229) (lf 1080981571400237142) (lf 14832345229) (lf 14832345229)) (node (lf 127008023109831) (lf 9298122896727891165262) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032807) (lf 1044946171204460618) (lf 8121032807) (lf 8121032807)) (node (lf 3375405) (lf 115461874925636) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 15838576720) (lf 1138821)) (node (lf 1269911) (lf 684626316250775568) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 1135039055815180400) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 1062972122370768988) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033385995) (lf 3342691) (lf 5033385995) (lf 5033385995)) (node (lf 1333096278577676296) (lf 105563317338136) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 14832804051) (lf 990868890211549196) (lf 14832804051) (lf 14832804051)) (node (lf 16846315699) (lf 9395535884) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 1135014318682636312) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 1135012667535654956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 129755190755364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227553884) (lf 9002893894868871446548) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10805780629) (lf 12886237248) (lf 10805780629) (lf 10805780629)) (node (lf 1564735) (lf 954868682172563520) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 1004423675128807474) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 108862791794726) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 9003056040948131495986) (lf 1409359877)) (node (lf 4362346521) (lf 100065222246416) (lf 4362346521) (lf 4362346521)) (node (lf 113813078204559) (lf 1004396184519131144) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091621) (lf 801715503818375176) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740957921293) (lf 3277173) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 954846691940007960) (lf 59926403964965) (lf 59926403964965)) (node (lf 134705007206549) (lf 828743701672427540) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041812513980628) (lf 127552744914956) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46730922074131) (lf 1008895937198424092) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515577) (lf 1135023662652096556) (lf 1515577) (lf 1515577)) (node (lf 12839492372788973043740) (lf 1062972118746890278) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056879) (lf 1098969576328445988) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 14362894422) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231119008) (lf 119860995244116) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 1004413780731969604) (lf 7852630117) (lf 7852630117)) (node (lf 3490067) (lf 115460130095146) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1105927) (lf 3260753) (lf 9002956971651933814852) (lf 1105927)) (node (lf 1335331) (lf 8043708236831480463376) (lf 1335331) (lf 1335331)) (node (lf 1728595) (lf 909801897895477256) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 93467615510536) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973575) (lf 3408255) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664260750) (lf 113260167282716) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164759) (lf 1062972117538930708) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577650871) (lf 909808493555646484) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848893111279762) (lf 117658683621420) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4362543129) (lf 138550143057966) (lf 4362543129) (lf 4362543129)) (node (lf 1135028616763703452) (lf 13154115652) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056383) (lf 882803388063301668) (lf 2056383) (lf 2056383))) (node (node (lf 10537361557) (lf 1008919577168183374) (lf 10537361557) (lf 10537361557)) (node (lf 14295801989) (lf 138553498501216) (lf 14295801989) (lf 14295801989)) (node (lf 7986798663) (lf 990900782491205702) (lf 7986798663) (lf 7986798663)) (node (lf 3359007) (lf 129754318340146) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13745036271623) (lf 3539291) (lf 9003002015344788996178) (lf 13745036271623)) (node (lf 100617059360903) (lf 8264843990133075312664) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056162730178) (lf 122604942032908) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731837160) (lf 7748461248061741924360) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 1187857) (lf 1187857)) (node (lf 1089973376620322978) (lf 864791188308672556) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278171) (lf 108864469516324) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599027) (lf 115458653700116) (lf 16980599027) (lf 16980599027))) (node (node (lf 7896026202252887867526) (lf 864791194952532022) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12550824091) (lf 1008906380142968886) (lf 12550824091) (lf 12550824091)) (node (lf 106390194929471084095471648) (lf 15571083368) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 129749620490276) (lf 8657969249) (lf 8657969249))) (node (node (lf 270351) (lf 1008926176385433690) (lf 270351) (lf 270351)) (node (lf 1630345) (lf 8265105231896812109908) (lf 1630345) (lf 1630345)) (node (lf 13282196226605860044900) (lf 115461539381328) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408175) (lf 134153572876356) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 129756465823826) (lf 1138823)) (node (lf 1237135) (lf 7822122127965194256400) (lf 1237135) (lf 1237135)) (node (lf 1053962173196812426) (lf 122609640030271) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 1099008066416705644) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3309929) (lf 10403029131) (lf 10403029131)) (node (lf 32438747504683) (lf 113259898847256) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510330785941) (lf 105013292859412) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528306159701) (lf 990868890009763852) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10134659219) (lf 837759151358033948) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 14630469676) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 134155384815652) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599005) (lf 9002920916466635718676) (lf 16980599005) (lf 16980599005))) (node (node (lf 10805780617) (lf 981890282822516800) (lf 10805780617) (lf 10805780617)) (node (lf 516143) (lf 8855446067257749012544) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 1099000916571226162) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 127554489745446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 1044936275599687736) (lf 2483134469)) (node (lf 6510092321) (lf 8265006115321614434320) (lf 6510092321) (lf 6510092321)) (node (lf 999912930287337614) (lf 14966390792) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 138554573168874) (lf 74772159692808) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9887652997285959254020) (lf 3424633) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1351139264859242508) (lf 8855419023669752184856) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 65426781003847) (lf 1004411578487455764) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041812513980628) (lf 8117369110137863028748) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1677893637) (lf 1134996726765027356) (lf 1677893637) (lf 1677893637)) (node (lf 8120639543) (lf 1080987063388209196) (lf 8120639543) (lf 8120639543)) (node (lf 123709890977949) (lf 14966669354) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 11945787428) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 15033720928) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 138552693194836) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 990899676537126980) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 134151828045866) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764917767) (lf 3227987) (lf 1098987168514834502) (lf 4764917767)) (node (lf 417827) (lf 8043735258429244735504) (lf 417827) (lf 417827)) (node (lf 63227757748243) (lf 990866691188293640) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040911023) (lf 107761266884616) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301723143) (lf 89619861889040) (lf 5301723143) (lf 5301723143)) (node (lf 3959873587) (lf 123155772080156) (lf 3959873587) (lf 3959873587)) (node (lf 14430150809) (lf 105014769303588) (lf 14430150809) (lf 14430150809)) (node (lf 66528306077753) (lf 1044916484390027284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1677910035) (lf 123156241842220) (lf 1677910035) (lf 1677910035)) (node (lf 106115288719513) (lf 7822284278442500816950) (lf 106115288719513) (lf 106115288719513)) (node (lf 778331) (lf 13557555274) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 990893079265738788) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 981901280086278228) (lf 88521223348365) (lf 88521223348365)) (node (lf 47834057990151) (lf 7896161339924160348238) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577798375) (lf 1062958370959122502) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 111063023042616) (lf 3522847) (lf 3522847)))) (node (node (node (lf 84122371432583) (lf 3318163) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035927981061849222) (lf 10200907800) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8929206034056095482002) (lf 9396019212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140753663525096) (lf 9002920909869565952008) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10035389081661512728584) (lf 878287699444989976) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 3825623077) (lf 963870381587218476) (lf 3825623077) (lf 3825623077)) (node (lf 104576584825608357357895706) (lf 111057050353700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 134150351650836) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330320810210796666888) (lf 1008906383028650038) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16845856923) (lf 8043735281518988918842) (lf 16845856923) (lf 16845856923)) (node (lf 1153045214564941984) (lf 16375513183) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 1062964968028782628) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 1135026965952036954) (lf 221199) (lf 221199)) (node (lf 15637979273) (lf 981901275053113428) (lf 15637979273) (lf 15637979273)) (node (lf 1925227) (lf 129757338239056) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 127556637229126) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90117) (lf 3473719) (lf 120959835799626) (lf 90117)) (node (lf 778255) (lf 1135030264486920288) (lf 778255) (lf 778255)) (node (lf 50033081278475) (lf 1135023662652391508) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 1044950569250971730) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268778629) (lf 3490145) (lf 10268778629) (lf 10268778629)) (node (lf 3825524745) (lf 1134990677302935576) (lf 3825524745) (lf 3825524745)) (node (lf 64327135158341) (lf 1004403881369075724) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 666609713080860684) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724123619464) (lf 10939990040) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825508373) (lf 954865381221548076) (lf 3825508373) (lf 3825508373)) (node (lf 138003542139035) (lf 115455096930340) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 7748434233061047418900) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84122774184073) (lf 927843788759089210) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980074653) (lf 123158187999296) (lf 16980074653) (lf 16980074653)) (node (lf 942187) (lf 1004410480989077554) (lf 942187) (lf 942187)) (node (lf 1157563658807279808) (lf 1099005860212703268) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 1335435) (lf 3547567) (lf 134155988795496) (lf 1335435)) (node (lf 8191210140627507527822) (lf 9664036880) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 61028331806791) (lf 630578720997998600) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792429613) (lf 666607514057605128) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11476885643) (lf 3342701) (lf 11476885643) (lf 11476885643)) (node (lf 102816082649227) (lf 131951596797976) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443482325) (lf 12819005460) (lf 16443482325) (lf 16443482325)) (node (lf 66528306045013) (lf 97865930522636) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 954876376337989676) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057749) (lf 1004403883113906214) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 9002956945263654748180) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959660571) (lf 13825761358) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 117661569302606) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1004418177973239864) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 9002839861568947552294) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3260747) (lf 8707908139066776682552) (lf 9463472261)) (node (lf 10805780625) (lf 119856431841296) (lf 10805780625) (lf 10805780625)) (node (lf 53331750412305) (lf 882810539452432392) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584210991) (lf 1098953083654012936) (lf 7584210991) (lf 7584210991))) (node (node (lf 702640716170477700) (lf 3219847) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11142328850567594819598) (lf 10469343260) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430134471) (lf 122605479264276) (lf 14430134471) (lf 14430134471)) (node (lf 8121147479) (lf 9003001976861882023948) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657363) (lf 102265520603180) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524279136281) (lf 113261375242286) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890928797) (lf 1004418177033715754) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105591) (lf 655396) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 1335416) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 138552827412566) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 1099000917779185732) (lf 16443613413) (lf 16443613413)) (node (lf 3326235) (lf 8707854088174666743850) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 8117513259410799607882) (lf 13355786375)) (node (lf 6778363941) (lf 8265105194513416765456) (lf 6778363941) (lf 6778363941)) (node (lf 102158438020456222074355730) (lf 1098953083654234120) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722695761) (lf 120955406614536) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892722831) (lf 837759150552727568) (lf 13892722831) (lf 13892722831)) (node (lf 63225878437907) (lf 8043735265026314502172) (lf 63225878437907) (lf 63225878437907)) (node (lf 15101239449) (lf 1826852) (lf 15101239449) (lf 15101239449)) (node (lf 13872528070710125199416) (lf 8707628896098669903892) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10268893331) (lf 138549404860460) (lf 10268893331) (lf 10268893331)) (node (lf 105565532897432) (lf 119858981978166) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827031) (lf 1826896) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 1098986069003108388) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537312397) (lf 1135023667417153620) (lf 10537312397) (lf 10537312397)) (node (lf 14430101703) (lf 8043744299713359953998) (lf 14430101703) (lf 14430101703)) (node (lf 16577781927) (lf 1004418179181199434) (lf 16577781927) (lf 16577781927)) (node (lf 3522857) (lf 129754720993336) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 14093533264) (lf 286739)) (node (lf 1319055) (lf 7084234350616960499728) (lf 1319055) (lf 1319055)) (node (lf 12175328513094792527882) (lf 1008926171352268890) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 1099000918718709842) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885787659) (lf 3195235) (lf 2885787659) (lf 2885787659)) (node (lf 7046897701) (lf 8264961083723387158552) (lf 7046897701) (lf 7046897701)) (node (lf 51132995510293) (lf 1004413776973873164) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 8117234002149041668108) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 963877532842246168) (lf 1204243) (lf 1204243)) (node (lf 1387172460663029780) (lf 1008911876090232876) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 9224371956933029675210) (lf 122610311200804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 8707691946493453205524) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416393367) (lf 1008908582051905594) (lf 12416393367) (lf 12416393367)) (node (lf 138551351525532) (lf 927847084408291392) (lf 138551351525532) (lf 138551351525532)) (node (lf 1925349) (lf 1004413779524010034) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 97867675353126) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 9002920932959310135346) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 1134986279256424464) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644900102929465358) (lf 74773166325768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788191944845590572) (lf 9002677715489687502856) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 1053944578863022218) (lf 927825094175735832) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443416725) (lf 801722103908155412) (lf 16443416725) (lf 16443416725)) (node (lf 112434676557187077582389332) (lf 111060070252556) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1008922871206674476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441861204) (lf 122606687223846) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131228) (lf 11140382756) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361555) (lf 14228676692) (lf 10537361555) (lf 10537361555)) (node (lf 1441222253865320480) (lf 13825409102) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852597349) (lf 1099000916973879352) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 107763548586026) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3178833) (lf 9002920942854914785348) (lf 13221601413)) (node (lf 15100813457) (lf 138548129792016) (lf 15100813457) (lf 15100813457)) (node (lf 1513262256791076880) (lf 891787499385962504) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194347) (lf 7305658325498614562824) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771571798148) (lf 3539325) (lf 85771571798148) (lf 85771571798148)) (node (lf 131403384938639) (lf 102265050841116) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430036119) (lf 1004423673115541524) (lf 14430036119) (lf 14430036119)) (node (lf 16577880247) (lf 828743699055018004) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670533) (lf 1597484) (lf 117108525670533) (lf 117108525670533)) (node (lf 466969) (lf 123156980039726) (lf 466969) (lf 466969)) (node (lf 1008927827197329564) (lf 14966734898) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056439) (lf 15838576676) (lf 2056439) (lf 2056439))) (node (node (lf 10478164980977407000588) (lf 954876376337989667) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940565910645915652) (lf 138553095848026) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 945864786217418822) (lf 1892455) (lf 1892455)) (node (lf 3473693) (lf 11946033202) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 1098993765584617552) (lf 13355901063)) (node (lf 6912598055) (lf 702645107706527768) (lf 6912598055) (lf 6912598055)) (node (lf 133604958691475) (lf 1004384090159480844) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507192107241) (lf 9002812823478508863496) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706439) (lf 927831143100301328) (lf 13892706439) (lf 13892706439)) (node (lf 133602945163411) (lf 864786790262095916) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 122607894986788) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 108861583835156) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 1008901984982138926) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909018) (lf 8265096208204882935862) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976450695248) (lf 14967079004) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658034801) (lf 990902974870536228) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117288054694580748428) (lf 117660831383638) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 1008919574282502222) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161893) (lf 1062960569982378058) (lf 7584161893) (lf 7584161893)) (node (lf 3440941) (lf 120959433146436) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 16375513168) (lf 1204357)) (node (lf 1269903) (lf 9297843639466133225488) (lf 1269903) (lf 1269903)) (node (lf 1053962173398212802) (lf 14965792804) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 1099000919389798492) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033517067) (lf 3424615) (lf 5033517067) (lf 5033517067)) (node (lf 1333122668064718884) (lf 7600923333064909127704) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 14295916741) (lf 1044912086343999500) (lf 14295916741) (lf 14295916741)) (node (lf 16309182643) (lf 882782497342259212) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570256915) (lf 89620667007004) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 13825065004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 129749620613156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 7748524305053594992660) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101715094446217) (lf 13087801408) (lf 101715094446217) (lf 101715094446217)) (node (lf 532543) (lf 9298113881832055013440) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1044940128856637490) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 111061815083046) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 7748515317645549535288) (lf 2483101701)) (node (lf 6509830169) (lf 819734305072136208) (lf 6509830169) (lf 6509830169)) (node (lf 131405532717199) (lf 9127321608) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399416036) (lf 828737101985251336) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964941) (lf 8043744270026546003992) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470204565) (lf 1004403881905946644) (lf 134704470204565) (lf 134704470204565)) (node (lf 138554908754148) (lf 129751768203276) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1946329107) (lf 1008913529384468508) (lf 1946329107) (lf 1946329107)) (node (lf 4362543159) (lf 1008923970718318636) (lf 4362543159) (lf 4362543159)) (node (lf 12839492374438441811996) (lf 1098983323579875366) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056863) (lf 11408850980) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 14631067738) (lf 12550627475) (lf 12550627475)) (node (lf 1597507) (lf 123159530176596) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 122608700489796) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 120957688315946) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3293521) (lf 8560280149878373056580) (lf 2617319431)) (node (lf 303139) (lf 8265069165716397735952) (lf 303139) (lf 303139)) (node (lf 50033618231379) (lf 1004413776705437704) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 8560054936911655288840) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 3441023) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664227982) (lf 116558702215196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 1099000914557960212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 81369229459476) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 954846693886673028) (lf 117660831105068) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8120705081) (lf 8043735274921919152174) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232471708) (lf 14966882372) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023663) (lf 891810587452260388) (lf 2023663) (lf 2023663))) (node (node (lf 10537361549) (lf 1008919579315667022) (lf 10537361549) (lf 10537361549)) (node (lf 15369543813) (lf 16107110512) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 990900776048754758) (lf 6912794663) (lf 6912794663)) (node (lf 3408159) (lf 134152364916786) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1140924423) (lf 3178845) (lf 1140924423) (lf 1140924423)) (node (lf 819750800901554310) (lf 8855139800492854706200) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043744303020015894674) (lf 1004393985764278284) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507124990184) (lf 8117396129536604045320) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 44531361882121) (lf 89619862323216) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 12214255660) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398212635) (lf 108858027065380) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 120956211920916) (lf 16980599019) (lf 16980599019))) (node (node (lf 1253401) (lf 12215148598) (lf 1253401) (lf 1253401)) (node (lf 16845856947) (lf 117660227125306) (lf 16845856947) (lf 16845856947)) (node (lf 12987084341976450596896) (lf 15838576735) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657969217) (lf 134148203872292) (lf 8657969217) (lf 8657969217))) (node (node (lf 516129) (lf 1080983770423492698) (lf 516129) (lf 516129)) (node (lf 15637995657) (lf 963886876543598676) (lf 15637995657) (lf 15637995657)) (node (lf 16175145191) (lf 122609640030288) (lf 16175145191) (lf 16175145191)) (node (lf 3440943) (lf 13288210502) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 134154512400466) (lf 1204359)) (node (lf 1564823) (lf 8043483056850111528976) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 120959097626716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930667) (lf 5460866824533992112136) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11476770955) (lf 3178861) (lf 11476770955) (lf 11476770955)) (node (lf 58827831894059) (lf 116558433779736) (lf 58827831894059) (lf 58827831894059)) (node (lf 134704470319301) (lf 81370236092436) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121131123) (lf 1044912086343516172) (lf 8121131123) (lf 8121131123))) (node (node (lf 10403094675) (lf 878304192388087836) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 15033172012) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 1004396186532397094) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719085) (lf 945837291111841812) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12416458905) (lf 1008911880586788928) (lf 12416458905) (lf 12416458905)) (node (lf 1581247) (lf 1008911877701107776) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1004410481391730744) (lf 1990891) (lf 1990891)) (node (lf 3440907) (lf 129753513033766) (lf 3440907) (lf 3440907)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 8117513249515194957880) (lf 4630618117)) (node (lf 10805813401) (lf 864770301345923088) (lf 10805813401) (lf 10805813401)) (node (lf 1071978770998050958) (lf 860285394489851912) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138554371817700) (lf 945830694041714696) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9887652997286160605188) (lf 3449251) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1433647) (lf 981868289704280088) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 909832138022010900) (lf 47834326425623) (lf 47834326425623)) (node (lf 138554908639444) (lf 9002839847275296391180) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 5704458261) (lf 1135014318951071772) (lf 5704458261) (lf 5704458261)) (node (lf 4362543159) (lf 123153356161068) (lf 4362543159) (lf 4362543159)) (node (lf 139103053766869) (lf 1004403883382341674) (lf 139103053766869) (lf 139103053766869)) (node (lf 974943) (lf 12348489764) (lf 974943) (lf 974943))) (node (node (lf 8043618171440365453450) (lf 15033172035) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 119861129461846) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1004423676336767044) (lf 6778560549) (lf 6778560549)) (node (lf 3473689) (lf 801734197529428010) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 8117513257211776352326) (lf 4765048839)) (node (lf 1368227) (lf 8265096187314162008080) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222141603906) (lf 1044909887320743944) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040714415) (lf 108860778528776) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 10939293740) (lf 5301985295) (lf 5301985295)) (node (lf 3691405331) (lf 131951865233436) (lf 3691405331) (lf 3691405331)) (node (lf 1843415) (lf 122606955348004) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259515496) (lf 1062930883167944724) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 3691192343) (lf 123158389325868) (lf 3691192343) (lf 3691192343)) (node (lf 105565532897432) (lf 8265006136212335362102) (lf 105565532897432) (lf 105565532897432)) (node (lf 778327) (lf 13556768842) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 1098979471933243428) (lf 1958079) (lf 1958079))) (node (node (lf 10805813397) (lf 1008922875703066708) (lf 10805813397) (lf 10805813397)) (node (lf 12027736550504854511682) (lf 8043735292514105196622) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257831) (lf 1062972120894373958) (lf 15638257831) (lf 15638257831)) (node (lf 3375401) (lf 12348686392) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9731907719) (lf 3375457) (lf 9731907719) (lf 9731907719)) (node (lf 8486322024707295297670) (lf 981868287690637336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1744981) (lf 14966423564) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 990866690986868744) (lf 7852679251) (lf 7852679251))) (node (node (lf 79724190736521) (lf 89620398571544) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852204083) (lf 1008906378532012076) (lf 7852204083) (lf 7852204083)) (node (lf 121510733439179) (lf 122609103093796) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 6789203541226405904404) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428900450345598996) (lf 1135014320695902262) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 102816351084699) (lf 113262583201856) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 16376389748) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 1098993765584617508) (lf 17249050817) (lf 17249050817))) (node (node (lf 516123) (lf 1080987066810892384) (lf 516123) (lf 516123)) (node (lf 1908873) (lf 8855446078252865290324) (lf 1908873) (lf 1908873)) (node (lf 7315742795) (lf 134148203872319) (lf 7315742795) (lf 7315742795)) (node (lf 3277107) (lf 129755660517446) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 548869) (lf 3506487) (lf 127556905664586) (lf 548869)) (node (lf 86441664369572614215221262) (lf 138551552344184) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 58829979607051) (lf 8265123247394833252438) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040960235) (lf 1062964968028889170) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268844169) (lf 3514795) (lf 10268844169) (lf 10268844169)) (node (lf 7046897703) (lf 95667712540696) (lf 7046897703) (lf 7046897703)) (node (lf 46734814781461) (lf 891789698409218060) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 6272559594774731063308) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170764) (lf 13087473688) (lf 87970662170764) (lf 87970662170764)) (node (lf 7852204069) (lf 12885426220) (lf 7852204069) (lf 7852204069)) (node (lf 138003407855819) (lf 122609640030244) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 8560090972305744085012) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462613) (lf 963872585778118714) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980123805) (lf 131954281152576) (lf 16980123805) (lf 16980123805)) (node (lf 876579) (lf 1004411580500721714) (lf 876579) (lf 876579)) (node (lf 3162371) (lf 1099008059235991588) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3178821) (lf 134156257230956) (lf 1597579)) (node (lf 1318945) (lf 954842291477250064) (lf 1318945) (lf 1318945)) (node (lf 44535523106831) (lf 666607518017028104) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429788193594314408036) (lf 81372987424776) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13624369291) (lf 3285391) (lf 13624369291) (lf 13624369291)) (node (lf 837765199679471754) (lf 10201530392) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832803989) (lf 9932890132) (lf 14832803989) (lf 14832803989)) (node (lf 8121131093) (lf 101164465455116) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013756563) (lf 927831143905607708) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 1080977167783411756) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555767837) (lf 1004410480183771174) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549869) (lf 9003001981259928535060) (lf 16980549869) (lf 16980549869))) (node (node (lf 6107144219) (lf 13826023502) (lf 6107144219) (lf 6107144219)) (node (lf 1441187619047669792) (lf 119860592590926) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8929278100447367282850) (lf 1062950674377728056) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 891803991053746214) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3293515) (lf 9003074058645175894072) (lf 10000343173)) (node (lf 12953329817) (lf 123154966773776) (lf 12953329817) (lf 12953329817)) (node (lf 62127843434513) (lf 882780300131205128) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449960527) (lf 6272640657369000624136) (lf 7449960527) (lf 7449960527))) (node (node (lf 79174300680324) (lf 3375485) (lf 79174300680324) (lf 79174300680324)) (node (lf 96218744414351) (lf 1008892084880769052) (lf 96218744414351) (lf 96218744414351)) (node (lf 16577650899) (lf 945837291984273428) (lf 16577650899) (lf 16577650899)) (node (lf 8121147447) (lf 747678904554389524) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 107214866432044) (lf 117108525670547) (lf 117108525670547)) (node (lf 532537) (lf 116559910174766) (lf 532537) (lf 532537)) (node (lf 139103322218653) (lf 1004423674591936554) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105583) (lf 14093533220) (lf 2105583) (lf 2105583))) (node (node (lf 10477894764999764770828) (lf 1597560) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1613893) (lf 123159932829786) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 909835982755938374) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 101167015591986) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3490135) (lf 9002956974950468698186) (lf 11208351879)) (node (lf 1368103) (lf 9298122862643030704144) (lf 1368103) (lf 1368103)) (node (lf 120410953392339) (lf 1099000913752653832) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323242088) (lf 127552476479496) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 864780748316999696) (lf 11745222795) (lf 11745222795)) (node (lf 92487031319406406267060242) (lf 8855392004271011168284) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1745049) (lf 105015306240036) (lf 1745049) (lf 1745049)) (node (lf 2056315) (lf 97866467393556) (lf 2056315) (lf 2056315))) (node (node (lf 10268893319) (lf 138551552344108) (lf 10268893319) (lf 10268893319)) (node (lf 12886417560) (lf 123157516910646) (lf 12886417560) (lf 12886417560)) (node (lf 1827023) (lf 14093639762) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 990900775847247908) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572181645) (lf 981902379597906006) (lf 121506572181645) (lf 121506572181645)) (node (lf 15503843527) (lf 8265105228598277226574) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 990902975072010314) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 134152767569976) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 14764703824) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 83572547584016) (lf 1564833) (lf 1564833)) (node (lf 12175328519691862294538) (lf 1080987063925211232) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 1044956066809110620) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033271307) (lf 3260771) (lf 5033271307) (lf 5033271307)) (node (lf 7046733833) (lf 819738703118647320) (lf 7046733833) (lf 7046733833)) (node (lf 64327672045589) (lf 945832893937762316) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 8559955859918876213260) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812111379) (lf 1008895936929988632) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460662915092) (lf 1080969471201902636) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 8191345281055680184474) (lf 127556167467044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227619436) (lf 7748515297854340235284) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 88520954912905) (lf 102265521111098) (lf 88520954912905) (lf 88520954912905)) (node (lf 16912957596) (lf 8043735284817523802176) (lf 16912957596) (lf 16912957596)) (node (lf 1990885) (lf 105015306485810) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 101166210285606) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3293509) (lf 1098976173398556722) (lf 1089541)) (node (lf 6509830173) (lf 95667175669776) (lf 6509830173) (lf 6509830173)) (node (lf 100949364644900102929432590) (lf 122604673597448) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429788193594314358828) (lf 765686706262540296) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 24740152582155) (lf 3506545) (lf 24740152582155) (lf 24740152582155)) (node (lf 8633913991695749628042) (lf 7896161310237346398232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134705007206597) (lf 1004400583371014164) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576213) (lf 9395896332) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220629) (lf 981874339434151964) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1080980466318344236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839366271999406669852) (lf 1004418176765280294) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056891) (lf 801731996492808228) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 14362001443) (lf 10537361547) (lf 10537361547)) (node (lf 12953526433) (lf 138552290541646) (lf 12953526433) (lf 12953526433)) (node (lf 7047258181) (lf 891820484734795844) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 108863060230186) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3211601) (lf 1098986069003206724) (lf 13221666949)) (node (lf 15101075617) (lf 7822347307946563190800) (lf 15101075617) (lf 15101075617)) (node (lf 1513271052884099088) (lf 1004411577682149384) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194343) (lf 7453232278088559411208) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 855780147877691534) (lf 105563585773596) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650839) (lf 1044916484390510612) (lf 16577650839) (lf 16577650839)) (node (lf 16577781975) (lf 882786895388770324) (lf 16577781975) (lf 16577781975))) (node (node (lf 702645114753925252) (lf 113260637044780) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 991289) (lf 131953073193006) (lf 991289) (lf 991289)) (node (lf 9298167940976811344028) (lf 12819300408) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056431) (lf 16375513124) (lf 2056431) (lf 2056431))) (node (node (lf 10478164982626875768844) (lf 963883583041880142) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11953940565910645915652) (lf 131956428636256) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274567) (lf 945864779774967878) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 120958225186866) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 1044956066809086032) (lf 13356032135)) (node (lf 6912663591) (lf 7084252369413516525592) (lf 6912663591) (lf 6912663591)) (node (lf 133605361377491) (lf 105012755988492) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303419347177) (lf 7231952413996934955016) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892968591) (lf 981874338628845584) (lf 13892968591) (lf 13892968591)) (node (lf 133603213598867) (lf 11677319212) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 107764957872164) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255266907) (lf 111060607123476) (lf 8255266907) (lf 8255266907))) (node (node (lf 12282159239) (lf 1135014320159031342) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532957843482) (lf 8043744286519220420662) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12986944728738600452128) (lf 15570821224) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658034785) (lf 1098989367538040868) (lf 8658034785) (lf 8658034785))) (node (node (lf 270363) (lf 1135024766928781398) (lf 270363) (lf 270363)) (node (lf 1630405) (lf 1080977168320561230) (lf 1630405) (lf 1630405)) (node (lf 8121032805) (lf 1062972121162809418) (lf 8121032805) (lf 8121032805)) (node (lf 3457325) (lf 127556503011396) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 120960372670546) (lf 1335429)) (node (lf 1564827) (lf 7084252365015470014480) (lf 1564827) (lf 1564827)) (node (lf 981897982089117834) (lf 122606687084582) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 1062977062656868447) (lf 15772246187) (lf 15772246187))) (node (node (lf 80396297311661228071944203) (lf 3506535) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1333122668064718856) (lf 8265006119719660945432) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 16443416787) (lf 1062926485121916940) (lf 16443416787) (lf 16443416787)) (node (lf 9224480056519836713138) (lf 76971182948364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570453523) (lf 107212853051420) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 14227767340) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 129757338239012) (lf 1810525) (lf 1810525)) (node (lf 16980599029) (lf 9002902902068126203924) (lf 16980599029) (lf 16980599029))) (node (node (lf 10268876937) (lf 927847087293972544) (lf 10268876937) (lf 10268876937)) (node (lf 516155) (lf 8043744292016778559552) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 1062972119552196658) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 11140726822) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 8117450199120411656248) (lf 4630585349)) (node (lf 4362346513) (lf 105562780467216) (lf 4362346513) (lf 4362346513)) (node (lf 131405532684431) (lf 12818907144) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399416036) (lf 882780298319003656) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403915789) (lf 8265105198911463276568) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002017000365523092) (lf 1004410478975811604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 138554908754132) (lf 134149814779916) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1946361877) (lf 1080971123422527516) (lf 1946361877) (lf 1946361877)) (node (lf 466999) (lf 1080981565829988396) (lf 466999) (lf 466999)) (node (lf 123709890978005) (lf 1099000915765919782) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007735) (lf 93463857414180) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 14631329882) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 131955623329876) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 945863680263340100) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 127554758180906) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 9003002007648207601732) (lf 4764803079)) (node (lf 319523) (lf 927820696129224720) (lf 319523) (lf 319523)) (node (lf 63228026216531) (lf 945830694914506760) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040943791) (lf 97865662087176) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 3506559) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 117658213859356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101255893) (lf 105014500835364) (lf 15101255893) (lf 15101255893)) (node (lf 66528440393833) (lf 945837291111481364) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 954848892909928580) (lf 119857706909740) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023577) (lf 102266795671606) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 13288333382) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 97861903990820) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230797) (lf 1080977171206242382) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026937276495052932) (lf 138554572243056) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214782563847118569510) (lf 1004423676470984774) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3440927) (lf 107764488110136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1677860873) (lf 3244381) (lf 1677860873) (lf 1677860873)) (node (lf 1035927981531652258) (lf 819738698689380376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8929188018558074372242) (lf 1004396184787566604) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663541484) (lf 9002839845076273135624) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035172900632860393480) (lf 107212048367632) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089973376418857106) (lf 927841584031383596) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 50033349713947) (lf 122608834625572) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 127553281785876) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759285257) (lf 13087719478) (lf 31337759285257) (lf 31337759285257)) (node (lf 12550758555) (lf 119859250413626) (lf 12550758555) (lf 12550758555)) (node (lf 17248821469) (lf 15839518828) (lf 17248821469) (lf 17248821469)) (node (lf 8657838145) (lf 990907372917112868) (lf 8657838145) (lf 8657838145))) (node (node (lf 778273) (lf 119859854639194) (lf 778273) (lf 778273)) (node (lf 1908933) (lf 8265123246295321624660) (lf 1908933) (lf 1908933)) (node (lf 16175145189) (lf 120959097602128) (lf 16175145189) (lf 16175145189)) (node (lf 3457327) (lf 115462009143366) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 129757136912476) (lf 1335431)) (node (lf 1826967) (lf 819734300642869264) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 127556167467103) (lf 1695823) (lf 1695823)) (node (lf 62129722712109) (lf 630578717038575624) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 13624254603) (lf 3195245) (lf 13624254603) (lf 13624254603)) (node (lf 90068884532267570048622626) (lf 117657945423896) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 117112149942421) (lf 122605478903828) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566579) (lf 91268860657676) (lf 8389566579) (lf 8389566579))) (node (node (lf 12013707411) (lf 10469269532) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 16107044908) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 860285396503117862) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 990873288056635412) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416393353) (lf 105564055994432) (lf 12416393353) (lf 12416393353)) (node (lf 1564859) (lf 9298167925027583557696) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1004411580903374904) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 134151559610406) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3162443) (lf 9002956965054864048184) (lf 2483200005)) (node (lf 10805813393) (lf 113259361976336) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998018190) (lf 1004400582565707784) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 138554573168868) (lf 990866690986508296) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 86321394720907) (lf 3506553) (lf 86321394720907) (lf 86321394720907)) (node (lf 25841409253391) (lf 8855446045267516456984) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248672326) (lf 909808494965243924) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2023543) (lf 1062926485121794060) (lf 2023543) (lf 2023543))) (node (node (lf 1946329093) (lf 107214061027372) (lf 1946329093) (lf 1946329093)) (node (lf 35737953558553) (lf 1135030259721961516) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733455517) (lf 882798991828877354) (lf 121510733455517) (lf 121510733455517)) (node (lf 909407) (lf 13153894436) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 123159664394326) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1044942878508122180) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 9002839863767970807850) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 9002956972751445442630) (lf 9597689991)) (node (lf 1400995) (lf 8855391997673941401616) (lf 1400995) (lf 1400995)) (node (lf 102157552558725185994768402) (lf 1062954524547579912) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8855513644349823500462) (lf 111059801817096) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 123156241842243) (lf 9731956875) (lf 9731956875)) (node (lf 7717969971) (lf 10469965852) (lf 7717969971) (lf 7717969971)) (node (lf 15101255833) (lf 516132) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259515448) (lf 1098959680723779604) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838675991) (lf 131954482479148) (lf 5838675991) (lf 5838675991)) (node (lf 12886417590) (lf 864791192066850870) (lf 12886417590) (lf 12886417590)) (node (lf 778319) (lf 14966931530) (lf 778319) (lf 778319)) (node (lf 1827007) (lf 945863679390810148) (lf 1827007) (lf 1827007))) (node (node (lf 10805813389) (lf 1008922877850550356) (lf 10805813389) (lf 10805813389)) (node (lf 12027664488512300269574) (lf 8265096221399022469198) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911047) (lf 1099000917913403462) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 115461069619256) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10268778631) (lf 3408225) (lf 10268778631) (lf 10268778631)) (node (lf 3825524773) (lf 1008889885857513496) (lf 3825524773) (lf 3825524773)) (node (lf 51132995625029) (lf 860285394758287372) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 8117513223126915891208) (lf 7852679219) (lf 7852679219))) (node (node (lf 88520417976457) (lf 107212584615960) (lf 88520417976457) (lf 88520417976457)) (node (lf 3422855189) (lf 100063611633708) (lf 3422855189) (lf 3422855189)) (node (lf 138003542139091) (lf 12818448420) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 7231925398996240449556) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428896601853558792) (lf 864793393975787578) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227823600260169882) (lf 116561118134336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 860288695843356722) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 1044956066809085988) (lf 17248952545) (lf 17248952545))) (node (node (lf 778267) (lf 123156242038880) (lf 778267) (lf 778267)) (node (lf 127556637982856) (lf 1008922872817385556) (lf 127556637982856) (lf 127556637982856)) (node (lf 7315742763) (lf 134155384815696) (lf 7315742763) (lf 7315742763)) (node (lf 3391797) (lf 134153707094086) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 129755928952906) (lf 155655)) (node (lf 1319067) (lf 5756068777307456864272) (lf 1319067) (lf 1319067)) (node (lf 12175328519692063694914) (lf 981902374564741206) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 1062972121699680338) (lf 16846266603) (lf 16846266603))) (node (node (lf 684626317392527492) (lf 3539297) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046750217) (lf 7084369463003828371480) (lf 7046750217) (lf 7046750217)) (node (lf 64327135158293) (lf 1004411577950584844) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 81373255860236) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170760) (lf 927848735823216664) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852204053) (lf 927847081589604396) (lf 7852204053) (lf 7852204053)) (node (lf 120410684874907) (lf 120959097602084) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558109) (lf 9002812830075578630164) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10268893333) (lf 981886984287633466) (lf 10268893333) (lf 10268893333)) (node (lf 12886425756) (lf 12885884992) (lf 12886425756) (lf 12886425756)) (node (lf 106994141370981130044981282) (lf 909832140035276850) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3187075) (lf 93469628776486) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3195205) (lf 9002893911361545863218) (lf 1335443)) (node (lf 2214830105) (lf 1008885487811002384) (lf 2214830105) (lf 2214830105)) (node (lf 61028197556295) (lf 1004384089891045384) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429734148749317144620) (lf 6567707497755597504520) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624500363) (lf 3441009) (lf 13624500363) (lf 13624500363)) (node (lf 1053944579064422562) (lf 138548666662936) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16443416773) (lf 14966489108) (lf 16443416773) (lf 16443416773)) (node (lf 8389566565) (lf 107761535320076) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 927848736091652124) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 963886874261880876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 1004411579695415334) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549853) (lf 9003056024455457079316) (lf 16980549853) (lf 16980549853))) (node (node (lf 6107389979) (lf 14227767331) (lf 6107389979) (lf 6107389979)) (node (lf 1441222253865320504) (lf 123159127523406) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 1876069) (lf 1062972119954849848) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 1044926379995037734) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 9002902928456405270596) (lf 13221568645)) (node (lf 15100813465) (lf 131951059927056) (lf 15100813465) (lf 15100813465)) (node (lf 62128917192721) (lf 1004410478170505224) (lf 62128917192721) (lf 62128917192721)) (node (lf 7449960495) (lf 91268592222216) (lf 7449960495) (lf 7449960495))) (node (node (lf 85771571798154) (lf 3391869) (lf 85771571798154) (lf 85771571798154)) (node (lf 131403384971431) (lf 95667980976156) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134423) (lf 1004418175557320724) (lf 14430134423) (lf 14430134423)) (node (lf 7986896983) (lf 765693303332306964) (lf 7986896983) (lf 7986896983))) (node (node (lf 86321931657349) (lf 105564055535660) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543129) (lf 117659421818926) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 1062972119015325738) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105567) (lf 14764703780) (lf 2105567) (lf 2105567))) (node (node (lf 10478164982626875818004) (lf 16912769148) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1459221260487139394) (lf 131956025983066) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16443547845) (lf 1004413780866187334) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 107764085456946) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 9003002010946742485066) (lf 13355835527)) (node (lf 3691372583) (lf 1008885489422041104) (lf 3691372583) (lf 3691372583)) (node (lf 133605361361107) (lf 860268902083624972) (lf 133605361361107) (lf 133605361361107)) (node (lf 13577380161132323242064) (lf 129751499767816) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892706443) (lf 10939924496) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 819750793317302316) (lf 102816619585683) (lf 102816619585683)) (node (lf 1843353) (lf 122607492284452) (lf 1843353) (lf 1843353)) (node (lf 8389615731) (lf 101165002326036) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282175639) (lf 11678277678) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 131953610063926) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 14966997074) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 1098987168514752548) (lf 8658067553) (lf 8658067553))) (node (node (lf 14832345237) (lf 1008923975214694486) (lf 14832345237) (lf 14832345237)) (node (lf 13893165191) (lf 963883578008715342) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 1004423676739420234) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 13153992772) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3473723) (lf 15570108496) (lf 1106053)) (node (lf 1826977) (lf 8264825971336519286800) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 9298240000213807661152) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1062970465587028060) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885902347) (lf 3309923) (lf 2885902347) (lf 2885902347)) (node (lf 7046897673) (lf 102264782405656) (lf 7046897673) (lf 7046897673)) (node (lf 64327135043605) (lf 1004418175020449804) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 8707529812508821061644) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 107212585238552) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 105561169854508) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 127550328922148) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 8117450179329202356244) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 101715631349909) (lf 1135014320964337722) (lf 101715631349909) (lf 101715631349909)) (node (lf 16913006748) (lf 8265096213702441074752) (lf 16913006748) (lf 16913006748)) (node (lf 1876163) (lf 1004418177570586674) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 107763280150566) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3342661) (lf 9002956961756329164850) (lf 872488965)) (node (lf 2214797329) (lf 7084369458605781860368) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717255) (lf 1004393985495842824) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091627) (lf 9127100424) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740152582149) (lf 3539313) (lf 24740152582149) (lf 24740152582149)) (node (lf 24741897609229) (lf 8265096191712208519192) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 860288693830090772) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 120955675049996) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677893651) (lf 981891931620196380) (lf 1677893651) (lf 1677893651)) (node (lf 9076653868811560468630) (lf 116556286296108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861148) (lf 1004423674323501094) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056887) (lf 91264834125860) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 14362632278) (lf 12550643867) (lf 12550643867)) (node (lf 17248559289) (lf 117661971955796) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 1004411581708681284) (lf 7047258149) (lf 7047258149)) (node (lf 3424531) (lf 11409162282) (lf 3424531) (lf 3424531)))) (node (node (node (lf 882786900221427845) (lf 3244369) (lf 8117513256112264724548) (lf 882786900221427845)) (node (lf 8265006124671490523280) (lf 7896134284241535614992) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1513271053890756624) (lf 909832137216704520) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194319) (lf 9002758780282980319240) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973579) (lf 3383707) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664260774) (lf 8265006121918684200988) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 1062930883168428052) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 891794094777729044) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822122132367603810436) (lf 113262784528428) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639513) (lf 11677925422) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520860) (lf 14966784056) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 828760191729549348) (lf 2056415) (lf 2056415))) (node (node (lf 86322065875085) (lf 981897981551394894) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674949) (lf 15033368672) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 1004418178912763974) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 127555295051826) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3490139) (lf 1098999263142838352) (lf 1122313)) (node (lf 56628540203047) (lf 85772107743256) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410953375891) (lf 76972189581324) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731837160) (lf 828737103596027912) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7600842263877932630150) (lf 1008895936393117712) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 837769598262853778) (lf 1008901980485435436) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626206978131) (lf 122608700391460) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255135803) (lf 9932767252) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 837769597188259894) (lf 14429905047) (lf 14429905047)) (node (lf 12550824107) (lf 8265123229802647207990) (lf 12550824107) (lf 12550824107)) (node (lf 12987084341976450695200) (lf 15570108511) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034753) (lf 120952453726244) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 1008926174237950042) (lf 270359) (lf 270359)) (node (lf 1908935) (lf 8043744303011894837332) (lf 1908935) (lf 1908935)) (node (lf 8121098345) (lf 1099000918181838922) (lf 8121098345) (lf 8121098345)) (node (lf 3359023) (lf 129755526299716) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 127557442535506) (lf 1597573)) (node (lf 1826971) (lf 85771570872336) (lf 1826971) (lf 1826971)) (node (lf 1053955576127045770) (lf 122609103093823) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 1099005865245966440) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 864774699392434200) (lf 1400875) (lf 1400875)) (node (lf 14295916693) (lf 1062972117002059788) (lf 14295916693) (lf 14295916693)) (node (lf 2007157) (lf 945832893064970252) (lf 2007157) (lf 2007157))) (node (node (lf 82814444134824463330082835) (lf 878301993364799516) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 101717107957911) (lf 14362001452) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817045) (lf 134153237332004) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599021) (lf 7748542319452104507412) (lf 16980599021) (lf 16980599021))) (node (node (lf 12416393365) (lf 963875884313002048) (lf 12416393365) (lf 12416393365)) (node (lf 516151) (lf 8265123235300205346880) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1098983324385181746) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 120957419880486) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 9002893914660080746552) (lf 1409392645)) (node (lf 6509830161) (lf 7822284257551779889168) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998051014) (lf 9127583752) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 131957302051044) (lf 909801896485879816) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9887652990688889487364) (lf 3408249) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351139264859291660) (lf 8265123213309972791320) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1761367) (lf 891794096455729172) (lf 1761367) (lf 1761367)) (node (lf 134706416615636) (lf 7748434228663000907788) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 46731190542357) (lf 107212853674012) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 1135026961187029036) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218715) (lf 12819185706) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007711) (lf 1044928579017981988) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 15033172003) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 14228062292) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1004418178778546244) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 129753781469226) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3195219) (lf 9003074065242245660740) (lf 4764852231)) (node (lf 352291) (lf 7896161305839299887120) (lf 352291) (lf 352291)) (node (lf 50033618214931) (lf 1004418174752014344) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040911055) (lf 101164197019656) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723147) (lf 3539327) (lf 5301723147) (lf 5301723147)) (node (lf 1466419) (lf 119857237147676) (lf 1466419) (lf 1466419)) (node (lf 1761493) (lf 122606686879780) (lf 1761493) (lf 1761493)) (node (lf 70926621122665) (lf 990873288056274964) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 954848893111279748) (lf 119859854393388) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8120639513) (lf 7600923349557583544374) (lf 8120639513) (lf 8120639513)) (node (lf 794719) (lf 14966898758) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 1044932977064558628) (lf 2023615) (lf 2023615))) (node (node (lf 14832345243) (lf 1135020368882270286) (lf 14832345243) (lf 14832345243)) (node (lf 1630279) (lf 16912449656) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1044943972181205062) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 108863999754296) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9739988966106397196292) (lf 3277149) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1035923583015338118) (lf 864774695634173976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8929206032956583854226) (lf 12818939916) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140753663541480) (lf 9002902895471056437256) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10035389081661512728588) (lf 1134996725959720976) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8929061901273685835922) (lf 954863182198259756) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 111063492804644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 129752305074196) (lf 16980598971) (lf 16980598971))) (node (node (lf 84626873552489231146975240) (lf 927848737836482614) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16845856939) (lf 123157785346106) (lf 16845856939) (lf 16845856939)) (node (lf 15101304993) (lf 16376127604) (lf 15101304993) (lf 15101304993)) (node (lf 17249050865) (lf 1044950569250865188) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 1135026963804553306) (lf 221207) (lf 221207)) (node (lf 1613961) (lf 8855419056655101018196) (lf 1613961) (lf 1613961)) (node (lf 131957033582820) (lf 127556167467088) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506479) (lf 120959567364166) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 134155183489116) (lf 1597575)) (node (lf 1564815) (lf 837748699420786704) (lf 1564815) (lf 1564815)) (node (lf 44535523139655) (lf 129757338239039) (lf 44535523139655) (lf 44535523139655)) (node (lf 68726792478765) (lf 76974940848136) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476787339) (lf 3244397) (lf 11476787339) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 119856968712216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134704470319253) (lf 860278798225293332) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867093) (lf 93467883945996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161191059) (lf 10940022812) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 983084) (lf 135802102669463) (lf 135802102669463)) (node (lf 51133398294557) (lf 1004400584578973734) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050869) (lf 1098959680724140052) (lf 17249050869) (lf 17249050869))) (node (node (lf 6789122479188201341064) (lf 107215269593152) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564855) (lf 9298239982621621616704) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 1004413779926663224) (lf 1925283) (lf 1925283)) (node (lf 3244301) (lf 9002812839971183280166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 8560280143281303289912) (lf 4630683653)) (node (lf 12953329821) (lf 116557896908816) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092016033906830) (lf 860288693024784392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 1044909887320260616) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 3539321) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026049810471) (lf 1008889887468552216) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 1004413777510744084) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147507) (lf 8117513225325939146764) (lf 8121147507) (lf 8121147507))) (node (node (lf 5704491029) (lf 100066497314860) (lf 5704491029) (lf 5704491029)) (node (lf 66524816023607) (lf 131949449314348) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 909820589593149482) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 13288128548) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944730714125) (lf 16107462768) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 131955757547606) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1044942872669577284) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 1062942977796210730) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 9003002008747719229510) (lf 10134560903)) (node (lf 1466531) (lf 954842293893496848) (lf 1466531) (lf 1466531)) (node (lf 102158438002440724053245970) (lf 1062924286098661384) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 9127460872) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 734172510832263184) (lf 9731956871) (lf 9731956871)) (node (lf 7718002739) (lf 138548935098396) (lf 7718002739) (lf 7718002739)) (node (lf 1761433) (lf 1564708) (lf 1761433) (lf 1761433)) (node (lf 13872496543863466164280) (lf 91269397528596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838659603) (lf 10939727916) (lf 5838659603) (lf 5838659603)) (node (lf 105565532897432) (lf 113261912113206) (lf 105565532897432) (lf 105565532897432)) (node (lf 1843423) (lf 1564752) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 990899676335603748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682637) (lf 1080980471888609364) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027736546106338197510) (lf 8855392031758801862734) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911015) (lf 122609103142986) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 120958627840056) (lf 3457321) (lf 3457321)))) (node (node (node (lf 84122371432581) (lf 3440993) (lf 84122371432581) (lf 84122371432581)) (node (lf 2617548809) (lf 1080947480969183256) (lf 2617548809) (lf 2617548809)) (node (lf 64327672045651) (lf 801717705861644300) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332435) (lf 8560280116893024223240) (lf 8255332435) (lf 8255332435))) (node (node (lf 720655664502898824) (lf 878301993096364056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852154917) (lf 864793387331960876) (lf 7852154917) (lf 7852154917)) (node (lf 138003542139083) (lf 14965932068) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250171) (lf 7305712375291212873748) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598984) (lf 12483584058) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953542813) (lf 117660629778496) (lf 12953542813) (lf 12953542813)) (node (lf 876647) (lf 1004403883919212594) (lf 876647) (lf 876647)) (node (lf 17248952513) (lf 1062970465587003428) (lf 17248952513) (lf 17248952513))) (node (node (lf 188431) (lf 123158389522528) (lf 188431) (lf 188431)) (node (lf 1663051) (lf 1080980466855444564) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 990907373118521426) (lf 7449960523) (lf 7449960523)) (node (lf 3424565) (lf 13556645962) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p29487 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97c17842f584be0bd2156c25d05590fae1df83ea882f0f0420b44198782106223bc3c308ed144e2b085128a1f1584287450d8ac21432288c5610a2142061e090808af3157c2bc518b877e462a8a9c3c322a5450e12e9142a1af097c86b50b9873e42e2314c25b0c5112ce02684b2a37b16fc35951bb8ca219da8dcc10700ca09da8dbc17b236b21fc3dcc8bb0f710b4613982790bbe0b428d9c11f02a946c6110875e8fa71f4c10251af8a46458a8d6c1d1044546ae01f83caa25344a41e551a989561ad28d3c4e50d6946962df85f72347165435947dd91761f728d0c80510cb2214432519f80ca088a8cec6510ce1466e07091998486041a8cbc19706c946562528150a32717141ea51918c5e18c42d2518f836e055a8c6c75f0596088a8c5c06d0bca0faa8c4c0e901ca00aa1e5c3b50795461e2cb801f04ed46162ab87750add11d61e18474a3070e8407090a4a30308ac0d181c6a2ff121c827517d8eda156c8a5845310d221ac46788c910f621842b781ef097d45ee3b6852522e245e61168887038e1f3e41187cea2c708e48b1514b834e1bbc22984f69ebf090c0cf4f5da2963d7476684811ebd15ce2ab8572a2ef193432585a4a2eb0e7c0b38326a2e721fc45cc8bb117145c62ab822d0a4a15ba480c35706a624028b7c5db0bed45b60308045010d41567929055090a41c28b5c7430e961caa23ac69308e945a60d68222a2cf334c70584851b8545967f88ef9090a406a23ac12908e923d6487807511e9267e4cf8351121d458e2ab87750ade438c5465161878218542d2515f840e08440cf47e7902a1f9a8aec11f08ed456e00b801f010d456600d8086a2af158c2af84e8a2ab018413c51538ac2158c23851518bc6177c3af514f8476067a8a6c3c3023e11d28a5d14b1daa11f476b514b891612147ba50d98eee43628a4c3c308e941367fe9009083e404a823d0472096107c826514784b6176c13a514581a60b0a8a1c615014e0aaa8a0c7630d421c3a169c3a105a544fe167913d8cb219542d2513b84ae022c15047e585661f921d8c781076144e672b80f31d4944de5e38bd50a322f3289ac03b079b16cc1e647e58b6617f41da8257011600ec15087e5079920b643c882ca26712ac0cb81510d6a44c61c28364a25f170c39286b2a25b1c9c895c4a30d6944a641787b3902a1eca893c5930b2a1c0a892c58b0b1a1c0a5aec5e516b9448e09f81c6a243038408243ab8ece0e4c11c83aaa23f1da41d4511d8aae1dc42238570a2370ed42d983c8a23303cc52250c38116430a88bc3bf0aca158c1f55115849643d214fc093053d042658d862117a1040e084820b0205415e07181009ec33d842dc85b520ad3d867b085b11ec5444e79e827f1f1d4446094847886230e5c188510f806a0f2403b87998f32209a839c39320e5443601a83c8a2170efc03380ed07d53eee12b82591f75442618a8b5ca20f027420a5105836206b420a5103888e110451e5101902e1fbe46787eea1ff083410f8100a1fb3b2413f8edea1f721f43e3c8c90f8d1bc637986f10b4943e6561851b163143de12490f581c2041a879cf4301973e5413f8e5e818f031c00880ca84ef096c13b50f1813a105a5aec25b16b943be1cd83b0a1db16fc2fb50eb877e0924083806701c60faa21dc56501da10ea874c09d0831439e37c84670a1d43962de86090c6d438e40f8883910a220a870c249020d437e1cb82670c860b0c0ff8312a1bb1bbc0d3836aa1b70e7437f90d98c961d7a86bc69302520bca86ac0e1049203fa869c4ed1775434634186b6a19f174c02d83e08f33230c3cc50cd8ca219d2865c6f70ebd43263bb872aa18f217c46787b4a18b1c2431550c3805e03cc05b50c18f0e209285fc7290c71226e2c3889b1182222285ec375044542ee1e4862b216f20a444fc8b3113d1f9685b87e4a1731b440b7832a907b20f485bc8c1104906360e180b8830706340c18222a16b16dc01f848f079942ce336866b0ebd42c6348870105e942be0ae86c3215b05fc37090ab8f7a221445e50a989560542853c64f0ce9429632882d2a1430e5c0ad86c506261b8440088cf1169055e37a850e82a3055c00981508c5b0f0485046298bb60c6c03482788afb18b42be86288cf3427c1118185029919ce33987450cf1428e2fd862aa14318540538416a13f046c08c82228877196c21d508387420b42422c25f210500160028003108942762b2843a907321e441c4831918220f23c3c787106112ce1de84b2a13723043f2485b906620fa3c8c79110b542660028001112f17341ef478b8f16225a3fdc7910ff520ce3c58832908b17ec20544b38b8e12cc1ea42cd87420b323cac7951089425e0cb814ca12b047c24b8154a1271b8435547a9910218f645587a88c7318f42c5863882d705b40b5802aa12305940b1802aa11f1bd40d8850ea11b034c07c508b8cea16f433b4b5d80da09e254bc809119e2312546c39307551aee05880f48d6b1aec2c686b4950f0d141a6833516b90cde5468337069e0ce45434337951a2d7419b8a96951b0d2419983471519422674f82b51f6d421e7488f4b05663cca842c2b51d69420e08e868905e542060d681b1083141fe2d586d90d5540f6244847d207941f64da8453136141ee27689b4a0f301940348222a0ef012c1ea507580920552839c2390751) (ReplayFast.packedGroup 6 0x443c015526987c610da933c193008a49968878086a4c7084c08352618f72497e40d83a8a4bb0f9c21c51b5845a04dc8da9170a3cb08e48f2525b8b16166c35b525987ce10f292bc86b10f9495654681c924a71f3440f525181aa03da903c779240d493e0d581ad005549362b991b5a36a0602925c62b11471e8445152498d921d7a923c64908551a36346875ea48b192416052438a4e1d9c2b8524183461bac1b6523f8efa15e291ec60b054d48ee3bf8676a473224c40c5237828e050c015523585320db2919c781048215e40f49120a3f303340fc91f8a46315cc8da817e8cab0b341698655055548be03781068f531ea42b9522d8fde1e8a915c219033d48a61d491d902fd489e3808512a44b059c195522381a6487a910c0490185487e54691ed01ed0bb637d82ec9197037c08342ed83660bb41be47c590d21f123e7c7cf1195487607181069d430ad4750521b834e1bbc1b6521982ce0cb290bc085233148560308276a42743041ef521185623e1a907c0e3087a19dc906c3f3020d1c463888570a417176c13b520982ba05fa903c2410a8a15e2902c1b10a21480e1098100a4030fc408351dba3b6199a8ffc1b90e0214428fec3e3087147ee09b81c6a3f30db414b9082a3ef08ac8f751f5a3d247ce40f91f1910615ca8f7c773151947b63d5881ea3d7038484142b9951a0ae43f6881ca3d31dd454650fba1f607228f3c0e123a547963ba8a8d21c615c28f1c63d01f1478644a8668a3bf027406451dd8dea1442457c821115d1f2e3e387b68f931f243e587b90c7a03d40ff8178a3b747542b951d98f7a207a8ebc1a50dd2114c27b51d5910622b28e9c6512105474632d9082a39f192416147ad81f21eb433451cd8c7a1f2a8e5c7911055472637484f68e231c448e3c89310f947163d480f8a31b0a1c7a443b187360ec28bec81f110646128a5c82d0f851f9e3f387d0a28b3f8c7d48fd50fca3a9289fc88910f5447e11f90eea21f017402f82228f271e4c3e1510d8b7a17da86cc24521dd4316102888c8f5b1eb445750c38c9e10f285dc019010d4286327866ea11b035407c499f9e7a16dc7a649018a4e470246bc4831dd1235632882ce91a704a434982f491a3003c00d8154919f02ac08148cd87424632464c3b521750b4612d82d0918f1b0c8be48c3874244fa460c3b5221d15be3b6856e917716c486248b38686428235dc2290d7522c62ac914a8de71bcc86c48ab9202267a1eac3c107a922a61cc9144914b0e4c88f43cd876a0f3244bc3b522190a7e301829e910b0acc86148798efe19d2437c3b7112d0b061cc82c0853b095c14e42a184ae0a82411c235211915c62ab857087b70edc1ed43e1876e0f82189c39706250b0e1cc82c288170ee42054369872a0da2172c25905c90ea61c983a8874f0e4c1d343a587260e921e4c3b507910f1e1da83c688bf0eec22f43dd876e0f721efc3b707bd116e1dd845a88c70eec231445d8776117227cc55909f110ae2ae842a8f83208c3e0482190462082409c8231025201e41188068ff3208c3fc47e390461f8a3dfc8230f7d1eb641187ac840b22141024117910a045a3e6c8850f9921264428848902b221443747ab910a1eaa3dec8850f7906a640a81a8801b205400647a1902a1e823c9c8790f25214e43c8852912b22ac45448479156211a3fac8ab0fe91fb645587ec8fbf22ac3ef45d5917617523cbc8bb0f2d1ffe45d87fe90c722ec43148939192231a435c8c910d5202e464880a8ffb23243fe4889919e22223d7c8cf0f5d21a6467886890bf233c42f4809919e2022400c8cf1001224645288b090ef229443b479b91661e6a43ac8b310e9213e459884e908322cc420479f91661e7a426c8c310991f5646087d48f0b23043c248559182215239fc8d70e7d223e468873e911b235439f488b91a61cfa444c8cd0e7d175644985d48fb322542ea4587911a161a3ebc88b0b0d1f5644485868fa322442c347c3911e161a102c7d704091f063ec82048f631f5410247af8fa208120d4c7c303511e6e3e081a8822f1ec408b47978f5e045a04ac79b012900363cb800c8f271e4c006478f8f1e00323c6c78d00191e263c4800c8f0b1e1400651c3809a12bc8df436b872a0daa1b6c39506d913de2ac84f6897b156c25e44bf8ab612fa260c55b098110b62ae842c88130ee4204440d87721032203c3b9080d11861dd8460a383155c2b7456b8aae15aa2b6c5570ad9464e1de9192a31f15848c75185847246120abc56102ad0ec612683b0a2ab096c8aa5077877a41da8b0c25d22c145761e1915ca2131794884511d846e4472839c77520e544861249120a20b0f0488251078782441a888c693222143a61e090e8a16b0ed485a50b184be42c286ec39521b943c61e090f0a19f0edc86750e78ac2439a852c3a12149423e29f908e859f0e8416742d587420b5221fc565087d0a9612e82a48553097415442a784ba0a9a285c5610a1546fe1de83d488370f0420d441587821052209c3c1082510e62b28438886f159421b443d8aca10f2194c39f06510cb61cf832c865f0e7c1974471878611c21bec39d06f909e612d827884eb096c13a427b84b609ea155c25d05550bbe12f82ee85e7097c1794479878611e2239c3c308e509ce12d827289a7158c2694327873e0c9a195c39f06550bde12f82f685e3)) (q (ReplayFast.packedGroup 6 0x313e30490f096c7170c39186b085bf2d8c16f4c498956310e39286b4987718cc5b9c59b0d652d8e5b18b7319ca30ec1718ce898770e741cd82fb1a3a345a5b9c39d07362dcc61d82f91a3a0b8c6d44c3b96c6365c1ce839b1a392dce5b182ff060a35f4171c39f07360d7216fc2df16c60b8c68682ff1b250b8e5b1839f07360b8c67282fb06ba33a2171cb63073e0e8417f8b7285bf0b7c171839f07422d8c6728b7384e601841468c3a96c70e741cf83a116ab0bc41778595003609ea171c39d073e385c97f8d9285bf0b7c6b642e1811602da16fc2e105c60b7c9768c4285bf0b7c9768c5c85bf0b7c0208b550f0e2d7e41283c896ab4c5c1cf83a104e609d497680510032164c6248c4f082e107443742df80820ed45af82590bf60b7c5aa87c296bf4c5c1cf83a10b96173413d806118912d5641683c885bf0e741cf82df05ba2d52171c2e125da30a2170d317073a0e7c1d0828d04e609d46768cf11a22014400c85930b9600d41568cd905c233dc20b841d10de1e1c412889685c317f41da8259073a0e7c04983c9104a1f543c282e305c22d525a3c615014e0ab217bcc9f073e0e8417b858904e90bde17b83f718691f46301840a8723004c8df42f7993e4c5c3ad821f073e0e8421e82f7262a4c648df800f002209ec2c9841685ef327c98b821f0eb610f41fa8391096e01bc3a8839d042a0e7c1d08b47237e003c0088013005a0134025827b21fe164c2ca85cb055a0bdc8a48c670a2631f404683b916be01546af8cc11f7637dc6f88cfd1a823634088800d0b5e180c34087d096bf37246e580f3147e114c5214b47993e4c5c1cf84930942139498c84e11ab22d1c6e88dcb09da2a7c5e48b6302ba4b3c3618cd4968f327c98b821f0eb610f41cf839b168e2e0454f8bc517922e945b1876f04624b3c20f91f110092d1e64f9317043e1d6c21e8b5f083e2d1a5afc39f07362dec5d38b5f17562a64119876d067e2d869678801102e0ea25a3cdf509da37c21c8cc9f072201bc98b875b043e0e841cd83f509ca137c273843d237e2dfc5a38ba3177a2f04025876d047243fc5208b610886488a1c8c06f193e4c5c1ce875b043e0e7c1d08391237e003c009804d00960fd413d843d21fe165417b8c6716e6136c5b04d5f81e6107c51e4b618eb61d2433b8b61148a291c8818d5e96e729045b0c0f31abd0e4664f931704361d5c24984d3153a0e7c10d8c9f262e1d5c24984d316c2056c1cd8b7f04620e745b993191776069c1d08b470eb6087c1c8843d17822e8c6c392cea6371e4441b4d87900a32ee2ae80db04092826504833f141531f665d8cf705fa361a633cc6718fa0bf463653198ea2085424984a10a1d4c5e1cf83a10bca01b413d5315873e0e8420984150b26006413d53138c1243a2988c01901854c3e2e683daa61b13ec874530b8b8e3482984c6870d614c1e1ce839f02521a4c17b53058b8241da981c39d074248f2980c1e3070d4bfe34482f0a5fb228c05c52fb811602e2464c5b311914be61cf839b032e0d7a97bc68725eb16fc35b52f383ca41d2978c7230d694bbe04d82a4a343130c8a64d338b8e129c690c047237d3476392838899ab46842604c9f993e34741cf839b19aa0be41ae8d20993f0e741cf82f125221a2464f8d3306123352976c39f07424bae0308272a5d30e543758888a5cf1dcc90fc235243d1a4612e825b059d1a36348868ca5cb1df4971c24b0af14b8635686af2279491e06d9246a5bf1e442c352dd8d86057426051c78a321ba43b3822d238e490a94bc23701aa4a5c2b952db8d8605743b6823302f61ed43de885f117a130437083d70bce0ff296cc1b90e02143a947c767251d01fe06e80df005501e603f807900551aee35d91eda3da0ea2941c24d2505494611b844324a14b5e1bf8654a5ab057436184bea5a70a247a452d19cae3f841468f3aa1f708b40d2851b21f64702967c34302b61b1418952cd9d620ad47a452cb9d4a0ad479d410982122f32964c6c3258622f444188650ae607bc25f52c782de134a388c6e90e214b16119817ea5871b0c36e4af982b6057457c4123824e048c11152c1954e149c53752bf8eda48c61199230a57b003c00c80c8a57708c43b492b9868e0ea295bc39d035e088a92cc5390af12fb6075864f24b129a65f0844314bd299e2208baa94ab29546068a6908862fb252aca55088e11145f54a5594ce110452a52b58cb603b421e52b3855e337a90dc29924354ac61b68a8d10162062957c09b23d3182c15447e9847247a2398c299056e1fa43f687ef103a0b043988a8ca55b29245e7844717a54aae34486b6a55302c474852a7834a147c89147a9846e1ea407c529ba53606d417752a58b861aca945c65b25154a8e1668219065d4a6e86b929b05e1184e30982aaa54309847a5529f826a089c0e3529d85fe39a294dc6910a1d4a663a590b106554a5e2158847908e220294ac3270d960bd2949c52304664a3a948c11d05dd4a3e8e091c7a38e1c3a388c7670e214a361e183c10a194a2e07682d2a5131a2489752878876450c8e85285803605323e5c7cb03894a0e3c08578a5031d043a2851124ff084c84e527d8f721ec293dc19702a149e63e7870e89ef069427b5277842614428e8c0ed23a149d605b92738f4220ba938c241247d49be1fd8676a4db012c8c9526b808a) (ReplayFast.packedGroup 6 0x35c42d683cb104a13b4418808d081217fc1f88cf5083e33fa2ffcd6b0c0211f42c1803b1ae216b41e5882510aa13b422d846102be20c40468409104e1e2c4158891105e1e842bf85610bfe1aac2f887070f86157c2b08c0b1576149c220834b246201d405a47c389ca2fe23cac19719d517fe6b886d70daa160c60985fe8c034d7c6d88db709da33c43008cee801713b41dc8cfd10861e543c887c300161182678cdb10ac215941f88daf26b236ca300cd71051a311a2ffc5ff0aaa1804446886509da116c230815f09822b8e1eb83fc8f1f0ee49c081150f1d286e2b185651a6a462c6ee49a78ac61584994479f809a464a200cd712706286c2598ae30f3e36ec01d8d710b5a4c8c700808d0772158c2b0856519e22ebc5d88ba1134e0f2c22a8457080220943c287d500a20f646ea4b5f90622d7a678d3231c0233c42b185611632114c58b4cf19a160ad41578e1126ea35123cfcae3011a4c8c3a78dc10b5a00ec8ea8cf1079220bc41487a10f3e381c2e192550172341415793731a8549562af85610a3e4e12678d32326fa33c470351d588fa49526e0d3230e9e157c2b08db709da49545e2852317961c946e08b19056a33ba6f3d1d50ccd2b8e9918de31bce36c423e8ae31bda33c62af856117622ecc28c872517712b8e9918de31bce36c423e937716291e7e420879f19e1286e99180ab0442083c10b8561199632fc0f58cc709da4e1c571847d196a4c2c6138cc3020203cc50d5387997e332c9918cc709da1d3c92a855f0ac24e162928bc4a70712ac653538189da357a9bfc2b519394df601d83cb104a20bc41488310f4233c644f8cf09bab172c88b8dd4a6f71a249bcc11d05e94dde15a8cfa99e302342fd8cfd081a33c415a8d0499e3023467853758b864dce3928e4ea6e30acc97d927307994dbe2b08565220d4db636d936b9172222a9b4c7270a914d9e392932ba6561ae29b2c05b0ba60f7a3c7c7910f1d293e2b185610aca293c2298a50a6c708cc3b691c126c345cc37050af86ae42ba9afc49726494d760319116a6b7157c2b081e90a954d6620f8ba485ef162417b535781e6107c528534f8e46128c9a753558e9e49529a9c49d264922ee15988baa6a3158c2b08565082a104c010859b08f14d3e2af85610a914d362b08565014e185420d534b8e4e15329a4c68905e94d1e393854e885312ec25c8429084e4312894c111225205029a2c5610aca105420980110b1646fa06cc4411545035e06b80d90f094d0e45c86e0a6830dbc1c4533f8ac6158498f533d8a362a7a99dc04d267312a40a953378a322a9a922c0db24894cd62b18561177614645e153338ac2157c0f3854aa3c347841d453318ee2111c88e91d50cd14cbe02988c0a3c3478440e532da4721c3a995c59b0c754ca608f8478a64f0bf464053258ac6158499053238d0e454a990c11f08e54c7e1e19110990f321c8c58c72a63b129486553198ac21594901c6090825432e2af85610e5215227ddc5570a461a7c2b791730db938c63bb90ca9c4f081c901404787a2011a67ec08d19f937466e882ff0602388a6e8ce27061238c222fc36f22850f861b7831505dd011e6e88046800f117c00383e09137226c7dd4047809a011c712525588a2145492a530786de0aaa71cc7291c9d374671c8dd1260e1ca4243931597721a845db5307808e0c24616848707a600442288e3d03864c5498393190832423c56953199c7a114471b84ed17624c5e37a850aa60f38f42289306a62b38f4228863b260f181c3048e3724ab142c740c4ed1761393e305863a9c83182c31b4dd1808e004c0078e4307ea3a0417e8303050239ac73a8e4f062a37442ca82789c7f182420b4e3987ea49542438309008e390471f93070cc638e2983c67317694c06154859304ed4b1e30a8418a4ab011c73440bb81e602ea911c19b0316088a8f8c5490362154a84cc1b10a253eee33186269c430dbc17a4e17811a17ec2054df78b9a01541ef485b8b9a216a6fac461263621ba6f8c31504f1374618182f3062a39d26e5c31505e5372636892c69b7b00e40198e209b5300840644d97a3960f2a6c9c4fb22b9363667b86dc9b0f22d43704ca980420312156ccdf055a32a2657c22b24a932a66b68caf195135f602180c89abf04546af4caf873e0e6c17c835d195d35b617e839f07360c0c1ae8d7c9abf1a042304cbb997622326acc6090c75345e3b78d078dba34061d48cf7904222fa676c76f07513366252927a99331c9c35a4c6d8b16166c3584b7989da1182171c39d07364c02156c2e3055a31b25a9c55109c2153a156d307073a0e7c1d0839b05de4a4417880210b361a241568cd9071234046768c99090a1d441ce875d0e920e841cd838703d2423c68384b50e564c4c67b84ed16f22d4c14c8b2885c7343465182e30612345a6a0c0190189347601080c29a2f0e741cf830325fe36a2688c39d073e4bfa686c39d073e4a4245dc5fd117533f6276840c90b7015442d4cf18172148485148678f82219c96a485b883e0f7a002c41f000a216c84c4ce590b6102a64fc68722910b7e64f839f0742451c16f4cd583c603223ccc799079520e641c87c28543426c15042f78b2618ea16fc2f705be33542d785ad19d933566de85bb1a190b7e17b82df193d33062c9863298fb166c3194c6782ba4b0c62ed0ab02f5))) (q (q (ReplayFast.packedGroup 6 0x4d6c1fb800880b311ec690847b0802158c2b08c0120ee00241c884728013016462b84870012319202cc47b268a0884107828d18e233ec682810100b233fa600cc011ad61204682828d18ad30c66188e13090e3802618c48d0902382a600c3bd08f6158c2b09111264630042468c279a32306617e8d989803342c70982ff1b21100660085630aca100260bc11d02a93006600828d183130061f88d5694370dbc16845cb83c64882256c5cb0b9e17346268c1926ba30c465384ad1802309c62982ff182e1e7450d4c018b96173c2e68c4d18324d746188ca71872305c6208c010956286a61cd35d187130c62e785cd189a30642e58d27095a0bf41818c271862305a629c2f90959309e2b18565184d313614684ac9893211468f4c018b9a173c2f38007194e300425682f911763612620c305095930e66938c3180c237c2613cd852316347a60cc5630aca31348c58c2e982f158c2b28d9d2316348a600c5630aca321a55dc281051a30ba534c59b0b1a18ea529c09b260d12b62b185650959294608e81e3212d293e04d82a8917704740f1907490df0a3461c47c39892329a3dfc47d1d011e760cb84ab22ad1e2618a82f08e0f01041e446d78ac2159404e841a8dab12942a5464598ea4d34645454d85e60df225dc34707b349840bd43bba67e359a05ccded09da381a059c4952645001e0039319017202cc64e40b987b202cc0038d71269a336c2a68d0b01720eec67740b98bfa0acc04585a9076a00ec25d8d1926be341423e91350fca2094417882906ce21543d0889f26f602e43158ce70a42357a2a6d34d19b61b5c677803b0b5212941e485fd0566022c01d854c89770ed424488bb216e44d222bc6a518010f660598d14877712a49a240b3800e35c432286d507b233441dd80b326a2381a1ddc5630aca173c2e684ba816702cc9a686ab0b5e094c2b08565077617e420940b381164d3435580390ac215943ce828d05160a046308da71a6201140c9916d01e202cc0de8415004205321ddc3bb21361f5489d86810cf60d9c6ca937b1c310f6636a85fd0116001c9a686450d5600e46b885af04a615842b29351082a104c6b380190b26445c6ab85cd0776158c2b0856516322c4c58b845707b211543c946ed905e1e8417046d7895e4d1236ac007269a34e2355c2b5055e351a322d319000d180625293328bff04740a64585883e4d922b4c3cb24e602e22a6c55f0ac220bc41487a10a99001e2b48ca72666001a2b4c007094a329a2a6c89f017218ac0de87050a9913ce022915902a512ee6ed918b1a6112c60f3855f0ac212c49a544b98c160aaa256c5cf0b9a100666b918b19e905e611c877522fa0ea2004c55f0ac212b49b440078802001c6658cbf0012334c66584b902f2334c6658cb50912158422884b5176105e62b1856102f112e62b1856109da05e666383c32222057e65682ff193900260048d7080af2b7428d8bce8013002466384ed198602ac110820f0ac215941f683f71972309c080935680130ef404683b90ac615848888493195a454c23982590b2a1634085801b1a42445c6138cb9198600bc20f80550f1220cc6fb4007880202ac110855f041e15842b28d6b000e4d4c00484a907da0fdc08080571be6373c62b841f01e62934529851714a1015e2008d6b000e002402b847f1bfa02ac110820f07da0fdc6ee810118ca016620f80f3149d015e2008d6b000e00242549354801335c46f780090db2367c0cb84a922ad00266f793531bc611fc05582210abe158c1078565095213a45fe8ddf032a040453440079ad610046b8935f0c020ed42d6803b000e00246f18def08fa19ec1e5882500ae1f541298cfa80af158c2b285cf0b9a34a48c58dc6801300ec6b885ad26be023402c800900ad016601d847d19fa20f41e540579ae216b49af8e0b18ae12241f883cb1b9e209441881790815001e6b584010c0200ec6b885ad26be157c2aa85610aca160c0038c191bc6382c24483cb104a20ac448815f18ae06541f88dcf0972015c02c8df3083e2e945d38a9909e614642b487af20fe1ed40bf44b9a6be0fc46e787871bc621bc0bcc41f1be5057e9af8009851a3412003cd710ac615940af800718a60a1c694918b07f9001e200815f1bde305c6b58601007635c42d6847d079620ac448882510aa1e1c2c285830afe0ed42aa806f032a002437684f107e2371c0bc8645000e115c25c84bb01ae17fc28c86ab0dae223410285691bbd17fe2af855515422f3c36c86d702fa1efc39f40078b0615fc003417987e2371c0ca806f182e157c2aa856507b60f7c25d80571bbe2e9c54c856924fa05e2004c03b0b5a11f41e5882f0f42209442a85610aca1184004810b174a0654022855f0ac2377c0a68bc5037a110c05a415f9ad61004300803b1ae216b423e83cb104a20c404684ed0812057c68c828d18ca0fc46ee841f1bf9057e2c18d6b0c0211f401d8d710b5a0f2c412885509da118422d815f021620c404684092702180c4158877112220bc3d085f90bfe1b5455d87c3051a30f4618870706de004415547c38ac21f0a55dc6d91576065c1468c4095771b642af8561178a4b6c54f46d5811a157c2b0806f008a065438386d50db22f1454f92bf02fa107c3da885f09811c1e3558707029a06f405a852d1087110c06a87a88bff35ac300847d0076) (ReplayFast.packedGroup 6 0xe326dbc37105e936ce3b186a10db936c6362815b218936be3b682330ae5352e00793108667352c57e8333161d367e7628d9d86023cb26ccc1e3018d36560e980c09a3b012468e4d91801e35d26c2c31b04f135d604c81d3019119561ba80a30ca9357e1ba82aa9aaf0ea46a9d343103534ae1188d2a9a970ce41a48af09a8f0dfc1554d4583ce05426a1d1b70ae534e61c082f49a6b08e46954d3186922c12697d09f029934b610c80fe9a571dd48f990729a5309248774d27826a4b6a692cb310d422cba68ec1e31a3a0532691c1e9018d2c962218b249a3f45cc2b948a79172229a68dc0e10599342e070823d020d0966046825899fb1aa43528b4099eb010c0624cf18bf6232266bc889116a1b72665c2c7054d1e3e0d5812a84b309643c746bb846a1aea661c23324992ae611a8ab8907711f441d4cb98ec63eea05dc02f01751c4628c8710995b110c94b4c8ba59a4082643c7672525226e116889a88bb146c22e40598902016263ec5ad235531d61ce8e3098e700ec1e54c658a3e475a2b7c5570add31863b688b28e0f16ec3834c578efe43ba629c0411b79313624b91a09893090492c4c47845a490a14fc257053d31061a086c521bd30f607190c2987315848474c35840e084c08245cf8b9a173c7d24c3184be09741c4838f185f06bc1be4c2d8096477a60cc045032a054a60ac5d70bb21d7a600c53d18010c463628310982714e493848478136025c841442d8ae2211c2164c0188ca2f7e0d8850e96f31d4c3a6869522ed2afe108820903d52af6033822295770a3c9694ab9874a44044544a5d847a037c1114a5194a20bf4184902c94a33c7c17f8f009437286c17f82fd1e29286e77f83092051286650c903106123c1250cc2ff05fa3c9a503c2df04fe30d20b2d15104f205948cf49cb8d1a0bd2485c56501c6088a484c23102f522ee12d83bf0bca1bc244dc51b238121be484890b0b49216611582350462281a41dc4ed270214c443a88588faf194c2d247c38d121ac23d9c0a50a0210623cec09b05551e2e3a2874d0e551b5e0d1876d045a146c8e0887f10f621f445c88090f8e1b8c86e8301038d16a6125810488bb069411681c888530cfc19e8abe881b1db49614405883e2ea2200c3090602339a0c6c5630ac2146c5dd41418ac62b5202cc11116f100c62b185610d0e11e2004c6890d6500160a08221041e085c0c68429025a00240028d531a66129c080886f08ba31c467f8c2d01e644b40f58a18800b05040028cef051a10346234005828206342148009016600c4200936f1a66129c9368d4f00b21b5c2d4878b1a0a33ec67f8c2d02220014202478b851a0bf461e46d79a2a0a346304429994e1e746a7440d9a66354a0c6c28b051e33bc6998c2c828310a4145840d031a16b42f38c71000e00dc0048111079620bc3d9845d0696050222ec55f0ac206f49a3845c885300c46a780590f3a329c2148ce288bb31c40e18d0a80b31a2418a82f305e2006c02c4455a586106e42f88b4831b0634206c0b31acd06360c6840d194e1f0c3ce84ab1a2a369c17c88bb1b2910360c68d75007e10042d680090796209442a88310222106c206934f1a1510362b0931319f6304c276840d1761106e437828b1a9e00c450d8428876f170c897872518f906360c6879d194e00fc20085ad00120f2c41787b3104a215408880ab00620edc256912d083605040b98361062a10a46858ce7270209643408cfb0faa17e436b442985fa352a20dc6190bce1d643a38671007e16b41e588270f1604d420d86631ac5106e256855f0ac217c420d839117ee139455c441b957a13945fd43918eda43ea0c6cd4f0516338a087cbdf17f6110c52e40318bce00c40038ca718e6335c024810f1a6a0bfc1828d1f14a2348a087c21d0eaa1e74691832d05f23122018c03119ae0c0c6918391157500c60188d2f094634d41848cd68063002420080311a4a30042d683cb105e1e84412885510623064696810f182a15842b2840d1a524d3420a9319220e346c0448d3118e60acc0c6440d8abe15542b0856509da11745e28461174a160c33f84e5081a2a7c5e4809104661db42144031983234b401884a71a6a19ec2d584a11a5e10041db84ad0ac21594695841b1a524d349b78d1b18e6095c20993190bf234c4159889a883715842b2841f09da2e92018cc191a5a043c00484010ac2159420d8d33185e34ac01893451a52107c2028bdb0b5213b469890cb1a5d101602a83b7095a158c2b08565083e272c5ec8bdb1bee115441d8833001a10143eb441b983234b40048401076e12b42b28d350b5619ec69593451a52107c4e583f7185e106c6fb85f91071106e018840100aa3064696867b0b56043c00483b7095a15842b289cb1bee2f6c41d8833001a1f5c0448405083634a260cc5630ac20f0c8888d1f18624c8c60c4c318ac615841e191111a3e125460cc3011a69043e2b185610222043c696931f1a3d30060208cd69437018418a8df10b2a0bc402cc3150eba088450d400980120164600847b2646122c242912d1c01300623d93231b6e12048968dba8723157c2b1819d09d1016602c800907220c246e1439180b2002409685630ac2123c8b383c32222306202cc00900b233bc2478d1880b3016423d93231a090166004848519dd0026200805908f616348a985c71862)) (q (ReplayFast.packedGroup 6 0x476e75886d91d69199e3b9866691af235c7784de78fde0b0a453c77123b515b66f3856c8ccb229c33251f584721dd48fa53dd8ee619929edc7730cca22bc8f744bd8d8612f2538d3ad046208ac5384b7188522dc29d8c1b52761299e5338bd29e0b177478253878d864e1a68fc76d1a3e1032409c211043202a4848480789c6055239fc3950d8a0ce416c873f100e204c9ecc31103ee0daa9ebc53b0e554f5634f8523251d4f4e23684e899ef33dc36f4a3385de00845194071869e1b0c0ae8070a7a3110c54c53cf91a6372289fd13f26e939ae0ae8e6b258547ee29491fa92031d8c4804a3385de006c51953cd8a7248125cec76f17394f2e3508763046a0d2445293c999ee4b0a50ac231044e28529b0c8b51b65432e11b90ca9d03135c5be4a3b8eda4d82519c0ef1d0128be09484769423111c5c24a09942228241aa8343145d284651d8a11067a28ca9e3c7670859298635086a514c14f164419374a787081c2bc53c184564eca9dfc31706f945f63a6875322f92e763b18b9c9b6f1d6c3ac8753065e088c7408db6a77b170c3194e818eb61d640908e809c5708cc71553bb8a362e029dcc11f029d4ede2ee83eaa7634ec428953b581c610e25ccc76d0ede2e6268dc6c31a364b529d9c76f1aad4ec628884690aa510ae3b7842aa75f0d3c9a353ad847208b41198a6c9a5b082469653ab8ffa20629adc20926b52b3e54a8227159d49860ae9260a6fb2e145c1844116f541d608e9074a4a708ac9be925303894e6e3ad874d0eb21d149cd53a98c1a105a04cc099012e088a9d3c19d21dd02463ad8759058e0b2404850bd8eb61d649c2919f21794e96007801101dd4e8e092837105dd48c604c9230a743183c154539f87fa137c1f5539d8146088a9cdd15104f54cce3619332a4c7081c93153998c1a43c29cbc11f02990bb6014802705da45da9cad24d09694e4e024939181924e3e010814ea71b097412f899916c225f29c5c54125c94d5e10493568f9f0d543e7538986aa37ca0e3c6e90a4206940e35387a27e15ca8d0c6a10eda46829c2c60f054d1f3e09b851f0f9d317662e86e0a5a714f49695361a1961b0c9b053838a2a12d2951c25d04b6097c951537d84560ea2391c7230c754dde2368694a6eb08dc2218572a6e70fec081465d8b2a166c32e5141826a1f3e11387cf075137ce09b82310a5222943e7c81b103e1ee43e68df2838f071c3e79140a6df056c36290faa6bf14ec873495387860efc6e48952a6bb0cac194816d04ed4d6e10c8106a6b30d846945357843204129aac74d0ea60ba49aa832e9b1b0d5495d86a11b1932ee0ad86c519754d1e3b1822d268d448e0d19122a6ab08441be4cb9846632e29a9c04902994d3e12d825f06514d2e3078a4ea2e745cc36f4df39be605ea9a3c52726871a848d0d1a123814cce97486eb2653231438745d78bae17da988c6050c6d1f5e32b87d6a5270d0c949530b8ec61a7c36e5307802e009406452db868e4982969c46717bd4a5e8558908a4c308c4930529382761a9487d527d87860efc4a98dc91281498609a83d8a4b301240a7524d84be0f0c34985a4a487257c4b085a492b725644ad85a4a463075406451f3869205e26c3c5ef23ad346e42f8d868e5f097412d8d1a830304ec2f7876b0d4a0602371c6870d6d1b7e371872f0dbd475e36186e0a3ab03bc11151b98b1217d489d808509be17148cc83fd01be0faa8dbc085020515ae3b686a10ad546ae2918b208ad715ac8d0c87f10fa22e444986dd0e6a4502863d0c71445467e04f82a8a3271a945eb517d8a260844269517982ba37523e9c80b0fa545a60078019047a03228b3c4d723150da6375836895c701bc571470d9172224c350870ca2af1244289515386920d3c53b513b8bea19ca89ad2152371445e26b8b16990f08cc65c869f0e6a321a695c3471a55444629f9204a20304d487dcc5d0db9437e1b782a696872d2c2218b42a1971db42b950c788862c4a7b9cb1b09b62c5a7abc16f065d3c560428f1495cb04d409d8ae49da7110c5d44dcfa2f215c2528c36121dd286650c8dcf1eae3e0a32aca511ee63b4c1808f54839b073432a470d8e1a1cd436e4f5786020c247ab50bfa17e4a0a84bc6a520a9423e3b38523238141fe11e890aa063431c0bf502d82e245a2814c36525a13eee09a87ca9f4b1dc42b94f6784662a426e7ca191db1286e50d8dce8f97089c3e5817a9c0338043da4f538a6e1442048c09104453cb602083ca9e4f1b141a186e09e2b038c8cc4f0587c61972780d27d02f53bfe118813524c205f2740c125044539ae855817e9c6306e40d984769c571db470cc17f21561b72709c16f065938462528d449c0f06f41c74e0190020c4a0f7c1251b6d07366e88e2b05fa39aa0e5c1cb03da07320c0c6e3117a1ef40bec18103de05f26fbc13f22f537ce0fb81c69bdb138435a4de3a316442c1664ddf8ede37526eec0491ae9376e03482789bab08c49144dcf9ece3b3c1808f529b2b02646ca4dc7813a03126e0c0431ae936f63108b889b0b149c0bc4b6183720df23cdc06d04ed1e360348d848cab374472144578ede08c45b0442b8462355a086c6a108ad02461098655059901c6350876301aa157411786dd117a22d43de8849040a4ba4444817b02fe10ac08680910dd204d409c80710f361e326ddc1b90362) (ReplayFast.packedGroup 6 0x4e5aa3bc5910b1e16342ae8559008a126408f915d005613ec04484091bd1472e24191ca9a1f51ec687545b81e216342ae855b0aae51e4247848328b65174225884b109a1e1c413911b00020f746798c9b189a340aa2dc0f10b4e15742ab947728b60f22a3cc0f10b4e51e28e5c3cb2396116e2ac855b0cf6116aa3bc04128ee51ee2de8d12a8f315742ab844b288a0f1aa3bc0411a1d51d604e802aa8db15642ad84830cf651b41e65473861232dc24b811f183114ae384852aa8e312242478dd3196e51be0ca918ca8db472c22d546b8aba15642fd8406a61f15742ad930ea8d302342045467823e00aaa32c35521f5518e02a83dca8c312a43cf545f83c6477aa2ec55d0aae1c1ca2dd445089551262ae855728910a7e12b829e9877170c61d5459a70a2d1c84e54138a6e4a0a189c6bd0ea60c4c13282d2a15f08bc03a90ae8b531df48f385a9219a422c88a88472826393a963c0a7258d515e3be864f0af2082c21e4ca9802632a283cc015004603127a8d07904f53bf62ce858f0c753b36766830905fe3bf2309c3770c253b3676683011ea1512e32890a528960b3aa2ac68d05e1514e76483011e71278ea2989e30d4a2812a29c6a90d422782a28c01901ca09e485251bb8c5a46ec20b544f8d1e1a2c3af4f758912120c7ba544d9c7e18b48ddc0e5210538e63bf8e392375512e07282aaa8931c1ca2284489c7319441d8855f0efe0e6c2f985f5250619d43948e39059e420c0748279063a1d7ca23c6070c75409e78882fd204d49062ed8278952f1d8c3759241152e1c3aa22c84f1051510e34286830ebd4f2611a876f27920ea20e4c229016207228ecc6f706f9052e0a2814b2311473e03a84e5156937d606d91ce8cff192413388a88cc31dd411c83a9103622e436186e1103e220c2b9943702ba47641aa86c30eea08e42ab8393088219840bc83a91036205c3dc88631112242496e92d50cfe13bc08880551be947661aa91d887b31dd411b83d8a87b0d44a1e40f9846a47b407c54418c9e50fe3be8676a87b01d48ecd2c523b241caa1bc15d0d861dbc1d4881b0f72218c45c890925aa121c36e4d018ee250da206c76d06923404206543b87c64ad2a1cc7390cd150de11b84470ae5505e1aa9072a41f193c3bb823d241d21d63bf864f01c6422c33a8d59213914c643a85309dff0d1c77f45a981c216a2142d415282e0a2c1428f2a8bc317843af400b8cf6002aa1acfdf1fc61c247f25237828e050c1d09189044606b491b543384b60b52a18c235151950be28e845320e150b60b3819ea85708d467b54298d0e11c2a13cfe7201a122c7775407a80e3fac80f848f1de550962458fe883e31bac0f84cc18b123302973c44525cd50567f094151e75508e28e869f20a950867f59015090a3bca996c769265a4aeaa0fc74d0e8219c2a0ec29904c23cca958c5f30bea1bc2923c74d0e8219d28f7c5150add0ca6197832903f3059c1b241f185321dcc32191ef058207c40fc92b0a3df1fc43f7880b102e0db40f691ee9093491492388490fed00160028d70a83716f42c985f6858f0b1ca054b9f8ee21d9c5cf54199d620abc7da48c78a2e231a8c6c1e523193cde3bc8f36a7d718649f54b9d8eda2e7250ac22f14292e663b58b989ea71bd47a94ccb8c1e332a969c6f925a5444637a91109c271b44709479b8bca1e6aa09c0432825505e7cc827d1e9150561408f8ca827481c0644ab186a20d4c5585089a112421c5c3508986a60d5c54844058ce63f8c7ed8fe11fae10147ec46ed8dda0f2202bc0571791421e1a88aa49e6b0fec3394ebda10e501484482af1d653a869088f9a93e73a8479a8ebd055e3dc24f4cb131636110458e47dd852a1f7440d49df93d227cc22989dea8231834209540f8b7a18daa06c17f23b20e92a05c06127f14fce3a6875309a60844287487590ea20a28b2c0a50a0e06ea46bd3f311ae4592a04ceb105023a72a03d4071df212247745407891a122c7f84fbf9e86403c1408f949e6b3a847df48af8496415a2efc5df04e91f9e45793de853f180c3f3829e8adb1dc42b64ea19e6a0ac47504f359d2a0acc79a5405a10e0ac484453dd9cce0a347a548af915e4f72333d1ef115e199a3e8c0930fa1500e8c78e3e9f033a4476481c31e8d1e4e2e2931080b7016c3c94ed79eea3b5c2438f80a8032cb4595844116454ffe5da8bb308822e829fec2891c8d4fee0709134a7f3177c13b499f933e16e42dd8ff0a31b012424c93b89ca746347328e531c5d46369fc918d1e554fe6146827f1f314fde732828b1c5d4fce9f99164a7eb3bb47798ee90f7e3bc29f9c487091e3fa26d4c0131b51394e14682811c8d391672982811c89102e41e840aa7e3399c71782b11ca14fbe7c68e5704fe3cea81cd01105623eba7d3c5ef19ed3e867d0828f05063e9a7d0d039050e3e827c4c65321d24ed279bc5410af13ca679b8287051a3ca279bcf3704fe3e22544c33f15114fb616393a0945f1a4c517524b8bfa0acc045924b016d4fae2d98f60a7d33d0c15a8eac880b198c20253e79e923ed415890209f5b3eac1588f3c959f3cfc1588fac94e329c456753e586aa2a829f1c51b17612d5e1a18b56a75b0d0c9b74acfa75a2b3a67bc76f19ee0ea25b8c12308e52a2e00a8023019110a62148b7106aa2a2a9f0cf2109063c3a9efc7730751)))) (q (q (q (ReplayFast.packedGroup 6 0x35440018095007600b48e583c91bd6381441280510f0e383c98784fb1bb2130c5dd40959aa2000c6bc85ab012a120c8e5845b006a215c62f8833261e0fc46ec4095992a38140288e0f092201cc2478ccf231a065c0ca8da5051e317a039c55700e614aa028c5ab0a2a122429683c6805b00ec5af8050800700346bc855d0ab6155c2c085830006112c22480f10cbe18dc98885f90b36182404a80c7005a02c4568926915a902562ac8557240e44445e2402d8b5615742ac8c89080e20fc4188833104a0252001c5ab0aba1564425884d0f0e20c4413930f0792225c85a83c7005a000c01d8489090610242ea86370be2189c8ef809d21e2483c0624627990a0fc461145f1991237946f08c5128de32f22eac59b0c1237846e28c4d1979160e6bc85ab001a15742ac85570c7618e42fc859b0c12197c224884b109a1e1c4188827261e101c85a83c71b8a32f42418c4d1bc114be26d83ea87a7164c31b400d801a35e42c185f119c20f4c2ea852f0cc6187417f83090c4e07a461646279b1232f40f484af20e914be2978d688c3b15742ab946b0892186e426883e8a5f198c2ae85590aae1c24224884b10a220c443b946b0a5e06f4616828d19f117c600683f7186d17562e28d728b93006c0a745c1823a054a2bfc3f7051a317a1e9c5c507a6198c6b943d387a617142d3855d0aae11244258787261e15fc1f68dd88aff15742ab844910961e1c987885110ee06f42bf85c90ba915fe2f8857f0b8117c6637830903ce31a22e4c5590aae15fc2e48c908bab15642ab8d131a121726384852e87a717142ae855707a6344c331844910961e1c98785c187da33ca1e9c5c1079e0f4c1848c6905fe055408e8c7e8b8317142d38d730aff15742ab8663056a11244268853113a2264313857d0afe1a842f84583801a17046b745818ab6155c7b9400d801a354208fc04928bd01ce26d8bb2801b35e40068073023d14b641288270f0e2134987829d1c1e38146ec8489098614aa14ec55d0aae198c224411f8b4e080c4128787261e047a101c707078e1224684411f9aaa169c296811f053a3dd41018d02853b01048e58d64823f11442d3858d0aba155c08f84c3112e209c426844b01e2160414e8ca92291160663783090b0514ae2ad852a8a5b169c2ae85570076472c1e48827109a112c079811f1ac914ae14e8bae823f130c14e811e86d7138460242c38aba156c2ab84e117c90a762ad855709c22ef208fc4c30ab60fc45d7848918b101ce0068d790b1a169c039811f0076472c1e488250f0e20c498780511a0633cc67c84fb09861244238411f9af2169c08f84830407116c3c8882b078d047e6bc800d00e631bc2c6858b0b4e15742ac8d03261a33e4248811f19e64c3c41a87871082209420480030791047e2ad8c4d0986326c2478bae822f0fc462a4095a61e42d41e384830b0501ce00685e71af21724039945d289203c432f8639012a031c63c40958ab2155c29f9207178901ce2d38041239616341e48825106201446ad83091aca308465240518aba1564a34400d9af216340288d6f0b7a14ac412811f1062003462f8c2b28d60104a368c5118aa13ec9cb830918490036413884d104a20c42c585a70aba155c01a91cb1ae651ac225844901e600346378d03261a33e2006c0730612156c41287870aba0f74078883128d6169c01a91cb10562244417858d0baa0c1413f800d0b0219f460e88c91926186c04e809b1a7d003617f87f304061cf4161880d0ab61e1c2ae83dd04a620c4a3585a72396426c1da873703fa08041b5861d0a5a045c00680950bfa0a72296c73d0e7622f43ec852c8c3b094c39e873b03fa080410182b10c3a02543ea8785022e1f622eac0f11172156c3c3855d07ba094c418946b0b4e00d48e583b50b1a1cf439d81fd04020c1413f85d50a5a18743ea867d0f2e003404488c90c36324e6468c211911232665b8cb119564424650461b83ca48822c1cc8d1a1e31a2296c2530b4e472c1da858d0a5a160c3ea861b119211ec6498c8d1a1f31346424c938092079493d90951b41232639d87332125160e2c188c8983b094c41283b50bfa0ac43ea88c98d3a2322295c5a7112e317c61580412235047e4158877023e317c62c84890a55047e41287870b1a169c2ae855b006a472c08f8489091e37fc6648c4d28c6374a08fc82b10ee35cc2958d6880c715742ac855709f637a444b8825104e20c4426946b0812112c2248e15011a03c432f8c93018e14fc31c40519af2047c2c685a70aba156c687805100c6364c1e3882510561e1c418885510ee0f74a35845b0a5637346e28dd3184230729cbc49922b9364e687806300a2047c2ae855b0912123c2418d93104a1e1c1ee8cf328e637326c9c7072236342464d8d03007606548c68c6e9a1f516c60e8045032a021a610c4991b2530762968ce08a5715642ab852a8a5b0c24652411fa8b6169c687804123961c1c41288310f0e14b42de8e05183a047c1848cce823f30842c8858f0aba15642aa8045023e00ac04484091bd602940508183010d30762ae855b00a2018c1ee8dd88a5b343c38388250f0e15742ad8309199a14b4028806307ba375a296c5a70082472c701811f008a3074383882b10ee209441885910b1e15742ac85550aae51dc0158e0d011210246f480a5014212242968183037a) (ReplayFast.packedGroup 6 0x143c5b184df099e26e42d244cf80021a5c39d81f504021ccc2ab85c70b7e19bc1fe92ad00de2d942838aa0805b1d2c267802c8a5b087c10c85550ebe0f8c2698505086d10d63a98203043210d426980010d0e0f0c07184db0c9e194c32b80010e7607d410087330aae4ab41f4c4df0d2e26e42bf8aa08407000434b873b0e6e07d410087330aae0fa410184db09be0f8c21c843d0782103c4dc8aa1179e14b4343857f8b4a171c2df83fd00de15ee1a78e188a5b37249f98b650a2a0d0c9b786dd026e22dc56c889318721c3c5e8450786863862280c52924f247ea218c13728c9080e8fe850108f6000434b873b0ab207d410087330aae0f0426d84df07c610c44f78c0b156e10f451787d70b8e16fc1fe806f040638621f4c65707d210f2280c0010e7615640fa82010e66155c343843189b6137c1f18ab7181637241eed29316dd01ce1e085c300e50f5602691be858706d4015402d842610c428940019af215642ab802d058600041ea400d886e10e43a980038432134a000c001000635e41ee800d0afe10dc21c874d00c7084c289400d87ba0004031843707ba0f0c016800d0aae11bc23689b90fad018e16180031af20fbc1f683f11b7e316c2db848900c63832237c55b0aae2ef2231c43708721d3493b445b8a1614343a6927e885f06e491343dd805a35e416185570aba1a945f542c3805a0004006852b0aba15642ab84d717ba276c5fa89dd07c60b0c8be846d0fad00b626d8d790ab2156c01684e109b600046bc855b085e0dae3bc853727863d4a161c437213a130c1f482130a260a7637c86fd0b490276327909c80030a7426d829d0002000c6bc8557013a38341618dbf09120f72161c00100060274706800d1af2155c1618e0309262ecc8df848d009a3332161c5570002000c04e8e0d053a35e423f83dc813b0fd400683c1053a155c0008d791aa20274161836a87bb135c5d942c38aba155c5d38559178a10444dc829d00020f040068d790aaa130c237850708ca11b45d987d70586122421e8cc91836324410580e3223249ac62c409d8aba155c5d38559178a26e41ee84c308de11942368bb3013a0b0c244804919910f762ab836b89ae2ecc24184891bfd0a762ad8557177a000494180031af2156c2738b7f0a562f0454e8355053a123416183f51c190b0e247848d1b710a7639d81f504021ccc62e405181c610f2000c051000635e42ad85570a0213ec2bf82c3000230f41ee836b0a6a13945318c09156a473c14e436b8ab6155c5f88a5717e6139c1b58aac87bb156c2ab83dd0d4a30221eec47b0a6e118a1b5c075053b0d5c14e42c38aba156c2ab8be5058614dc5ec8be70d3e2fa2000cd79001a000c28084fb06d60fec1fa857f0aba156c0008db518aa373401a805507ba1e1c412911b21ca3812000cd790006140427d857f001a0dac1fd83f50a5a000441b879108b6120c6a8452d9b5a14b462540018aba156c1ed83dd0af6000402a91cb18890dae2bf855d0ab6375c701836b07ee36fc2db84832396116c000858086d7380c2bf8dd70aba156c1fe8c5b06d6015422d8581a6360f722bfc3ed07e20fbc62d8dbf1c0614b601a85b7239514060288d790ab2156c016c02d0d4a301a231c55b085f2ebc3548bc280a335e402885590aae135c26d8bf507ab1a946054311814a106214ec73b03ea080439990ac85371d4c21784d284070cc404ac34321722dba028c4db09ae080c6bc800d0006014404a84fb04de123c2418cc51c060a7464683c10aae26e418883d507c60fec14d43d58aae44641fd8c54853b079426f919484df155c5d9409589b6025208ac011271d02566bc809504de35e4006800309f60a741b58051078204521b5d1c307ea380c2438ccc822b0f8c001800d1af215742ac855b1b7e36d46d683fb0cf6311402a83dd106e1e4423181151b02097c18884d30432175c21e429b9a5a134a137c29d00a2000c0068d7909be025423d850109fe13ec1e087330ab6155c1f18dc9256a430c10c84d30d921b348b085a5002a094412f89fd11ba24344b5897907aa0df43518699116634f46d6898b04de433c14d8838853b13ec26d84d705390c462ec86c90b490a762ae855717ba000c6bc81f504021ccc5fe84df07c62abc6e48b6b1e4e0d0c45e88b50f7a20040bd830106210146028840f040702546bc41178eee19d204ac55d0aae2e9c26a853717422eb434f8baa80a3136c2ac85571789000e04a8d79000601446a8409587da35e400180510cc615742ab8095022e36b204ac0030cc600342ae8557012a3484224884b0f0e4c3c625828d19e5025600186631af215742ab847b092602544258448822f4c3c41a884f0891014633185ab053a1874425884d0f0e209c98790b5078e446c44b8489090600ec31385f1078e120c44b8051022e130c10185590ab613ec5dd405189063734a388c4a805b15642ad855706d62fba001c00300a200b204ec7d7086e10f404e80eb005502563c38855261e116c6e640738c121692028cd7900a211ec936879f012a01cc634409580a211ec1f6800d1a4215742ab8095185633cc079930f0896101e4278834812b014423d879f001a348404a83091af10256612828d19350146006855b0aae01448df84e109ae2ef2039c30918dd01461e88072805b000c2bf8d12800735e42d585590ab6)) (q (ReplayFast.packedGroup 6 0x30262948ad8980f1d7c2828bf4980b170c5724c01a88a113244cc77f11312fd6a27847697e736ec1bc912697e31ddc17b4beb86b245d20c1c18303d52fa6116851b1b9d1876766861c97cf1814303875e97cb056c1a192c497c702648ea4bd98ca22b825e0c74321dd2b9689e85a50c16420a539cae5027e29ca59cd24f047a088c08280bd02d52c96302860b23d528a65148b2516712e5694593a917292dce2c58b72972f184c1d7875e972b18b41674b6f8d0e11da5b6c03b07912dae0c98d4485a7182c1694b63807e0f225afc0e301ba105a570c7770ced2ade42380c880e71a1c0394ab58e861d4c33b42d389720a9c04f82d295673a6c0e18ed8955b110c7df4aa982ba40c496e4a8d8c9e4eda04ec0e30139298e305879c94af059c6ed4a0f8da23d5a4edcfd305fa3be230ec61d1ec525ae1f18050920b409475a82b31f712326122942c89ff184427f8418916709e48a38065210522969e790b8913b0a940739458913309149d348958ac64922448c47b02a2501a43bc4450ccd14362e18636836b06d4234850c90af171c8df4853a13e054c0aa81872359214623e85bb18e5213e022946690971dac40d881d11722254a1c86e081b32a8406c8a98907f035497345718d961cda27cc57124ae13e241cc2611c5d03de06980f6906f0c047a648338efe34a2415cc9d0802346239dc2a5054e008439d42c18c7e0b02406c5df228e19da3f9c2a5013e4e723ecc35320e51f1613e827f1cad1e5e9fe8f8c89fb13f4238473b8b26166c17a935c880b4a0c2a19233080a481c120912b03d20dfc08280dd054a1cec39ed3150d52464a39dceb51f723d3477c82af162a04ec53c4405880a079c941473786ca0cb2399c993132200aa38ec905120600aa386c349210d1016270840503ce4b8c3a183651832046408e832a8d471d4ca05832c880b090420281e70af11a6630484188cfb08c4a1b46598b3e164431d4657a4e602d2202c2410abe1d2426d84050032008406e902c880b1e043be8745240e0fec1f88363066e014420a86390809189e12e8ebd1291187676690268be3164c2c585f68817107c20545d58b3216442fb45838b3a163c319458184ba50ca2bfc3a10efa19443af457b8ede057494b91d68a5b08c411a8a0e89ef0574a1e44e38bfa18aa26ccad31772149c5d9425584ae022c3c2405b84aa016a267d275112d102e205870688df026c232c04919a9118e3b48349114a206c386881888b719ec2304435886a3c1c2418f02886b123c242902e88630ce416c86c50dd610c49b044338efe19c2218c80110124f62207c527045a4a3a1f4cd0121c64f7a100c51d116107f628f84f683eb147c95387c5116100b61d086590ebd000e8bb86768003157400080030ab200b42ad84db17c5000601684e1005a00040fa92070d6907d6207802d2506000c00086970e7615740fa82010e6607f43bc8579048e2b4454c8ba116f610c45d541fd805a000c00086970e6e15740fe81f50e66156c1f4440f805a000c00086970e6e15740fe81f50e66156c29a85390a6e0fa626d84e717d22b845ec850115510b0e29b8156836f06dc16143dd808651d204ac7250c7500b6001855d0aae2e9a001c001005a118c00183dd0e821cec0fa82010e66156c2ab8bbd08661adc01687450ab6155c2318bbd012a130c0018437081e00045e789bd07ba1cec0fa82010e6616241f440958aae118c399820103ea1cec000802d0e861d043a280030ab62ef421984df012910ce34b84d9180210ca137c5bf0ce5025613784e8800700b40018781086a116c26d8582800700b422d84350ab2155c2ad8c0506621d143a183e309ae137c0018ab7145e025221ac45b07ba00b400086970e7615640fa82010e66156c2ab8463180a0f8c26b86dd086a22fc358882107521dec5cb4463805a1de46f6800088b7133c2ac855b180d0f7601687450e86000434b86890d0e0f7422d878104de1d0c39d855903ea1ccc2ad8b95180e341c2ad8559172a0cc42c0833f244a2db222dc55707ba156401687430e8a0004343855b04de30121eec45b005a1d043a280010d0e0f742878213087a156c2ab83e31779116e016874100021a1c1ee8bdf08b61de435a445b8ab6116c3c084d509c615ec56a445b8ab6155c5de80010d2e1cec0fa82010e66155c26c843395b22a845e7834f22010f7601680010e3a44aa14dd239151909be1f18003800610f2016c46f005a000414d84a304dd0a6e2ac846f0aae0a6c1ee802d09ae2fd214dc3dd0536116c261846285370f7414d8213086614b43a584c50a1d0a6e1ee829b0e9a0f8c21e429b88de00b42ab8bb307ba1554232850f0422085414d875f0a57132421e4507853a1694207851088df136c1eec52b005b00b41ee846f240e141c23780010e4e15fa2c1c4e70b0115fe01683dd0af2091c2bf45818ab2156c5ca8355156515fe941857b84021ccc2ad8b7f25b62a72283c55b15a911be23d86b500010f76237802d805a0f74267c4db0ab2155c60543dd8aae1ccc10081f50ab21cec000802d09b60f8c21a84df08f6000439d855903ea08043998557156e0f743718dc8886b1a5c2e385bf07fa137c037857b156d080e2e185bf0cdd00b626d8203086a14b42628435040614b40168437081e0f0436686d10e96087c2aa80012886038c109847b0aae) (ReplayFast.packedGroup 6 0x3b1476a84f5057a3c02231c233044e280c2a1893a85cb00942ce83a300c60aa400b8159140a1394488834f05ca1dfc62b8d29047e030449742e5804a16741d180630552163c31a82bf9f523cec1588fe2838f1384499415989ca071c05782bf0ed222ac2c785a10d66056448792bb1036207c3dc8883076624dc17288b713fe27d428c9184876700a41de8017078606f48a0814d27050b9623d83bd078624ac25a84d5025a27ac0ae890882b31da40ac82e51b6622fc41083a685cb16842c7859d0b2e0efc1e186c30d8a21bc6e488fe82b31a843b483b3077a0f0c95d82311b1a206c40b84630e6a1afc36086c50f721ffc404861f27d64cb428a84b5025a2424186830b03ee056412982b10b0e0db43fd82e4857f1da42d0858f0b3a165c47e9243129e36320e3c4e50b42163c35980290b3a0ef42cb801707860afc0a684b5126a23f49218915275e089c09a895b038e14d44ab4935857e00942ce83a300c60aa42c780170c76032475e492f9f523cec1578ea4857f0afc2c7823f116e13942d086b3132600942ce83a300c60aa42c785a10b2e0ec487787610efe18d475e892f11fa490c4ab82330a320d3c9a142bf8b1e00942ce83a300c60aa445b85a10d66165c198837f126a264c77e8ebd248624f44ab89450ec61a842ac8431034e25044a991870d864b0c45a880925d20db415f8f9c93270ef41e181e9189526263a1921892f70d4c6c248b78a7a30aa2c1c7630dba160c45b49778ab615644f2495d877e0f0c4bb8dc91399253e36186c524f923e6217898e8b9f0efc1e1815d02b6173a207c40f251e08cc47c48778c8221da21fc0e3087d24d637586e9131124be2d0858f004a16742cb895b05523af2495c9e10a8624da493c029003e009400b871c92371ba43b4870e8543023401c85bb055e180c1e582a11049245e0588cae91eb085c3af483d808216ec6cb93809073107c5b6883d1c2d1c0e0bf84dd20f91ae621785508d5342c428545eb8c8619044b48c371349173e4bd8dc913d916a630c94048b07224c387456d846e111c2b641d7877e0f0461640af8052007c01280170e65018e057806303ae264a2b5c6510b5110b648d893b0862245a16ec92f18ba24ea16dc6a12099075e983912082ff14dc62a40af80c6264c0578c2b070a16842c780250b3a0ef41e186b306fe0aac8f38c5f096a278c4ec40af815e0384012859d25ae05fc6a391ea82ff08f43a987450eb21d34694831b03ae2332057c0e1004a165c96b915503d24352031c9930e0627c40bf8063124616842c780af0a86151435c8583129609844e089c9135618843548f84815f23a428a8c37015e09842d0858f0b3a165c4a7895d12b603543208445046e44749988881051a478a057c1e9003e0c3c2cb82790b1e168401482f311d2145461b859d07660efc1e08637129626944e089bd01aa111432082370ee210b49988e950b9e3d547b48f2f1ee217ac057808d05ba0b6c2fd805a80c70c3c00f859d0b2e09e4632801f0b2e09e48528e3911d230dc4938933088638e4499820b18ae0cc428a89370ad6018c49d47ad8ed61eb20bfc9f1132605fc38147ad81aa111432085ef0f5905fe474858f004a16740bf883911ea24ac0f4837f0556318c49a4961863a09e249ac94106b223f2495c23f0b1e167462b86350b4200a4012859d03d20dfc15582f51d7a25045e088fc91eb30dc47c8927122e09141ac8c57126a111449a893b0b1e167448a863504c218847b8483982fe1dec1c288f9122e06061228c0a82ff20e40bf8385126d05fe41c88e9045e14541df83c311ea37241c2892b069e057403a817f0f7221fc2b789331c72150449a8181125123d61c28916907323a461b85a10b1e20e4359896111e9318e31d8ebc92c30d3c0b9915b12c225041b0807504c238ca4b0c0750d420efc1e08c631cf239dc721825304c20ecc4a78953084e107c03848f5869e08bc0b98c37077e0f041e189d712ca25ec06a8dc913da456c0ae807504c205fc5548e370f76107c8f1483982e6456c47a883912c12f06122835902ce2f041954c5986b2059c94c49f1929623a40de8025002e03044f8471984c23a4222ed1cd08b9018e3bd80250b3a0f041e183810e320aac62c806323a531a66e4897498cb0dfca254c5184664682381c8e9132631441c2870298bf163c012859d06fe078c1558c648e07317c61583a10b42007c012859d0b2e31a4328877f06fe0aac381944b210609e418e91b098d327244e08c2b0b1e167431a8c690c42252a634c3c10786401c80c907b2039317e62f823f18ae16842c780250b3a0ef41e1837f05561acc25a81e318cb18d475e894a98bf0e146158c5e93b30ef41e083c3280e402480f901b09da276262fc5a10b1e1ac44d589b51392271428e869f203d314601280170186314262eca030a3627e262dc76b0bde42ba62cc029003e00942ce859728960aac0dd827923a6082c110821921de0c744664c5587820f0c98b4c519246252c4f8c261255124be49785210a4e27c2497c9330a3224ba4eecc510a52149c4ee4c519252148c4994c4b83c612d2622c539185530de32d83bf078203b421f4c2d8c9e10da615c1b125193096928922d2489308e9a488d3024a055a610c6e918ca1d8c34f8869265130765ae928a983708ec95b4c19848a1dfc605c35921dd))) (q (q (ReplayFast.packedGroup 6 0x10bc4da400d877e0f041e18201001a2692100c2c1138a14a416081d70b42163c0ac86b1078641ac0fec50320f9075e0ac89ab03ae103c4e2852903ae10b42d0858f02b21ac40fe824107860804838424180c605641e083c305ba277447c4201885a16842c781590d6211f417241fd8b42163c0ac86b100520ef400b83c303fa090423e820120a909060148017078641c424582011e4507f60ac8029002e0f0c2448483091e080479041d7885a07f42d0858f02b21ac41df83c107860e5c29a81d7048215e43a28437134a107c82e847d20bd075e4de8397139214d461581fd0b42163c0ac86b1138a0efc1e083c30a46417c838841f0842075c9da800d13be111c47444218842114c4e743978a060e5a210c9d713a625744e6850109be241a1cbc1fd000216842c781590d6227141df83c1078627242a489b50ec61a7c374854308a626c46e4800d09ba25d44d28927072e1b141a1842119ad150e00089c5077e0f041e1905d1c12107c4d281d7001a139c4e089b1124e1afc43292d4885b018c1e083c3085a271429485a10b1e056435883bd077e0f041e1904720a226d422989a5001a26c2207c06302b20f041e186b9130107f62d0858f02b21ac44e283bd078207f4294904a83fb018c1e083c3085a16842c781590d620f0c1e0853520ca103c4da845303f9103e2d0858f02b21ac41e085350786419423e8549081d140636285008a6b2714294c69f1391140e03183c1078610b62178980881f0ef41e083c32092418c241906686db0f04830433f8d8a0cfc36e42e5877a0f0c80f901509063faa100c4e7029d05a66fb89c4815f0d4c7d34063938a140c3b186eb0b42163c0ac80630d620e541df83c3015e05a462289ab136a1a7c2ac851d0a6a37244d886c3285e08044368869102a15d445c88c50d7e223436d870b138218fc2f386190cdd05a61728922815f140c37582e500c60d9c4e281590b4200a40b489331252277434f836d015e0bd42168bc1081d05a64de81691856140c0ac89c5077e0f0c4d589b5118e26c46e4852882d3140c03189c502b20efc1e083c3135626f42a490990e96151c6e4854302d1151e1e083c302b2018c2a49099138a140c4d589bd06da02bc014853518b205642744535938a140c294c43112e905a6014801f004a005c1df83c31b92134c4ba81690e3a14061a18cb886db1bac11c93d485cb06f42d0858f02b2018c35889c500520ef400b83c30a020b942a885030dd626d44d5836d284630840a784dd1361140e03189c885cb018c17286eb139114064e4852913550b9629a81bd004a005c1e083c30a060b943a585130a02032461a450387820f0c3a085750a150b9629a8063072a27140ac83bf07820f0c281928d0a2614543a6850105ca27244d589a50ec61a7c2ae8a970e1e0a5c44991eb12d219242ad888f1b92150a280c1a302b2018c4e28029003e009400b89c9135623a43b1869f04521404273871c8a070efc1e1821109a608542b085470a2a140c3af863f0ab7018c4e28159139226ac4d887630d3e156c9994547840e15e429ac06302b214d4372854686db27140ac836c8a8f056403189c506db26f44d5822d27aa2722031c063078630e4491806318aa14540bf89c5058226f43b6822d22e221f43e39122858305644d541fd89b626c2031c9b50a8e1de49038063250615e40578247138a1dbc0ac8029003e009400b89ab12461f3c38e40638a8e26d40d386ef0ef2271428a81fd1382075c4d2806312d2036c394894b05320db440787f5058219d2031d2071246018c2b5876f11d2245c4a541fd82b226ac2a392071246151c4da89c50b3a018c3b58515034e1bbc2ac83950052007c0128017077e0f041e185eb12d21afc40a88b103fa26c43818dc9001a1c744ba89a5044e32ea35fc76b077e0f0c2f5888d0b9f1b0c3628c691361167628a8547136a1bbc014801f004a005c8fb881f0f9a20548c081fd026e1c0c38e4547936a27140ac85a10052163c1de8017078626f42cb8547015e26ac1c2854b0d6e055484b454782b2165c4e283bf078626ac46389b11b92151c4ba45978a2e26aa2a3c33f02f1150e36289748a830fec083453587820f0c28991f10a1513d61df83c107863c5c78d841f1e2505660ac89c489ab0cc487744638466350a0acc4d702b110fe2d68c7d0b9a452a0acc9b109ca05621d9c2390692347a172c3bf078210fa15ec76d1135071e1aa8dde82f71dec6944159924e05741a786c302b205ec057876f24c208c43b7834f077a0f0c1d484bb1036207c09688b911061b7434b84b50a2a151c2a09185126505ee0ac838502ba0d3c36181590052005c0a682bd05ca05ec11381c682f71b0c1a7815d002e00a40a682e5077a0f0c0bd87b70ffa0ecc25a86971296098418643b38a8226f2172c3bd07861db411990fb02f61a5c3dc84b510fe47ba15ec135124505660ac896502b228142728911069e173c2d0858f0d660ef41e182bd015e1dbc1d9823112760ea425d881f025a220c25a85150a86461450142bd85ca00942ce83a300c60aa40ac858f140a1394488834f0b421acc1b082611e660e8c031896d002e24440148299131e0af41bf814c857b0f0c1e083a300c625b414c898f085e27e41df8dc913da156c13091870b9e0ef425a8463057a04d41bf893a857b0e641e083c31da2) (ReplayFast.packedGroup 6 0x9c00e825d0c321c5c394857925060894103837d1292268c473891f0e6625fc06d80b10e61165e20785a30b221acc12f85970ca9103e12e90791292481c20748fd80d62af247cc8c703d518560538615055123d640491f8800b09948a885db000923c6075802a89f3069411684f888c3127c97b4111822211823fcc7f9117d126624c914c8bc317742f0446b88d61a24095400d801a2b92474c00d167123260068c04909f003442743dd801a0f72283c00d0a0d0a76006829c836f00340db4003801a000a0a5c00d0295231e006924e918b003491b48c3801a4ac2409c00d10251f5e00687d6916f00345bc48b1801a4b8203cc00d00f101fe006807e9157003489e489b801a49aa449c00d2321223e006917690ef003446146f1801a1bc20b5c00d02d521b600690908057003401545a5801a169221fc65708f6096c7298591087e348479e443f887e3d3432b847b04b6394c142848f09123b245b58f468caf10fc12d8e53050a009c00e825d002a21b44388f491e663b247a681930b56021c0a680f1037a078c748808b0cae4ce479e46578076195c1e54871887e097c43882811f9e0bfc8114871887e096c12f8f8b10df0bfc7ce486d825a10fc12f886d14320a0441bc8371e7110fe12d8e53050a067421f46699f6a0a047c3443f84b6394c334872506621a5c2d1825f004e164400a83610d6e0d94507847b09c20e141c0814d094e12541f8886f087e098447d8261122625644a88135044e1db4633443f84be094412e8f331e723d247a58ec91e7a3d1479f85fd076a1a0421f486f82c209744af941d131921b612f825b10d23cc417e8f9e90d3097c12d83091b39219e47782392765212e2f7884a908316cc460483d9e523914716483984625032348c84d089914d629a83fb0d2120663a68676902b085447a46b984be096c1ae86b918611a462e786590ce514d6348853482d30d4c0b4480f88fa20f2347c5b310710fa637a93d6878308e41f4409181221c720d9c1b3078113f634784fc900f281c66f47fd8efe43323fdc359119114b611c852c8f9f08d49ef457f8abe15fa3e2c775173d1f0604d86128f6f00046b04797801a0aec0b091888e6b3e24028471d8c1e42f2215c35508551c3e1a493c08e171db49644703844e240236ec22b254d115e19e84568d833c548dc46bfa3a2378a35cc74b065d1a462e783ef187a008c2cf8417138e268c4e1866905b5007e00f8f2b1e760a0c71746698b4616443594633a0723d0a2f5c26705b23e2a2e7c94902c20e0c2e7829912fd17562d986248b9f096c12e8f331f0e0a0413f8fb50b430fec728459d80ea03d22cbc027002a201c0a6458f848e15e22c0c58f0a4e16022c7c92d0a3224c22c0c52113dd156e42087d08ab3097c12d8bea8a8f17bc334453584b6394a280c745041643ba0b0c96704b6097446a89670a021cbc0b085430a6a23c422189d48a87096c2a1416192ce1cbc0b0825b13f614d42a1c5d51f7d03e606a80f88a6b05844b385010a8614d4477454382c2259c2808447088a274229ac44111d514a612f825d185d140e11a88768a0303b432d858082c3259c12f8027003a008c12d825d002a1cbc348928b11aa0b343a9863f0e9a033410992a306fa058428093cd09ce268c4bf88e7137e25cc4d9871d138615741ca86ef034e08bc3b58db08a03096c0118b9482c3259c12d8023172a259c348825b04ba0b3410587450af2259c397869104b64a2c12e82cd019a1d4c95184e104261d3428a825f04ba0df44d1891f12fe239c4b9855d034608a40b084db135d058612f825d06fa25fc1ca89a90b46009c25b816122921f042898871116226ca27acef71e960bf47e844dd8b3e164431b825d20f23af2216c77501aa487a213c3f1187910863e388190749106e27286b682ef08bc03a8176881f196475e417f837205fa1e1cba108822ed20b4c5ef02d10f06173837c877f196c9d443bd94ce2f3a1cbc5db22a905a611c84410c8205a21b6d1d708364b72172c48b090a40ea16ec6510d450b062dd85ad1e9109068098eef04030c247a141fd888e288a0ebc03f225105fe12f825d0e020df20b4c77323c105662de863280c7114c6b3402981aa110c8e29374804b02c414c8e9e803f1f143cb40178ece4702006c017001a248a00bc063130200a40ac801f02e6005c0de814f004a08cc4e2876d02fe0ef41df83c1078610bc4d5854b026e14947908f0f09d2120c6e493ad12e900960bf89bc803f05fc4e281590052007c0128017135626f4100871d0b2e137c4d881d70d8607f447482370ade21fc431800d097e248c0fb816883fb07f4006c06313020e0c00641fd803e005c01480250e3a021407889c509be26c436181d702b205fc4de82010b2e1db41e183c100c6260421783bd077e248c2a582bd20b6413c73e887f00aa230445c85b70b5a1b6a0bfc4db001a481c0eb817f134a139c4918159135600a400f8025002e1c740a7813709e905fe0068201240e248c0d281d7136205fc4bb89c50052007c0128017077e0f0461b93b5087225a447480cd073208a4273871d02ba219a0ebc15903fa26aa006c9c9001a0b0428e8200801b09042d0858f02b21ac40eb82c1138a1a7c6fd836d001a0b7421387630aba0efc1e1870f118a173c44442dd877e4162120c6e90403018c1e083c31302)) (q (ReplayFast.packedGroup 6 0xecc5378233114d0ece3a785210e8e145426e86410ee207cc39586190ac22b5c0c685550766199c566838115960e54377938715b90ece2b08ad70a42155411b8239142e2b341c08acb0dde2b7439f8ac9010a1fea0f9c56115ae06342aa869715ba1b0c1d98acd09aa1c2c68f92c309de07cc9b544d58e8e083c26a45cf8a2a085c107805903d6165c2b08ca704d6146c09a84e5153d165e6538515042e083c02c81eb0abe2b640e18c7a8a43157c2b0840183822f445e2852115b107060e08adf0a322b5a059d37f19a10166653805901664cfc19441c18a36149c5e54059880201646b3855f0ac215942768bc7178a2e9458c844103822f2c3108df88383157c2b08bc50ac62eec28a874f0e8e1cac34b8bc907662e041c28ad703820d3468f4591a1f22c6a256cb190a322c82200c5610aca441c6ae40598ac215948838563076e057c98f805924da100423c840f1bde0c2467d44799c160c24682440f89da12045d844018ac232fc66387bf1969057e194815f19a50ca62008c2680b318e428a83b708f20e0c53183850ac21594883855f096a17141fa84e50c6e35c4653840f077a03642fc84ad06524df45cc82310e1a33b440d88b90b220c2434d8cfb1a0a336c02c83b904ae4b7a2c8c5630ac237bc70592c321a511e613583b70a2a36a42b085630ab211e425a83f7018e088410781068b03110456d851b178d09ae2b0826b0ae715cc29293e28ae72b5c28b8ad28ab3166c2c68636881f103c65344dd8abe15842b28ba5174e146c568440f9bfa0c2467f43f98b8a18da1b4c00f1a810ca62d585af1a3109ae2af8ad90abe49545d9418d831a05020f6c0e3241a10f20e4c53725c503de221844517f501c6021926480b744d48b48276804f0e6c3bf944e804b0cc44198336804716fc004401586520094038864f00b6007400a86750046021c0f680f704be009c2c8859f002a0a0c13f81c91e9a3ce41b283011d9205341c2863a8047016c07b802302c2099c4b9402389ce0da42f3825f04b645d42ac816706620cbc35e802311ca219c479402382ce156412d825f22ea016c01284dd01ee0da420e816104d609a4011840f01e607b41fc819307e6267c30e8a1b24262db2011c023002a03042e786b8865301c402d825f04b61d0c3bf832886d30094038864f00b6097c12d867724761d0c194c32906d107e60fc832e8abb1dfc3a087771861155e1848efa89f3097c12d893f22ea23ea21fc871087d137612f845d9f96404c17f8f42881f097c201ce911d460bfc75a436986ba2a1c0e440f784be096c07b425182b620e20f6c25f0265072612f817f9fca3cec09ec2ff1f89016e03880250c9e016a038c4dd1291016e2d18591225e045c3594025804a239c038805a826738bc94e8e5481ef3e2c4378f2a80e3139c4d1859f0046105c2d1825f004e00742c88599002a138426d89a902a6270c35b83eb0d4a286c20f825f1e3240ac17e8f6c80b7268c22189b8804b00944a4865f09b900a677c8ee505fe3b22012c071004a00a4207805b1372247c11b8161026604f405880f70c7a220440e8c470fd226844be86f7271904ce28d813323ca251a02dc071004a00a4207816100b625644c58931016205fc1c0822901ee27bc50087a5034a16043e381c880b7008c0148015018201c4012825d046e016c489891902fe0e0449689390b521c4202dc23702c2016c09e80b101ee18f44408c4712fe05fc1c089f6827b250c0bf895480b708dc2ab816101a60e640d2851b0266250c4a688db070219244b18c470ece1c4437493c7238e21ec27c8be90bf62224353805a826708dc0b080b108ba03da038c0250052103c0b0839911be23ac46c88ef11c608b42ae80db0c9205fc47681a50a362384038838111ee311c3b387110dd24f1c8e3887b09f22fa4311861f1112016e34e8869080604f409985d100b501c68f288e4804b0094014840f02c2237c47588ef11c208b40d18299248a1fdc3f88883101648d43968572804b00a42078161004a27444ac8931053208a40589245245a03da012c02300520054060807102c209744928025129901c64a4816105323094058891e805300a41c289c700520dfc20781610732097c128825b03da165c4e888dd12b2262c3248299248a1fc4405836905b225e4507855913ce243403889fc8b2f0dfc0b0825f04b6165c4a1867f130a283c4b7826704c23caa33fc37f0b2e260c2d180270046167c25b87310cfe1b943748987082e481484c853d22911cc6361898c8cff058432487670aae0e6489f459793461bac3b3855702c20e6412f825b0c92165c3fb888d248a0a643988951141e19fc49f47318b4616442cf85990d86490a2cbc767278907b60b088eb11de238447187670dd60a6492287f70fe2220c405923503da15ca014c40f005223bc8fa88e480530584014859723ea28044e883831316256414c8849248a0ffc3f891111016486c4f7459782c226544d0838312fa251c14c8849248a0ffc3f891111016486c4cc402982c2034c12f825b0b2e26e411b87670e6226544b88649141e265c2b9802910f6379c141828714762672398c1610fd2207c3d5882300de096c879459782c2165c4cd89d10ed250c440b87ef0cfd165e8fa8990881f26fc207859704ba008c00a80c10e6227cc4a44731804600543be816104be) (q (ReplayFast.packedGroup 6 0x12bc026815482bf03dc0d18da70e8e083c877818d1a7600146b5812f1b5633ac1848cb303ce15842b181411afe4c7c6d1848302be320c3f28367070d057e07b8ceb028235fc0978dab061232cc08e800502be35aa0d1c0f7000a35ac0978dab19d60c2498e8cb2831b03dc0978dab19d60c2465981411afe0dbc0028d6b03ce1d1c10790ef070d057e25292f282830b5c0028d6b028244b40af414d801e4a120a0c0051ad612c407b8141097636aa0a0c0051ad604e60f38cd8825f00146b5855f0ac2128c9b440f781ee00146b5912d025e34641838c9c825f0c0c1828cd281ef00143008d6a81b70ac427140d7808a053205cc31506c102ce30587250c69018e07984ce80b303dc5ee40318a46145c59b4007975a110c52540058ac2158c003931f000a157c02c8bc5163615940189107077613b46ae4007800a157c2b08059178a2c6c28a874f0e8e1594003872b0a62018c06b91070061018e00287470e9e1454003872b0a624d4406b40078ac2158c00384952851001e002855f0ac201645e28b1b000e00c60188063269a1aac68a82b319b5018e05c82b501b5001e003855f0ac201645e28565220e036c03184ed1b1e078c17e8cc680c7362c0f182fd197d00c664b8c71191e0ac42768644800f157c02c8005163615842b28031000e4d348838ebc806301642af8ad904d6001458d849f006236a4059806318e102ce0e180b280c74c9c63540078abe158402c8bc51636098406d400580b2001c03185c3025e04e40c680050b360252002c55f137200140a08b64831b1d3c10b83831c9e0df2002c5c30eba1d3c10e87470eaa0cbc00288930d6505062af8b1b16ee0b641308ce68273018c3928520825f4a2403140db99f613b468240d78abe158402c80d71789018e2b085652406018c06d853081af035c0af8497025e13b46f782ff1b1504be70582ff1b1d036e2af856100b22f1458d826101af33ec2768d05267e125c0af40638abe0164003820f00c60cc41a28c571705018e02c855f00c62a8406b855f00b22c6c13087951939035e02c855f0ac215949018bc51636158c130832919f64c7c276847880c71c142af856100b22f144dd89b70aca2e9c58d8563177a15540ae806315b20e141c18b8316ee0e4c11883470dde069c06d8b4b028204e4097832902760b5c29990dd10e6204406b82048283157c2b08bc5034e1bbc11883930ac62ef40ae87590aaa242478088f50f69018e2b1855f00b22ef40ae8561178a2c6c0d280631f760d1c26a8b8280c708842af820f0281016600380590a4206342b080630786137427784ad072a2b5c0ae8221041e0e045ba81a30a82110c5218833020a0cc40558fba8a8315841ca8b1904c233fa1cac00700b2137428d854081b70e5406d87d3246915063ac82210e8e083c33b8541142e110c6b144ef82ba08841078775068e4b6c69a84431baa48bc50b44ada7762b321e1d33d14dd016603180070ac20f0c25681f30662083c2b0834718ae0162256c3c300c60e1484443c38ac20f0c1c284ad04c2338a231ca4b0a32290a207cb510a322d221e1c06306ca353a031c4e50ac213bc2b2846300c633bc20783c31a0a4c649a6910708fa345466d8c7105662c52207c5630ac24c9499f94291055018e13585150e9e1d1c2b0934500c633ec3959323096634142078c9c88c7118c28b82611631118e1308b1480c7083c10b926d0f3e07aa02ccb810a322e22003c007037a09ac2728059025a157c0318bcd08c6165c5c144638abe018c0038b1b00b204b423144bb85fe33aa231c55f154213542b1855f177a05742b08bc5034a088410787cb028302ac05881051489018e00381bd09ba01640968747041e15842c0818d0a3608b45e38a9f0ee20ecc7d28331110e20848fb90ef1701001e02c812d0abe15840a0846300c644dc2988149000e1f140f9933502ba15842b284bb175a17445c444bb8466146425d8b80800f18e4096855f0aca2e9c5c181091542190411893db03c6179c0038c968a63157c2b0814589de2f145e8851d1765018e0a0806302890f0e2b08d0519de1efc67d406380b2052423180630aca14c41e191f516f914c62b085650a2e2f1c5d28b81088247d20a2c14100b2173c255851500b205042e784a9028a11ec382874f0e8e15842b2872b240615640f18383134e0bd42988d0519ce33bc41d8cfa8a6314c417f8e0b1b86203c6f745319902363c6c58d8310a213b429845cf80b2118c031812d0ac615842b285cf0a2e2f1c5d28a9f170217462208d2a8b9f2ed45d78a9b16fa1dc40ae82330975018e096855f179a2e0c03185978abe2a841188563177a05743b984ba80c7157c2b08bc50ac62ef40a4932500c62eca231c55f08c62f342b28ba70c82016409683850c7204245e88c1f0eca078c64b80070bce157c2b08bc50dd2158c5de8555179e1b0c350936c88c715842b2859708c62e9428c83851759165e2af8561070a44da231c7710882118a277c4ef0a46145c5e544ef977214645d8446380b21d1c10790ef066215841c29335025a0ecc0cb81f28767057423141f3a66e2a7a0a0c059025a157c2b084dd04d62b6456d85810282139453741418abe2b643b8814102ba118c26a91f51599016628a874f0e8e083c10b856100b207ac26e85210b2e16042e78adb0c821dc40f9872b0c32) (ReplayFast.packedGroup 6 0x1d1c2e984250846433c3ea815d0d8e1b9c862888b011e218c3c28459097d1686091840787f64fc2129c12312a2048c15885a08247048c06583fb1c5e0fbc8c186150cbe03c479e8f3f129e3d020d3c585083e101a091c0cb02460fbc8c186150cbe03c413f8f8f1f22253c7c9412381960fec1f791830c2a197c07881231cb2397472d8041034e446a091ce491c96393402086912235032e3198f4326e6460c9778a4f0bf2032c04d825d0156010c07e80fb07e601ec7a18fe71f2a3fcc01582530e0e16d41da85d306de048c41287d51f961a048054955849244d2301c6030126107c672858492a7107c600870692a30ac413f8f86929f107c3f9494d883e385c30d844c9297166c4a149459f5a3fba4a1c5d90da512ee931826505be08f468584ba927b4c0c49e46f18c5e18c437888ee92831c5ca23486783d2219a205c603081524fe3bb8631000524f669b92b318ed24ee7d48fe305663a9249cca91170e4b745bf442f813a10bc8c594071d0124de01f8ec88b9702642e5487d90fa0caa49ac87d244924ce2de863a92630e6c00284cf096924b60518d5e92570fec35c489b899e226a494c23f18ad0836106821b033d249e11e838a8c0f028c155454d8c7636a42cd86070a9918d62de8634919712bc876489580f6232a1b9d20b00560dcc0d9440f969e2a145a8840f18a11bee44a86fb06320df2256c387073a12b2492cdc124c501e603c807f2331248e0f188e6923f1dac37049198eda1d8c60749158b6e16ec9f58f84922716fc26786b29223061c48344bb8bb612ea487c36f21ae009c30b490d8b0218da091c84f055a048a37dc39d04420ca437d4909912a06cc429483b907614c231ac5810c691c063808b608ce31ddc338417183ba05c2038c0431b2a01c2483c099019121a600c88689203074c04c8597001e031247fc5fb07d523f626a91488e2306cc1c444ad871e0e1c388862f10fa12b240cc741103103be01080ee91f7133c35b85890da523de33c827291eb08f40f543738e960dcc19748f3872612ea1d0c651057605841d0862f0eee18c438b88ef90fa0882471c3a1059e420c03288e291db019413c48eb9eb63d3c1808eca91d31dec528442f8716154c2a78491085d20de15d816103a602fc41b48e79b524d4a472c2bb02c20e84070823d2306087433c827902d602fc9ab48e3872609e2470c221072621f413c48df863a088246ec48b0c91236e324848f20a910d630e8f5d0c920bf421a48958c0e1bee37d85a48d9b225436685a491b3166c15548cd88862dea1a1cb5b06862e6a462d2872315229e1198a0a9137135425a41c1838205e2446ca4d0882296a444c29d26ed220609191488e230e1c1c787210e22476243ec6cf0d961692439c4c9231505c665480c502e20262438c6110441060e11d818290df1b4c1104869804205c2433c729071d214e110837d09461b4a424c375014612e241dc375043920e638b8721044120de1d0886d0d190d0e1a18a949057083410f81069047027c0774815830e064410e44cb89960ff2408c3fd098613a2407c0a51c7d178e2f189609017153c2a9829d22ad1fde13c88c702d608723f9c5b31802225a0efc04b0ca2211c3f941d583be075410e47f3818a342c06447f18986462a203c40708991f965308a488e47170c3914691904e107c34847dd8b8a18ea3e9c71b099d06661248104831306240cc821c8f97026406247c7823a00aa3a7c74f106d1f16378872a8f7f0c0c1838f4c8f4b3d3484290248f2b4fa4808475f836e143a3aec29d0a151d663a187530ce90cf65c5833d16d11d563a885108e9f0c244ed4747959e3fea39fd2cb1fc51cce96c8b468e63182c86f472d9d5a3d0c1578fae8e23128c17945098a122052386c7dd07511c2e14e851083771bd40dd46f387361dfc25746ef820a30d4095807e8dcb12c495e46b9841648aa355c39f02ce0872353cdaf21c6505a34ec23d093d1a6e82983f71cfd1a3612180e1043908b6116856f034a21f43e3929e8cff16ec796467980d2019410e46678426441484086530879018e01a806282a700840a94661808a173a324c6490cc23c8c2448f0c8cc311f423f8f108c934f84792464581da430a311c76d1e4e42ac5f2461f81460872300cf4d20460a347344027882e1054308850e800b001401345fb800a23f2038c00500e1178600285e08ba30014a2a45cf800a34ba2cbc00517c5060e00281828b0300145f34565800a301a2b1c00517e915860028c1a8abf00145cb4555800a23a22a0c00510a514ce00292228a6300143f9402d800a00b2290c00516e113be00289ca89bb00144624099800a026226ac005289d133e0029442897700147a84165800a0592258c00514b912be0028c14895b001463a44a3800a1a3224fc005256d048e002812288f3001444d4421800a499a1e1c005221d0eee00288cc872b00143794393800a45421a3c00521650ca600290da84d7001433c4223800a427a110c0050ebd08760028222842f2aec9fb420f8456108436e42058b2a1a2c90a832e834f43042c241a386aa19820c6c6891c41057e030920a82832eac5248443179d04be2c685f681ef165435b400581ee00146b5813919c604bc1848ca6825f04bc6bd40b38b8602ca07bc0f7025e36ac0a08d7f000a35ac6758309196604740f3815f1b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x453e8b3b15f6115c132826723062bba32ac4cf25e9186e517820508ed169e3b78769168115ce0ae9228874f1b0c3b78d53074d0a0e58d91f5160909f616f8573050609f4614457385be30fc13f8ce88a3f454c5878351150114465768b05163e2bcc30d8a7889234b6423a8700885f099413a839385be0e4a194c5930b361b4c19443e587ca070459e8a7d16762cac9c48ac4885729e4582842b163d0f965858b0f14ee2c446438b08842b46ac58a420d842a1d52054c211015205aa0efc0bd017e0e7c0b5802b043a0494197415f8612408a04ece73207e0a347ac4005a4da0ab2000c00502be077c000809d05ee040c78a8243000204041fe939f01be480204ec1df0486057c00280010eee1c5c04e839b070a4874081935b120e012c217409d80021c5c3bb81df02be001404e839f0206040478a842e82031394936409d8002077c0af809d06ba040208fc573178a2ecc28f8ad882034d6ca308f5e813b04041ae815f000a0ff4055877700021c5c39486310c5e077c106809d0c9e483c1f2811f26262a2c156915f02ae16943458220841b10bc171820c885f0ff4121842f001e12442fd4101800a1ddc000871703be090c0af90ff0202415c06f842f87fa17849cf4297842e4b420efc51102be00140ef829687d70d5433e429782be14441cf829700024b9439482f7000a136c1fe85a703d24af41f58875071d0a5e288815f000a0a5c0efc0010b8a0e7c0818ab524c64d6c0ef804b0dca10bc197873704be1dfc1248003043a0bac03f442f80024fe402d8bf10ced0a5e0af8005052e0ff487b82b78f36394a14bc51102be00141fe83d70002186455a810326b602ac39b825b0f3617940658bd923ce19440708ab714e20e2c534829706de012446482b706561fac3f6833110c620741d2842f189e50ec49c45118a2218963bf93588b4f092c71388af11fd14461b1802502be001496844919aea389a227cddd1c4d11362888513092245220e3c15d038d0f1e328940a84d73ad412acf4d055e3ee20afc15f01f6249412a826b02be03ec4928255000a19dc3a4818884d71d6c0c4425582be01ec4928005103203ec07e804300020f1c3a2875b0ca2193c9a5940b043a313c12a816f151a09ac32c8555071e34a418b837d071909ae492821d000a000432f80f10e4a103c6948385062e09ac32a84ad14321d3c1408ec8881f0d94844941484ab0f1c3268745000a4d6412a43c782be01ec00280fb0086000491d86770e921ddc32c82f70a9a0956012915506c650520afd1b707ee020403d80010d1a4d5c61a86512816192c3a687530cbe03c437386590c76169c2e1815f0d461cdc19783310332437c03f8b5f0e5a1a4408581b3023a04a41da838d2132235c47a8405078e1524412882709ae2134546844d089e1894256904d081e00fc184826904a9057e346874526b21a34326800502bd1b9e00286e706c20a12373d35700021cdc197819904be01fc175893e84ab3a4412a8f328d1b00040028ab526ae48ec33b8777236e020403d82f70cb224f40af8737242a03842a6c555071d07b65dc8b7d15a62edc4bd8bb282bf45541b18284811f06741424005800219b42de800502be0e6c694808f06b2250431d84df12960d1a047c00126e600140af8875189e19b46948249073619ac2de865f01e20fec08390f701be4abc90581ed03c6250417b891306c20d1c368831908ba0fac1fa808f095a09fca298f4c895b3e4c7c881231f0d023e0478e2e83db00049b9815f000a0fec87b92af24c619b4694866b0b7a196417b838d0df615320afc00526e60004335866d0b7a057c042926326b620ac8cc868d255e07b405f865905ee137c03f890907110e861ce821c82bf00149b980010b7a07b405e80bf047a074c4a0865905ee393c472805b112a00ac0af871107410fce8898e58874300941b193ee82bf4dcc0f680bd000a00042de863b05ee074c47286091c9e057a0f6c38f000b4dcc000866b0cda1c9431787290e2e24941d0839b04920e041c286f303da36a454590f109de1bc4449851111d2001490b807f00960124272874f27e90e8600087170e521c949b9866b0cda12b40f183a1010a4d6c415914f095e0fd4272835d280e26a437843a1800218bc9b984ad241e43c41d091e7124a0d940af935b10561b94905908927dd057e1b283f302be42247d48fdb1f1a3f643018fd6895b4dcc1d080010cd624942de8a8b1b5212b21d0c00114c64abc1c183a123061b1e95e92408d233a9c79e82af1f5518967768eeb02463b82000c0010ce5186e13384568ba7484479545a1894e1ad222cc16b10da0d8a212c36f124e14c2211c0551081101e2c485950d6100061f780008247107c226861b0fa100060008ffb187a0fd40008f4b2022197c0788fef0e0e209c426844d083e401c09184070c5a479a203c0011e9617cc0af89550c2a44d473382430845048e000901101e2197c7a58707104e2134226841f200e460c7cd861504fe101a000c0010be64dcc09191e700b5108e1448365057d094e3469134824700041fd937301364fb443c85f30cea1ddc1c780cb9a16016a047ce5d1cb6254c72c400187ea168412981230196197c0788f33128a3cac66e85fd0b6600d43f9889700a6209441388291182213444f844f0c4a1d9c11983ef0f0e25141da82570002) (ReplayFast.packedGroup 6 0x153491d454587f615142a6c3c70509151679a83fb0cee1ddc17b8a69000250fc288801507e21514844854b125e0a148f484b9058a0dbc464817e8a972c6c5118b051626110c69a454597da191413b82848237035c08d8420886b3cfc79584351e81103e184840f1de914d65c38b890d3e2df2205cf3b1d4a3f547eb8fdb1f523f64045840a8a23004485d44f99e7a3fbc15a8ea689773b2477b82b51d0d12b60218d41010d12665d98ba1088628fa235cea51fb63f547eb8fe30d1e3f62226cf3f1e823cac7a184358c063cca215cee91e7a0bf47e344298efe4362195cff11e7a0c24774416b86564d3c0b5432790fa096c1934427868a0d345c34425890223748284405803209da1cbc6931c62234a1b9c51309321c2a1a1c42906850d46092821c868f408c7a682811f390c3e5e88ad91be62eca175c6b508d64a9213ec4d50eb9094e7318f9704fe3d1a116d05511b645fc32441df8ace1364291852515bd06ce4478220820b146c116410194d2000a065c6cd044101e6096874e804b0e7c0828555120d00060128243019606cc080827d0002176c03c942d089e295c12182528003032c0808025036609f4419817300024fbc199830f09f2090c8db921712564d6c44a809900921f1c19341018366009408085db03bd0b7613282df0486498c12941df84864fec90b407984b606cc0129241001e006400d807882030b741cf802502ce090c8db80990196498c0d985f3112a1b042738c19243a000408087530e9a192c9d4832f249a144c12f888f05d61a2427283f5232e0e5c2a581de82030b741cf802502ce090c8db80990366225460c918302021d6433a832f0eee15741cf8389071e109405f8372820306cc01282430d8246dc16e800102020e7c0b3809918322504232834710ce1b2c272912f03bd0b7616e80cb100e460c0d9802504864874000865f01e246dc9ad809906ba21e4879871d27520fbc1a842dd804a090c06581b30206201c9ad80990cda19ac2de8001020225041a38465100e139426f88fb1286128c26a8a690e5210d458a41dfa80e2c520d9c0cb004a466c0d9879b019600948db867302020ff20e0c6510bbd06ce72980cb810a009202dc67904ed00960e081b3004a0004081935b03be1d4c325864d0ca2193c06585f500b64b941258545271643c41f7913515160cbc2d28b1f16262c5434486a52099016e0d980250382040c9ad81df0ca2193402d80cb0bea00940d981c102064d6c0ef85e70c9e0004326864b0e9a1d4c9318405065a0cbc1c08385066249348788513163e2c6c5808ac30dae2c62065c1c1020606cc012935b03be194432680ca83bf1ddc1cf86770cea17cc378825b04be2a2c898832683830b740e0865128161d4c07d80fd008600941cf807b03be173c1fd81b3004a0e7c3398285120e0c5c392874f14323b24207c2811dbd0b7616e81b2838306cc012808126ae0704890819905ba1d4c325864d28160cbc12f807f05d6224c89d85a485bb1ddc93741c183820d9416e41c18eee0e7c00086770cea17cc4a486f08367070401281b3081e1944081934b26b619343a9824912aa22541978e5304be17d4447935505d60e5c1c6440f838219440d9810326b61934012805b080b1d4c39b43e58bea16920d9c1c10c9e1944325874d0e8a1d4c012940b00f602041f292e50496136c1fd8285081e4d5c082832f01ba467c1b2825f005606cc1c68c490809103e1fd8673010201ec07d90f103be36a45a98a69246211321f2c07b03821944a05874d0e8a1d4c01283e51a52092420780fb2696077c1c693551b6e08449df41df8a6a077a207c3e503821d146948331004a0924040807b0ca2502c000874d0ea64d5c0cc832f0e3a037412f802b036604741c688f90a2a2c7c58d8a7918a22c821f2c3fb03821944a05840e872f02f405f802a838307041cb810326b6498c2f38025073e00042fa85f307ca1dfc694824910ea21e472789410662026471f865904421bec35e838d03d24b949028b1f163629e45908b190a324d8a1f2c39707ca03849ad833a87cb0f943ac81c10be60e5c9ad8103004a0e7c93186e504ee1cda1f2c1c10bea00940e0866d073e18ec2c086bd0002179c2154215842a2caa1cbc3fb0383070491d80010a3e40a20e0c67305ee0004a1f923b095a147c0128397010201ec1cf921501c215548f3923b07160a8c0158673164a19dc3b0923b103201bca1f8001084e46ec9d883e509ae07045858a7d22f22cca0e0c1c1160912b64a389630cae46bc4ac4397a476020403d8ab5004a0e7c39b82190a990cee1c7869d0711032e02d8e52804b189419d80250196000453b8af106c62c3c2f380010be63cec1cb8b0b049615ac1fd913527dd0e5e311827f18c10cee312833a86a312b4576826715e50cee065800114ee2bc41b18b0f09760a14588826516ba0e5c9678c3d158220144018b0711061fd43818df5161615ac57540cb86a20e8c1b18001067612ec2f983fb02064fbc06586c689771ddc5ec880d05090d461a883a3071d127e1f7828488af2bec1338aee872f08f444a8273072e19cc17b823d23ce03848c194511bb6127c25c4397872e12ea1a8c00107460d442b5851086a3000422b833b86a20cec53a445788ae05e433e80010b4e0e8c26b8a7915f237540378d0b0a2119f6000821488af)) (q (ReplayFast.packedGroup 6 0xfdc1b280b3068e1a4c06b82052506136c27080b7225a1022102c36507e2020406b8693256a0fdc1b0833101660d1c037826909d205bc36884d3040a0ef4956871105b61adc14885c30655035e34980d684d30fc404092b506c20d9419880b3068e01bc1348015255a0a04148832b991607f2148c5ef179a0a4455142818c124ef42e1877b0d5a1c4c3eb880484d30fdc01b847b083a0fc44cf92ad065600a40af83cb062a17bc2f4882505022d343c38f3f1e5609a41ef408187ee0d841b2839b01660f1c9418781049a136c270912d16d6102c040819901ba4d5c71f841509fe189c27d83190ddd102e1b2928316d602cc1a38693016e102646b86c102bd0f1e1e383650332037405983470c5a38fc75e89e8878f0d1c05ac0b50fa90b6e16d9406877b4ad430d84d285b713ec46b40b789f611ca01bc037007e00ec74340b5a2063b4c52340b387f602cc05a83f705b6403c7568fe71ffe00ec04685ad079220bc3d080b705d73d0c18183051dde404c25584f285b702d4059833107e20b6c1d8834705d50ee63df8ec9060a3be2175c34b01b10b6e21c8501086d02ce05a83f70166403c7568fe71ffe3f6c2d6803b0792023441787a1034e02de0789121033202dc06e879523d21cb20d3c3611e863efc8b6831502373bbc17e8fca81670fdc1f880b5068e02cc9ab93b52242069c235811b05b6138426d928306c21b045b5912d11ae11d410287f308e2198c1b58ba90e7a413216dc3f1016a066406e9121276a0d1c03780d905d60ef42f78bcd17522f5414882da85d70e044f482a51d790a463b682330bde1a5c7358bbf09ae1ad43608385236a1b320d3c0b3016a066406e912101e20fdc1f88291034e159c270928325e22dac8f4899f06561b9c1e48825104e20c442683c708960ee420f8eeb06123cfa148c19901ba448443341a786c20bac09680b3016a066406e808100f60fc49da80f1068e01bc21f807f109e04746e484e9095603641de817d081e1eec3ef81a704c227a20d3cf491e7e0a442f781a685d702d40598347033202049ab8c3507e24ed41de843f00fe102439282ea88134ed40af85ef175241341dc841f13d2098479f43b99e820c2477640b387ee0fc405a83470d2602cc235811b0812138426d9283101a1b0464c88d708ea13f423987f306d64f34331873d07723be2204c3f1068e0d843488439086e4ad410c87530ca6502c19790df1d7a07f208dcfed1d6240147fc868f204102ce1f883f7068e046c7f08f3b1d4a3f647eb840b1faa16bc5b6841f104a1e1c9b28f8d22da02cc2a2411b86c20fc405a83470236112410c8439217e102208dc693016a035e1cd80d7047e046a224c0b5068e42fc1f88347081210dc95a87530ca6502c19787310d3a1134286828088131a447a4826103f902d61fd9089016a0fdc1f8836508d50b1e46b8475005102d61fb80b482bf057c7a4413d805a1e341dd40b5868e0d948448fd51e763a947ec86e7011a1c1c41787a1106e0b1c07880b7016a24bc0de80b3070e3f941b7813c858f0d948448f3b1faa3f6c7f08707104e213441288310f0e3a947ec808d1a9a0d1c34983f11fae102c20f858508123e34275916d058e10dc3fa856709c21de422485630e3a1afa3fac36521121fd241bd08906ca20dc0788fd51e763a947ec86e7011a1c1c41787a11c0e02d241bc3650a220fc44208837087210dc95a82190d460cdc433d1e9081521061b284e1101a1ad42138544906f0d941a384270fe9103e7a08fc905fe4022140c281081e3e72419ceef0612404a40ec34d2559203627084f28fa31f44512415f82be3bd203cca0d1546111c550402980f200a2403c7eb0c2920161cf88ee9007307495a44ffa75213fc11046e780821b9a3facfdb0d223f823f9d0251dee0c047e847ed9fc63f6c3318fe08fd74ad431647d5948a2e9c2228bcc83fb2c740fe8b1a8fa32cac2238b2c8eab43049b2474f8c2a3af2397cb0d167e29fc0e38b34825f165409747239fca3b9c2478fd48e3b3f5477384851fb91c465d98a3f088e2ed2381c93d10711bcea0d940e806f3a9c01b8ee88dcf00ec74846e58bde28a2348d2ad0d2217bc5d4844317991b5e7528fa907ee0fec7ea8fe10b5a00ec376444195b62b442208ad88d9b2b6c2f78adc8d8f170c38d890c8d832edc2f78bb487a72df45db8a9b038e2eba168c58907a50186976806125d6038416846bf8bde297c2228be08d3b3fe47cc900f1f6a180c802469380264562348ca470bde2922346c79b0bca1afa345cb1d0bde2c7a210cef51e920bf47e7411b82360744210467d965628942218b228b9f0bf47e241d7890a075a006c5cf0019137611d84dc8cd302f441b42058d26081206dc5b501b50cfe3b7833e8af70d542bd465980764dc232bc5cf10ed18963b5891883931de40e446238eda45c22e7c72f0029169e318862f000200542d2439384ca0e4a2afc39b0abd0ee623d8a72853f0ee414f440d847210322b5c495261115167738f3b06123f921e3d009209a1f447dc43478002144467a83fb0a8a48ec1e3877f156a3cd41cd85810ad64a0c27087290e461cf41a3456b800214441fd85452476193c9d4865127420f1c2d383f10ad5169e58d8a23155a2c4a2b5c72d086a502415786688abb099c55c454586ca15122a6ca35119a2e0a2a2c3fb0a8a) (ReplayFast.packedGroup 6 0x195a438c025052d219e14b916f003d213673a8e6d090639c2090c12105dd19962f7866484fb13b4521420d8b2a083413e4843873e0c642c04841861238ba12cc259091a11fc78d46e788761e6c37344c183de07aa22ac6c302ba1154260483b9dbe0c2479546039f723e747fe8603201120de7288e9f01e63eba418c25920d2121c78e48279cc603cc757481da02a3bcc243901e84b33c7c835848120dd00ce4068e5f1e863fcc8068fcb1ffe3ab4805803300aa0962406d013201a11fc80547f79b9616546f847f581ce10f21eec0e707ba10e23f6d39500511f7e0ce80248fab021401247bf8ef24b8a3d6c3af0f051e567a68f9d04fe39a22bdca35149215ec52047879ca61dc618a80288ecf4d1c5328d2714251cc63cb82cc87670ecc5e1472f832e00a238ec2fd1ca90d6e1cf835a8e0f3fa47f8847f1fd51bbea10848128491bb618a8b548dcf10e421b80eb27f11b960cb85c08a072f6c52c8b8d0a062fda108c21106e20cba1a3c26504e60b7c1a346d79e86403c1468e5e868f0d1c46846938f2e420a050c0a11c7d16de2db86928da718943b387711821039e07388f08d8f10f407386988d7f13941b241f983f20d72351d4032405054e00881528ccb1dac332891e8d3b12bc88646938116018a348c01b1be119be8588bde8b93003c2e44127824e4592330ce431f060a1c79843118c120c42092c12505e50b5695a8b5d05a909c6138816709ba453a308c61121e119660ec87ca837709d41c986f70375194e2c485930b2a4de449a41bb84ca0b7c13a827311ee0e4c00c801b03750a3e144828f1ef9192600c84b88c4f29140588ad88c3f077c6048bd08c3712ac97a460d813e2052123c2472859175604f861e8ba734c458f428393e60a0a2e7d19f107516be04c92208b5b04742774585960a29e45618b21162a4e2458f4565898a15920b8c88f0ce9031606380c5003205c22aac58112650e4653e8a8114d60e4453d44d189a20f322a2c0a1083102a610c80a88297082c0a581ea8a1b028410e434b86960d345524501894a154a27fc76d108513f65c193e5179d13ee8638b1a88d311a45ef44f38bf62a32268d0b70ba912de35686af0b4912b604c80c288e72ac454d8357172107d65118b1715862c6458a8b01045207d2023ce1f008e3982238caa3141a111454c446b95a602c451f444b8726016a224c4d1110107960f280c6887f0d3419a8afc886b01d45114425887a03ac905440f9e86397c1448fda881744e47ed4409895e169216ac65b01da0b521efc5db11650f6e03a8a44879708842f086d287934d748a343c79cce38bc15a8e1e80ef00d403b43bd8b5a16cc82143b99b7a2e121d0c075045e1eb2111c22324b10e5e462879a86fb08c49ef43518cf2482a1a3c1d10cf10bee17d8f38865703848cf430f82420bd2175c7d7086d0b069ef83a917323032142d143087509461878aa0838f19bc85093a882f72d0c51640fd8d862a7204dc13f027629ba040c65b276d00961fd802480f7174c7cd406183ba074c10e40258582009403d809b06c202040bd839b01f603f40308661033203248aa8284819316248d1406186c202041cd80fb01fa010c05e837f00c20a1204dc081004a0d848448fe11a9a0b0407d80fd0002010c0e38661071e032404d832b057e1a2a0e3c08121120b0401283611fb63f84000806f03c609443318fe3065618e2012c2eb01020e7c02182c100f603f407d81c71a5205ec3a18741269e15541c68025019235d404d837d06420a120e3c1c704b60a120e3c39f010203ec07e80430aaa1984000838f038e0cae392819885d70e7c04082c101fa03ec17581e30cc10bae21f82c100f6020402180fb073e15546d482c100f60204021839f01fa000401583dd0136026418b831b063e0bac210868b0c660fc4130843485d718e43638028824304841a842e1800218e2128cb67170a094455141c785c20204021806f120e05bc0e390890fd9071e5e98b851546071c5df406184b61fdc2aa859305560182170c39f066e3532160c4ad010108b61168649091a1092148c0b708250a06774847d1de109a61cb8dc8834f47fc4694125824a04841d082f083330ee42a240d9816e106206bc6591f5102ce1b78ebc81030fdc06c808101663ab47f3803b034e03c4890819901ae037430a8faf1c7e40442d982b30dd9069e04081a705d63f6a0d3c08107f6069a06cd08901020d947ed408187ee0fec040826901b2035c1f8828107620d1c40e4281a56a035c20e8fd51d4a3f847eb803b0b5a0f24412878726ca3e348b6921525d6502c2c48593087a082c10c90ef064e1dec004854481b309a404083b101660d1c05a862d01b203c40cc834b01ba1b5c71f893a84d30a04148808104d24d5c1f892b500a21a8c19b426985020a4404083f1083a4ad4028940b04d10a46844828101e202040598fd505821b9c1e4882f0f4218b41488ea4850302041f882e1083a4ad41a3806f21123f547528fe11fae00ec2d685cd079220943c383db26ca12dc7c6916d242a0a042ca912f0a890b8604090890a2202cc1a3806f05c2136c71f828085c33cec7f0834714aa098437242919f5224bc1704281a1123f8439f8fe30cc61cba134cfd51e763f5c7c687550e0d081679d85cf1dcd02de306887081030fec1b28081016e035e0718198816f))) (q (q (ReplayFast.packedGroup 6 0x28e18b80a3043902165eb862117a501de05b8b5e80ab2c148f98b1e800b00140ca8055000a01dc0f190fe800b021403b805509ca05a405580bf048601dc10d821f0736015427280050675090e42b82ac800b02ac0024169a1fe01de8db808500ee01540f1834480ef01548db800105ba062c33481d30962482c121890b03d204bc379819709ce0fbc2729305010a153c2ee816906b20dfc178940700ed05a60428173000203c41f9850d02d1153e09792f485bb021416e4215842a00c60188b1a82430dbc09043458d72466216ec1032332015405f84df09ca0d148df858905ba394a1a2c0e30c0507360e68a19051a0a1c6cf8660866b0d1419a8b5885ab17f42a74055810a0152142c28505a9015602a8243020e040c35c80dd08c9098e35a819880ab090c08380e3032e040c272800100aa187498284e709be04bc97a826328020902131c12f25ea0b1a02ac2431056062c081890700961874121810701c6037c06e90f502e60004078920b0be20fbc379919f082e25143a393f100aa113413188c08c3b040c121882b0316241c025861c8a1b1434130932f1c5d1876121810701c6137c301c3fd2316394a2fdc0491221177648a8f6080ef05cc078861d039a01dc50d45b1911a08822a8cbfd06922e3a172d03505ca3c22052c0a5082d05a658d8b1d16262c7c0b48b04813b21e404e40f78b1203da1bdcb2b23ea2c22134c2692171028e051837b11b20c3a19dc1e900c20cec3a487510e5501de02a80768a9f16c431590b7216901de03b80350f3114b696c914305561bf428544f38736389c86a88f688d71ee4431920915c64b72233c52d08d50e9629684f3045e28e2174d3ab0749019e233849709c2139400a803306ca0d843bf87fd0ce619d485385f5116e223c17493851a3a019a233c4e509c2119c1b2803307021ff43bb8675214e0e149c280c700cd119e27084e5006619cc3ac92470be617d41b282b70ffa1dfc110864b08ce0dfc9c287ed214e348c033cebd00cd119e233803309ca19cc1fd84e109ae10042a780c7066222bc2a84467802a00cc33985f509ca0d943bf92470eb20adc110888f06c2119c969869505d20e32033ca2314f201d4033455591a600a22a8c767149113ce296846b152913b69c28ebc899750647a444c39e861174372883288fb38944208e6888d708dc45344319bea22a451e4397818e012432c435ba012407c276901a8653122423e901a856f0e6c1ad413da3a623b4167403380661c9415b40338fbe00cc09e87450e9a1d6c34e83fd0bba0e5c26f819b06510e5e019813d0eb61d143a6869d07fa0adc1b28729070a4a0c448839709ae0f8c0a8805904810e5e1b283ad07fa1774194c3291ca504f601986f3072e066c26f82b707fa1c8438b8e530f3601b434685e3109204f21cbc2b700660d9439087170736088434e88f486531e34048868c856f18e4019c0330e4a170c53486b280671f7c01986510cd60adc1fe431fa5060d92019c0330eee005438b86310c5e20141ae839b07021744397836084232bdc5978b3108622c0a0c9ca8d0ced01ae0c9802480671f7c019406796362c4c51184ff163d00ce035866b0cda17cc2de801500660e3c1c4835d035e393c37d4033806601ac0cb84df0cd619b41cd835900ce0dfc2e8802880cf19b4033838c80d700cc1fe84df0316394c2f28b5d0f360e5c1ac838f22161582033c329126500ce033866d06ca0d841cd80330da21552019c06700d60d941d6839b06c219b4499858110860c7c49985bd1c9e182410888d5073619ac1f78437120200cc9418e11005100ce72784e90052079c24b8033089a180c0a082610d422c82108c38d0e022d4c94180ef8802094a035c66b0cda24cc13282df0c16160418e83de80cf0ff41b28361042208fc1bf923b0c9e19443cd8067151a132c5078a6905ea03bc6db406780d6019c5348db684230d941fe821124f6053426b880a84230d941fe84f32506084427484c3045a031c26c846b162908461b2839b06c20ff426b83ad071a2ad491d864f151a462c10885fa89e70d941cd83fd09e6154c2a8824d1b762252279c36507360ff426b84e10a9e0eb46dd84f3247521f643e901e912b17ec44a402d8d9e00b247ac361063a394a235c46b1d5d216642c8a6c91e32a2454948ef892e2f7a150cea51e763ea47ec82a11fa90a2e8078f4305163f6a474c527149509ee1c9827a91cb0fb421c48dd87f6007a46dc6eb0dd22dd2464c23523da03d2462c363003d22ce85c893509d1118e2318a4484a3077c1288b8290172a3491d4767942e1d9c52241b78a9e06dc40548af904e403244ad43f09b62a32449d0150906407a411c2c5104521e61478e7f051638f2378c3fd0f36007a369ce7b1ede0a34836439f873e1bc219ec879067903ae075925c8a7b159c36944698a7a11a2164c60f05911f1e12f87c690a7005400089be86e30dc4487439d873a214a1b9c29d06e522363a188fa85bb295c16e46f18eee1bc2087c77f126101660878059111921f677983011f9921e61aa8b5687cf0f9c3fa487787fa2d7472944d39d163b0c2438ebe80b3111c02c41198232134a41dd03d206d16de7ea8ea51f52395c7f285b71fb51a665088a348a1b20ec7ce42c98592467a188c3110a1a1a62365c5950d964d7243ac08300fa00aa32bd16f025e) (ReplayFast.packedGroup 6 0x408c16a8fec8cfb0e146d492bd0bce19f43fb808e8cfb0e14063800511ce00a43928385018e1f541d6868b0ca703740834233860e108401487151195089e119822715b117fe27387828b9f08a41158a91000a28d22e5c4e5162916be5118a79163610a403a876d19861bf40968dd08b470004511413b82763be22ccc1bd02a2026c39e86b51df1026e0de813501362a6a2cbc13525b63bfc0fb806f119e494a047ce53011e00922b3c6730169159626f84748a8f0c1c3e544e3a56a18543f644258c9e4ad421244c389c2100224ec04d0bfd126e11487c90395113601c85b509c50cae7f585b32039037600080dd089a17c419540dd81ba038407d80df089a4c04729444d81f64fc422693e7051a038424d879b0e8e082c1cb85930c6611349f380e301ba03c47a58f330cc6048c20b8f40893703ec729844d860e03ec9f880e10416084c1a880e301ba000424d83ef089a09fc750449b8be2105a19ec33d11e22aaa233c893142a2162183ccdf060e328c2338d771a2235b2233ccdf060e0c246514307860e4be46a6430788ce352468884671a92343465183071aed119e17c8cde8793176c1e4444989361b8a21ac7ef10023102219c76b0a8d10a64f4800109f50e5e424913485c70b8c21a418585c6061216ec2312571087e3ab82dc80ef087c03b431185c60e5a00ec01d062106ee2d181ba82cb08240b243e78efa429a0b1c1630df50e961d2856708cd0b7e03288228367000400a826505be1ddc0d943718dfe0dc2160d07305810f7602183dc87bf159447e439b8e063af2188c00f07cd0a1617185ca83eb166432941bb8b2a1b220b2c2190891005e119801680cf22640338c1902ca10cc0e08e5280cf10a40cb877f00ce059433a864b070243349c290a709ce0e1438281bb00020fd40638ebd09f6105c37441bb837616fc1cd877f00ce1c542578165048a000400a8675111e1a1c26f864b096e0e0486693850e4e10a41c2918f0316026475e81f48377019c1c081650efe306412280010cea43348538a330051019e44c91a707ea019a060c04d093a46ca033c4290e5e0004214806709ce137c60c93a302ca1dfc33a864b248e429c8668429048a0e6c000818b032e14cc9d285cf058e130c33e8ebd0132165c060801b06fe0bba0b2c16508521dfc3b3867682cb19ac44c877f183209141cd8e5303820a1438b838503761d240b242858efe3064729824507360a1413a88f717e610ba142cc191ca6070421480010ea108362de8609095e0a1487280010cd6083400a8033100a032c1fd83ef22be007c2d78807073908362de8609000219ac00a80250066201400f820d258e0f7a142c5bd0c120a1487280010cd600544028033004a19ac00f83ef100e0f7a142c5bd0c1200140ca8197030e06441888637041b12bc2de80150b4a19ac00f84d5100a08348a392d90509224e11382290456282a269c4d311263be42408ec0912711fc2468e8890df3b5c4378edd09023dea437c47f091a3b522d3c77909b621ba251c83d0de6197c3bb85f30cd6214c2d3839f07f6007c13285af05be10242518381150e05fa41ec7670de50a6614c883c91234354713805a911b3994079900e911708ec47c48898b8a356208dc11b1e8521e643c87730ed22f5243ccb850eca2e22436d0e70a0d21ae0218dc690d30be47e941d584ca0b7c6a5806500d2075241dcab31ef91b2636488888df3084c10581ea841b1be410684d5101e143a241c48310764102241c8692076120c81a4869a07a11fc8194115894a0452430d26d00651d6e7a38eaf056a40722b4c03b0ad118d63ad87450ea619ac31a484981c21832421c0b303f920ae04692fc8fdb10dc1648438868b00141b242b790860adc2e287ed0faa000472082d1262220ac8f58839068a394a15bc4d70fda210c00282b70e421c5c1b287d507fa178487548438fda20c600288709017248c0cc47ed80021bca1fcc60907f11f7643485d48fa71d2c3a1839306891ea63b783531aad1b1e26d8ad88d7b1af468b46498d8e480a2fdc14106a615322d7d2410c920f7a21ac1910bf5063e21a8a78830b34740f1818f030a16ba3ccc7430efe07e23c7c67924811d463a885930c1604f23b3c00107ea00ca3a8c7dd00651d2642488e281b3036401085628e0f434411045218a4208ec27446fda2e636ba37dc1430f1d1ba67f390111dde3ffc01f8cf08dcb0054009801b195223e2260c4c119520bd235cc79d0d710e8654d8bb517422edc1d08a3e8d7324b40f54597800223cc2cb818b003d0ca638383291125035e7f18ea501ae3f52271d2fb1146138a348c77f23391a361c68929071119a62c685890d22372a204c7770b7e1c4c317866b0fa61022330d0d725b24a6a32cc00100cd07fe0ff87a88b631ad438a85b083f71b0c374845325aa2184431886b111607ec8e4461d800a0094081460d800a00940834603892e49ea178c2ef05e2008446c42b19d0a3a3c1588e828ba317445c182311541174611c8f668a9f0924286c7d524390aa611083190ba1097612e886d055100ae0a3814304ba00ac463860c85530aac15487970ac112c67e78e55051a3ce21a2c31d04e90cee7488e1f051a3ac216ec6790bc503fe69680ff01c214c2156d28b0cb6237a12cc73d0f49090e1258f368437092c90e416984b220c2092c3150249)) (q (ReplayFast.packedGroup 6 0x4019801f00da182404a8ab5103248eca1f827704f25134943943b23a20a8c1ba92c706de05ac91284e9022a143c626908909a5045669184a5009d01ce30480010c9e194433593a9014a02840398889012a00cc3788001006606240cc81e7022906ee32886cb0bbe007a039c001002a19343a686090c9e104c052850f00e643c4316866b0c7e0ffc4448033037624bc39684cb041a050436c825523b508369418c1309c2136c248838a8377000458f8b211626288c3b18cad16364a0c60984e109ce16120c9c6090002005431887290e4a0834327864d0cd6223c20993a9014a0284351924d03764d7c0088019032646fc1fe806f031213a49418c1307a6054416d420d8e2e1ca433b83f5041902562e18094885f0c5421745498b7e0bbc2d24285800a061c0c882848a8b012c290c4a710ad10e69bd8c1707061ad21eac4db175d0ade15b926c84574694090c71f024100ae01881e707ea0fdc018802b070a1c9c0cc878706b900c61fa8169005611ec273823b006201340f584df042606bc1f685210cce10e415993490e4a046c27380050acd00c60188169847600140a186e4806300ac23d8857237e17143c586710b1a11dc1f684e7000a00543fa803080570fdc0154031816a2032015c3f508f6139c2a4823b005618e43cf81eb035e019c1c4402b88f600c40b48143028e0f542c5825d003200aa0b4c031258e11ec2738549047600140f584df042606bc303852111ca31b42b38168806311ec2738549047600c411581eb07da199a115c03108f60f542c5854521021272018c47b09ce152411d8005002a08ac0f58143028e204c10e80e71d7a11ec2a4803108521b4a115c1d1042611ec273854909be148447286b502d208ac21445d5846a1ea21d1c3ef084a2372160c739123d069600285d5162a18d40d2861700020e8c23982c1176e13a44258001168a50ec9ff41a58ee61f541d18005020611cc0558655240e1efc0e484db15a614548fb8caf1036069445c8bf91b0e2fba32ac7d50496040c00086390ca518d60008bb48c2f08e41188aae8bc3026c56945d5968a2df43ea90f6821b04345ff4557872609ec2d288ab0c2d0ace40e85d51de211fc77c42b185620acc15a8ec689a723ac4ed82ff0aad08ae43784d3055e0ad42f04229958608ac1148a208bc33b8c7e184811f81175640e8481091a406a2d3ca1715a2111456d4307860e169a106c3070419172e183907e8b630c1c3ee45af860e17522d6c3071201160618385b08afb0c1c3834521860e1482204c3070811158e183878e81b30c1c06c42a9860e0aa2051c3070145088e1838222855b0c1c15640ff860e03fa015c3070055016e183805a818b0c1c06244ad860e12b22a0c3070d390f7e18383de8a670c1c4654531860e16b227fc3070ca90596183816488970c1c2254351860e0d421e5c307079513ce18388fc861f0c1c18744ef860e2202030c30700c102de18380b685230c1c14844d5860e20e2065c3070195133e183889a895f0c1c4834071860e01c224ec30710290626183818888f30c1c47b4465860e19e2230c3070bc1060e183818287e70c1c2c043c3860e158a1d7c3070a810e56183853286270c1c2984099860e0262177c307099d0b56183890a859b0c1c257429f860e11e214ac307078509b6183839484430c1c110421d860e0872120ca1715ba2b4427f8ad88383111c8fa418f860e23820bec307000200548648395096d04f6183865d09a904ce3e8837a824b21c443a829681cb04941d780e500de04cc0908795027a2c7c35285ca827b0494072806f075e04cc090879514f204f459086a1163d04f60728075144604cc119861c82670004033818e81cb0ebc072812100ce00941838e2f075e039409080010cbe25240928a7902661c141c284090e4e031c5618e6704a6387c09a857d1c4a228423084b3105a398442883f282670c1c0008b1f0bce0cc435a89130c6a008c85384e10b5d048618388cb0e2a4692072c125075a04cc723813d01ca2bcc1338aed02420b32099c7d5004a01ac033824109ce07f2072c1251c8e1e5409e8af304ce09b457680e5172a397471785b902660c2486b8e251cc24a4433d836f053e394209ec1250f2a38bc1ac8b1f02660c2435086a51c4a2c8458a811d070a34e424e8659025d04861838121026504960e085db05aa0bbc09e90ed02fa23b48aa83ad025e049409941c185aa0eb417785db027a43b40be915509e6288c476807514f204bc092872e82fb0c1c1d68359062a009453c813300ea2244511413d85aa09942f383310002019c511802514f201d471782950fc21ef409e846502f904f62f3833105aa09940338a790002288c03a82950fb620042ed924115e6451c47681c10032056c09e83130abd119618a871c85df0c1c31485db075e0eb404c82ef08ca0c5401490ed0002031c1b4838500c2482c165891285ab0c1c31483af075a0b5404c846505de0c542778001018e0da41c2806124160b2c489802889df0c1c1d682d505de18a404c84650bb643b43b842ef860e49046c8878e85ab20f41838629075a3af404885d50abe1f4c10f83750c0e1ff42f84233870a1dec063800511ce19f411983070cfa0e14063800511ce36a41c083ad0ef61c149a48d3905de13bc18b858d0ab2241c04885d72042012c7da93e71dea) (ReplayFast.packedGroup 6 0x1a242e384a70d6d03a63eb8b0514462c745898445107e40340e18eee812300ac0634089872609da018c001002a223a015c031070a00ac1b2887080b34a1c44e402b870a00ac0fd803106ca1c9c38a871f0706009438281bd0b7e0b3484483f50bee007c3ac86750746332c0be81171d7a06b2018c4e5006200ac0298059070632a49a44059806200ac1c1809100b200c407c823b03f600ac1c2871f0e2a074c0748089040903a6198810b0ba502260c580e880b300ac04480590b8e434202cc03103d200ac341805901f208ec029809302ca075c0cf40898062074c0f4802b0d06016407c823b070a087c1ae86b7141e171c0498169193d01661c18031047600ac1c280890d0e03b402c835d25ea059c38f871503a6095c074c0e903f103b60158091a4b61e7202cc0f9070a016419a820480b300ac0448687070a03e411d81fb00a6481c91290b9285a45d436792f50ea613bc90a867101da0162044c385070600c407c823b0056058c0448205066a4894a1691750d9e496c3a98043242a1e743494089870a00c411d802b06ba059c03082130112087c3a1875309fe023a044c21301ee07e402d82cb025500c607c823b03f600ac34b8385240e022412e812b01223af40188b0916562cbc20684df164d00c601580f9011208ec12a821d03561c9c0d88b6f0062024a12ec02b0e4e03e4044823b04aa15840fd825d1d7a496c35c425d805608ec34180f9011209542b0830f070a1d0c3a984ff0ba608141ae8257863a023a12ac2130e4e07aa07cc187028e050c11d802b03c610e412a8383025a07ec015869700a600541c292070e3e1c5409581d101d218fc048821d0e620cbc75e80e70ba603e45758aff0bd62bc207cc0f9144e115c55c8aee81f341cc40d87ff06160c3407c82d915d2157450f40f9a0e6205c3f7877515ea2874573844301f209fc4544255828e00ac0c3814304761d0c3a5875309fe074410e87970896023a0fdc72500550786389871b081215020ebc0430a8d06b67528f3b1fc611347d441898f6e07ea0c1c7b725d105ae3db87b082671edc3d7412b8e3e1c54110411b83c63af208bc1e3015600ac0298385240e32a49cc911116de024c24c8ba116fa2ecc2168a3e81131c9c55f405980b218cc099403d807a24dc79e403d808200f4774407b847616bc12e40398f8e05aa015c0390056518401c807b00a600ca03dc117070a174c01c807b070604ac0158089022e014c1c29207002a046c0a1814701ce152a044c07b043200ac029831080f700ac0298d9900f6045c1c285d30112045c01c802b023600ac11d814702920eba08dc02528c216da044c3830072182c08b802b070a06f430384b90112008424e933b0a3e054c23d899f1d4a15a47ea4117807200ac1c2807b022e0e0c0f181db03a2135408d821d099a12740c184b905a60c942d8411b870600ac01c81e300f60e14095892f2112050c08d412b813e12e208dc383022e00ac01c87210a621c5c0e881db00f60e1484481470f2e112c8ba8a86822f01ec01583850706078c0ed81d1022e087408d81670256060e844892e82570094665801e82374a440bf849d066d045e01581d103b6078c3a687450ea601ec1c28219059203a4497832d150d03a61dd844a80f70e141b28197005500e60158039070a465a01cc02b03c60e1438281bd070601ec2e98f3b1fca3f8c75280390b7211347d491431fb220ac85140e187ea0a5a03dc02b03ce45ac0e881db0706078c0298015070a3af439f9089150e059c355873b01d21372015c199070a0d94272817301c200ac1c181bd00f6045c39483f50976177427c81d704c200a44698f44822f01ec11d80e100560e0c02981eb07ea06b40198ebd0c261ae486485f080f708ec1c281d300f61aac1ae407b805603841c1811725de014c430823b03a60d4403d821907ea17744a2811b083a16b208dc3fb07de4fc43a38755112d045e0f4805301c20e0c1c288610f16045c2f8835d0f3a195c2de878b01f60b3a085c2bf2112489454340e181c2023c07dc029062a0662070c38506ba066204ac46504f100ae015920701c20254595402b870615541c28c3911ae0acc0f4819900560d92070c38501c2025458440e18fd2205c404809500520e0c58182d711a6437461c8b28812b0e1435f819881271bbc140942080a7187404a825500a602fc2904053831202fc00080950306150c03f80bd03c6014c7ff84150c2238fc29f846901ba509c58a4053812a062405f80010a8601fc10981e1070603ec0f18faf04ae397c7f380e10432024c02981290235014e7778035076a042c805812b090a3d0c33f8303104a3f6c3c286ed00a63e5212ac20103c63bba100c201202507860c480e107064bba0c4c23d0c19060e11e850c812b08f42869207047a18743ea8429020e0374903823d0c3a001400083830e4a1ca42ac8923056e00a4a0388d3061e12d407193fe80e70624000809510d618244998073002a0fc432481e10362060c5f68411087a082c0f5884f25b248ec1c441838c1200040398417012a21ac1f8864903c206c40c480a103061442106c4fd0a9a05041aa93d114190786304893300e607820c4c609126601cc0c481e1a4760e3a0c4c0950c121ecc49982f703c20a540128189014203b408ac277011d0256444860912660bdc534807307fa)))) (q (q (q (ReplayFast.packedGroup 6 0x3341098ac701ea0e64056816b0eda38ac23f8113215e13c433d845b0bd217b456b885d0f22055c0d4858715be191c0c140ed95ba03a406c8001142e036c537822f015e2b5403a92090f72206c6768acd0f6a217c96a84510f7a22f40ae86c31c722b1c270839901a62b4c0b5930b08a6068456f82c315ad036e06c8add015e2b543618001142e03b456684e715b203a469a844315a22fb432790731036218c0bc93c9046e1ea407b864507ae12f423f80da81ef179c04786730cee2fc413b40ed80ce036656e86cd15b603a40578ad50d86247c45e888301da285c62d8d0101b229ba076cadb01d22b740578ad50d861b3448f88bf104203b456688bd10ca220c0028a6f25aa1f5407b8ad91b5e110407190e081ef2b7407480af15aa1b0c27087d515a643dc2298ac715ae190c0e4866515be188456140ed81d21f3c1be80ed142d03a61a68adc81b7139456940d989ce2b62057cadd015e285c26d8ad901b22b3426f8a6f06aa1a9c1e0817908862b6c56883e3185a03a406d8ac881d30f8c32786d11b92135c08f82510a0a1ddc11040db815e285c26d8ad901b22b3456e84df14de505c40d88b906aa05e40ad833f07b2123426b8ad281b3036c3bf84db15b202bc50b8add01d229bc03a82410c9e0f8ca1d8c2d158e03dc56486d11b92135c110850501b103de1ab86c517ca056c1338e0081d3019c06dc0db09be29ba06dcadb09b62b640578a17005a2b72057c00101b602bc3a2896b09b61102057c0db0002136c220943b158e25ac3a6863f01c647f41f18add000a29bc56c822715b61dac3ea86cd06ae03dc2b785150a9e2b3407480af0d2e1f9c30c872a81ef038c0028a6f00022b6c56e887b110e10d44108ac9282e05bc6e48acd0492415c10e87350372049a06dcadd00022b6c0028a6f01ee136c56c8daf10fe22e406d843281ef00145378add115a220c6d786c681db001453740e984620d549ef881f11062b648e081a303be135c56a40db95ba0d5c32f86cd0581035e23a8e1321ad02a608e83e0813b0dfc0fa409b8b1e0c7a043d1bd0b7e1ddc204817080ff200c139405f804a0914877877b0332469c012404f9a96017c0274077849e12b202ecb9d0dc101561ef84f307861c2c262850880a70a742318bdf142e23a4522404f80ba018201ec29d0a1e11b42834037807a10ac26884f4805b111c3b6807506ae07fc95f4027a16e036a010c02700420004016812b06321b3c3ea90ed052d00b638f872700424b8c38a8053005a151400290a900021a240f787d5006e162c2df86af07fa20442748f0502ae0aec87b81a506ca422408f82e4806f1f5400280372556135c02783fd06ca1184875404f800214ca01bc7d50002219a016c021005a34cc081402d8042001402990a901e2009c34481ef0e4e1c7c392825f0e0a00dc027802d02ae024c96380550bc21abc03f807715ba29bc1a780d7063204ac3eb829080ff4b1c7598ea71d3e16cc1e685fd1052227c75e862a80ef070c1958fb32496407202ac0371dee3b847438ee90b66492a016c04f0042014c00280270d1207bc38f87250d2e04a446984952292131c69c86d100ee00b2027c68903de1c9c8ee804f092a28ba027c6890e4e0084002805321521c94049804f00264d240c68d3906ce42241b29144809f00840298005004e1a240f7872504be1a5c027836f07020b9c054807f005b00b4112821c809f0084029871f009e34a41c3404f8d12008400280010e3e1c543c480250a66394a016c0b30a3e0b5c0598054804300ac38f804f070e008419890d90695008639387250056013c1c392830d120bd400d80210026308c04880270e3e1c540c0809b22860a94155802d08761ff43078087016a04ac1548e6f21da0c8c7d0409b870e4a0c75e8b1f158629e458d81051631013e39280ed01221c9c015871f0d120b5c1b7838101d203dc04d858f0106013c255927b0c3624ec5618b1b013a149458a409b8d2e026a07bc38106de1c9404880f681d30e041b78725012203a407bcebd0ba503a63928727012200ac013868903de1c7c34b838106de03a42c7828301ee24ec1148b05163e10a40fe8cf70bce428207bc2e704be0e5407380b3085103a61c0836f05ae026e2338ebd00ab2b0c53c8b05026a0ba418540278e4a009c04d92ff07020dbc1c187270cc21c7c392800525c60d7c074893b0b22015458d40e9a5fe0e04002833681374bfc1c0836f07061c9c33088450e3e1c940558091000a4b8c19b800506be0afc5618005072204d477340278d12024439380f725fe0e041b786610e3e1c540158027013615f42c4820301d227cc18380b481371a2417992ff06de026c13782ec8137009c048872701ee4bfc1c0836f0cc2211438f802b01d227cc05a85a70b1e026c1af833705623c2a074c33315862c1458c820f1629009e344872725fe0e0442280910056097c3578027111e02cc0748ac2804f03dc97f836f0d120bcc00d81ef0042435c39380270e2a1c7c12f86af0aae0dc425b82cd011d03de34482f300424bfc1b787270cc207bc38f871504be03dc35787d7025603e417584190b26135c1ce40f989920f2a07bc0f70d120bcc00d87270e3e1c5412f8579041603e432d87d704f616fc04740f98e3e04ac295858081ef4bfc1c0836f01221c7c38a82831086193c101857c81db) (ReplayFast.packedGroup 6 0x4a9c54f872700420e1c8ff87010c2a029c1df812b154a422435e407980ba2a4455087e9103e220c55280791536188c0c54079954201745488697154a1034038c4d71539017653c8261070a02b402e83ad004a00f41198381007a2a8c55285ef14f24aa47a48a0d0de603fc75e405d87621dec01e8d2900f202e201ec03d00ba0e140568001141a29e405880c70e31017601e805d1542093455384db09c22a941a5923f153a1cf42cc85150d8602b42c1837f1826236a02ecaa7007a01741bf8a79151e047c28a852303e62a6c0d892d301fa09847a684ab007a0dfc5478a79047e00040f58369225e03245b991bd0d721a440388a8504ee0a62093d3790981047e3758001141a08dc94780fd8d422a9202ecaa7258200045068237154a0d2c8d04047800600ca01ed0891522011c5508775007a00045069073103e220c9ba8a990c9e2b840238aa1152205e40008a0d154e148c54d84d7154a4f2c54e4047807a011c5488a79154a01740568001141a42243b7803d28822a6406a86bb00de0ff426d918b011d01760008a0d046a1384609920724e22a6c54f8aa70a2a1a7c0c0403d81fa2a4455087750002283455287d9103e220c01e9375153100f65488001141a2a8455287d9103622e484485e7120617cc2fa80af00ba50ac0bc803d0d2e14543e2405d954a1ddc01ecaa11522240c02e81790d86145496081f3153a06c401e40fd8bce00045068a91046a2a9426d80fd0f51045e2f78aa481e30fd4076c3f7052d036e30f84d881830fd4023c0030ce5004e5188b65088e2d9a001c0030172002c62140038026000c1fa80b907ee01dc1f6800b008e030432784370cee1ddc44440c181e2050427d833b016203cc0568e6900560312023c5c50172002c8df801107da01dc1fb83f510322ad4001943f09b615fc06d80c127420dac41b818d008e03cc7558eb101da3aa2009c00301e202e42e286390ab200ac06383f707da049c08f91bf016a004c26d84e7229211c403a804680ab2c7c58b8b1500aa2c12060c609111238fc20c853728ad01561f58a788007000c05c85c50c720b449888e410c6e00ac2cf81171446031c00585c50f3e46fc51f801307361d0c394872500aa0aca001c0010182292c2e288890c7629a430283f50cbe000442980b9011e000c91d86e70efa153452282390756207c441908f001628fa060c0010cbe17140158183015a031c130894103261ca47a08f471f0203047a2850b04f906a61c4802b070d0416000810482ff16fc3ae93170191042e0bf810b05f63d320d2c781049a38442bc403b8be60f92017c03b18a638d40178e9283471944326864f080a4ea20cfc0010bce17ec67b81408327182431d86370e42064a0cdc4df06c904f609e8476831b50a4990931f0051062e01580ac8307168c58e41818ed20a6c48d417d99fa34920b8c2fd1c4905be0da86a882d72dcc52941698b8e11220adc66922dd02e60ad8f431066056c22e816902d6103c0cb80b882d705a4879415b82d205ac8998eef02b61b5a0b5c40f02d31f7c1fd828a82cb065401241638056033431c415b84023d0c17e8fcb00470084011415788f6501c8ae832882973d2c17f8fd081f304d425d400980420022034c14b0bb601a413c83210c5203e410285db14ae054401586b481f3176c0a5806904f20c8431480f909a5052e2ed806904f20c8431481570296134a0abc5db00d209e41908629095608120a5c0f90bb601a413c83210c5212ac0bf40f98bb6295c0348279064218a40a8802b0d6a05fa070c1d103b60872062c7e509321a7c5d6844317a1002e09384a109260fb41fa83d1079e002c8618c2d0c9e084c06286490ce503165f68001002a1d7c0ab886d05ee507a005c3ed0926128409383f501c2049c1fa867307da01dc25384930952128409383f707ea1384272814b079e11ec07c800b0eee000400a8003011e2ad440c8871085e1a52005c63b0bf2000400a8a69111e10a490186190282197c91d83a50a9a2e740ad8463018a002c75a8e8706120ae2005c0f3111a396c7348e5d0b56173400540f9a406000400a865f17b2474c07c840102b7209c7fb8fb30246400a0a5c3cf0ce6393c3bb8bd923d248f400c86f70112023a094c4f71745049e1f6811709c202d408f807703fa138c75e411f87f21e4c21b411780ee0fdc08140e18ce62064285850f0426430c407407787ee01dc070404b809600ac125935b095d01de08b85890096148403b800507ea023c1cb8669047a00a41e78150822f01dc0258521000a0fd483b84a90f0e0d82062d017201640047fa8e6101da3ec203bc0c50096047c08b84e509c201dc0ee8546823f0eb42a3411787ea41dc0258521022e078c04786690051045e02580c5095a066c1b240c587ea031483b85890f1a023a062c18b009614841fa84d71a3a012c062831706360732089cbd5088e2f42085c30510d10416015863882031cfc21440f98426052a07bc0910c71022e04585bb055e018a07ad24d064d03b642d841f0ab620d2074d3a10abd00ee01d80350082387206dc77d00020054080867281b3110c19e40cd866224a484440af8ece0e8a056cac301b629bc56e80af15aa03640008a1700ea03a411792090f6a217c96a84510f7221fc3dd863d15520f5c0ae86c3123a24840768ad9048215bc86186450a2a)) (q (ReplayFast.packedGroup 6 0x34e069859c823f01ec8a7410580f6305a07ec22d008d038e764828d1de9033e222908c816f154c06d8e6280ff1664056405180ce0d5c01e4047817201440008a3f008e2edc03f84e7004a00f41ab80751cae02dc0198672816f01440238001147e02dc03f84e7004a2edc01e835700ea395c06285e700ea2e8426d83ef175e396c857841f0ede1d8c72e8b7d1772504ca0840c58cee1d9c33a40b7808e014403f83e7015e510203fc0010932193c85380af0ced01465db8bb50ed602e4028871127fe001407187d526b6498c01e860d0b960d5c12480ad0b2e2df2028c4e70d822ed45db8025007a014403f83a1019e2c5203fc21b147e316c1ea4051976e00f41ab8bb50ed601fc5be40478172011c3608bb50e8a1d845db80510f022df408f847300ff041440d88b923ae0f52028c71127fe0014028803d07ae0f8c1ab836d175d011e3b08bb700021df43bb877f147e2ecc5be82350fb2031440f88831a6a126403f8025007a01d48e08e570a2a05140239281000e19ca03fc7450efa00043bb8bb30efe2df451f8235018a2edc3ec881f110634d424c801d0ec2137c8e081ed016e051411d8673011e06c4068804705ee016c07e807e823f2df40628bb70ede001451f82350752207c441811f17721de45d987112195047e38285fe820b047c07ac4e7007903be5df8a41088e2ef2067c249000a00940828070818b0d4c5db409b9c220662009c4df09ca139c1fa80b9016e026c00994070d0e024a009c4e709ca137c05c80b7013616342cd800507de0fd41fd8197030e064406780e9018a2a1c03390ef0ef6004a074c4a30c75033e2c6859b0b2a001400a80cf01ea0ca204dc4df09ca0fd404d914d25ea0ca205bc0050bce28fc5db8baf0e221b0c03385d516f9026e27283f525ea501a01dc4e509ce019c32f88530eb217d400083ef07ea0fec2fd8499018a026ca0380b70ad609b401d40c582e601ec17181971fae3f5472b8fe30816108a05bc09b0d0e501a003c5f507f60294003877d250648fc33a82090062068c2b888c4814b1d641f783a30c8a430c07490a704321dfc39b8362800f1d6492385f5000e19d405b82910062029487393d30a1d001e01e800102820d5c1fa83fb0efe1ddc1d2854d033e1a5c06286591cae50d400383da81d31e6c212409b8172024c24c4037806603a4382865f0b7e1c9c004913301de026c2fc803681371c9c89980ef0eee1c541668001002a152425b864f0172026c24c40ef88f64bdc04940e9806646f434186870d0a1ad45b980c90b7e051c00080151d7a1afc49687fd00ce0eb4074805b0e9e0a9c01284e100220064289837f036e03ba0a3c6b501ca1afa019c003020a00ca086c4e50ac9041600083b7000218e401587d5020a040c0868198820b187417083450002156408281471b52043469c8028828f1c940008c3a8287101c87640e181c2053208dc11d09524cec03d8154821b001447340e785760584458812a81af01dc1fe409d8e664b1a03dc1430292051c11d8005002a061c03d8197005602740d7856101ce0dfc06b811b0b5e0b7c14f801e81af1ad40be85d31fc9027603d81870286051c11d81d1043a1e5c189811b0286061c0cb81470476074410e879700560e2404e810d03c6079c189807b0292139c0de80d70d6a05f41088fbd208a3e8c8208ebb1eb6115c291844c821b4a5490c40d78286051c0c3823b03a208743cb819700560e2404e911f131210fa03dc197021a050c0a381870476074410e8797005601ec660815900b6023a03dc143028e061c11d81d1043a1e5c015807b05ee016a03dc14900f6050c01586b51252078c0f384e702ae035c33781810ba61cf413541819fbe24bc10a41578d6a042a04ec1d1029208ec1a3809d00b504360a4879f029200ac0cb8c6d0b3604341bf9379021504360a48143028e061c11d807b03a208743cb859b03ce001400a85930c12162c385802b18da055c5a2818909ce039c0cb847703c618641c4850306ce0d6c150810d0aa2060c0c086430a3215b20c4c14900f6079c0e88005002a00ac0cb85930c12162c3858c6d0b36078c494868d06ce1e7c0ab8427054101ee0c38143028e182c03d418398060d245c9418194be0d2451b40138d6a02e400992ad0e7a0ce47f240918002024201ac035008238ba067c58d019d05e61058254809f1f54027411f8ee60b7200ec01b0039045e23d82c681ff14740c440fd84b609c206cca0901b20d0a068c7df01a200940ca819881a300942e184e526cd033e2cd86891269029e2e1932a810b02c45238621149501e60428b1e80bb03440678784807b0174553803d154629e43108639254101c6329810280bb00f4551805d152201c490380ad23ee207c3e680790392138454f86dd153501e653c805d152200f45518071240e02b48fb881f0f9a206c45c88630b9e2a943b98a0d0162136c2708a9d15361b0c08b86db00f2245c0e581f7090e12fa03cc48d08fe07140fb84be80e300f4551805d15222a8403881c1141901c6552802b015a2a8402e8a91007a2a8c8fb881f1106188c54d82bd22c647d454f851500e21bd402e8a91007a2a8c01580ad23ee206c43187d5154a01e4361870f0bce002c1fe83d7097a1144287844f096901e603c84e100ba2a4401e8aa300f2481c05691f7103e1f342e786971536) (ReplayFast.packedGroup 6 0x1c9c290801107da0fd400180731efa3d94331894d00fe071c7b540738016011c2d0871f0e2a1c9c290801107da0fd403b8003096601cc0e3807f0cc63b6424081691eed01ce05380ad038620ec76880731d9d029e9039205014e145c02040ff808e000c2598edb0b421c9c7bf848102d23de2077c5a107da12cc9038179022a430c21440eb9d723a2c17e8e9881af00ac00e40158252013403b801d005607a40f180150d6a501c023401589ca135c270812900ee007401581e903c600cc19880b9024a031c077803d002a1894095869716e6115487483d701d6035c065c0cb01fd04ae07786c300660cc425a8451263e4b543f9887d10be44dc45a8663123d04a603b801d005607a40f183310bce001ca0381290172011c27084d709ca12d406380ef007a11443128d1a825300740f1807703d2001ca038659008d0006000820c81df000407740f7800203da06cc00101b102160008084824f00041ed41258002159a091c0010bf5048600081d4823f00040f24005800a222a08ec0011b31046e00081848233000424c4115800207f2087c0010fa1041e00082de820b000434c4103800215ea07fc00507b903f6000862681d300040bd40df8002050205ac00101690376000854c81a7000491040cb800232a2064c0011a45031e00092ac8187000406140bf800228aa05ec0050b4902be0008a3c814f000452240a180022922049c001148101fe0008a4680e3000451a40618002288a025c001149501060008a42802b000400a801d03ba4b4c0f186bf06fe049c014401d8002031a00ac001018e1254003802b17be03243a687c123a2007408a4005802a000630e8001009601fc90380a1006600140f492e30e8201c403080dd008101c60b08853132225244e3852903e225fa000c07f0faa086c050804b0faa08f4019807100fe1384023804b250614e426d8005007a481c0008b1f16262c745908b19162e19043b280fe80c3012c03080bd014202fc22c407f809608f403f404b81420014025836480ff028401980b90faa029a025c7d50492028401980710a9e012c21480b880971f54081807f0faa012c0e482430ef2092c00280010436445408380df1b524e4c09e80470126034c46b407f800a138403f40a7a6b6498c03882d50851028630e8831000e0014405409b88f604dc1118ee68083138426d8054804f01043848489004d019e02680670002005400680a10136230c86440a181421ddc00690cc81430e040488777001a19d427680e4813b059c02d811e80e7198c4a64027804e0f3202dc3fb009b00343394031809a046a00dc639001b006c05c8073006200cc00684e502c6032c7eb800109c224a42a684d70056197c31d8e4f0c123ea47ec841f007a048c0948ba6803717d400d40318062003401580330002006c1fd88dd00d2047c0b1803d1cae3f9403a87e48037000c00d4031801a00ac053400d80060034335801b819603a2006c03301a20a5c02d82f714d202e403980310002031c01985bd0cda0fd449988dd1c9e00341f9827700361394270803d085205041ab892e8037006c003809d008e051419485c909ce140202dc777094619da018c001002a00cc109820b00621ddc02d86770be623741cf856280b7032c335800301d100c60658a6900b619ac01885c501d1016e17b8a6900e6028410582130002031c05c80cb002a00cc068805b0efa0ec427384db09c248fc8458003014e2d4c023908906e61c8a02dc20b0426000432f801f00b60b1462b85fb1fae3ea47ec9139024501ce065864f185a02bc33b877700e5032e07e80cb0002005401980d1021e0fbc1f682f7003e01b48c58b5d273e42e40828153023a0492082c033020a0662087c0d101fa00cc087410581fa00cc0688105021f459c00f41058196029a07ec3f1019600cc00f80730dcd032e0008015006618c43bb862f0196193c1f8801f00da22ec0c740cb8066127c1f6862f0eee18c40008015006617940368873117606cc8c587f10a5e032c26b84df0ca200ac9cd88b30e52054434480fc81d303441fe40d3800e023a04ec743098a13ca049c79b2416035a043cf4b06063f8a029c03d026a02b201dd3dd204100de0a793b9023213a200bc1050b81004e3f5809c800f00ec01b800700264222003c017000e00dc029801503c20fec2df8121003e1ff400491470d96106c1a54053800a0d2a01bc0170b7e00dc0008052806f005c00383fb0b7e00540f080370242007c3fe80090eb20f22029d0ed0bae17640954037800e0fec72b803700761a5c2f38013007a174403a8a4919ee28d201bc03b002e001c1fd85e709b6138427387bf2506481c01b804680771c9c00b4037807a42240568e57026e01d42bd4017800e00dc8958016806f0fec2df84e102861ac43e1877d03760bba00bc5bf0ad6001c05c83fb07de469432f80010be60e8c00f88530282099400b803d09ca31b4074803a802f16fc34b85e706ae395c36f83db00ea22f46308883146237245208a45002e1b0c0299362802f292c5228463002d001e8998033066202e41fd83ef07ea1a5c2f3822b0cbe000401b88530156021c343912d0126011c27284e10d5a0d9401e80070ffa043c616817f0c7e05040bd86df117a22d43d587ef086209941298463045e034a0a3c4e72111051646b804680d3176c52b80cd00d1))) (q (q (ReplayFast.packedGroup 6 0x3d1c0188e908073138401b802b005e00e400e86d509ca00f41a780c500ae3aba01cc01d1d4a1b540188fde806f138401584e50002029400e80b9015a00f407c81148063164405680fd0a3602c4020402f8062125c01740318dea14ec96c850f0352081c3bd90ef00660fa2017c53b005e00a422f8098805f00bc0198198805f14ec1f4877b03524b6438090d722d6066407d8317021a1cda013c02703321f7c3004027833200a43ef8795004700040ad401f823a029c00680b907de0fd4007802f1c5e3cf4748911b105e1e844428f3301723a4479e800d1e7e1a3c4038f40802701ac019811b001f00340098697060a003c70f84031d4a00c409c8ea71d5e009c74f827f01523a72007c0010172004c0078305003e395c0cb9197034a045200fc0b9001e03aa009c00f001a16d400f80231cd200dc7f886010172225c031808b105e02347dc87a10512402405d8fe5037a336430183ef002500de73483f5051a408a011d133000e0a5a00fceb5000e0cea007c00d056a003c3d2913300463a9417c8ea2801f003415a800f060a3a92007c697001a003c96683c7056a100c00685a901520a1c74e400f801a0ad400387a5060a100c00f92ca801b00347338165001d008e059937a801b0034037803a803f000408d80b3025e4de2006c00f023a0fd47f780b9001e3acc00f8fe3000e3d2c812808b04fe00347db401f9e960c1417c902500463f42007c00f2042001c8128ef706123d2a007d3dd004a3bdc0ce8086801b052c0548f9a800303040268007017200040068039001d003600f800d09ce00da007c00d001e007c21487a509f212ec32c848f008d007e01c80b900f60ec400f805101bd007e03380f1017201ec1d8803901a203a406f805b0de2007c72b85e704ca019401e812700ea1db405780931bea1fe48eb407b809a0fec078807b211201340038001011213843918046811301ec844804d0bce395c01e8071007202e409380df00ea41cc3ba881b117202548eb809280f700e405c84e702460196273801f01e200e405c84df09ca462c08c83fd000e0004391400f809a0fec00a800f09ca0a5c003880a80333f547738fdf0916011a007c01f00ca033406c80cf0efa15fc044800f0032030c090927080cb01ec142915f013a007c032807b050a007c8af809d01224af413982470aa6036c05b828f1fbd027604e823b08f2007a03dc651108e01ec048826280f701ec06940cf80ce13a2039cfd507ee395a038c0ef01ea03bc0679207015a01c407b8b7f170e316c5c2800d00e5033e08180f716fe05740388075045e03bc5c48b870d861d8c07f8e1880e701c40808b7b01aa03dc5bf815d00ea05cc0128c330206395c0398105002a387a039c07100ea05cc01281031cae04045bd822f019e01cc5c24105845e1e9c3d187b9026606fc0bb410382e64222080c07101ee2dfc01c8b8518b62e1a07fc4e10a6903de26d80ef80e22e0c05c88cd00720412070cec905f23b92000c00d0001037600680f681b300343ac40d1801a1ff2066c00d248d012e089804a800b01ec002406989ca01ec0038029000e0fd403d8068818b02b458f80b10141029605280a7801a1bca052c03301a20a5a04cc1a702dd01ce01b867280cf01341fa806700e502561fa807389b6135c003800d000200e405c87230231019e1fd801f09b60fbc00684df0bea17cc01c80b900ce42e46e4924d0c9619d43bf812280cf02e400682750ffa036201cc04d0746001c03380390c9e13941fa83ef084a03143cc8069821a0512033c00d014a0132024c0a1012601c4235925e807300340008672806f001c1fa865900020d940338047007a1cf409d4001806e465c1fd801f007200043ac806880030fec00f8265074600dc03985e70172012427085d1000101260398039074600dc05c809509b6012204ac0cd07f60fd409680070bce13a43be8c49007a011c990810300ea213201cc3fb003e17cc039803909c21df42e490cd04ed000609684d7007a037406f800102061dbc03a870c807301cc01c83a3006e02e4024c001020100e61fd801f0be6012404a87430e8a4af413b8279108e00e204ac3fb003e4334032d2bd241500de2f9807307f61ff401b801f04ea482c032816d01c100de003806707ea196401b825901c900de09c9283000e0fd432c83ef00e6078c0248759006d01a602485db03b2073c03480950132119401c4073832e0e8c272828507f60fd40cb801f0bb6064403d800711a209e41f78c57014e01cc13481b92642109c023848309ce1b52053c197014d01ce0cb819107f60fd400f8c57050a001c03980a7893a041c75e84270b6d01ce1fd8197003e176c03d88d104f20fbc452819104ee315c09685e7017206842138047015a01cc91f8575219901ce06f80dd22f60e9c5de40118bde247a005c5a10b8e002c69083f500ee12cc1e28727002201cc05382b5008e03bc05680ff051a04fc71240ff81fe1a6c0e18e2881ff0ad4075c0f300c1029e2d080210966000c27a407380ee002c1fa80110b421c9c01085c71a4212cc053807301d5029e70d828d1d1901ce005804700ee00442d08021090205a417e8eb680231684393800b00ee12cc0088e991d06011c24081691d2d004600580ff0b421c9c2e3800b1a4212cc023801101e638f4711848102d238ea008c5a10e3e) (ReplayFast.packedGroup 5 0x1cc773857300920ed41de8b63007e04c44d688c900ba209200ac147001d004e00784e709c2010c00981e32721004e00784e707ee13843ef90890031003e1f88041009e032a006c01d0026006c007801d001a202c00a800c801f003400a800f001a007400982bf08de05ac102400f800e00741988870801b003c3d2800d0059003e00e80131d7a003c04f91a90d6a44b424a875b0df214b4261400f803a009400e8013003e11ec00686b50f49003600e8021001a1a5c007401f803e12ec00e8013235200b200fc3c7001a007c0ba92cb005600d418087a5000e000a015cebd003a004c0599341071a0bc411f80a2803f00f400ec4e5003a007c02380a500561e9402883f5007203b2015c6b5014a0074003801f0976011c393875b091613e46998039052d007600e84e5008d007603b801f08f60074064802b0d6a501a01cc19d0005007e08e80a5032a007c0ca8197042e1cfa00bc3fb003d003e01c861900a200e423d8619002613e40078489008a1d6c00b81390215003e30c84f9001e1224748875b00ae079c05640518976123c27c40398c321e9201acf39056a3a8a010c02501e20fd40014013802600ac0294013806a0084773801303320086019802101ae12ea010c02b2266008201ac02b215200860178150802700840704003806600340018039002638bc79e8f49006a446c412828710aa3cac43b910900a21a5c01481391e8e1224016c02d008d014688484b100da178c2f2878d0f363cf47a691331d9244b47a3848b008e125407384e509c2135c8b38f4516e60d94028808122161a0408883ad099e0ab4275821d017a0de4892401380260984019800d0172198c0004013802610840af86890042002c359403980060ff2005c669011d000e05c800b006601dc0018e2f1cd2003c02c400380ee02e401c80131d223d240798002807301dc01c8e911d6a0c247434039817203cc02d8f490007000c01c405b851a057a02cc8411c4900060008b1c80af0004042405180021eb2026c00110f1012e000810e8083000405a403b8002031a01cc00100fd00de18480268007000c018c663001900b62708001005e006c0188331001a042401b811500f200b43508061046e347c88b402d8002003403c8109163a02fc01684e5150500de000802f003600c40068109006e0ee48fa91630096145429387090a32188405680150352009c5e3890506ee23ba01bc001005e006c018800d02120cc403c80b9009602d43509347015a009c0f1837f00b22412018c001033204b4017801b001a042403c853d094a135c272803d069e50d402583b2805f138401b802b003a00bc01c81390026)) (q (ReplayFast.packedGroup 3 0x2c258828d02e1005e004802880170024014800708410026001801700320024003800a8033005c0038005052d005e00b81990046006401b90fc8033001423e4017800a00dc071847c8007001400b8003052d0056006801389b6139c270800500aa0ec4072800280231b141a08010801f00340004005804a1f7c05c800f07ee0654272808300fa139c01d8047069a3b9c09f80ad000a44b4391400f8172003c3ef83b1001e139c3ef84e1008e00f4055806f00e2004c28a8577002a35f40568097026e026c1aa849b01410056009811f001e139c01e807104620fec1fb80dd0fbe138402384db015601bc903804d002a) (q (ReplayFast.packedGroup 2 0x4006800300be1fec21f800a800b009400b8075007900060068013000200342e9800b000e0014034838f005e0fd40cd8003022e0022002c00d0ba60d940054001800a003400085d3001600cc01880b8800b00147a44019800a0a4a00bc0051c5d002e0028f3a8013012c1bd40058006005c0038009000a) (ReplayFast.packedGroup 1 0xa800d00c2003c000844701710006000800f001a001400483590662000c59d8afb0bde004445f87e309ca006459582650d4a023c00380268013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29487 : (runProg 6 (evenMask 217) (s29487,get4 s29487 0) p29487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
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
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h20 h24 h26 h38 h82 h84 h86 h88 h90 h94 h100 h102 h104 h108 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29487 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R (R Z7540 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z737 15),Z4718,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1885,Z5851,Z1885,Z1885⟩,⟨(R u49 Z2717 49),Z6660,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3761,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u20 Z974 20),(R (R Z4950 u86 86) u124 124),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2143,Z6052,Z2143,Z2143⟩,⟨(R u49 Z2932 49),Z6882,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z401 u104 104),Z4080,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1298 26),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2330,(R Z6210 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3166 127),(R Z7100 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4480 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 Z1530 94),(R (R Z5720 u38 38) u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2515 49),Z6411,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3300 127),(R Z7289 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R (R Z7564 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z755 79),(R Z4788 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1980,Z5947,Z1980,Z1980⟩,⟨Z2768,Z6721,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3816,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1048,(R (R Z5025 u38 38) u102 102),Z1048,Z1048⟩,⟨(R u108 Z2173 108),Z6107,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u26 Z2978 26),(R Z6939 u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4155 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,(R (R (R Z5389 u38 38) u86 86) u102 102),Z1381,Z1381⟩,⟨Z2358,Z6246,Z2358,Z2358⟩,⟨(R u94 Z3218 94),Z7159,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z618,Z4550,Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5789 u38 38) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z6471,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R Z7336 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,Z7684,(R u1 Z45 1)⟩,⟨(R u79 Z788 79),(R (R Z4870 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2038,Z5984,Z2038,Z2038⟩,⟨(R u63 Z2814 63),(R Z6762 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3866,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1153 u24 24),(R Z5077 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2214 u44 44),(R Z6142 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3023 63),Z7026,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z481,(R Z4264 u86 86),Z481,Z481⟩,⟨(R u20 Z1403 20),(R (R Z5417 u86 86) u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2386,(R Z6322 u104 104),Z2386,Z2386⟩,⟨(R u127 Z3248 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z684,(R (R Z4612 u38 38) u102 102),Z684,Z684⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5805 u38 38) u102 102) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),Z6564,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3445,Z7477,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,(R Z7802 u104 104),(R u65 Z117 65)⟩,⟨(R u26 (R u20 Z875 20) 26),Z4888,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z2108,Z6024,Z2108,Z2108⟩,⟨Z2865,(R (R Z6800 u24 24) u88 88),Z2865,Z2865⟩⟩,⟨⟨(R u79 Z334 79),(R Z3986 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1251,Z5166,Z1251,Z1251⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R Z3096 u44 44),(R (R Z7068 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4308 u86 86) u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R Z5619 u38 38) u102 102),(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,(R Z7255 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u94 Z713 94),(R Z4668 u124 124),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1789 u36 36),(R Z5821 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2634 113),Z6607,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3514,(R (R Z7509 u24 24) u88 88),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R (R Z7545 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z743 79),Z4738,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1893 u38 38),(R Z5858 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2732 113),Z6669,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3765,Z194,Z194⟩,⟨(R u20 Z984 20),Z4983,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2153,Z6071,Z2153,Z2153⟩,⟨(R u113 Z2947 113),Z6895,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4098,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1308 26),(R Z5366 u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2340,(R Z6219 u82 82),Z2340,Z2340⟩,⟨Z3194,Z7114,Z3194,Z3194⟩⟩,⟨⟨(R u108 Z600 108),Z4496,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R Z5724 u38 38) u102 102),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2525 113),Z6419,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3319,Z7304,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7604,(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R Z4796 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1990,(R Z5962 u82 82),Z1990,Z1990⟩,⟨(R Z2777 u38 38),Z6745,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z244,Z3829,Z244,Z244⟩,⟨(R Z1072 u86 86),Z5030,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2177 108),Z6118,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u26 Z2984 26),(R (R Z6950 u24 24) u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u65 Z452 65),Z4164,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,(R Z5398 u86 86),Z1389,Z1389⟩,⟨Z2367,Z6264,Z2367,Z2367⟩,⟨(R u94 Z3223 94),(R Z7173 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z643,(R (R Z4594 u38 38) u102 102),Z643,Z643⟩,⟨(R Z1629 u30 30),(R (R Z5793 u38 38) u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2542 49),Z6490,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R (R Z7399 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,Z7744,(R u65 Z66 65)⟩,⟨(R u79 Z792 79),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5994,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z2826 63),Z6769,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3875,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1171,(R (R Z5118 u38 38) u102 102),Z1171,Z1171⟩,⟨(R u108 Z2223 108),Z6155,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3056 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z498,(R (R (R Z4278 u38 38) u86 86) u102 102),Z498,Z498⟩,⟨(R u26 Z1407 26),(R (R Z5476 u38 38) u102 102),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2395 u102 102),(R (R Z6350 u24 24) u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3252 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4620 u38 38) u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5809 u38 38) u102 102) u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2593 u82 82),(R Z6574 u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3454,(R (R Z7493 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R Z7819 u104 104),(R u65 Z128 65)⟩,⟨(R u20 Z923 20),(R Z4901 u124 124),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z2116,Z6031,Z2116,Z2116⟩,⟨(R Z2884 u24 24),(R (R Z6805 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4016 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,(R Z5315 u86 86),Z1274,Z1274⟩,⟨(R (R u108 Z2291 108) u124 124),(R Z6186 u82 82),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨(R u63 Z3127 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4336 u38 38) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1469 u30 30),(R Z5630 u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2469,(R (R Z6387 u24 24) u88 88),Z2469,Z2469⟩,⟨(R u63 Z3268 63),(R (R Z7265 u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z717 94),Z4684,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1808,Z5827,Z1808,Z1808⟩,⟨(R u20 Z2656 20),Z6619,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3527,(R (R Z7525 u24 24) u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z747 79),(R Z4749 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,(R Z5872 u124 124),Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6696,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3774,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z5003 u38 38) u102 102),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨(R u108 Z2163 108),Z6087,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2956 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4120,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,(R Z5372 u86 86),Z1364,Z1364⟩,⟨Z2345,(R Z6226 u82 82),Z2345,Z2345⟩,⟨(R Z3201 u30 30),Z7136,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4518 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1553,(R Z5736 u124 124),Z1553,Z1553⟩,⟨(R u113 Z2529 113),Z6436,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R (R Z7311 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,Z7631,(R u1 Z37 1)⟩,⟨(R u15 Z764 15),(R (R Z4829 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2016,Z5972,Z2016,Z2016⟩,⟨Z2790,(R Z6751 u82 82),Z2790,Z2790⟩⟩,⟨⟨Z261,Z3847,Z261,Z261⟩,⟨Z1083,(R Z5040 u124 124),Z1083,Z1083⟩,⟨Z2181,Z6123,Z2181,Z2181⟩,⟨(R Z3012 u124 124),(R (R Z6956 u24 24) u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z463,Z4174,Z463,Z463⟩,⟨Z1394,(R Z5402 u86 86),Z1394,Z1394⟩,⟨(R Z2373 u38 38),Z6288,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3234 63),(R Z7187 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4600 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1657 u88 88),(R (R Z5797 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2546 49),Z6540,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3408,(R (R Z7405 u24 24) u88 88),Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z88,Z3692,Z7758,Z88⟩,⟨Z811,Z4878,Z811,Z811⟩,⟨Z2083,Z5999,Z2083,Z2083⟩,⟨(R u127 Z2841 127),(R (R Z6779 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3882,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1179 u88 88),(R (R Z5157 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2231,Z6164,Z2231,Z2231⟩,⟨(R u127 Z3063 127),(R Z7045 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z508 u90 90),(R Z4290 u86 86),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u20 Z1411 20),(R (R Z5480 u38 38) u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2399 u102 102),(R (R Z6363 u24 24) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3256 127),(R Z7217 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4634,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u100 Z1753 100),(R (R Z5813 u38 38) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2608 49),Z6586,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3460,(R (R Z7499 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z146,Z3741,Z7839,Z146⟩,⟨Z960,Z4917,Z960,Z960⟩,⟨Z2130,(R Z6036 u82 82),Z2130,Z2130⟩,⟨(R Z2907 u88 88),Z6823,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z353,Z4038,Z353,Z353⟩,⟨(R Z1283 u90 90),(R Z5341 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2302,(R Z6198 u82 82),Z2302,Z2302⟩,⟨(R u127 Z3151 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z562,Z4426,Z562,Z562⟩,⟨(R u94 Z1479 94),(R Z5648 u124 124),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2478,(R (R Z6392 u24 24) u88 88),Z2478,Z2478⟩,⟨(R u63 Z3272 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4696,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5839,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2668 u36 36),(R Z6630 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3538,(R (R Z7530 u24 24) u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R (R Z7555 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z751 79),Z4761,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1922 u102 102),Z5930,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,Z6712,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3799,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1025,(R (R Z5021 u38 38) u102 102),Z1025,Z1025⟩,⟨Z2169,(R Z6102 u82 82),Z2169,Z2169⟩,⟨Z2968,(R Z6913 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1371,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1371,Z1371⟩,⟨Z2351,(R Z6232 u82 82),Z2351,Z2351⟩,⟨(R u94 Z3213 94),Z7151,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u108 Z609 108),Z4534,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5747,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z6448,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R (R Z7317 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z7670 u104 104),(R u1 Z41 1)⟩,⟨(R u15 Z768 15),Z4855,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2025 u104 104),(R (R Z5976 u24 24) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6757 u82 82) u104 104),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3860,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5048,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2203,Z6136,Z2203,Z2203⟩,⟨(R Z3016 u90 90),Z6967,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u26 Z473 26),Z4186,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1398 26),(R Z5412 u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2378,(R (R Z6296 u24 24) u88 88),Z2378,Z2378⟩,⟨(R u63 Z3241 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4606 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5801 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z6555,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R (R Z7410 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3701,(R Z7781 u104 104),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4884,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2099,Z6015,Z2099,Z2099⟩,⟨(R u127 Z2850 127),(R (R Z6796 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3895,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1236 26),(R (R Z5161 u38 38) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2272 108),(R Z6174 u82 82),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3086,(R Z7050 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z513 15),(R Z4298 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1426,Z5601,Z1426,Z1426⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6370 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7234 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,Z4656,Z708,Z708⟩,⟨Z1783,Z5817,Z1783,Z1783⟩,⟨(R u113 Z2622 113),Z6595,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,(R (R Z7504 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z172,Z3756,Z172,Z172⟩,⟨(R Z967 u84 84),(R (R (R Z4943 u38 38) u86 86) u102 102),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2135,(R (R Z6047 u24 24) u88 88),Z2135,Z2135⟩,⟨(R (R Z2911 u88 88) u104 104),Z6862,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z378 u24 24),Z4052,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1290 26),(R Z5346 u86 86),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2319,(R Z6203 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3162 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4454,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1483 94),Z5688,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2504 u104 104),(R (R Z6399 u24 24) u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3293 127),(R Z7281 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4708,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1860 100),(R Z5845 u124 124),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2700,(R Z6648 u104 104),Z2700,Z2700⟩,⟨Z3543,(R (R Z7536 u24 24) u88 88),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,(R (R Z7542 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z739 15),Z4720,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1886,(R Z5852 u124 124),Z1886,Z1886⟩,⟨(R u49 Z2719 49),Z6663,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3762,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u20 Z978 20),(R Z4951 u86 86),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2144,Z6056,Z2144,Z2144⟩,⟨(R u113 Z2940 113),(R Z6884 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4086 u38 38) u102 102),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1302 26),(R Z5356 u86 86),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2331,(R Z6211 u82 82),Z2331,Z2331⟩,⟨Z3175,Z7101,Z3175,Z3175⟩⟩,⟨⟨Z593,Z4482,Z593,Z593⟩,⟨(R u94 Z1536 94),(R (R Z5721 u38 38) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2518 49),Z6412,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3316 u124 124),(R Z7291 u82 82),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R (R Z7565 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z757 79),(R (R (R Z4790 u38 38) u86 86) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1983,Z5955,Z1983,Z1983⟩,⟨Z2771,(R Z6731 u82 82),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z237 65),Z3817,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1063,(R (R Z5026 u38 38) u102 102),Z1063,Z1063⟩,⟨(R u108 Z2174 108),(R (R Z6114 u24 24) u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2979,(R (R Z6946 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4156 u38 38) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R Z5390 u86 86),Z1382,Z1382⟩,⟨Z2360,Z6248,Z2360,Z2360⟩,⟨Z3220,Z7162,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4590 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R (R Z5790 u38 38) u102 102),Z1606,Z1606⟩,⟨(R u113 Z2538 113),Z6472,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,Z7342,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,Z7685,(R u65 Z62 65)⟩,⟨(R u79 Z789 79),(R (R Z4871 u38 38) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2039,Z5990,Z2039,Z2039⟩,⟨(R u63 Z2815 63),(R Z6763 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3868,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1154 u24 24),(R (R (R Z5079 u38 38) u86 86) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2217 108),(R Z6144 u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3024 63),Z7033,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z486,(R Z4266 u86 86),Z486,Z486⟩,⟨Z1404,(R (R Z5473 u38 38) u102 102),Z1404,Z1404⟩,⟨Z2387,Z6328,Z2387,Z2387⟩,⟨(R u127 Z3249 127),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,(R (R (R Z4614 u38 38) u102 102) u124 124),Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5806 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),Z6568,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3449,Z7484,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z7804,(R u65 Z118 65)⟩,⟨(R u20 Z877 20),Z4890,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2109,Z6025,Z2109,Z2109⟩,⟨Z2871,(R (R Z6802 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z335 79),Z4002,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1254,Z5173,Z1254,Z1254⟩,⟨(R u108 Z2281 108),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R Z3097 u44 44),Z7080,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4310 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R (R Z1445 u84 84) u124 124),(R (R Z5620 u38 38) u102 102),(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7256 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4672,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u100 Z1796 100),Z5823,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2635 113),Z6608,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3515,(R (R Z7510 u24 24) u88 88),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u1 Z15 1)⟩,⟨(R u79 Z744 79),Z4740,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1894 u38 38),(R Z5864 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),Z6672,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3767,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z985 20),Z4987,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2154,Z6072,Z2154,Z2154⟩,⟨(R u113 Z2952 113),Z6897,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5369 u86 86),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2342,(R Z6220 u82 82),Z2342,Z2342⟩,⟨Z3198,Z7116,Z3198,Z3198⟩⟩,⟨⟨(R u108 Z601 108),Z4498,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5730 u124 124),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2526 113),Z6420,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R (R Z7307 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,Z7611,(R u65 Z34 65)⟩,⟨(R u15 Z761 15),(R Z4798 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2001,(R Z5963 u82 82),Z2001,Z2001⟩,⟨(R Z2778 u38 38),Z6747,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R Z1074 u86 86),(R Z5034 u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2178 108),Z6119,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2986,(R (R Z6951 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨Z455,Z4168,Z455,Z455⟩,⟨Z1390,(R Z5399 u86 86),Z1390,Z1390⟩,⟨(R Z2369 u38 38),(R Z6268 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3224,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4596 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z5794 u38 38) u102 102) u124 124),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2543 49),Z6492,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R (R Z7401 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3689,Z7747,(R u65 Z68 65)⟩,⟨(R u79 Z793 79),(R (R Z4875 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5995,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),Z6770,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3879,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1174,(R (R Z5129 u38 38) u102 102),Z1174,Z1174⟩,⟨(R u108 Z2224 108),Z6156,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3057 127),(R Z7041 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z503,(R (R (R Z4280 u38 38) u86 86) u102 102),Z503,Z503⟩,⟨(R u26 (R u20 Z1408 20) 26),(R (R Z5477 u38 38) u102 102),(R u26 (R u20 Z1408 20) 26),(R u26 (R u20 Z1408 20) 26)⟩,⟨(R Z2396 u102 102),(R (R Z6352 u24 24) u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3253 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4621,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1736 u36 36),(R (R Z5810 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2594,Z6578,Z2594,Z2594⟩,⟨Z3455,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R Z7822 u104 104),(R u65 Z129 65)⟩,⟨(R u20 Z924 20),(R Z4905 u86 86),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2119,Z6032,Z2119,Z2119⟩,⟨Z2886,Z6817,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z344 79),Z4018,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1277,(R Z5316 u86 86),Z1277,Z1277⟩,⟨Z2295,(R Z6188 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4354,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1470 u30 30),Z5634,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2475 u44 44),(R (R Z6388 u24 24) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3269 63),(R Z7268 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z719,(R Z4688 u124 124),Z719,Z719⟩,⟨Z1817,(R Z5833 u124 124),Z1817,Z1817⟩,⟨(R u20 Z2660 20),Z6623,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3530,(R (R Z7527 u24 24) u88 88),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z748 79),Z4750,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1918 u102 102),(R Z5886 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),Z6700,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3787,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u20 Z992 20) u24 24),Z5004,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R u108 Z2164 108),Z6091,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2958 113),(R Z6907 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4126 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1366,(R (R (R Z5382 u38 38) u86 86) u102 102),Z1366,Z1366⟩,⟨Z2347,(R Z6227 u82 82),Z2347,Z2347⟩,⟨Z3208,Z7139,Z3208,Z3208⟩⟩,⟨⟨Z605,(R (R Z4520 u38 38) u102 102),Z605,Z605⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5737,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6438,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R (R Z7312 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,Z7646,(R u1 Z38 1)⟩,⟨(R u15 Z765 15),(R Z4836 u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2019,(R (R Z5973 u24 24) u88 88),Z2019,Z2019⟩,⟨(R Z2800 u102 102),(R Z6752 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z268,Z3854,Z268,Z268⟩,⟨Z1086,Z5042,Z1086,Z1086⟩,⟨Z2182,Z6124,Z2182,Z2182⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6957 u24 24) u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z465 26),Z4176,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1395 26),(R Z5404 u86 86),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2374 u38 38),Z6290,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3235 63),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4602 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1659,(R (R Z5798 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2547 49),(R Z6544 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R (R Z7407 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3694,Z7763,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4879,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2084,Z6000,Z2084,Z2084⟩,⟨(R u127 Z2846 127),Z6790,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3883,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R (R Z5158 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,Z6168,Z2241,Z2241⟩,⟨(R Z3068 u124 124),(R (R Z7046 u82 82) u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4292 u86 86),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u20 Z1412 20),Z5489,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2400 u102 102),(R (R Z6364 u24 24) u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3257 127),(R Z7218 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4636,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u100 Z1754 100),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2610 49),Z6587,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3462,(R (R Z7500 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3742,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z964 u84 84),Z4918,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2131,Z6040,Z2131,Z2131⟩,⟨(R (R Z2908 u88 88) u104 104),Z6825,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z366,(R Z4042 u124 124),Z366,Z366⟩,⟨(R Z1285 u90 90),(R (R (R Z5343 u38 38) u86 86) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2304,(R Z6199 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3152 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z565,(R (R Z4434 u38 38) u102 102),Z565,Z565⟩,⟨(R u94 Z1480 94),(R (R Z5674 u38 38) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2479 u44 44),(R (R Z6395 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3273 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4700,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u100 Z1854 100),(R Z5841 u124 124),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2679 100),(R Z6632 u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3539,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R (R Z7556 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z752 79),Z4763,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,Z5939,Z1923,Z1923⟩,⟨Z2755,Z6713,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),Z3810,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1038,(R (R Z5022 u38 38) u102 102),Z1038,Z1038⟩,⟨Z2170,(R Z6103 u82 82),Z2170,Z2170⟩,⟨(R u26 Z2969 26),(R Z6914 u82 82),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1375,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1375,Z1375⟩,⟨Z2352,Z6236,Z2352,Z2352⟩,⟨Z3214,(R Z7152 u104 104),Z3214,Z3214⟩⟩,⟨⟨(R u108 Z610 108),Z4538,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5748 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),Z6456,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3365,(R (R Z7318 u24 24) u88 88),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z7674,(R u1 Z42 1)⟩,⟨(R u79 Z785 79),(R Z4857 u124 124),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2027 u104 104),Z5978,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6758 u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3861,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1129,(R Z5049 u124 124),Z1129,Z1129⟩,⟨Z2204,Z6138,Z2204,Z2204⟩,⟨(R (R Z3017 u90 90) u124 124),Z6981,(R (R Z3017 u90 90) u124 124),(R (R Z3017 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z475 26),Z4188,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u20 Z1399 20),(R (R Z5413 u86 86) u124 124),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2380,Z6304,Z2380,Z2380⟩,⟨(R u63 Z3242 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z669,(R (R Z4607 u38 38) u102 102),Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5802 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),Z6556,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3436,(R Z7416 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,Z7783,(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4885,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2104,Z6019,Z2104,Z2104⟩,⟨(R u127 Z2852 127),(R (R Z6797 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3911 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1238 26),(R (R Z5162 u38 38) u102 102),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6176 u82 82),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3092 u44 44),(R Z7051 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4300 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5604,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6371 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7237 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4658,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1786 u36 36),Z5818,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2624 113),Z6596,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3508,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3758,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z969,(R Z4947 u86 86),Z969,Z969⟩,⟨Z2136,(R (R Z6048 u24 24) u88 88),Z2136,Z2136⟩,⟨(R u49 Z2920 49),(R Z6865 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z380,(R Z4058 u86 86),Z380,Z380⟩,⟨(R u26 Z1292 26),(R Z5348 u86 86),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2326,(R Z6204 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z7095,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4468,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1490,(R (R Z5717 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u49 Z2509 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),(R Z7282 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4710,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5847,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2706 49),(R Z6649 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3559,(R (R Z7537 u24 24) u88 88),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3578,(R (R Z7543 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z741 15),(R Z4732 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1891,Z5853,Z1891,Z1891⟩,⟨(R u113 Z2727 113),Z6667,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3763,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u20 Z979 20),(R (R Z4957 u38 38) u102 102),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2145,Z6067,Z2145,Z2145⟩,⟨(R u113 Z2943 113),Z6886,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4088 u38 38) u102 102),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1303 26),(R (R (R Z5364 u38 38) u86 86) u102 102),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2338,(R Z6212 u82 82),Z2338,Z2338⟩,⟨Z3177,Z7104,Z3177,Z3177⟩⟩,⟨⟨Z594,Z4490,Z594,Z594⟩,⟨(R u94 Z1542 94),(R (R Z5722 u38 38) u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2520 49),Z6416,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3317,(R Z7292 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R (R Z7566 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z758,(R Z4792 u86 86),Z758,Z758⟩,⟨Z1984,Z5959,Z1984,Z1984⟩,⟨(R Z2774 u38 38),(R (R Z6734 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3823,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5027 u38 38) u102 102) u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2175 108),(R (R Z6115 u24 24) u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u26 Z2981 26),(R (R Z6947 u24 24) u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4158,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,(R Z5394 u86 86),Z1387,Z1387⟩,⟨Z2361,Z6256,Z2361,Z2361⟩,⟨(R u94 Z3221 94),Z7169,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4592 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5791 u38 38) u102 102),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2540 113),Z6487,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,(R Z7363 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,Z7687,(R u65 Z63 65)⟩,⟨(R u79 Z790 79),(R (R Z4872 u38 38) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2040,Z5991,Z2040,Z2040⟩,⟨(R u63 Z2820 63),Z6764,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3873,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1167,(R Z5084 u86 86),Z1167,Z1167⟩,⟨(R u108 Z2218 108),Z6147,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3025 63),(R Z7037 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z492,(R Z4268 u86 86),Z492,Z492⟩,⟨(R u26 (R u20 Z1405 20) 26),(R (R Z5474 u38 38) u102 102),(R u26 (R u20 Z1405 20) 26),(R u26 (R u20 Z1405 20) 26)⟩,⟨Z2390,Z6336,Z2390,Z2390⟩,⟨(R u127 Z3250 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4616 u38 38) u102 102) u124 124),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1712,(R (R Z5807 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6571,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3451,(R (R Z7489 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3722,Z7807,(R u65 Z126 65)⟩,⟨Z917,Z4893,Z917,Z917⟩,⟨Z2110,Z6028,Z2110,Z2110⟩,⟨(R Z2881 u24 24),(R (R Z6803 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z4006,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1261,Z5175,Z1261,Z1261⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z6182 u82 82),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3124,(R (R Z7082 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z543 79),(R Z4312 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R Z5621 u38 38) u102 102),(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6379 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7261 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z715,Z4676,Z715,Z715⟩,⟨(R u100 Z1797 100),Z5824,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2636 113),Z6615,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R (R Z7511 u24 24) u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),(R (R Z4742 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1896 u38 38),(R Z5869 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z6691,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3771,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z986 20),(R Z4989 u124 124),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2155,Z6079,Z2155,Z2155⟩,⟨(R u113 Z2953 113),Z6898,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4106,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z5370 u86 86),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2343,(R Z6222 u82 82),Z2343,Z2343⟩,⟨(R Z3199 u30 30),Z7131,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z602,(R Z4506 u124 124),Z602,Z602⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5733,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2527 113),(R Z6422 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,(R (R Z7308 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R Z7617 u104 104),Z35⟩,⟨(R u15 Z762 15),(R (R Z4804 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2002,(R Z5964 u82 82),Z2002,Z2002⟩,⟨(R Z2779 u38 38),(R Z6749 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z250,Z3831,Z250,Z250⟩,⟨Z1075,Z5036,Z1075,Z1075⟩,⟨Z2179,Z6120,Z2179,Z2179⟩,⟨Z2997,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2997,Z2997⟩⟩,⟨⟨Z459,Z4170,Z459,Z459⟩,⟨Z1392,(R Z5400 u86 86),Z1392,Z1392⟩,⟨(R Z2370 u38 38),Z6272,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3232 63),(R Z7175 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4597 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 Z1644 94),(R (R Z5795 u38 38) u102 102),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2544 49),Z6535,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R (R Z7402 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3690,(R Z7753 u104 104),(R u65 Z70 65)⟩,⟨(R u79 Z794 79),Z4876,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5996,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2837 127),Z6771,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨(R Z1176 u88 88),(R (R Z5139 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2225 108),Z6159,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3061 127),(R Z7043 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4282 u86 86),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u26 (R u20 Z1409 20) 26),(R (R Z5478 u38 38) u102 102),(R u26 (R u20 Z1409 20) 26),(R u26 (R u20 Z1409 20) 26)⟩,⟨Z2397,(R (R Z6354 u24 24) u88 88),Z2397,Z2397⟩,⟨(R u127 Z3254 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4628,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1737 u38 38),(R (R Z5811 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2597 49),Z6579,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R (R Z7497 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R Z7827 u104 104),(R u65 Z130 65)⟩,⟨(R u20 Z926 20),Z4910,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2121,(R Z6034 u82 82),Z2121,Z2121⟩,⟨Z2896,Z6819,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z346 79),Z4030,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1280,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1280,Z1280⟩,⟨Z2300,(R Z6194 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3138 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4368,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1471 u30 30),Z5638,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2476 u44 44),(R (R Z6390 u24 24) u88 88),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3270 63),(R Z7271 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4692,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5835 u124 124),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u20 Z2662 20),Z6624,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3531,(R (R Z7528 u24 24) u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R (R Z7553 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u79 Z749 79),Z4757,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1919 u102 102),Z5890,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),Z6703,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z218,Z3791,Z218,Z218⟩,⟨(R (R u20 Z995 20) u24 24),Z5008,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u108 Z2165 108),Z6095,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2961,(R (R Z6910 u82 82) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z426 1),(R Z4128 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,(R (R (R Z5383 u38 38) u86 86) u102 102),Z1369,Z1369⟩,⟨Z2348,(R Z6228 u82 82),Z2348,Z2348⟩,⟨(R u94 Z3210 94),Z7144,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u108 Z606 108),Z4522,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5738,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z6444,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,Z7648,(R u1 Z39 1)⟩,⟨(R u15 Z766 15),(R (R Z4850 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2022,(R (R Z5974 u24 24) u88 88),Z2022,Z2022⟩,⟨(R Z2801 u86 86),(R Z6754 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z269 u38 38),Z3858,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1095,Z5043,Z1095,Z1095⟩,⟨Z2187,Z6132,Z2187,Z2187⟩,⟨(R (R Z3014 u90 90) u124 124),(R (R Z6958 u24 24) u88 88),(R (R Z3014 u90 90) u124 124),(R (R Z3014 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z471 26),Z4180,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 (R u20 Z1396 20) 26),(R Z5405 u86 86),(R u26 (R u20 Z1396 20) 26),(R u26 (R u20 Z1396 20) 26)⟩,⟨Z2375,Z6292,Z2375,Z2375⟩,⟨(R u63 Z3237 63),(R (R Z7195 u82 82) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4604 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5799 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z6547,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,(R (R Z7408 u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,Z7765,(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4881 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2095,Z6007,Z2095,Z2095⟩,⟨(R u127 Z2847 127),(R (R Z6793 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1181,(R (R Z5159 u38 38) u102 102),Z1181,Z1181⟩,⟨(R u108 Z2269 108),(R Z6170 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3073,(R Z7047 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R Z510 u90 90),(R Z4294 u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1413,(R (R Z5589 u38 38) u102 102),Z1413,Z1413⟩,⟨Z2401,(R (R Z6367 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z706,Z4638,Z706,Z706⟩,⟨(R Z1763 u102 102),(R (R Z5815 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2619,Z6588,Z2619,Z2619⟩,⟨Z3463,(R (R Z7502 u24 24) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3745,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z965 u84 84),(R Z4939 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2133,Z6044,Z2133,Z2133⟩,⟨(R (R Z2909 u88 88) u104 104),Z6828,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4044 u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1286 u90 90),(R Z5344 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2313,(R Z6200 u82 82),Z2313,Z2313⟩,⟨(R u127 Z3153 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z579,(R (R Z4436 u38 38) u102 102),Z579,Z579⟩,⟨(R u94 Z1481 94),(R (R Z5675 u38 38) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u108 Z2492 108),(R (R Z6396 u24 24) u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3274 63),(R Z7279 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4704 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5843,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u100 Z2685 100),(R Z6638 u104 104),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3540,(R (R Z7533 u24 24) u88 88),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,(R (R Z7562 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u79 Z753 79),(R Z4786 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,Z5943,Z1977,Z1977⟩,⟨Z2757,(R Z6714 u82 82),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z227 65),Z3811,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1045,(R (R Z5023 u38 38) u102 102),Z1045,Z1045⟩,⟨Z2171,(R Z6104 u82 82),Z2171,Z2171⟩,⟨(R u26 Z2972 26),(R (R Z6918 u24 24) u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4153 u38 38) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1376,(R (R (R Z5387 u38 38) u86 86) u102 102),Z1376,Z1376⟩,⟨Z2354,Z6242,Z2354,Z2354⟩,⟨Z3215,(R Z7154 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u108 Z611 108),(R Z4546 u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5749,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6460,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,(R (R Z7319 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3661,Z7677,(R u1 Z43 1)⟩,⟨(R u79 Z786 79),(R (R Z4868 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2028 u104 104),Z5980,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6760 u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z275,Z3863,Z275,Z275⟩,⟨Z1141,Z5051,Z1141,Z1141⟩,⟨(R Z2210 u44 44),Z6139,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3018,(R Z7020 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u26 Z476 26),(R Z4256 u86 86),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1400,(R Z5414 u86 86),Z1400,Z1400⟩,⟨Z2381,Z6311,Z2381,Z2381⟩,⟨(R u63 Z3244 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,(R (R Z4608 u38 38) u102 102),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5803 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),Z6558,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3437,Z7433,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,Z7786,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4886,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2105,Z6022,Z2105,Z2105⟩,⟨Z2855,(R (R Z6798 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z3959,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1239 26),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u108 Z2275 108),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3094 u44 44),(R Z7052 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4304 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z5606 u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6372 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3262 127),(R Z7251 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4660,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1787 u36 36),Z5819,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2632 113),Z6600,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,(R (R Z7506 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3759,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u20 Z972 20),(R Z4948 u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2141,Z6050,Z2141,Z2141⟩,⟨(R u49 Z2921 49),Z6870,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z390,(R Z4060 u86 86),Z390,Z390⟩,⟨(R u26 Z1296 26),(R (R Z5350 u86 86) u124 124),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2327,(R (R Z6206 u82 82) u104 104),Z2327,Z2327⟩,⟨(R u127 Z3164 127),Z7097,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4470,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1499,(R (R Z5718 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2510 49),Z6402,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3298 127),(R Z7287 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4714 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5848 u124 124),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2707 49),(R Z6652 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3564,(R (R Z7538 u24 24) u88 88),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R (R Z7544 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4733,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1892 u38 38),(R Z5855 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),Z6668,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3764,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z980 20),Z4980,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2146,Z6068,Z2146,Z2146⟩,⟨(R u113 Z2946 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4092,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1304 26),(R Z5365 u86 86),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2339,(R Z6218 u82 82),Z2339,Z2339⟩,⟨Z3189,Z7106,Z3189,Z3189⟩⟩,⟨⟨(R u108 Z595 108),Z4494,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2524 49),Z6418,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3318,(R (R Z7293 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7596,(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R Z4795 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1989,Z5960,Z1989,Z1989⟩,⟨(R Z2776 u38 38),Z6735,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3828,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),(R (R Z5028 u38 38) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2176 108),(R (R Z6116 u24 24) u88 88),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u26 Z2983 26),(R (R Z6949 u24 24) u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,(R Z5397 u86 86),Z1388,Z1388⟩,⟨Z2364,Z6260,Z2364,Z2364⟩,⟨(R u94 Z3222 94),Z7171,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4593 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5792 u38 38) u102 102),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2541,Z6488,Z2541,Z2541⟩,⟨Z3394,(R Z7380 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,Z7740,(R u65 Z65 65)⟩,⟨(R u79 Z791 79),(R (R Z4873 u38 38) u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2050,Z5992,Z2050,Z2050⟩,⟨(R u63 Z2821 63),(R (R Z6765 u24 24) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3874,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1168,(R (R Z5093 u38 38) u102 102),Z1168,Z1168⟩,⟨(R u108 Z2219 108),Z6148,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3030 63),(R Z7038 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z496,(R Z4270 u86 86),Z496,Z496⟩,⟨(R u26 Z1406 26),(R (R Z5475 u38 38) u102 102),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2393,Z6344,Z2393,Z2393⟩,⟨(R u127 Z3251 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4618 u38 38) u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5808 u38 38) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2575 113),Z6572,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R (R Z7491 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,Z7814,(R u65 Z127 65)⟩,⟨(R u20 Z922 20),(R Z4899 u124 124),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2115,Z6030,Z2115,Z2115⟩,⟨(R Z2883 u24 24),(R (R Z6804 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4014 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,(R Z5314 u86 86),Z1273,Z1273⟩,⟨(R u108 (R u100 Z2286 100) 108),(R Z6184 u82 82),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3125 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4334 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,(R (R Z5622 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2454,(R (R Z6380 u24 24) u88 88),Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R Z7264 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4678,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u100 Z1798 100),(R Z5826 u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2647,Z6616,Z2647,Z2647⟩,⟨Z3525,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3594,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z746 79),Z4747,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,Z5870,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6695,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3773,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u20 Z990 20),(R (R Z4993 u38 38) u102 102),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2156,Z6080,Z2156,Z2156⟩,⟨(R u113 Z2955 113),Z6899,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4116 u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R (R Z5371 u86 86) u124 124),Z1341,Z1341⟩,⟨Z2344,(R Z6223 u82 82),Z2344,Z2344⟩,⟨(R Z3200 u30 30),Z7133,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z603,Z4512,Z603,Z603⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z5734,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2528 113),Z6428,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,(R (R Z7310 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,Z7622,(R u1 Z36 1)⟩,⟨(R u15 Z763 15),Z4827,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2015,Z5968,Z2015,Z2015⟩,⟨Z2781,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z259,Z3832,Z259,Z259⟩,⟨Z1082,Z5038,Z1082,Z1082⟩,⟨Z2180,Z6122,Z2180,Z2180⟩,⟨Z3008,(R (R Z6955 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u26 Z462 26),Z4172,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1393,(R (R Z5401 u86 86) u124 124),Z1393,Z1393⟩,⟨(R Z2372 u38 38),Z6280,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3233 63),(R (R Z7181 u82 82) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4598 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1645 94),(R (R Z5796 u38 38) u102 102),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2545 49),Z6536,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3405,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3691,Z7755,(R Z87 u82 82)⟩,⟨Z810,Z4877,Z810,Z810⟩,⟨(R (R Z2056 u36 36) u38 38),Z5998,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),Z6778,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3881,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1177 u88 88),Z5144,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2229,Z6163,Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z7044 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z507,(R Z4284 u86 86),Z507,Z507⟩,⟨(R u26 Z1410 26),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2398 u102 102),(R (R Z6356 u24 24) u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3255 127),(R Z7215 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z702,Z4632,Z702,Z702⟩,⟨(R u100 Z1752 100),(R (R (R Z5812 u38 38) u102 102) u124 124),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2598 49),Z6580,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R (R Z7498 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3739,(R Z7829 u104 104),Z141⟩,⟨Z935,(R (R Z4912 u38 38) u102 102),Z935,Z935⟩,⟨Z2122,(R Z6035 u82 82),Z2122,Z2122⟩,⟨(R Z2906 u104 104),(R Z6822 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z349,Z4034,Z349,Z349⟩,⟨(R Z1282 u90 90),(R Z5323 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2301,(R Z6196 u82 82),Z2301,Z2301⟩,⟨(R u63 Z3140 63),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4422,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1478 94),Z5643,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2477 u44 44),(R (R Z6391 u24 24) u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3271 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4694,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5838,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u20 Z2665 20),Z6628,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3536,(R (R Z7529 u24 24) u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R (R Z7554 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z750 79),(R (R Z4759 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1920 u102 102),Z5922,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2750,Z6706,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,(R Z5010 u124 124),Z1023,Z1023⟩,⟨(R u108 Z2166 108),Z6096,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2965,(R Z6911 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z429,Z4140,Z429,Z429⟩,⟨Z1370,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1370,Z1370⟩,⟨Z2349,(R Z6230 u82 82),Z2349,Z2349⟩,⟨(R u94 Z3212 94),Z7146,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u108 Z607 108),Z4530,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5743,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6446,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,(R (R Z7316 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z7651,(R u1 Z40 1)⟩,⟨(R u15 Z767 15),Z4852,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2024 u104 104),(R (R Z5975 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6756 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3859,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1100 u24 24) u30 30),Z5047,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2189,Z6135,Z2189,Z2189⟩,⟨(R (R Z3015 u90 90) u124 124),Z6965,(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z472,(R Z4184 u124 124),Z472,Z472⟩,⟨(R u26 Z1397 26),(R Z5411 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2377,(R (R Z6294 u24 24) u88 88),Z2377,Z2377⟩,⟨(R u63 Z3239 63),(R Z7199 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4605 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5800 u38 38) u102 102) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6548,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3433,(R (R Z7409 u24 24) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,Z7768,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4883,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2096,Z6008,Z2096,Z2096⟩,⟨(R u127 Z2849 127),(R (R Z6794 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3886,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1235,(R (R Z5160 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6172 u82 82),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3082,(R Z7049 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R Z511 u90 90),(R Z4296 u86 86),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u20 Z1414 20),Z5600,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6368 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7224 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4648,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1765,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z6591,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R (R Z7503 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3746,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z966 u84 84),(R Z4941 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2134,(R (R Z6046 u24 24) u88 88),Z2134,Z2134⟩,⟨(R (R Z2910 u88 88) u104 104),Z6855,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z377 u24 24),Z4046,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1287,(R Z5345 u86 86),Z1287,Z1287⟩,⟨Z2318,(R Z6202 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z586,Z4440,Z586,Z586⟩,⟨(R u94 Z1482 94),(R (R Z5676 u38 38) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u108 Z2493 108),(R (R Z6398 u24 24) u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u127 Z3292 127),(R Z7280 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4706,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5844,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6642 u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3542,(R (R Z7535 u24 24) u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R (R Z7563 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z754 79),(R Z4787 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1978,Z5946,Z1978,Z1978⟩,⟨Z2762,(R (R Z6717 u24 24) u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1046,(R (R Z5024 u38 38) u102 102),Z1046,Z1046⟩,⟨Z2172,Z6106,Z2172,Z2172⟩,⟨Z2977,(R (R Z6932 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4154 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1377,(R (R (R (R Z5388 u38 38) u86 86) u102 102) u124 124),Z1377,Z1377⟩,⟨Z2355,Z6244,Z2355,Z2355⟩,⟨(R u94 Z3216 94),(R Z7157 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z612,(R Z4548 u124 124),Z612,Z612⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5751,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),Z6464,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3375,Z7331,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,Z7682,(R u1 Z44 1)⟩,⟨(R u79 Z787 79),(R (R Z4869 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2029,Z5982,Z2029,Z2029⟩,⟨Z2806,(R Z6761 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z284,Z3864,Z284,Z284⟩,⟨Z1142,(R Z5052 u124 124),Z1142,Z1142⟩,⟨(R Z2212 u44 44),Z6140,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3019 63),Z7023,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4262 u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1401,(R (R Z5415 u86 86) u124 124),Z1401,Z1401⟩,⟨Z2384,Z6319,Z2384,Z2384⟩,⟨(R u63 Z3247 63),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z676,(R (R Z4610 u38 38) u102 102),Z676,Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5804 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),Z6559,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3439,(R Z7472 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,Z7793,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4887 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2107,Z6023,Z2107,Z2107⟩,⟨Z2859,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z3978,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1242 26),(R (R Z5164 u38 38) u102 102),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3095 u44 44),(R (R Z7054 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4306 u86 86) u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1443 u90 90) u124 124),(R (R Z5617 u38 38) u102 102),(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7253 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z712,Z4664,Z712,Z712⟩,⟨(R Z1788 u36 36),Z5820,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2633 113),(R Z6604 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3512,(R (R Z7508 u24 24) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z178,Z3760,Z178,Z178⟩,⟨(R u20 Z973 20),(R Z4949 u86 86),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2142,Z6051,Z2142,Z2142⟩,⟨(R u49 Z2929 49),Z6878,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4072,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1297 26),(R Z5352 u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2329,(R (R Z6208 u82 82) u104 104),Z2329,Z2329⟩,⟨(R u127 Z3165 127),Z7098,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4478 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1529 94),(R (R Z5719 u38 38) u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2514 49),Z6404,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3299 127),(R Z7288 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4716 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1871,(R Z5850 u124 124),Z1871,Z1871⟩,⟨(R u49 Z2712 49),Z6659,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3566,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29487 ok29487)
