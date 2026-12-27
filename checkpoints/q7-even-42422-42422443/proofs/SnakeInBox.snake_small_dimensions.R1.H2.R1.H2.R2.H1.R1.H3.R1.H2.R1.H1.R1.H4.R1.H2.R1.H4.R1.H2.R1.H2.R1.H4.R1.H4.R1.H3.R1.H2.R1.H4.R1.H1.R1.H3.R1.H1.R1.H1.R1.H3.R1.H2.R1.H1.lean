import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s36963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 765688905285795852) (lf 57349)) (node (lf 1826977) (lf 107214598537270) (lf 7748524321546269409330) (lf 1826977)) (node (lf 11953940559313576148996) (lf 136352327270428) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693605) (lf 860290892316508172) (lf 7315693605) (lf 7315693605))) (node (node (lf 40133852274697) (lf 3293529) (lf 115458116829196) (lf 40133852274697)) (node (lf 837765199679471754) (lf 981902379597906006) (lf 9003074065242245660740) (lf 837765199679471754)) (node (lf 129207314800843) (lf 1117010367009701934) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957302001868) (lf 1004413778718703654) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 13892706443) (lf 131952334995523) (lf 891806189405683748) (lf 13892706443)) (node (lf 8929061900174174208146) (lf 8855256889685120040976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443482323) (lf 1117015865104793654) (lf 16443482323) (lf 16443482323)) (node (lf 16712130803) (lf 1062972120760156228) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 117660831105052) (lf 6567806593440074252326) (lf 14429642899)) (node (lf 138001394393259) (lf 8855301930079440338968) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605853) (lf 981896877275037772) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105473) (lf 7305541231908302716936) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335431) (lf 3326265) (lf 8707610877302113878028) (lf 1335431)) (node (lf 4362346521) (lf 900825489529700416) (lf 7748515319844572790844) (lf 4362346521)) (node (lf 98531217821732469624815622) (lf 112158508154908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 122605478903828) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490069641) (lf 3539297) (lf 9932406804) (lf 13490069641)) (node (lf 1351139265865924620) (lf 136354475827296) (lf 13556842570) (lf 1351139265865924620)) (node (lf 59929625468997) (lf 837768495059386420) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855513644349823500462) (lf 1004413778987139114) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715085) (lf 927831143100301328) (lf 1062947375842476068) (lf 10805715085)) (node (lf 7852171285) (lf 918813497142902800) (lf 7852171285) (lf 7852171285)) (node (lf 48934106587207) (lf 1008908579434659898) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056315) (lf 1099000917913403462) (lf 2056315) (lf 2056315))) (node (node (lf 88520954912905) (lf 864786796906020910) (lf 11140792358) (lf 88520954912905)) (node (lf 68723570860085) (lf 1117004867975086104) (lf 68723570860085) (lf 68723570860085)) (node (lf 778331) (lf 136353804157014) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 891787497707962376) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 8707664920497642422284) (lf 2483200005)) (node (lf 417827) (lf 107215269625920) (lf 12617318460) (lf 417827)) (node (lf 48933166964805) (lf 16644014108) (lf 48933166964805) (lf 48933166964805)) (node (lf 8255266891) (lf 1062972117538930708) (lf 8255266891) (lf 8255266891))) (node (node (lf 1155085) (lf 3375473) (lf 801722103438393364) (lf 1155085)) (node (lf 1581231) (lf 8264825971336519286800) (lf 129757136912476) (lf 1581231)) (node (lf 1062970472097464516) (lf 918833288352202804) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986896947) (lf 11946156082) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013756563) (lf 878297595049787416) (lf 107759119400996) (lf 12013756563)) (node (lf 3691405335) (lf 981868287690506264) (lf 3691405335) (lf 3691405335)) (node (lf 53332287348809) (lf 136352327761984) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329366077) (lf 14765514844) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 837768497676632116) (lf 8707709972986590625834) (lf 14698111123)) (node (lf 105565801365684) (lf 819750793317302300) (lf 105565801365684) (lf 105565801365684)) (node (lf 1153045214564941984) (lf 860268901815189512) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375377) (lf 8707709954294892953608) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764917767) (lf 3408207) (lf 882782498684698636) (lf 4764917767)) (node (lf 12282290311) (lf 981896882039767116) (lf 909834883848290372) (lf 12282290311)) (node (lf 13490487432) (lf 7379562416274619760686) (lf 13490487432) (lf 13490487432)) (node (lf 7315742797) (lf 778276) (lf 7315742797) (lf 7315742797))) (node (node (lf 112159649513604) (lf 3219847) (lf 120956211920916) (lf 112159649513604)) (node (lf 63225878437907) (lf 7379481334988652527632) (lf 63225878437907) (lf 63225878437907)) (node (lf 8781650092016033906830) (lf 7379562420672666271798) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1675407238955417700) (lf 12819333180) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10268876947) (lf 136352529317912) (lf 720932) (lf 10268876947)) (node (lf 4362526745) (lf 8264952076524132401176) (lf 4362526745) (lf 4362526745)) (node (lf 138003542139091) (lf 963880279742267464) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138689183988937637950) (lf 1098993765584617535) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 837769597188259894) (lf 8707809052178392956970) (lf 85837127663781805736280076)) (node (lf 17248559293) (lf 1080962874132037660) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 945860934235734024) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 990866690986934280) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548869) (lf 3457325) (lf 891789696731217932) (lf 548869)) (node (lf 1826971) (lf 918841538850160698) (lf 11946098738) (lf 1826971)) (node (lf 112713432342661) (lf 963880277192015900) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 1004411577950584844) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205143286557491204) (lf 3539291) (lf 129751768203276) (lf 9740205143286557491204)) (node (lf 8633913991695749628042) (lf 136353804738646) (lf 120959567364166) (lf 8633913991695749628042)) (node (lf 8634058124478226456770) (lf 1008901982364893230) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211023) (lf 14966636582) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 783715955024183312) (lf 990885382684229668) (lf 7600842263877932630150)) (node (lf 3557187621) (lf 7527136352371890192400) (lf 3557187621) (lf 3557187621)) (node (lf 16443400341) (lf 7379562422871689527354) (lf 16443400341) (lf 16443400341)) (node (lf 16577880279) (lf 1004413780866187334) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026202252887867526) (lf 123158389325852) (lf 97867675353126) (lf 7896026202252887867526)) (node (lf 7010609527555859234970) (lf 7600959361861928157208) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718491165) (lf 136353133068364) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657969249) (lf 630578721601978376) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3506491) (lf 93467883945996) (lf 1597579)) (node (lf 6510092321) (lf 927847087293972544) (lf 8707746011679214305340) (lf 6510092321)) (node (lf 113812943986823) (lf 981902372551442460) (lf 113812943986823) (lf 113812943986823)) (node (lf 15503777959) (lf 860290892853379092) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3260771) (lf 6272640663966070390804) (lf 5033271307)) (node (lf 11142328850567594852390) (lf 136355549569136) (lf 1062960569982320714) (lf 11142328850567594852390)) (node (lf 12249124504285601153036) (lf 8855301945472603127860) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662171752) (lf 1004418177033715754) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3422724115) (lf 981874338628845584) (lf 12616957988) (lf 3422724115)) (node (lf 64324987297813) (lf 981863891926204432) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 8265042170506912530496) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 111063493050442) (lf 8255135803) (lf 8255135803))) (node (node (lf 84122707067016) (lf 927848737299611694) (lf 134151559610406) (lf 84122707067016)) (node (lf 4362575925) (lf 1117010365533306904) (lf 4362575925) (lf 4362575925)) (node (lf 1827035) (lf 1117024663613866074) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 1062924286098178056) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 7453331359479384997900) (lf 10000343173)) (node (lf 3557072901) (lf 927851487487967304) (lf 1062952873400926268) (lf 3557072901)) (node (lf 48933166964745) (lf 8264952088618760306734) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 105014769303588) (lf 15906726091) (lf 15906726091))) (node (node (lf 1946296333) (lf 3506545) (lf 7748479269057321205780) (lf 1946296333)) (node (lf 16174817455) (lf 783705503086903312) (lf 134156257230956) (lf 16174817455)) (node (lf 8707854107422429315212) (lf 8265105214304626065460) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 122607492595762) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 878307490654584856) (lf 13288128548) (lf 1220629)) (node (lf 65424633159703) (lf 83571205439512) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346977352) (lf 8265060189303468556360) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 114852675792889672658419772) (lf 852063) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 981886983751221386) (lf 927848737702264884) (lf 882798991359115306) (lf 981886983751221386)) (node (lf 12886450356) (lf 981880382318559260) (lf 12886450356) (lf 12886450356)) (node (lf 942181) (lf 1004393985495842824) (lf 942181) (lf 942181)) (node (lf 3522833) (lf 8707745983091911983112) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 7453376395475658784780) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 112161125793868) (lf 13154189380) (lf 8486322024707295297670)) (node (lf 50033081278475) (lf 7527172397661583638574) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389533805) (lf 12818513956) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973575) (lf 3473789) (lf 990873288056700948) (lf 1140973575)) (node (lf 92487031319406406267060242) (lf 7084360451406527102992) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12470512453668972421186) (lf 864791192335286326) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1675407238955302964) (lf 1098983325056270396) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 12147957909) (lf 107214061027356) (lf 16375513124) (lf 12147957909)) (node (lf 171527438237720) (lf 7379517368183718068248) (lf 171527438237720) (lf 171527438237720)) (node (lf 138003407855819) (lf 981894678251782216) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 6980100184) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 918841538581725238) (lf 7231970451485188653106) (lf 270351)) (node (lf 565315) (lf 918834384642424860) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 990896930509520904) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 1098953083654569992) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 76971719819276) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 981891933633462330) (lf 9002956961756329164850) (lf 1564815)) (node (lf 13758931077) (lf 136352864206876) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 14966423564) (lf 1892455) (lf 1892455))) (node (node (lf 9731907719) (lf 3293533) (lf 990868890010189836) (lf 9731907719)) (node (lf 4093992973) (lf 1080983768276009050) (lf 108858631192646) (lf 4093992973)) (node (lf 8634058124478159274122) (lf 7084369478396991160372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1062972118746890278) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224988445433233416) (lf 819744752043212816) (lf 882803388063301668) (lf 1224988445433233416)) (node (lf 33538661834773) (lf 7527172381168909221904) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443285653) (lf 8265042167208377647162) (lf 16443285653) (lf 16443285653)) (node (lf 16577650871) (lf 1004418178912763974) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910025) (lf 16644595740) (lf 103365233573926) (lf 1677910025)) (node (lf 9224227823600260169882) (lf 8855337958876459368472) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839492372788972978204) (lf 8855446074954330406990) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 17249018081) (lf 6936642379230459625480) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1089541) (lf 3408193) (lf 765688909446594572) (lf 1089541)) (node (lf 12953329809) (lf 981891934036115520) (lf 891816087292264508) (lf 12953329809)) (node (lf 127007486173319) (lf 1080983764853276700) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282160193960349040712) (lf 12819005460) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476770955) (lf 3211625) (lf 93468420816916) (lf 11476770955)) (node (lf 11745452175) (lf 16644595836) (lf 14093713490) (lf 11745452175)) (node (lf 112713566560397) (lf 8265042163909842763828) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 105014769811498) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570453523) (lf 1080953530431176720) (lf 1062952873400696868) (lf 5570453523)) (node (lf 134702859460757) (lf 136349106536464) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164807) (lf 7896125303430559924288) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 1099000918181838922) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378259) (lf 1008901984982138926) (lf 6936777505910978658346) (lf 1946378259)) (node (lf 8389140541) (lf 981868289972715544) (lf 8389140541) (lf 8389140541)) (node (lf 70925010313305) (lf 1080987064193646688) (lf 70925010313305) (lf 70925010313305)) (node (lf 3490055) (lf 93467615510536) (lf 3490055) (lf 3490055)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 8117414146134136815628) (lf 13221666949)) (node (lf 30239724199943) (lf 1080973869248479267) (lf 7453376426261984362564) (lf 30239724199943)) (node (lf 57729259970569) (lf 1116992774823395374) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846250155) (lf 107764957872164) (lf 16846250155) (lf 16846250155))) (node (node (lf 5167620109) (lf 3195253) (lf 882786896731209748) (lf 5167620109)) (node (lf 1974417) (lf 918813493921284112) (lf 1974417) (lf 1974417)) (node (lf 43435743043599) (lf 1117012566435643444) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 1062972119552196658) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465157) (lf 918841536568459288) (lf 1062958370958917668) (lf 29139004465157)) (node (lf 135801968320663) (lf 8264925054926368129048) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 8265069196502723313736) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 15839518828) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129505521685) (lf 1008905283517022260) (lf 8707755008982864412714) (lf 51129505521685)) (node (lf 516143) (lf 819754091852234780) (lf 516143) (lf 516143)) (node (lf 876579) (lf 882810539452432392) (lf 876579) (lf 876579)) (node (lf 3277077) (lf 9002902895471056437256) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 8707754992490189996044) (lf 13355835527)) (node (lf 3959808043) (lf 981897981551394894) (lf 8707809066472044118084) (lf 3959808043)) (node (lf 99740291233316286277107722) (lf 1117002670428192814) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623630630988) (lf 12818645028) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3154239495) (lf 3383707) (lf 882796790993436708) (lf 3154239495)) (node (lf 102816485367955) (lf 8043591143241168617488) (lf 102816485367955) (lf 102816485367955)) (node (lf 14698602707) (lf 900819989354315830) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 13154902084) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691192343) (lf 107214597963804) (lf 120952453791780) (lf 3691192343)) (node (lf 33539064487979) (lf 819738703387082776) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029609626) (lf 1117024662405906504) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 129755190755432) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 981884785264377910) (lf 8707709977384637136946) (lf 188431)) (node (lf 1614019) (lf 900822184887795740) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 1099000913752653832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 6567707499954620760076) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 1098955282677268492) (lf 1335429)) (node (lf 2214830097) (lf 1080971125435793466) (lf 1062947375842918450) (lf 2214830097)) (node (lf 47834057990151) (lf 981896874993221660) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 1062954524816015372) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268778629) (lf 3440993) (lf 765693303332306964) (lf 10268778629)) (node (lf 7315365925) (lf 119859854671962) (lf 1098987168515031110) (lf 7315365925)) (node (lf 42336231399437) (lf 1116992775226048564) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 1004410480452206634) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956877) (lf 864780748316999696) (lf 945853783786012708) (lf 9731956877)) (node (lf 4094074917) (lf 900799098633388048) (lf 4094074917) (lf 4094074917)) (node (lf 134154513055892) (lf 1117010367815008314) (lf 134154513055892) (lf 134154513055892)) (node (lf 140754200477940) (lf 108864469794886) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 2214797321) (lf 819750800632234030) (lf 882796792335859750) (lf 2214797321)) (node (lf 35738222026781) (lf 7896125281440327368728) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305037) (lf 1117012568717344854) (lf 15101305037) (lf 15101305037)) (node (lf 17248821441) (lf 8117233999950018412552) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 7305712370893166362636) (lf 4630585349)) (node (lf 1335331) (lf 1080971125838446656) (lf 8707773033276978577468) (lf 1335331)) (node (lf 8486430125394151096454) (lf 136354475016220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 122605479329812) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3178861) (lf 7231925398996240449556) (lf 11476885643)) (node (lf 96218744414351) (lf 7379382255796850196496) (lf 852056) (lf 96218744414351)) (node (lf 130306960629957) (lf 8043699249423435006004) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986913395) (lf 1004410480989077554) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 89619862355984) (lf 13153894436) (lf 12013707411)) (node (lf 1098981675319574676) (lf 864774695634042904) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 999917328870719638) (lf 1117005970171084864) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727732084829) (lf 720959) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6107127827) (lf 136351120121902) (lf 103365502009386) (lf 6107127827)) (node (lf 68723570810909) (lf 1117024659184680984) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450662432) (lf 122609640030271) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3293449) (lf 7231970428395444469768) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3342667) (lf 7305793435686459179020) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 136352865214536) (lf 111063828348996) (lf 10847144912192639614982)) (node (lf 110514207752328) (lf 8264979110216524578862) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129722712141) (lf 111063492804644) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 79174300680324) (lf 3252619) (lf 111060607123476) (lf 79174300680324)) (node (lf 32439284441139) (lf 136349105750032) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998051014) (lf 1008905280899776564) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 1004410481660166204) (lf 16309182643) (lf 16309182643))) (node (node (lf 10182836929063844724740) (lf 981891931351760920) (lf 111056580591652) (lf 10182836929063844724740)) (node (lf 1107989974220062870) (lf 7084360455804573614104) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104575551798932480008470554) (lf 8043744296414825070664) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1007727) (lf 115461539430482) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 98964368424995) (lf 120957688315946) (lf 51131384569869)) (node (lf 1564847) (lf 918833285130780700) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 909832137216704520) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 9127657480) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3473751) (lf 909804096448970764) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 1080977173353726030) (lf 1098986069003272260) (lf 102816082649227)) (node (lf 113813212455051) (lf 1117004869451481134) (lf 113813212455051) (lf 113813212455051)) (node (lf 131957302051044) (lf 134155384815652) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9731956871) (lf 89619861889040) (lf 1062940778772611108) (lf 9731956871)) (node (lf 133603213598867) (lf 810727106085814288) (lf 133603213598867) (lf 133603213598867)) (node (lf 14698569875) (lf 1117005969499996214) (lf 14698569875) (lf 14698569875)) (node (lf 1117027414004498612) (lf 122608700555332) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10268893319) (lf 107215269134364) (lf 1098999263142838308) (lf 10268893319)) (node (lf 103916399648939) (lf 7379562404179991855128) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057755) (lf 8265105227498765598796) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 630578717038575624) (lf 2023615) (lf 2023615))) (node (node (lf 1319067) (lf 1080971125167358006) (lf 7748515314347014651954) (lf 1319067)) (node (lf 1613893) (lf 102262903357468) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1004393985764278284) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 81373255860236) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 801717702841630732) (lf 90117)) (node (lf 1269911) (lf 864793393975787578) (lf 891810588660383794) (lf 1269911)) (node (lf 11953940561512599404548) (lf 105561438289948) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564549) (lf 882810539720867852) (lf 7852564549) (lf 7852564549))) (node (node (lf 9739988966106397196292) (lf 3359067) (lf 9395961868) (lf 9739988966106397196292)) (node (lf 1053944579064422562) (lf 1008923977362178134) (lf 8707773038774536716358) (lf 1053944579064422562)) (node (lf 120410416439435) (lf 8265123225404600696878) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 11140587558) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 878285499884830736) (lf 11408850980) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 1116992772810129424) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832787605) (lf 1008906380411404342) (lf 14832787605) (lf 14832787605)) (node (lf 16712130791) (lf 1098986074036666436) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 119857706909724) (lf 6936741474914936373286) (lf 12282159239)) (node (lf 138001394393243) (lf 1116998270905221144) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725987057741) (lf 1117015866581188684) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067569) (lf 76974940848136) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597575) (lf 3359035) (lf 6936741460621285212172) (lf 1597575)) (node (lf 6509830169) (lf 900827140743299136) (lf 882808886963765308) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 981897974504865820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 1004396185324437524) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490135177) (lf 3162467) (lf 945837291111481364) (lf 13490135177)) (node (lf 1351139265865875468) (lf 123156242071648) (lf 129755928952906) (lf 1351139265865875468)) (node (lf 51132458639373) (lf 7379562419573154644020) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 12819185706) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 927848735286345744) (lf 1098976173398310948) (lf 10805715081)) (node (lf 33538661720085) (lf 8043708236831480463376) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426915254355) (lf 1117024661466382394) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615707) (lf 13557555274) (lf 8389615707) (lf 8389615707))) (node (node (lf 720660063086346376) (lf 878307492130979886) (lf 120957419880486) (lf 720660063086346376)) (node (lf 4094124061) (lf 918817895189413912) (lf 4094124061) (lf 4094124061)) (node (lf 778327) (lf 8855446081551400173658) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 9127100424) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 9002812825677532119052) (lf 4630683653)) (node (lf 1368227) (lf 918844286085726280) (lf 129754989428796) (lf 1368227)) (node (lf 57729259987013) (lf 7084360467899201519662) (lf 57729259987013) (lf 57729259987013)) (node (lf 7181262891) (lf 1098983322371915796) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559947) (lf 3408241) (lf 8707664924895688933396) (lf 15944059559947)) (node (lf 1433745) (lf 8855121781696298680336) (lf 134155183489116) (lf 1433745)) (node (lf 990904631520952460) (lf 8265069185507607035956) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8255332403) (lf 945860937054306354) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161240211) (lf 878300893584719896) (lf 1062957271447273508) (lf 14161240211)) (node (lf 3691307031) (lf 1008889885857382424) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348761) (lf 7600977402648716738632) (lf 53332287348761) (lf 53332287348761)) (node (lf 68727329235005) (lf 14764728412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627467) (lf 878307492533633076) (lf 7305793452179133595690) (lf 12550627467)) (node (lf 105565801365684) (lf 837765192095219740) (lf 105565801365684) (lf 105565801365684)) (node (lf 140752589668512) (lf 1004384089891045384) (lf 140752589668512) (lf 140752589668512)) (node (lf 3408145) (lf 7305793433487435923464) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 8117450174931155845132) (lf 4765048839)) (node (lf 15503646887) (lf 1008918479804039244) (lf 115461874925636) (lf 15503646887)) (node (lf 1663051) (lf 8265006131814288850990) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 1826852) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 112159850864772) (lf 3375485) (lf 9932963860) (lf 112159850864772)) (node (lf 92484965266054652776169490) (lf 7527055287578597376016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728595) (lf 7527136373262611120182) (lf 1728595) (lf 1728595)) (node (lf 1675407238955417652) (lf 12617244732) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 12147925139) (lf 89620399226904) (lf 14764703780) (lf 12147925139)) (node (lf 4362510361) (lf 8855247886883911794712) (lf 4362510361) (lf 4362510361)) (node (lf 121510733439131) (lf 8265123239698251857992) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 1098993770618060882) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663780156267462668) (lf 864791194952532022) (lf 9002956957358282653738) (lf 85837127663780156267462668)) (node (lf 17248559265) (lf 136351521865756) (lf 17248559265) (lf 17248559265)) (node (lf 1892547) (lf 1004418174752014344) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 74773770731528) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 909804095509135372) (lf 155655)) (node (lf 1237135) (lf 927843788759089210) (lf 120958225186866) (lf 1237135)) (node (lf 15369576645) (lf 981894675969933340) (lf 15369576645) (lf 15369576645)) (node (lf 15906676933) (lf 909832137485139980) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205143287027277830) (lf 3178845) (lf 134149814779916) (lf 9740205143287027277830)) (node (lf 4093992997) (lf 117660831416406) (lf 13288407110) (lf 4093992997)) (node (lf 8043708269824413548682) (lf 1117024660661076014) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 1004418176765280294) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 878297594512916496) (lf 93465468026916) (lf 1187857)) (node (lf 3557187605) (lf 8265006115321614434320) (lf 3557187605) (lf 3557187605)) (node (lf 16443482309) (lf 7527136375461634375738) (lf 16443482309) (lf 16443482309)) (node (lf 16577880247) (lf 13288333382) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 131952334995484) (lf 8117369124431514189862) (lf 1253401)) (node (lf 9224227824150620029098) (lf 7896107267041817853976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839492374438441861196) (lf 1117010369157185614) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8657969217) (lf 8707493781512778776584) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335443) (lf 3522875) (lf 7748398199865981878284) (lf 1335443)) (node (lf 10805780625) (lf 927848738507571264) (lf 7453376421863937851452) (lf 10805780625)) (node (lf 127008023060679) (lf 1008923970718318620) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720617126) (lf 1004406080929234964) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5033517067) (lf 3309923) (lf 7231871355800711905300) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 131952335093872) (lf 8707854105766852788298) (lf 11142328850567594852366)) (node (lf 100344827939107644646129676) (lf 1116998272784269364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1657395039200723052) (lf 105014769680426) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570207763) (lf 981891930814890000) (lf 103359999082532) (lf 5570207763)) (node (lf 103915996995733) (lf 1117015862554656784) (lf 103915996995733) (lf 103915996995733)) (node (lf 47834326425623) (lf 8855337980866691924032) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315739) (lf 1062960575552520266) (lf 16846315739) (lf 16846315739))) (node (node (lf 87971199107208) (lf 963877534318641198) (lf 945847187119161382) (lf 87971199107208)) (node (lf 35738221977629) (lf 8265123213309972791320) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827031) (lf 1080983765658763354) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 1098953083654012936) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 103363488743436) (lf 13221568645)) (node (lf 6778429477) (lf 963880284506996808) (lf 990895279094595644) (lf 6778429477)) (node (lf 57729259986953) (lf 1116991675311751214) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 105015306240036) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143965709) (lf 3539313) (lf 846758099712180244) (lf 42333143965709)) (node (lf 16174669969) (lf 810727101253779472) (lf 134148204068952) (lf 16174669969)) (node (lf 1062970472097415308) (lf 963869284625989684) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16846332147) (lf 1004423675128807474) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944596496403) (lf 900803493189935128) (lf 945864778902454308) (lf 15944596496403)) (node (lf 100617327796375) (lf 6641611576436974796824) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438467608) (lf 8855355999663247949896) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 114852675792889672658288700) (lf 1826920) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069845) (lf 963877534721294388) (lf 882798992432857130) (lf 51129237069845)) (node (lf 532543) (lf 1008901980485435420) (lf 532543) (lf 532543)) (node (lf 876647) (lf 860280996443275272) (lf 876647) (lf 876647)) (node (lf 3391763) (lf 108860778528776) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208302727) (lf 3195219) (lf 108861046964236) (lf 11208302727)) (node (lf 1368201) (lf 112163273277516) (lf 129755526299716) (lf 1368201)) (node (lf 99740291233317385855918146) (lf 7600959373956556062766) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584194637) (lf 14965997604) (lf 7584194637) (lf 7584194637))) (node (node (lf 3154255887) (lf 3506557) (lf 765703198936973348) (lf 3154255887)) (node (lf 102816619602099) (lf 7379508356586416799760) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470404365078690807826) (lf 7600959378354602573878) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712114419) (lf 891820491177246788) (lf 16712114419) (lf 16712114419))) (node (node (lf 12147925125) (lf 98966985670684) (lf 115454627168292) (lf 12147925125)) (node (lf 171528109342744) (lf 7527091320773662916632) (lf 171528109342744) (lf 171528109342744)) (node (lf 9224371956933029675210) (lf 8855446071655795523656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 134153237332056) (lf 2105535) (lf 2105535))) (node (node (lf 778273) (lf 927848737836482614) (lf 103366038880306) (lf 778273)) (node (lf 581699) (lf 1080963973643681820) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 105012488110088) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 666609713080860684) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3522863) (lf 990868890009763852) (lf 1106053)) (node (lf 8191210140627507527822) (lf 1008908582051905594) (lf 990889780731117618) (lf 8191210140627507527822)) (node (lf 8412634141899923931268) (lf 109959484866588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 945860934504169484) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268778631) (lf 3318163) (lf 1062926485121859596) (lf 10268778631)) (node (lf 7315365931) (lf 1080983770423492698) (lf 1062958370959065158) (lf 7315365931)) (node (lf 1679437) (lf 7379517383576880857140) (lf 1679437) (lf 1679437)) (node (lf 16175194343) (lf 1099000915765919782) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971784716) (lf 878301992559493136) (lf 891810587452260388) (lf 1224996691971784716)) (node (lf 29140480991253) (lf 8265042144118633463824) (lf 29140480991253) (lf 29140480991253)) (node (lf 134155184259268) (lf 8855337977568157040698) (lf 134155184259268) (lf 134155184259268)) (node (lf 9150697582724241866934) (lf 108864469663814) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1677893641) (lf 10939760668) (lf 8117414160427787976742) (lf 1677893641)) (node (lf 1548349) (lf 1117002668951797784) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 1117015866715406414) (lf 15101305051) (lf 15101305051)) (node (lf 17249018049) (lf 7231790284410349322248) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 872488965) (lf 3473729) (lf 9002776796880513089548) (lf 872488965)) (node (lf 15100813457) (lf 1008911880586788928) (lf 9002902924058358759484) (lf 15100813457)) (node (lf 127008023044231) (lf 136354072313884) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621353597059760200) (lf 9932890132) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13624254603) (lf 3260777) (lf 765693306419363860) (lf 13624254603)) (node (lf 16040452267) (lf 684626310076760080) (lf 129756465823826) (lf 16040452267)) (node (lf 130306960629963) (lf 8855337974269622157364) (lf 130306960629963) (lf 130306960629963)) (node (lf 17248952557) (lf 1098983323848310826) (lf 17248952557) (lf 17248952557))) (node (node (lf 82814444134824463330082835) (lf 1080971122617221136) (lf 1098981670956531748) (lf 82814444134824463330082835)) (node (lf 103366241173652) (lf 783709901133414424) (lf 103366241173652) (lf 103366241173652)) (node (lf 118211661586583) (lf 8043699256020504772672) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 14094426194) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 1008913530592428078) (lf 9002812842170206535722) (lf 3959660571)) (node (lf 68723839311901) (lf 8855446045267516456984) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555800609) (lf 136354475245664) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178761) (lf 8707628889501600137224) (lf 3178761) (lf 3178761)))) (node (node (node (lf 882786900221427845) (lf 3244363) (lf 846753702739410956) (lf 882786900221427845)) (node (lf 56628540203047) (lf 1080973872671359048) (lf 108864805060676) (lf 56628540203047)) (node (lf 57730333745161) (lf 819750798014988334) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772246187) (lf 122608700391460) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000833945388945089052676) (lf 3277173) (lf 882786897804951572) (lf 81000833945388945089052676)) (node (lf 16174817425) (lf 963849490866077712) (lf 16174817425) (lf 16174817425)) (node (lf 12322920488879339945998) (lf 981883683135504436) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 1098983324385181746) (lf 16577880243) (lf 16577880243))) (node (node (lf 83417800140907063963435012) (lf 927848735823216664) (lf 1098987168514752548) (lf 83417800140907063963435012)) (node (lf 855784546461073558) (lf 8855220865286147522584) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 51133398278219) (lf 8855365006862502707272) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 16376127604) (lf 1056891) (lf 1056891))) (node (node (lf 33537050976269) (lf 1008913530995081268) (lf 9002902914162754109482) (lf 33537050976269)) (node (lf 1581247) (lf 837768490630152220) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 1004410478170505224) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 909801897425715208) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 9002902897670079692812) (lf 11208417415)) (node (lf 7181033515) (lf 1008919577168183374) (lf 990899676335767620) (lf 7181033515)) (node (lf 99740291233317385788735498) (lf 900815591307804718) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057873101) (lf 129755190755364) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5301723143) (lf 3408255) (lf 909818389160312868) (lf 5301723143)) (node (lf 133603213615283) (lf 8264952072126085890064) (lf 133603213615283) (lf 133603213615283)) (node (lf 16309215443) (lf 7896125297933001785398) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205941) (lf 13154115652) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838675991) (lf 102265520603164) (lf 6980042788) (lf 5838675991)) (node (lf 94902964506261946789871642) (lf 7084387477402337886232) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9224371956382669815962) (lf 1080973870054113352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 134153237332072) (lf 2056383) (lf 2056383))) (node (node (lf 516111) (lf 981891933365026870) (lf 9002857882564526833714) (lf 516111)) (node (lf 1630403) (lf 918836583665713180) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 860268902083624972) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 7231790286609372577804) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 6272640659568023879692) (lf 1597573)) (node (lf 4362346525) (lf 136352529596474) (lf 7305793462074738245692) (lf 4362346525)) (node (lf 98531217821735768226848834) (lf 1008918473160097820) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7986798663) (lf 1098983321835044876) (lf 7986798663) (lf 7986798663))) (node (node (lf 13490004101) (lf 3473761) (lf 801722100888141844) (lf 13490004101)) (node (lf 7315169293) (lf 1080987066810892384) (lf 115462277578826) (lf 7315169293)) (node (lf 59929625469003) (lf 819754096549871668) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 891817740988891178) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956873) (lf 878307490117713936) (lf 97862440861732) (lf 9731956873)) (node (lf 7852236853) (lf 8043699229632225706000) (lf 7852236853) (lf 7852236853)) (node (lf 1098999269451923604) (lf 8265123232001670463546) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712122612) (lf 1062958376529264710) (lf 16712122612) (lf 16712122612))) (node (node (lf 5972893705) (lf 878301994572759086) (lf 8707745999584586399782) (lf 5972893705)) (node (lf 68723839311931) (lf 8043699234030272217112) (lf 68723839311931) (lf 68723839311931)) (node (lf 123160135155916) (lf 981902374833176662) (lf 123160135155916) (lf 123160135155916)) (node (lf 1157561459784024256) (lf 765686706262540296) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 97865930522636) (lf 1409392645)) (node (lf 303139) (lf 136352328081472) (lf 115461338054716) (lf 303139)) (node (lf 8486466154191170060422) (lf 123153624596508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 990896931314827284) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624369291) (lf 3195245) (lf 7305712375291212873748) (lf 13624369291)) (node (lf 131403384971431) (lf 7526956208386795044880) (lf 15838576728) (lf 131403384971431)) (node (lf 121509793800333) (lf 8265060178308352278580) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679251) (lf 891817741525762098) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161191059) (lf 107212048400400) (lf 945863679390810148) (lf 14161191059)) (node (lf 134153036538004) (lf 900803493189877784) (lf 134153036538004) (lf 134153036538004)) (node (lf 1108007568553951382) (lf 1117010368217661504) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889558125) (lf 1564760) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3959644171) (lf 95668451377198) (lf 846770194340085802) (lf 3959644171)) (node (lf 8389107741) (lf 1080947481775046680) (lf 8389107741) (lf 8389107741)) (node (lf 140752589668572) (lf 14965997631) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326217) (lf 103363220307976) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 7453367388276404027404) (lf 2617319431)) (node (lf 12282355879) (lf 109964250021960) (lf 7748542345840383574084) (lf 12282355879)) (node (lf 110514207752328) (lf 8855274920576303972398) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584194667) (lf 122609103093796) (lf 7584194667) (lf 7584194667))) (node (node (lf 918813498284261508) (lf 3277175) (lf 8707773011286746021908) (lf 918813498284261508)) (node (lf 30240126951443) (lf 79173158928400) (lf 30240126951443) (lf 30240126951443)) (node (lf 999912930287337614) (lf 1117024661063729204) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 891816085010505788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182836931262867980292) (lf 1008913529116033048) (lf 111057654333476) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 7379508360984463310872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 8265105225299742343240) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007679) (lf 122609640079442) (lf 1007679) (lf 1007679))) (node (node (lf 85835946946058649289785356) (lf 98966986260532) (lf 11409358890) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 927840484519739420) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 12818907144) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 129751499767816) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3178841) (lf 8117477196528920117260) (lf 1122313)) (node (lf 129205167055019) (lf 136353267867726) (lf 8707854102468317904964) (lf 129205167055019)) (node (lf 129207314784459) (lf 8265069182209072152622) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080994218402152652) (lf 1004400584578973734) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11745239183) (lf 10939293724) (lf 801734195516096548) (lf 11745239183)) (node (lf 6863008549520194945170) (lf 7379517363785671557136) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16309182611) (lf 1117010367546572854) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 1004423676336767044) (lf 2023543) (lf 2023543))) (node (node (lf 12282175639) (lf 109964249595932) (lf 129749620686884) (lf 12282175639)) (node (lf 103916399648923) (lf 7527136356769936703512) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555816989) (lf 1117010369022967884) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958111) (lf 6272523563778688778248) (lf 1958111) (lf 1958111))) (node (node (lf 1319063) (lf 136351656992822) (lf 882803389405626418) (lf 1319063)) (node (lf 11953940561512800755778) (lf 900825483422728220) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7047258149) (lf 860280996711710732) (lf 7047258149) (lf 7047258149)) (node (lf 3162407) (lf 666609716570521612) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 846753699786424332) (lf 155653)) (node (lf 1269903) (lf 878307492936286266) (lf 9002902918560800620594) (lf 1269903)) (node (lf 13758963909) (lf 918844280247222300) (lf 13758963909) (lf 13758963909)) (node (lf 7852564517) (lf 1004410478438940684) (lf 7852564517) (lf 7852564517))) (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 120955675049996) (lf 79791760533807327459983364)) (node (lf 1053937981793255562) (lf 1080981571400237142) (lf 115462009143366) (lf 1053937981793255562)) (node (lf 129206509461643) (lf 8855446057362144362542) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211051) (lf 12819152934) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706439) (lf 89619861569552) (lf 945849385739436068) (lf 13892706439)) (node (lf 1482805) (lf 819734305340571664) (lf 1482805) (lf 1482805)) (node (lf 16443400389) (lf 1117024661197946934) (lf 16443400389) (lf 16443400389)) (node (lf 16712130775) (lf 1099000917779185732) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 119859854393372) (lf 8707628905994274553894) (lf 14429642887)) (node (lf 102816351084699) (lf 864774699660869656) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555702301) (lf 1008918475039309900) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067553) (lf 630578720528236552) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1204363) (lf 3391803) (lf 7231889365801174908940) (lf 1204363)) (node (lf 4362346513) (lf 918839888039215168) (lf 8117450201319434911804) (lf 4362346513)) (node (lf 118211393167559) (lf 1008919572671741980) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 860285395295158292) (lf 16577781959) (lf 16577781959))) (node (node (lf 7379382255801213173892) (lf 3195235) (lf 81369766330388) (lf 7379382255801213173892)) (node (lf 1433647) (lf 123158389555296) (lf 134153975529546) (lf 1433647)) (node (lf 59928551661581) (lf 7527136372163099492404) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946281) (lf 11409285162) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 720655664502898824) (lf 963859940119330832) (lf 882808885621522468) (lf 720655664502898824)) (node (lf 64325524299813) (lf 1117010364996435984) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106587159) (lf 136351925108794) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615675) (lf 13556768842) (lf 8389615675) (lf 8389615675))) (node (node (lf 720660063086346376) (lf 900827139535339566) (lf 11140923430) (lf 720660063086346376)) (node (lf 8389107771) (lf 8855364980474223640600) (lf 8389107771) (lf 8389107771)) (node (lf 778319) (lf 1117015867520712794) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 74772696563720) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 7231970430594467725324) (lf 4630814725)) (node (lf 1400995) (lf 918844288233209928) (lf 134153036005436) (lf 1400995)) (node (lf 40136939708425) (lf 7379508373079091216430) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 1099000914557960212) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143932939) (lf 3457393) (lf 7305757411287486660628) (lf 42333143932939)) (node (lf 1974447) (lf 1116976280135467024) (lf 15838576744) (lf 1974447)) (node (lf 1062962225558880396) (lf 1117005969365778484) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7718199347) (lf 1004418177570586674) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 819738699561877528) (lf 1098986069003108388) (lf 14161436819)) (node (lf 30239992635415) (lf 1080947480969052184) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106505241) (lf 7896125307828606435400) (lf 48934106505241) (lf 48934106505241)) (node (lf 68726792364093) (lf 14967079004) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111115) (lf 900827139937992756) (lf 107763548586026) (lf 14698111115)) (node (lf 12886450362) (lf 900815587817930780) (lf 12886450362) (lf 12886450362)) (node (lf 843877) (lf 105012487553032) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 107761266884616) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79187223900077411688054791) (lf 3490127) (lf 882782499758440460) (lf 79187223900077411688054791)) (node (lf 15503515783) (lf 1080976071694614604) (lf 13154058308) (lf 15503515783)) (node (lf 50033081294923) (lf 1116998272381616174) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584194661) (lf 115461539381284) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171471) (lf 3391869) (lf 129752305074196) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 8264925050528321617936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618214931) (lf 8855301946572114755638) (lf 50033618214931) (lf 50033618214931)) (node (lf 1675403390463279156) (lf 1004418178241675324) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 99516071190661) (lf 107212585271320) (lf 852004) (lf 99516071190661)) (node (lf 1405158271735988248) (lf 1116991673835356184) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 138003542139083) (lf 8855419050058031251528) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 1099000918718709842) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736230924) (lf 878307492667850806) (lf 1062942977796276266) (lf 85837127663781805736230924)) (node (lf 1153027620231151776) (lf 98964368424988) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892515) (lf 105012487979016) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 1062924286098604040) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3408175) (lf 9395535884) (lf 155659)) (node (lf 1564823) (lf 963877535123947578) (lf 11946229810) (lf 1564823)) (node (lf 13490495621) (lf 1008916274136809500) (lf 13490495621) (lf 13490495621)) (node (lf 16443547845) (lf 12818939916) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205143287027277828) (lf 3244381) (lf 8707809035685718540300) (lf 9740205143287027277828)) (node (lf 2885984269) (lf 1008926174237950042) (lf 129755660517446) (lf 2885984269)) (node (lf 8634004080183119200394) (lf 136351119802414) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960495) (lf 122606687289382) (lf 7449960495) (lf 7449960495))) (node (node (lf 10035172900632860393480) (lf 810737552788455440) (lf 1098971775351734308) (lf 10035172900632860393480)) (node (lf 7852171315) (lf 1116998270368350224) (lf 7852171315) (lf 7852171315)) (node (lf 14832672917) (lf 1116998273186922554) (lf 14832672917) (lf 14832672917)) (node (lf 16577781975) (lf 14966898758) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 131954482479132) (lf 7231970444888118886438) (lf 13745439023113)) (node (lf 9224227824150620029082) (lf 8043681219631762702360) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839366271999406604316) (lf 8265123242996786741326) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8657838145) (lf 9002641686692668473352) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597587) (lf 3350935) (lf 765688908372852748) (lf 1597587)) (node (lf 12953329817) (lf 963877535526600768) (lf 108864268189756) (lf 12953329817)) (node (lf 118210990497927) (lf 136353803845660) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 1004410478975811604) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9597722763) (lf 3342691) (lf 6567806583544469602324) (lf 9597722763)) (node (lf 11142328850567594819598) (lf 131954482577520) (lf 14093582418) (lf 11142328850567594819598)) (node (lf 12249124504285601103884) (lf 864790092823658548) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657395039200723048) (lf 122606955724842) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422773267) (lf 1008895936393117712) (lf 990895278289027108) (lf 3422773267)) (node (lf 134702859460787) (lf 1008885489690476560) (lf 134702859460787) (lf 134702859460787)) (node (lf 65426781003799) (lf 1117002671636152384) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846315707) (lf 1062972121162809418) (lf 16846315707) (lf 16846315707))) (node (node (lf 87971199090824) (lf 981880387217866798) (lf 91266445148198) (lf 87971199090824)) (node (lf 68723839311925) (lf 8855419023669752184856) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827023) (lf 136354072592474) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 91268592222216) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 7748479264659274694668) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 981894683016511560) (lf 9003002003250161090620) (lf 10773348927598900822020)) (node (lf 57730333745221) (lf 810743598760230958) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 122607492284452) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167521805) (lf 3424627) (lf 7453367392674450538516) (lf 5167521805)) (node (lf 1581201) (lf 864770297587531792) (lf 1099008059235991656) (lf 1581201)) (node (lf 1695823) (lf 8265123228703135580212) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 105015306682418) (lf 16443662547) (lf 16443662547))) (node (node (lf 29139004465171) (lf 900827138058944536) (lf 108857557303332) (lf 29139004465171)) (node (lf 135801968418983) (lf 7084333434206809341976) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549287205854838808) (lf 1117004871196311624) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 114852675792889672121417788) (lf 15839256684) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537051025421) (lf 981883685752750132) (lf 8707746001783609655338) (lf 33537051025421)) (node (lf 516155) (lf 1080959575597105180) (lf 516155) (lf 516155)) (node (lf 942183) (lf 860285394489851912) (lf 942183) (lf 942183)) (node (lf 3522835) (lf 891787498916200456) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13355786375) (lf 3227987) (lf 7748524300655548481548) (lf 13355786375)) (node (lf 1360008) (lf 963883583041880142) (lf 134153572876356) (lf 1360008)) (node (lf 99739700883462732043010058) (lf 8265042160611307880494) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8389501029) (lf 120959097602084) (lf 8389501029) (lf 8389501029))) (node (node (lf 5301739535) (lf 3539325) (lf 801731996492808228) (lf 5301739535)) (node (lf 100617462112403) (lf 7527082309176361648144) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512451469747699730) (lf 8855337975369133785142) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905641320629) (lf 1004411581708681284) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 810731505810817156) (lf 107214463729692) (lf 1062964968028782628) (lf 810731505810817156)) (node (lf 171528109326360) (lf 8855256894083166552088) (lf 171528109326360) (lf 171528109326360)) (node (lf 8191345281055680184474) (lf 1117015866312753224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 134155384815704) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 963870386754863158) (lf 846774592386596914) (lf 221199)) (node (lf 614467) (lf 136351656099868) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 1062954524547579912) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 6124985642184786214924) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 76972793561100) (lf 1138821)) (node (lf 1318945) (lf 1008913531397734458) (lf 97863514914866) (lf 1318945)) (node (lf 1630279) (lf 927853678659469340) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 105012756545548) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004103) (lf 3375457) (lf 8707854071681992327180) (lf 13490004103)) (node (lf 7315218445) (lf 136354073174106) (lf 1098987168514900038) (lf 7315218445)) (node (lf 51132458688581) (lf 7527091336166825705524) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 860285396771553322) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971784712) (lf 837759150552727568) (lf 909824986230177828) (lf 1224996691971784712)) (node (lf 64324987412517) (lf 8855337954478412857360) (lf 64324987412517) (lf 64324987412517)) (node (lf 120960373522580) (lf 1117002671233499194) (lf 120960373522580) (lf 120960373522580)) (node (lf 140754200477940) (lf 122608834773062) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48929945329673) (lf 13087244316) (lf 8707709970787567370278) (lf 48929945329673)) (node (lf 35738222026805) (lf 900803496679899160) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890977997) (lf 1117024662808559694) (lf 123709890977997) (lf 123709890977997)) (node (lf 17248952545) (lf 81372987424776) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 6936777489418304241676) (lf 1409359877)) (node (lf 15101075617) (lf 1008913531800387648) (lf 111063291478076) (lf 15101075617)) (node (lf 8486466157489772093634) (lf 119855089664028) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621357445551800392) (lf 14966489108) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 11476787339) (lf 3309929) (lf 765693307493105684) (lf 11476787339)) (node (lf 11745419407) (lf 6641512492847125954576) (lf 134154512400466) (lf 11745419407)) (node (lf 121509793849485) (lf 900818889842688052) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663541484) (lf 860290894866645042) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10134659219) (lf 136350381768720) (lf 891820483057057828) (lf 10134659219)) (node (lf 134153036538034) (lf 810731499300290584) (lf 134153036538034) (lf 134153036538034)) (node (lf 135804116066455) (lf 8265060184905422045248) (lf 135804116066455) (lf 135804116066455)) (node (lf 1130536563082215610) (lf 14093639762) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 6107144219) (lf 1080959579020197934) (lf 7231970447087142141994) (lf 6107144219)) (node (lf 4094074909) (lf 1117015863091527704) (lf 4094074909) (lf 4094074909)) (node (lf 106390194929471084095537184) (lf 136355548987504) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3211529) (lf 97865662087176) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3260747) (lf 8707709956493916209164) (lf 1105927)) (node (lf 10847144912193109418018) (lf 1080973874818842696) (lf 891820484265033796) (lf 10847144912193109418018)) (node (lf 110514274869385) (lf 7084387489496965791790) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 108864469516324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112709673787531) (lf 3309941) (lf 8707745989688981749780) (lf 112709673787531)) (node (lf 131954281660560) (lf 981863889643995152) (lf 131954281660560) (lf 131954281660560)) (node (lf 12322920488879339913230) (lf 8855446060660679245876) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 1099000916571226162) (lf 16846315731) (lf 16846315731))) (node (node (lf 10182728842672787832836) (lf 963859940656201752) (lf 13556596772) (lf 10182728842672787832836)) (node (lf 1107989974220161190) (lf 1116988375300423704) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 67626206978123) (lf 1117005970707955784) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056879) (lf 16375513183) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 1080962877555081268) (lf 111062083518506) (lf 51129237020685)) (node (lf 1564859) (lf 864790088797028380) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 891817738707189768) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 9127526408) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3359063) (lf 111060070252556) (lf 13355901063)) (node (lf 32438747488267) (lf 1008919579315667022) (lf 107759119564868) (lf 32438747488267)) (node (lf 120410416455883) (lf 7896125293534955274286) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507057823949) (lf 129757338239012) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5301985295) (lf 3506559) (lf 11140382756) (lf 5301985295)) (node (lf 102816619585683) (lf 8855247882485865283600) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430134419) (lf 8265060179407863906358) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 14966882372) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838921751) (lf 107214866432028) (lf 129749620555812) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 8264979098121896673304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 136352864632904) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 1099008064269221996) (lf 2023663) (lf 2023663))) (node (node (lf 778255) (lf 1008913531129298998) (lf 7305793456577180106802) (lf 778255)) (node (lf 1663171) (lf 1008908577555300380) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 105012755988492) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 7305577262904345001996) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 6936723446222775697420) (lf 1138823)) (node (lf 6509830173) (lf 102265521143866) (lf 7453367414664683094076) (lf 6509830173)) (node (lf 98530627489893313900199942) (lf 1080976068271767580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798631) (lf 1099000914021089292) (lf 7986798631) (lf 7986798631))) (node (node (lf 10268844169) (lf 3490145) (lf 882786895388770324) (lf 10268844169)) (node (lf 7315365901) (lf 1080987068958376032) (lf 13556711498) (lf 7315365901)) (node (lf 51132458688525) (lf 7084387492795500675124) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 1004411579963850794) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520417976457) (lf 900827137522073616) (lf 990889780730806308) (lf 88520417976457)) (node (lf 3557072917) (lf 8265060158517142978576) (lf 3557072917) (lf 3557072917)) (node (lf 134155184144532) (lf 1117012566838296634) (lf 134155184144532) (lf 134155184144532)) (node (lf 17181909238) (lf 1062972120894373958) (lf 17181909238) (lf 17181909238))) (node (node (lf 84628054144109948558278664) (lf 837765199141748782) (lf 108862791794726) (lf 84628054144109948558278664)) (node (lf 4094124085) (lf 8265060162915189489688) (lf 4094124085) (lf 4094124085)) (node (lf 1826911) (lf 1117015867252277334) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 846751500763168776) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 801717705391882252) (lf 2483134469)) (node (lf 319523) (lf 136352529645632) (lf 12617187388) (lf 319523)) (node (lf 8486466157489704943750) (lf 136355548889116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 1004423673115541524) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3244397) (lf 97866467393556) (lf 13624500363)) (node (lf 131403384971407) (lf 7600743184681767469072) (lf 16375513176) (lf 131403384971407)) (node (lf 130305886822541) (lf 8855355988668131672116) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852679219) (lf 1004411580500721714) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 89620398440472) (lf 107758045659172) (lf 12013723795)) (node (lf 1499191) (lf 918817891967795224) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1117015865775882304) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926889558109) (lf 778328) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6107389979) (lf 107214061666350) (lf 8117414162626811232298) (lf 6107389979)) (node (lf 106115557187765) (lf 136349643407384) (lf 106115557187765) (lf 106115557187765)) (node (lf 123709958095008) (lf 860264503768612872) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178765) (lf 8117414143935113560072) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 107761535320076) (lf 4764803079)) (node (lf 11745419399) (lf 927853684363739212) (lf 909834882774548548) (lf 11745419399)) (node (lf 110514207752328) (lf 1116994973846683694) (lf 110514207752328) (lf 110514207752328)) (node (lf 68726792478797) (lf 516132) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918813498284261508) (lf 3449251) (lf 115458653700116) (lf 918813498284261508)) (node (lf 32439150206995) (lf 6715398548333900709904) (lf 32439150206995) (lf 32439150206995)) (node (lf 1071978770998050958) (lf 1080962874937835572) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 891817742196850748) (lf 2007157) (lf 2007157))) (node (node (lf 10182836931263069331460) (lf 1080971123154092056) (lf 1062960569982205988) (lf 10182836931263069331460)) (node (lf 4362526773) (lf 7527082313574408159256) (lf 4362526773) (lf 4362526773)) (node (lf 104576584825608357357895706) (lf 8855401035659521736776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 115461539561554) (lf 974959) (lf 974959))) (node (node (lf 85837127537679366701088780) (lf 98964368547892) (lf 129753781469226) (lf 85837127537679366701088780)) (node (lf 11806492703664705601568) (lf 981883680853491740) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876131) (lf 9127583752) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 134149546344456) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13745036271623) (lf 3211609) (lf 909804097522712588) (lf 13745036271623)) (node (lf 129204361715851) (lf 113260637421646) (lf 1062957271447568452) (lf 129204361715851)) (node (lf 120410282221707) (lf 1117005968963125294) (lf 120410282221707) (lf 120410282221707)) (node (lf 131957302051020) (lf 1004410480183771174) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 13892722831) (lf 107214463729699) (lf 846770192460890148) (lf 13892722831)) (node (lf 8929061901273753084066) (lf 7896026197850478526480) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8929206034056095482002) (lf 963870384137617462) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 107764958167108) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429659287) (lf 112163272884252) (lf 134148204068900) (lf 14429659287)) (node (lf 138001394393267) (lf 7600923333064909127704) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605901) (lf 8265123241897275113548) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958079) (lf 6936606350433440595976) (lf 1958079) (lf 1958079))) (node (node (lf 1319055) (lf 136352529563702) (lf 8707746006181656166450) (lf 1319055)) (node (lf 11953832472922519257092) (lf 918839882200645660) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852630117) (lf 860285394758287372) (lf 7852630117) (lf 7852630117)) (node (lf 3211559) (lf 8707529812508821061644) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3391789) (lf 882782497342259212) (lf 286725)) (node (lf 1564827) (lf 900827140340645946) (lf 115460666966066) (lf 1564827)) (node (lf 125907840344261) (lf 927851479636181020) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 891817738975625228) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205138888510980100) (lf 3490139) (lf 9396092940) (lf 9740205138888510980100)) (node (lf 1053944578863022218) (lf 136353804476502) (lf 13288276038) (lf 1053944578863022218)) (node (lf 129207314768011) (lf 1117015864567922734) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211047) (lf 11140849702) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892968591) (lf 107212047613968) (lf 93464394285092) (lf 13892968591)) (node (lf 4094074931) (lf 7379562399781945344016) (lf 4094074931) (lf 4094074931)) (node (lf 14161584277) (lf 136351656673334) (lf 14161584277) (lf 14161584277)) (node (lf 16712130743) (lf 909835989198389318) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 123156241842204) (lf 6936777503711955402790) (lf 14429905047)) (node (lf 138001260109995) (lf 7527172385566955733016) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 1117024662674341964) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067521) (lf 8117197971152999383048) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335435) (lf 3473723) (lf 7305676342096147333132) (lf 1335435)) (node (lf 6509830161) (lf 918841539252813888) (lf 882808888037507132) (lf 6509830161)) (node (lf 127007486189767) (lf 136353266909212) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781927) (lf 1004400583371014164) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3228003) (lf 1062930883167944724) (lf 1138699)) (node (lf 61026049810471) (lf 136355549306992) (lf 8707809069770579001418) (lf 61026049810471)) (node (lf 59929625468941) (lf 8265006135112823734324) (lf 59929625468941) (lf 59929625468941)) (node (lf 70926084186217) (lf 14966669354) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1204243) (lf 963877532305375248) (lf 891816085010481188) (lf 1204243)) (node (lf 64325524299797) (lf 8265123208911926280208) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426915254343) (lf 7527172407557188288576) (lf 65426915254343) (lf 65426915254343)) (node (lf 8255332411) (lf 14966931530) (lf 8255332411) (lf 8255332411))) (node (node (lf 87971199107220) (lf 918841538044854318) (lf 129753513033766) (lf 87971199107220)) (node (lf 68723570860061) (lf 1117005967486730264) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 1008926171620704346) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 74773770305544) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 7305757406889440149516) (lf 9463472261)) (node (lf 1466531) (lf 927851485340483656) (lf 990895278289256508) (lf 1466531)) (node (lf 57730333745223) (lf 7527082325669036064814) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846266603) (lf 122606686879780) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944059559941) (lf 3482023) (lf 103364025614356) (lf 15944059559941)) (node (lf 12953444497) (lf 684626316519211024) (lf 16375513192) (lf 12953444497)) (node (lf 1062970472097464460) (lf 927840487606960180) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 111830139851395719213236274) (lf 105015306551346) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7748434236364146507923) (lf 837753098071392280) (lf 909835981346619428) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 136349642620952) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287234073) (lf 8043699260418551283784) (lf 53332287234073) (lf 53332287234073)) (node (lf 114852675792889672658419804) (lf 1564776) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698373275) (lf 918841538447507508) (lf 7748515309948968140842) (lf 14698373275)) (node (lf 12685099188) (lf 918829986595848220) (lf 12685099188) (lf 12685099188)) (node (lf 876645) (lf 122604673597448) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 882780299661443080) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 8707745985290935238668) (lf 9597689991)) (node (lf 127005875364007) (lf 136353133649996) (lf 120959433146436) (lf 127005875364007)) (node (lf 58829979639883) (lf 864786794288775214) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930637) (lf 122609640030244) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140973579) (lf 3416479) (lf 134150351650836) (lf 1140973579)) (node (lf 92487031319405306755432466) (lf 8855220860888101011472) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63228026183699) (lf 1116998272918487094) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936101522781798452) (lf 1062954528037240892) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268876933) (lf 95668450738204) (lf 15838576676) (lf 10268876933)) (node (lf 171528109342772) (lf 810731504132325400) (lf 171528109342772) (lf 171528109342772)) (node (lf 121510733373595) (lf 1117012567777820744) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 12818645080) (lf 2105583) (lf 2105583))) (node (node (lf 270363) (lf 900827140072210486) (lf 1062942977796407338) (lf 270363)) (node (lf 1597507) (lf 900819985864507420) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 122604674023432) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 1098953083654438920) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 286739) (lf 3457327) (lf 945832893064970252) (lf 286739)) (node (lf 1826967) (lf 981886984287633466) (lf 134152364916786) (lf 1826967)) (node (lf 15369609413) (lf 1080973869248479260) (lf 15369609413) (lf 15369609413)) (node (lf 134156258156740) (lf 9396019212) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 84122371432583) (lf 3277149) (lf 9002956940865608237068) (lf 84122371432583)) (node (lf 7315218469) (lf 1008926176385433690) (lf 945864779305205830) (lf 7315218469)) (node (lf 8634058123378647646346) (lf 6863008549512073887796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449731119) (lf 1004423674323501094) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035172900632860393480) (lf 878300893047848976) (lf 846774590507466788) (lf 10035172900632860393480)) (node (lf 33538661834789) (lf 864770301614358544) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443482261) (lf 864793391358541882) (lf 16443482261) (lf 16443482261)) (node (lf 16577781943) (lf 945864786217418822) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910037) (lf 16644333596) (lf 7305757421183091310630) (lf 1677910037)) (node (lf 9224227824150619963546) (lf 8265042148516679974936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105181121531399715726917660) (lf 8855419053356566134862) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 17249018097) (lf 666607514057605128) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 8117333081340843999244) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 981890282822516800) (lf 7748524327043827548220) (lf 15100813465)) (node (lf 127008023109831) (lf 1008926169741606940) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621357445551800420) (lf 1004413777510744084) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10403029131) (lf 3178857) (lf 7231889370199221420052) (lf 10403029131)) (node (lf 11745452199) (lf 16644333692) (lf 120960372670546) (lf 11745452199)) (node (lf 130305886871749) (lf 8043681235024925491252) (lf 130305886871749) (lf 130305886871749)) (node (lf 1657395039200706664) (lf 1004423674591936554) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570256915) (lf 1008913528579162128) (lf 103361072824356) (lf 5570256915)) (node (lf 134702322573461) (lf 1117024658647810064) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215052822) (lf 900825486912454720) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250203) (lf 1098989372571549770) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 981891932828155950) (lf 1098969576328855590) (lf 1269787)) (node (lf 4362575901) (lf 1117012564556595224) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 1117024664016519264) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 6936741458422261956616) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 846753701665669132) (lf 13221601413)) (node (lf 1368103) (lf 1008916280780783688) (lf 1062952873401057340) (lf 1368103)) (node (lf 48933166948361) (lf 8855256906177794457646) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250187) (lf 105015977410596) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143932933) (lf 3178869) (lf 107762072190996) (lf 42333143932933)) (node (lf 1974465) (lf 900799095143366672) (lf 1974465) (lf 1974465)) (node (lf 61028197556295) (lf 8855419039062914973748) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 1062954527366152242) (lf 16443662515) (lf 16443662515))) (node (node (lf 29139004497941) (lf 918823944382414872) (lf 108858631045156) (lf 29139004497941)) (node (lf 135801968418967) (lf 7379481339386699038744) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549291054346862616) (lf 918844283468480584) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 114852565098911132447113276) (lf 15838576735) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51129237069837) (lf 981891933230809140) (lf 108863060230186) (lf 51129237069837)) (node (lf 516151) (lf 136351119163420) (lf 516151) (lf 516151)) (node (lf 942187) (lf 1004400582565707784) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 8707754990291166740488) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 891789699013197836) (lf 11208351879)) (node (lf 1400875) (lf 981897979403911246) (lf 945863679793578052) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 8855337970971087274030) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501005) (lf 122610311200804) (lf 8389501005) (lf 8389501005))) (node (node (lf 5301723147) (lf 3359103) (lf 846767993437601828) (lf 5301723147)) (node (lf 133602945179827) (lf 7896017190651223769104) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470512453668770955282) (lf 1117002670965063734) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662517) (lf 1004413780731969604) (lf 16443662517) (lf 16443662517))) (node (node (lf 1237015) (lf 100066497314844) (lf 1098993765584617508) (lf 1237015)) (node (lf 1531963) (lf 1116992773347000344) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675162) (lf 1008916276016054344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 1062972122370768988) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 963877534855512118) (lf 8117414167024857743410) (lf 778267)) (node (lf 680003) (lf 864793387331960860) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 1098983321566609416) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 6272559594774731063308) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 1062926485121433612) (lf 1204357)) (node (lf 2214830105) (lf 1080966176089964602) (lf 1062947375842787378) (lf 2214830105)) (node (lf 47834058006599) (lf 963882476215304220) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 122604942589964) (lf 7047274567) (lf 7047274567))) (node (node (lf 9731907717) (lf 3408225) (lf 1062926485121990668) (lf 9731907717)) (node (lf 4093943821) (lf 119857707188314) (lf 1062958370959196230) (lf 4093943821)) (node (lf 59928551710789) (lf 8855256909476329340980) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 882810541734133802) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971768328) (lf 878304191582781456) (lf 11945787428) (lf 1224996691971768328)) (node (lf 64324987412501) (lf 1117002668414926864) (lf 64324987412501) (lf 64324987412501)) (node (lf 134155184259220) (lf 900822188377571386) (lf 134155184259220) (lf 134155184259220)) (node (lf 140754200477940) (lf 1004423676470984774) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5972893717) (lf 878300895061114926) (lf 107763280150566) (lf 5972893717)) (node (lf 4362575931) (lf 7600977376260437671960) (lf 4362575931) (lf 4362575931)) (node (lf 14832853197) (lf 8265123247394833252438) (lf 14832853197) (lf 14832853197)) (node (lf 17248952513) (lf 666607517547266056) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483101701) (lf 3522881) (lf 7231925394598193938444) (lf 2483101701)) (node (lf 1008911880453030032) (lf 1080969474624847936) (lf 7748542341442337062972) (lf 1008911880453030032)) (node (lf 7896134315035445444742) (lf 1080987063388209180) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1621357445551784008) (lf 1004418175557320724) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 13624270987) (lf 3342697) (lf 8707628896098669903892) (lf 13624270987)) (node (lf 16040452263) (lf 7084234350616960499728) (lf 14764703832) (lf 16040452263)) (node (lf 130305886871693) (lf 7896125296833490157620) (lf 130305886871693) (lf 130305886871693)) (node (lf 1990771) (lf 882810542271004722) (lf 1990771) (lf 1990771))) (node (node (lf 10403094675) (lf 136352529252368) (lf 909834881834975268) (lf 10403094675)) (node (lf 134152566751380) (lf 837753097467166744) (lf 134152566751380) (lf 134152566751380)) (node (lf 1108007568553951430) (lf 1117004870659440704) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727732084845) (lf 14966997074) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959644179) (lf 1080971124630487086) (lf 7453331375972059414570) (lf 3959644179)) (node (lf 8389107765) (lf 1008889887736987672) (lf 8389107765) (lf 8389107765)) (node (lf 12987084341976450695200) (lf 122608700391487) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3260681) (lf 801715506368626696) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1006706695) (lf 3293515) (lf 9002857861673805905932) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 136352864206883) (lf 8707755023276515573828) (lf 10847144907794593103878)) (node (lf 13490503876) (lf 7527109347266800336942) (lf 13490503876) (lf 13490503876)) (node (lf 1941613) (lf 122608834625572) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787525) (lf 3342709) (lf 108861583835156) (lf 112709673787525)) (node (lf 1466419) (lf 1008885487810871312) (lf 1466419) (lf 1466419)) (node (lf 131405532684431) (lf 1117015864970575924) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 882810542942093372) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182836931263069331474) (lf 963877532842246168) (lf 945866977925742628) (lf 10182836931263069331474)) (node (lf 1107989974220161174) (lf 783709906368053272) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398212635) (lf 927851482723237960) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056863) (lf 16376389748) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569877) (lf 1080971125033140276) (lf 11409227818) (lf 51131384569877)) (node (lf 1564855) (lf 900818886352863260) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 1004411577682149384) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 120955406614536) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 7748542315054057996300) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 1080977171206242382) (lf 1062957271447437380) (lf 90068884532267569981440010)) (node (lf 129206509478091) (lf 8265060175009817395246) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080994218402152652) (lf 134153237332004) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956875) (lf 3539327) (lf 91265370996772) (lf 9731956875)) (node (lf 133603213631667) (lf 1116991673298485264) (lf 133603213631667) (lf 133603213631667)) (node (lf 16309248211) (lf 1117004869988352054) (lf 16309248211) (lf 16309248211)) (node (lf 16443547829) (lf 1004418178778546244) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893331) (lf 105564055535644) (lf 134148203937828) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 837753101896597528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817037) (lf 8043744298613848326220) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023647) (lf 5460866824533992112136) (lf 2023647) (lf 2023647))) (node (node (lf 86441664369572614215221262) (lf 1080963977066709046) (lf 107764085456946) (lf 86441664369572614215221262)) (node (lf 1728707) (lf 136351924568092) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 122604942032908) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 7453151215494289850380) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3309881) (lf 91268860657676) (lf 1204359)) (node (lf 2214797329) (lf 107214866972730) (lf 107764756545596) (lf 2214797329)) (node (lf 98531217785703672605851654) (lf 136353132675100) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 105013292859412) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187435657) (lf 3514795) (lf 891794094777729044) (lf 110511187435657)) (node (lf 1351139264657915916) (lf 136354475565152) (lf 120959835799626) (lf 1351139264657915916)) (node (lf 59928551710733) (lf 7379535397975390371892) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040714415) (lf 909832139498405930) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940489) (lf 918823943845543952) (lf 97863514603556) (lf 9731940489)) (node (lf 7852171301) (lf 1117004867438215184) (lf 7852171301) (lf 7852171301)) (node (lf 1761367) (lf 8855446063959214129210) (lf 1761367) (lf 1761367)) (node (lf 17181909236) (lf 1098987173548294214) (lf 17181909236) (lf 17181909236))) (node (node (lf 84122774184073) (lf 878304193596047406) (lf 891803991590617126) (lf 84122774184073)) (node (lf 33539064504349) (lf 8855355973274968883224) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 1117024663345430614) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 882780298319003656) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 801717706465624076) (lf 4630618117)) (node (lf 352291) (lf 105564056027200) (lf 120958896275516) (lf 352291)) (node (lf 1646665) (lf 131949717749788) (lf 1646665) (lf 1646665)) (node (lf 7449960523) (lf 105013293416468) (lf 7449960523) (lf 7449960523))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7748434233061047418900) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 8043465042451602014224) (lf 14764802140) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 1117004869854134324) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986896979) (lf 12819251250) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 107212584484888) (lf 990899676335603748) (lf 14161207443)) (node (lf 3691405351) (lf 963853888912588824) (lf 3691405351) (lf 3691405351)) (node (lf 9076798001593970114710) (lf 1117024661869035584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 1826904) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 878301994975412276) (lf 846770195413827626) (lf 12550627475)) (node (lf 105565801365684) (lf 810743593928343580) (lf 105565801365684) (lf 105565801365684)) (node (lf 1153045214564941984) (lf 1004379691844468744) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195149) (lf 846751503716155400) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617434119) (lf 3359055) (lf 7748515293456293724172) (lf 2617434119)) (node (lf 15503581351) (lf 963882483530252364) (lf 8117477227315245695044) (lf 15503581351)) (node (lf 13490503816) (lf 837765196524503086) (lf 13490503816) (lf 13490503816)) (node (lf 8389501035) (lf 1564708) (lf 8389501035) (lf 8389501035))) (node (node (lf 112159850864778) (lf 3187075) (lf 9932832788) (lf 112159850864778)) (node (lf 63225878470707) (lf 6862972500923845558288) (lf 63225878470707) (lf 63225878470707)) (node (lf 1071978770998018190) (lf 136351522455604) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727329415221) (lf 1004411581171810364) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516071190675) (lf 136350381834264) (lf 14093533220) (lf 99516071190675)) (node (lf 3691421721) (lf 7896017195049270280216) (lf 3691421721) (lf 3691421721)) (node (lf 121510733439179) (lf 1117010368754532424) (lf 121510733439179) (lf 121510733439179)) (node (lf 909407) (lf 1062972121699680338) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280084) (lf 107214464319540) (lf 134151828045866) (lf 85837127663781805736280084)) (node (lf 12953559201) (lf 1008905279020367900) (lf 12953559201) (lf 12953559201)) (node (lf 1925351) (lf 14966390792) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 945830694444744712) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133315338245) (lf 3277145) (lf 8707773006888699510796) (lf 40133315338245)) (node (lf 129205167022219) (lf 113262784905294) (lf 1098986069003403332) (lf 129205167022219)) (node (lf 129206375243915) (lf 8855401021365870575662) (lf 129206375243915) (lf 129206375243915)) (node (lf 130307833233612) (lf 1004411579695415334) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11745222795) (lf 123158389325859) (lf 882798990016725028) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 8264961079325340647440) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832787653) (lf 1117012566569861174) (lf 14832787653) (lf 14832787653)) (node (lf 13798700558169410289718) (lf 1062957277017636932) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12282159251) (lf 113260637044764) (lf 1099008059235991588) (lf 12282159251)) (node (lf 103916399583387) (lf 8265006119719660945432) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398229021) (lf 1117012568046256204) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445859000902036996286) (lf 7231754255613330292744) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564833) (lf 100066497888310) (lf 7453376416366379712562) (lf 1564833)) (node (lf 97926681079912863791333380) (lf 1008911876090232860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 1004400582834143244) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 747674506507878412) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p36963 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ea2e0c5a70b814ee61f993b8a72b09149ca531d8b564c7299bc247266d4c9e1eb93268faf23743eb47e78fce07da9e7c04308014f369be8400a797178437c53c980de084a9e3d3c10dc94f1637293c388024f0642188d4a77f166466b53bd856202d414253bb8fa62352313c6270e2d4ee603b86290879040e08180ff005d10061f48400a76f0f5c383817b06ad4ed62cf878d0b694ece10d8399276306cc0ef53a7843a22840ef87e390721f8a7dec229274d0776064935303b916e62cf85b89f331a4c34885f09f230f5c0bd83529f0f3e447c381d703b23dda7c3cf9903a63e1a7c8cf911efa07547de53af855e0a0a9d6c3e9008605649be8400a7570fdc1f885189a3334ec1cc8d18a7532e840658ac4a74f167c3c685b5268a4b6a9d2c3f50ca617c29d1c04d26210e361ea838c8b7f08bc2df4805905a20129d0c303005e09e40e1838ea73f189c311877e85cb0904172539d8c2e0174319939b81124e6645a87b991261ee297cc22b0355202e97c880aa72f03ac15647ad8c3a1b041a385d304b21eb4456438f87aa0e3a9cac653017a0a1a9c9c5f90c654e4634e86990be11536290854c8b871e542e1538f962203246025291a52249d42259254a52311442229290a71b150c2a28d6ca0ff2d1c0648ac4a0b7066c0c98ffa9933326482d9063092e425282dcc9920b61254833507b88a217e4200505b8936326683f907b0942416a5b2cb6f16ca32641b08caa96cb2dbc5b2538b8eda1d8c38e53898f061d2a9c3c17d0a7549ee24e849924f54e1601f8402a70707e410181a4880717fc20148439126210a9c0c1f9040606aa3e9c8930fa54dfe30486f8a6fb21143eac82d0fa94dee2ef85e10e694de62eb85d90e6913762d380fd09b94dde1e98799046a0f929bac7990b814dce34583d101d60aaa9b8c6ab26df239447388c287bb1e141e5822907620f729b6c68b0cd21aaa9b5c59f0f1216da9b4c3f30b5a16ac21e41ad8f3206b240ac8df102906b62d382350b8506a60d481fb03594d9e0a284fca6cb1e8441e536380720ffa9b0d265094a420a245c0b309154d7e478880aa6bb225c9adc8e70fb54d66116935782fa06aa071d2f910bd037e06f801501c54d3e9aa926b269e49629aad3550932125c8445355a546129483a535383da044a9a8c1b50ab94d3e24f849720b94c2e2d6810726154d36059848e89ef1cac27b856ea6974d2c93584a321114d2e25084a720b94d2684292c1094a499a9a3c6490cf54d1641a889d913e22729a1c04d026a00ba9a0c17b045a06aa99fc729037a0dd299ec3d50e621a443bf533b8b520f54399877ea673014420953378db2051417f53358bf60932983c61f00c61082458c0870f6b1fc43d0c8e10f691c7e41e87a111624c1a38dc71f0eca1c6a999c79f10750fee1f483faa663011c08f80dca65f0fa4201532d845a069a995c37f042520fe41f88bd91b222f2992c11d01b1200e9928802a65308b41df47a58f4a234c37353278e22061c1ab484f909e4c9646f883aa64706840cf8212a6431b5c3998300a63f04ac0ad531d8e22061c29d531b843a07dc2da87e511e2225298cc3ef0d7604ac27753178fea1f4645f87d0a62b07dc44288e70fcd4c4e0278412a62302c406c530f8b4e170a986c3f50ca602f424647a98bee1ed43dc87a10f52234445a86e5260f173431952fb8e620e2a003c007000a4bea978c0b1055e0a12428c16d004a04d409080d8826b04dc09a82128ff7205446f88ce8f5f1864979863303e71ebc3fd407f83e603ac03f80ed02160394978930710a200dc2588e63080a301c5e2930b8d3e1372981c5ad0d3e138296ac247065e4b5297dc6bd05c9068e0bd81a2900316b426e47ad8f5a2002426c89310994be647888c0908f237c427479f8f3e211a979c0070002186412b47af91be22ba0f9c10b006e00c4978930703e61ebc071485d918e21723d7c4bd22cd07ce9838037006a42849799303092600dc97893070962455431d8003001203b4237884f0f3e00d497d807f021607b40f4803300624be414981db0fb21ebc47781f2a613237c4015307807200dc89c530382164bc4428c03101c51cee424885083e717d40fa81f3115e4c0c319873b0e6e184c30a8760a60b05f410948218f5a2082981c8af119e4bf2437c7a510dd107e30b841ea60318cc97fc7a111614bf631985cd0dc14bee01b916490931e8442452f981b202c488152f790a6236443647fd8ffa238440b52f591c21ff2979c51122d14bc601b80332019215e3d48856a5df237c3fd52ed8c3218ca975c11725d3226c3e2c8c70f891a060c08185005d19f634085d70cf94b9e0c1817f005d4b960bc8177005d4b8e0758114a5c316a423a84dca5bf07cc0f6872506ee1d3496ec82311e2238a96dc3cb07b94b660488097005d339e064810c96df2dbc673835f17052dbe1ae836316dd4b5e12182b905014b5609c86cf05fd48e65d08d830a8635ea90ec3f507e24b5491c84a524394b5624f8499245144ce12180230bc609a27e6c44308a211347e65123a24644ca969d2d3060e0c6488b52d3a3d60c2489451f3a06a401418a9056a2674b4c899830923e5448e18d83070632448a969c30d063e443a968c06f00e6084a1fec3e907f94b3e96792d1006600dc7f552d1a59e3e3c01e8f76a59f00d401d80411ef1) (ReplayFast.packedGroup 6 0x4d7c3e05469a5ce0d62a33c0f509a951965f18cdf07920b3416082cf15ee312c66d8219019203ac345878328c719a49a454618b0e500aa2fc21b0b0e5002a2ec7330ae506c60d881dea807087406493d32806226c0f687c50225516e2788572a8b3150420b86fd02ea14baa2bc17b06ad4ffe34493fea8ab03b426a844b0d59514e23184c6a8a303aca26544f809a036aa26d2db280e044a17cc72d037e0be41c8544b8d16511aa24d3370721511ea0888cb0d55507633387830b1206d439184650e9a50742ae5445838e15c2a21d35b0fcd51063a6943f8fc623b2a1ec29b205150ee0de872906ed50e6816829b23c950de0f09435a7c2044aa19c40508b150c617a8352a85f05ec1ac542d850a0e42a15c7850b0619bc9ecd3d90b6d4d4e9a981e0a853501c96d54278f0e4b6aa12c6290875508e1028124a84306d42c0941f8e461572a0ec82d11d5500e10e9402a83711e405f541988ea4c2aa07c783281e4f4a9f6c72511de1a2c13888c126be208c9f682aaa5bf1c943a692df11c64d7c15554178b321702a0ac4750d5f071c39985708d531abc3aa86a8a82708742db541184365032a07c897113622b445f940aa81b1e2c96d540b8e9a1d64355540984664c3aa03c7c7106950163c692daa8074f4c9ae81e0a8031e3496d93450b6d4ffe07684d2a7fb03f49e853fb917e1ab29fcc1b303c14fde05980e0a7eb0b4c66d53f38d12105c26a48cb906e232a9f8c2330b814fbe9f485b8a7db07b41bb53eb8b6e4fa644e88c8a66b4cd408a53e790be1f029f2c68f05594f8e99a86aca7c31f143ef53df90de21029eec49922714dbe9b7874ca7b7082c0d553d98e9a4f5e4568896a7ab4f4c9d7d2e902294e86117930ea73b210c3f25397805e05840d35385816a02f440052eb844e033497585b6a6eb019c0348212a6db1e9c3f2536390120a8a9a8d2eb27a54d2e0fb88a6a693044c35593358f92232a992c60327894c6e34a86b4a5fb109429e48c78e46231a978c0ed02294b8e45f86aa905720ac450527b828a1b64180507b8e9617f43a64ce7848e4e82428c04d10a1077610c81dc91ef013406c48f58b3e4c6a479c5f725f91eb611e87ac91e3112c9ce48ef8f064db2473d34b2691239610c8ce691c3127c93d48df894a4e1246ec03920f5236e12193ae91b30f449cb48d38b4e4dd2201c3e9080523361f49362918f16849a8441f87d6107a462c23b2669227e02393249127091497842e384820b8a155c3d1055509de11f827688e70fb42394887844a4b8a2dbc59f0b6d106e1f5841a88430fac2104259847a096212ac23d04a9095e11e8256855b0f44156446f87da11ba154c3d10551093611d824c85d3090417442e784820b9a1ffc3e907fd20e602183fc89db0fbc276441d87d61072211c3eb084513a61f784e889d70fbc27545598b4215622aec5a10ab9134e2d284d28f9720e43e54133907204ca41bc839106d20ae41c882a902720e440947c990721f220fbc89f03ed019644f80648fc3227c3f04865913e2192416c89f110d1f1e44f87c6802320b400847f9905a1fe23ddc82d0f75206641688188f4f224c3d3489191262242440c893110121c64498870917f231c4624863918e218a407c8c7101d202646388088d8f2374363487791ba21da3d5c8e70f5522b647388e4910b239c442485b91ce216a412c8e71049201e4738806914b23c445247b191e21ec2441c8f1110521d6478887490bf23c442f482391e2208a37fc8bf0dfd22ae45f88d2911f22fc447487f917e21fa40ec8bf1039223646c888c90a72364429487d91c221f240dc8e110351fae46f87ea8f3b237c3ce486991be21a23b0c8f70ec122a64798760914f23d43b048a591de1d8237fc8db0dfd1b1e46686c68ba722a42e948a3914e174a3f6c8a50ba51fae45185d28fd322b42e947e59156174a0fbc7eb03ed1f363f481f68f971fb40fb47b18fca07da099c7cd02651eae3e5813280cb1ec403240118f5600423d3c7a700211e8e3d180108f3b1e7400847db843a167c2db889711ce1f6c0d981df11ca1c943a5889511e2208c18b837486e70f341b94375879a0dd21bbc3cd06ed156e2d0855a8a5f168c29744d58b4a1352236c3ed08d911c61f6847088d70fb423544ef87de13ba2dac59f0b694ef612293bca76b08a49da45c38b4e170a2dfc5a70b7d4e1e2d59386a74b09149d253d3844e4daa245c3f509154d9e36c9366a69b0fd49a65321848e4c8299fc3cd267d4c1e1f59306a6730fc499c531387e24c4a27bc5a909ed4bee1ea92fa857f0f6415f44e18b5a1382140c24505010a16122828485070914141441387e2104a2b5c5a90ad512461fa849089130fd424444db8b5a136a26cc5ad09b1137e2d684de86ab0f5c1aa435987ae0d621adc3d706b50e461ea839087170f541c5438987aa0e22134c24304d10a1e1228286a5af02d496b42fb848e0bea17fc24705fd13f61fb84fc88770fcc21d453f8b5614fa29ec5ab0a7914ee2d5853a86a70f5c1a9435787ae0d5a181c24706050bf612382fc8603091c1804289848a0a2221ec3f3087910e61f98438886b0fcc21a443787e610da246c3f50919123e1fa848e8a6f16ac29b45398b5614e21f2c3d307c94f4634a92e08ae716a42b9456f8b5215ba2b6c5a90ad915c62d485708b7b169c2de45bb8b4e)) (q (ReplayFast.packedGroup 6 0x66c044559b8c2e106aaccc06d0875565e055864308e156561ea83d72b27051436c8302ab23012c209558f897a104aac6c3d507b255f2ac5c3d507b2522aac3c6bd0252561c17288152b13233c372558786c24eee0ac93bb0dc9561636782fcab07113c200558197aa2f4c1cd8be4aaff0f541e983c0aafb02c4140557b82b24c5c46255798896185c02e8420aaef01040ac9317049955d63b587790e3955ce2218617272555c6022953caadf1b1409884ecaadb065c0ac4c9399262d6c1b08ca2aad71b94ab4c8ab0fe9559e35e86e4aacb1a2c35555638f165136112944c993f2f5c65a83a7193d55860228041215d1b4e36b86d2aabf1c943a6555d819608640f0555b8c1a4c4aaacc79527e1555e3b2853ca9db08cc2e154bd83fa2002a56c0f529591d1e3a394bd11d521e62bc87230f0a0874a4883b929d9218e076887910ea218c44a84d50eaa550aaaac44d2725554e01b8605063e02243da824caaa3016c01c808926ca0ff2aa7c1c70e6615baa77c78529dd03e63c8871881ef03dc07c802e86eb06cc3928374aa9b08d4469554b8f0a15e42db55498f224c3aaa3c78d2a8533461138cd0aa8b182c33c5543844e16e2a47c3bb04e2523aaa0c58703c154fe36e8338aa7b181c20053d7a7ae1d42a20c3a7288154ee2a18da0a71b4b9c01782ed06ad4d0e058824526854aae28085729b3b2ed49c68d9c9933326495555398a8e2d1aa9bc1d703b23feaa9ac5791ae932662a38c98aa6719a43a85531830e14faa97c579169154b639193d8a557357c92fc543172532662a08ba882873264470925f094a4aaa09fc143027e084a954d2a92126126493b4c358b0616142bb8c34aa5713c429b54cb820a1a54a6555298f1219a439185790e99549e12d82bea77f0a1434b93bea80b08a44179404aa4b1a7c08384dea8370404a0d543b872e09c4a1d5523860a53d4891551f86ee547c96d5521845209c41cb8729037a50141bb951f904a20c2a8ec0b12a31546ea3283feaa33192c142551784525012a8ad4df038e2f8c1c754ab8e5252aa971c5890cce1e0c10e949125c64f62a5fc2190f06032ca5f54a7914a529a9a9c2190f8e1f849a9551381da0864a88d49125d34ba408954c18f12089ca60416782c2059c01754b7a96e044aa87c04701b15436278853aa9ff53fc0e082faaa17016c12c54ffa66e53fc17e55098ca20a1aa83c14f042e077aa82c7230e99540ea6781deaa03540461c85891b0554062c38583183d53fe36b856ea9fb012405254fb82fe0d4a99ac0eb266a23baa7cc86311354cfe16c933ea9ef0b641ba54f582720beaa79c1870a7953c60be853ca9df16d4a76d3d70e9531f607680eb18f953ae2088052a5bf09c496f53d98f0a4f62a70d4e109e21db42b754e987ee0fd42b654e78a863662a55c27126e652ac1bb54e584e24dcaa71c6cf26fd5386278856d0a7611f434054df88fa07142b85397a72e06ac0d4816725c94e5e049809925ca4e5aa5cc6890f821f1c42f88c92971535e23a94d6a9bb1e0c10c866929b703249a454d98382084aa6bc7630ece53562b882051001347639287231a39534ea1f81e0a9a3165ca0a54cf8fc220a2a55c825101951060d9872528820782a07c669281d4b8e44d875925c51f6e2c387daa93f4bfc3f644d389aa134c30b949f08e151fe278931c836f06dc1ba41b1829a06c2a32c63328974bfc41e544587aa52aa9fac3af298d4efe329880099bf20b40da872303ee14942ad4cdb846a1e64a0b4cd78c9632fe1618284989705ec0d34be3850a0a04329944485932f8c66f8c4b197e337c1649465077619bc9218cab85a219f2625cc4b17c60b24a3283bb247e161c66b823327e2234c3c087951956336c334944b28fd312e5f18c4b043a4efa625cbe3189652449df536fa6de23ba625c2c91136228445f8837284e32ac1638c4b11de4fd2a66c87711315256a4a84d2a99710a426f4cc5a10a48fc14b916285930b2466f4af783f20f92164caf717c6032410c9465198a0eec655904b01be532c66d87970592312c07581130f8a226ca488cd7046a505aa65d46515ee03241dd904b198a32aca30866919ae490c3cc8235097e1702a64c885112d531e96d81e1298b1f8441a4cd181da044a662caf70432509c41a87e10f8e0ecca49811326a6312c07685890b02331465f941919a1530ea388400a9831a240769348a97f199ca4b54bd913a16daa46c1b3291952ee40586aaa91b0e9ca4654b989aa111c35654b78f8a1f32430c88510c1529e46086aa909f213c20048678d1603ac433885f0f92204c46094a6a96b1a2c075889511364d7c3e288bf294f4dcca538112a9671e1c1d89484a9631c243bf54af88ca52b634784d2a9571cb41c686d38da61dfaa54c68f0555529e14a86aaa94b18cca51d2ff0fe1528641a889d0b71527e42b87e4a93b1cc41c7549b89e215bca4cc76d0a75525e075868b2691509e1d99426a92b4f9c089549381d6044aa48c5870f0a16daa47c1b3291b1c941bb548b8c960a0a982c5ab260952263c39487a5b61d344568830a90b0894066944ca90709c41bb5481880a1182a3fc2c3189551f62ba85bca8f708a4a0053efa7de1aaaa3cc5750b7551de23184d2a8eb0324a3654478f16511aa39c1ed289951c63fc8844a8df4ba42dc546d81d609c4089937328d7) (q (ReplayFast.packedGroup 6 0x37d432ec26b1b8a185c12083e91e56396471f8e490c7a3c4c3f2448d883e3d1c1f495af091a395475d8f1b04760114aca8f0f0d7609343f787f70fea210c45588dd08061b9ca4f865d0fd512362218dcd091a39cc6fec0451bc91236aca84430c2e0fa41ea83d707b237d473286bb091a09a42ef85e10606009409c82891c3e3924021823f0c7a4e74200448d88860fa41ea83d707b2015400e801f00d60c0c6e285e711ba0a2441d8e49047e12326fac04508863796a61824c883f56bc1ea83d71bca3d1c7948df5060a37346fe801f00d60c0c3678f031e3e37bc73b8f750072107c1264dfd9bea0c146e68f6707aa0f5c1ec82690bc20c0c09c8127060a37f470f93ad03263b726fec045298623126e6d5af1d6e3aec7258ecf008a37344624df587aa0f64add8e4b1d9e37f42ef828f1be9373620f826b1b9937f61ea83d707b209a400e828f1bf956ee1ea83d707b20bf417d85e1292b007c1344f7187aa0f5c78195851d6d3d9e1ea83d71e06394477f8eb705321b3c17e832d1dad3ca6ad78f291dd6112cadc4f29ab5e110c22894949bcb379477e8eb19ce23dc41358deb2b5e3c6422280451d623ca424b88cd108a1fe4184824c9d8f02c41444eb19c7e0a3c7584de59d8e37947b355b984d637426f2cde51bdb09ac6f64de5a94637946ecc26b1bb1379671f826b1bc956ce02283e9293e09043f487f906122312a51c4631ed5527ead783d707b2184430b826900d637527b5c77307aa1df41eb83d91ed6177c32a8269003a0a02a4ac26b1ba93dae1ea83d9051e0a0c6e5c26b1b953d9e7638edd84d63712763d5af07aa0f4c7638eeb1caa3c6c02284511eba3c1c24b83ff108a1fe44628305061e0efc76e4f5dab5e38fc1478e9a9e5700e430b844b092e546a789c0390896210c200441f8072112c3fb8843119a129424b841e9d8f3b1c7784ee7806e185c225805d07b20f4c422883d0f764bfc043863102161a8c16a4ec78c2e112c1f5946511b9107e30b844b00ba1fbc3fb87f10f3e1ee497f841f0112021c318821f01da1a94a4a4e6987aa0f4c4628305061e0efc7734e3f87aa0f644a2c653017a0a22062c0c50816251271dc037062a2312246c61707d612324a2ce852b5e03142f9860d0c160f641eb85d504d201ac1ea85d7003a0a242ec801f060638ec02a89451ece3c4c1ea83d905123aac734844b006e3dac11f861707d638fc7638315118a1fbc246c79f0fd6107c321863d099a12347954e3f8d7a3b1a71dcded1b8a37961478dca928b0f541ec82892b5e25146f78ded1baa37ac6e28dcb1b9a18f41f58617088e08ec35e8cf3a93e18ca4a2d5af19e61de4106853d128a379252bd4a30c612516224876b0ef21c541ea83d9051208340ff83d71abe295c6388d1519de148471d8e711eba3ac476680370a0e09d40d28e3f032a251271dc44907d60f541ec82890c2e18cc457879f083e13342468e3b1da63dd475982df2ad318f43f54e3b8892185c31988b3115655a47328e591ce6392c28384ff093655ec71d5569806e37a60cd88f09bcb3c6472a8ebb1e3e00dc35e83151b831b94ab488c499e71dac3bc871519e6370478c84531a9937062248d4c99e71dac3bc87151baa37ac2238d4c818b3a14ad7820d0ef233cc6f2853d018a4ce49898413009637546e08de91b79031674280c5014656ca062ce851bca03143bc95af041a14f43b581ff0e3a4c3c91c4de599e6379474255b58bf60c747614e0b8c8611ba6f2c26b1bc933ce0628e851c1633ca67bcba12b6a33da705c07b041a1dac0ff8779261e382c99c81a50e3a56dc79d4e0b80f6382aadbc51f247156d61b08d3699e701ec0628e852b5e08340ff83d70ef20f4c29e8d3119e606ac1b08b98ab6756bc10681ff034a56c622f9338818b3a14062841304d6382aabdc5f7062e559aa52c86f10953dce2fd8ec3a94a231274fcbaf0aee2ed2736c605062a0932705d5af08bd381e5928ac50a862caa6f4c1971bca07fc10681a50ed61de470381d51bd2142c27f87151bc214845d44e079bca07fc10681a50ed61de47038de10a0a1c545a34e078a422cfa4a3c5a501ea07da4a2c12904820f541eb80890f661edc3ce87d1128a251c16c81589bfb0a0474a4df585063a523d3c129062655ea062d5af07aa0f5c1ec8013002a005c01880510096013c20682690bbe1784308828906061e9c0628e9b051a3952062ce3107aa0f6414480c51b8a0a346e540c587d60f541eb830307b20a2402e80c5091e382c24e80a91bea37f4224844b1ecd37f611d805d07d60f541eb83031d3e1e7c3ce8421025604a428f84fd1d8537d6106876b03fe1de47388e6d0896142c38a81a51bea39a2062c20d0ed607fc3bc95b1034a1c5470380c51ce237f47344e078ed61de438a8ecd1d8e37f62298df5832a2e4a062c23b062604a406288c5049a18147b940c58fde1fdc3ce87d3018a056a3d3c3d507b20a2470a8df31c0e37f46de8df50f4e112c189805d091a231426687ef0f3e107a74fc7b3019a021a705ce9f051a39623d3ce151be6381c6fe8e0b1b7a37d46fd83eb04820c4c094805d015623143d387f6ab631dcc10385050a1615baad7c3d707b256b6314807704d156ae020831d032655eaad4c5df003a09a2ad3c6492699569605295a3803a036aad0c7f90499567ea6281deab3b) (ReplayFast.packedGroup 6 0x114421b806d1b7d3bfe2c480cb04321e0c1d99473298d3bf639981c7071d3bae3c38723290d3ba603b942496832d04a978b429dcf1e3c38e4edda89618c276bc1f928453b4e2fb86e49d9f08ccaa44eb5858a0a12183c0a9093a0c1a759c28d1f653aae2e784ee9c871dd435a4e318c9619fa714c64b0cf5386615795189c07194c24742578c32016c12b4e0186f20c02237c0a90c7611ba6fdc6192a1537ce30b844b0c653466065815488df127c2374c9d8faa0562633c7112a612f4621a843d00da118219cc03d006e3dfa16fce5f1b7a380c76782df1bf6327419c830f062638a219ccee1193a031419c833f17a11fa62268f4686730114303824d0fee210c20087d30fde1fe464e8e3107d204a40ad815903ae3d0437a8815041a1de41ec83d30a0214ec19c8f590d8a0b9c1728371074e0e6475587e918cd0ce61ea83d30a8a346216fc3391c3237ec16f8c9d9be63ad216fc607008a0fa41ea83d31c02390c7748129049a1fbc3fb87f90fa6056c16f8c9d0766328216fcbd106e20b7c7594e019c621af43038045018a04a412687ef102a0cfc1724dfb9bf63802712c6071c3701141264e199c3238941948ed29c07397c7018ecf1c363b5a767c3d507a60f12761c6050d7a09341728dcb902a1fba12acdcb0fde09342e485c505ca1ff412a4dcba5de20546e54e97a84e1ec44174e958436531a70cc3150626390a621c1310d8a13ba3f4c0c5047a0f541ec87e885bf031411e83d507b20f4c16f839918861fa612982510fd21e7431c80a7051137ee14582991bf6562c70c4e1b8516563474b4e13832a02226f9c28b2b1a3a526f0c609096e3246324867e991f0b9c40c87e897a30f541eb83d3191e32441cc8bd09bb3154c2774dcb84aa17341724dbd9cbe0b5c6de86070c0a18047018f711e063bfc1968dcb1d9e3b5a6ded59507aa0f5c6ec8ef1008a37847618e131be604ac76e8e1b0d9e0c0c18e8017003e09343fb87d310860564200818b032610fc0528dbc9dbb3bc46ec8de11d8637ccaca8e13008a0ca435d956b04993b0e7188045063a09343fb8843265e395624980de9c2b011cad24def802e009406d4de19bb238c4062810b1de2011472a831d049a1fdc3fa87b911563b0c70a8de1018a0114085831d049a1fdc3dc8ec310864cbc249811f07aa0f5c6f786cf0606005c01280e09bc3565408f8e9b1bc13b0e02d819301053ac6297841509bd37661ea83d71bb253d42f3832b1d62380c76b8ec31d9f0a2c74b4eb187ae0f54a7a8305008a3ac4766d5a111ad3b1e2ec85e70cfd3b0e1ea83d91d8d3ac61eb92d507aa53d41828dd90d6e3ac275fc0c51d77093c1364eb780b6022272ac3d507ae3bc40228e5525aa3764a7a86b7060a23143fa88ab1d631b947a94e559c623bc402295951d6223143fa88ab1caa3ccc74dc6bb0dc939567068e552b1a3a8a72ac045118a1fdc4218e9b1caa0fa499788dd09263ada74dc7f710860fa4062861907aa0f5c095932f11ba124c74d83031d6f005c01280db023e376a74dc6b70d9e3a6a758c3d507ae0f4c182832906460bf436783c11dd13a6e1f480c5047a1fbc3fb88690fd6210c277863d0c864cbc2a88f751e5e124cad34e85896e569a734c3d907a6047c16a4dcb87aa0f643258ec6860f154c23840c59cbe3a140628045006e372cadc40c59d0a37ac73483071cbe3d1c2fd80c509263d3475f8ea32b760a341828e0d118a12f413587f71de2376c421845107fd39de18288c49cd3397c742828f1bd63a8a6f6c3d907a60b52183ce5f1d0a37ac1838e0d051a3a8a183ce5f060e3a146f580c5097a3d341478ea29bab4e643184dcb9cbe03147428dcb1d6212f42588f6b1bd9372e7428deb1cbe0a346e543079d0a09ac73b8ef11d0a397c7a385fb018a124cad78dd507fe376c42287f91d0a37ac73b8e5f1e8e17ecad78ee7118a3a6c183828f1cd13ac6742826b1b7939de742826b1cbe00dc6ed4e73815211ba738c6170c613996126947107fd39662f382889cab0f541eb959506061b3c7b14e51a6ca1002727c31f0499392e3cf8e499076100271fc83d25fe4e4a6eac44308a2375270fc5df0cfd37ae1ea83d707b2107e14195a905010316062841f1ba337442fd85f91ca1374677e86071ce1107e0628e85083e0c1c72f8dd11dfa0114ad78f19049a1fdc421826b1bd611142004dd19d0a031472f841f060e37441f48045049a1fdc42188dd083e0c1c72f8045049a1fc497f83d707b2527c70f806b04d217542ef862f0d4619ea70fc045049a1fdc42195af1baa110c2004dd19d0a03146e88e1f0499374674295af018a3bac30b87f125fe18bc3f892ff1d0a56bc0628eeb0c2e0f5c1ec86a30c66112c6e8806b04d238ee2ea85df0cf5387e01b95b89bb30f541eb8dcd82720c0a6e2d5651016236232ec05d011112362f386f8860f0c14add848d1c960c141ea83d3060e0f04727448d860a0c24add83d507a6562c74a828b07823ad220fc41f091a0c14add8dc50cba39c418a8ecc8cbb0c14add95af063e39547398e4b0d7a19726e2ce51062a3ada246d5af091a3bac77e8e510c2e09ac6e8844b006e3b0a246c41f2b5e123435e8eb11b8a395478d8dcd08a23d7471d8f070fee125c42188cc9b9b56bc78d94a32b66376431e8e3f1d3537167588dc51bea39ca6e2ceb10d7a)))) (q (q (ReplayFast.packedGroup 6 0xc146df850f06123a347654dbf9c0a3d2c2fd8e35041216a478b8dbf1d0a3c746ef8eef008a100441e92ff19e63c7e2fd86329e3b0c1428487690eee1c7418494e31d89377e2a98f171c0a169c2d585a90b5a3c746b18d591e5a4ee478f8f3f0a863bd47448ddf092a5542796cf3f0a423c3278fc5ab0b5a3c1a78ec3050b5616b422b8bd10bc23a063b487771d01381671a8e050a223bd2702cf4b0bf637f26dfcdbf1c093c5e2888e349e2b182c027958e9e1316a42d684b1091538fe71f83fa9df7111c2218ef89d5f089c9a84ead847e17d4ab44dab85fe0e4261fcdab187d3aa61688678841308247314ea78fc61d82750c6190c2e389a749c73f0dc13a46226955528960ffa717c5ab0b5a186430b8e2e9d1f00940b64dab9b5615ec6d8420984123d9c1468ea69d1b1b3c740c71d26fd39de09c816c9c8f512c2004e4188a22332717cf1d27723a426e0c4511c7d082671a82090a1a370401e8e409b83398c2878dc11e9614347238e2f107a4bfc73b8f6d2ae6555430c8c269cef21143fc8f4b0ed21ddc38b8e771cfb0c7c1644dc19e96143472385031dee394c2878f050d760c7c6e04e478bf617e47294e41807e394a71ec64b050d38be7b88f269b6f186430b8d939c8e4ee472b44e7889a4f1216dc79d09ce1faa104ce3504123d1416d8f27093a3d2c3b487770e2a3cfc28385a71b6e154c7178d93080a38de6c1857b183d38be22984471bc63dd47884db78b4e16ac2d48da51afe366420285411b27169c2d48d6719ff54d46b64cf38b5616b430c86171d024ee4784477181da089c2d9d46f0229003e2a983ed060e215442b886f0fca003c27745b18b5616b430c8617099f39f49dc8eec88cf4c0446842db9e8a08247a587690b561ddc2d687150ee23bbc7828ef905b6133c73e85b10aa6119c77b843f088e38ac77685e1086916c673e820f0b561ddc2d48a950a264d9c75c835b067e33fa233c619047a17dc1f685531dee38ac23386b719e5133e7828ef90bee0fb46db85ab0b5216b49dc8eed0c2e111c26785b10aa63bdc1fb93671c563ae423386b7048233ca2d8c5a70b5616a46cc8da50a86028c5d744cf8b4e16ac2ce85a90b5a133a16dcf4b1df202a41f68db70eee1da438a85a70b5616742d485ad1ba600cc22982db1cfa4ee4776845d099f35546b68d671abe134426785b30b62155c2aa85290a4e4d2a16dcef908a63c142fb85ab0b5208f430c805b0c6622bc45992ef0f3a22ac6fd851307ee4d9c7158eb90d6e0b6c37247718eee08243b487151e8a3d2c01f85f91e8220f497f8d930ee1389e2d585ad1d1a4ee478a4d938bf2173430c8617184e144c01f85ab0b5216b41fb93671e82210445586e51b264ee475e83151cad364e73d83151c8d309e2d585ad1d264ee47904771894600fc2fc83e9018216ac2d487711e623d0441d88471c4e144c1fb93671daa09043f58467098635fa233c5a70b5a119c6c9857b184d38ae2d585a91e05389e2d585a90b9e1adc1838f031ec91dc601f85f91e82210445587710a25388e09c83008ee317e42d585a907ee4d9c09d84fd0d6e179c2ec86e10dca1cfc71183151da21dc47644e238bf239d47358771889a3c7a2e5c5ab0b5a186430b8e8f27723c5a173c64b0cf108262e58e2f1d4239047a587710fde08241828e21007a2312104ce3d1d4239047a58e2b093a0f1c1b782091c6e0b9c71383791c460a3471042e78aa604c43628c4310e6206417383091c411dc63b88e2b9c560a5c710477190d218240608e2f1c7a1dc41968e211c4e0a347118e310986141471b8e398aa6310a3b8c869108e12741e382091c6e154c1838c430c86389c1bc8e22841318243b885ab041216a41fb93670a0a1b341c88e2d1c72091432585f9007e4cbc22685f10cf220f430886a325fe18b2750c29b1c4123861bc832d078d172e7a585110a1223842e58ea1051a39ba750cf4b0a22142447085cb1e4e3a841468e529d43190c24e85f9007e4cbc41d8847060e0a347334e998d9e04e419783008b973a647508ea91d5a3abc2fc803f089a3dc441d883d108e4bfc18385cb27252386284851101821da43bb85a928e613247968f6f1dee3bbc77d855311c2521a7b7cf6f053639ba7b7c3e911be20ec4238f6f0536396a7b7c63b060e0a6c7334f2d818213243b487770b523cb47b78f5f1e0212642a994878e3a35faa39c511018218242618e30a84b1e8c429846ea8471af430183170dc9000e24b863b10da21bc429884108e2000c20153fb80da4da29cec63b0936154c2354f758b5616b47ba47a58f4a210270fc5d51c3d32e665d8bd90af632e27bac06d08aa10da7b8c499265d3dae64e88449ecf16a42d680bd0ca612427b1c6cf06013d7600e80d881e716a40798465175d03ce2d68ba681df03bc079879c9eb316ac2d48f1a9ea70de41df4f4189464cba799c35706b20bbc13185f096832d047998bab0b0e2ec2799c57b0b022eda797c20f040214340d34f2b81ea52a2794c54b1e3321f441e4e17a7f620ca6dfcdbf1c2d3c0e09d84fc9b7f36fc2fc8f03116a210c78c84009e3f18b435186789e370fdc9b34e09865209326fcce09277237e278cc0451bed3c4e2d485ad1e1f19242444dbf8b5616b421f8451088636fc7048f0780da10da781c5f90b5616b4ab98e09277237e430c8633087e) (ReplayFast.packedGroup 6 0x495c2249276a5271114227929283cb0de419b41e383c6079c0f24ea78b3e3a9ca5455cf8b0e4d449ae81e48fb71e143ed4d9f9b5e2ee42a18d9eab9b0de41e24ced9a5633b41b08b90ab9706fc96c55c996060b241af8ac49c030cb470055c7a2f63ea42289142ab8b02bc06c55c3809602928aed143202e12648ae55c180d214faadfc6690cd6353aadec1c70721535e9b2808c9fc7535c13441f383e618c27e6cfe31f9a3f1aaddc1c7078d56e61bd8300ab6f165c27885129ebb004c7ae5583a2d20c3488b50ed862e43b2426c04d2b051ffe3ff884d260d56ce2209148ab5f02bc070552f802a54baad4c0351f3d569e1bf8286ab4b105c29755a182720bfaac7c13502d9561e9cc8086ab0705b401280d8aadb05a419d556984b60d62aaac25b285d554601c80872a834d94466553585761a82805d00b226e127c803500b894a125c8055533a2721294806553181620372a97c01d014954b609e82feaa2b011c06e550b80da10e2a79c14105fd3b7676e83fea9b304a46ad54d7803a0a12748c5f91d21531e19095869d2717f47494f7180863dc26f2c5f91bc93b0e18a8ec2a98715e4a9647a780821e9a6e2c68b1b8937d62fc8df4a95f1e0ca9954a9843a5502a51c7332a294fb61d293eca8a30894a2847db87421f6a755c2271d5537262bd8dc8a93f047ca874e6f808239baa48c6090cf1521e01f8f70971f17e45c754738c3255524a3c3d1128d515607a94aea84f0894a495401877651829fac22728014c5630393149e23060c78853c5875e504219cc04506710dd61d38374a6cf16642de53578436509a9a8c21d29214d2e117935691bf0fa446f48dd87d22372469c23111a54c5602283fea33b185c30c919c9c8317e47205301809e12c49fb525f8c06560a7e1c55f091d3dbe23c810109b53d9e2fc8e1a9eb71c44a794f418b6e53e426a4f3180ea10da796c62108713c7603882129e2309841ac4f099e3a3c24788844b24d13c267848fc49e3b3c747848fc29e3b3c449294f179e2e0c4c194920e9e2f439c18a90bc9e231144222928a9e133f642218fca92af1b4c180495592aa255c2f84a9f843608941108ab2911b22344364a87950e150c54f4eef845208845da4edf8d1203b441a88330f8e219445f945502293b2e34b85f09d8b165423a94d70b8207e40fe85711d7b1dbc4004eab81d64ba49e94ea1843a1e349fa4e9d8cd21e0c3554e8d81da1a2426a45678176159c2474e8b81620a1a744c5a929b1376637a871a9b9306d46dc4dbb843a077a6dcc21d03c135de1b08bb49ab71af41724b8f88864f3a042cf3f010a2e3c6acc50b1e892e3e6db8447010a169c2d585a9171e14846ac8d5b1aee35e42bf8d969aef16ac2d485850af635da6adc5a70b5616a460b8c290aee30aa6acc5210b5636e429085a70b5616a42028d590af6356a6dcc40518112e3e04285051e6d2e362bc8ba2971704ac6ec4085810a38d42848db7082a115c6db87770ed21c7477d8f3f0b56357c2908f36929704ac0948ec48eb7156c3ad87b08b3b16ac2d485598d9a13f2042c0850a5709ac7444085810a065c0c98de6810b0524100820f034a36dc20a845d1dea3bec2fc8043080221143dd87d510761da42d385ab0eee16a42d68b8b171a2e245c7894b1d163724042812b1eb61c7492f408588320fac2ce815501de1e7410e81b508d215646dd8de71eb6021429580c3296d15662ce85290a4236e498a85589b930524100820f034a169c5c785a9171a16ac0218401108a1f5436e86cd09fa049c6e44e8b829216ac2d485750af614540aa86cd024e13f2740c12b2aed39fe36786f89cf718241734e6f863a093272dc60926fe179c33c4e2f81620abc1404e278aa63aac1834e09804a005c06c4df9800210026e4d3ad02aa21e45ca4d938b5616b46c94db78b5616b474493b91e19133e2d585ad099d33ce52b824c984f02c408f88f6917b010470445cb825655b2079c6190c2e33cc30886190c2e172c6e493fb1bf236dc71a80f3060a22f418c8c271dbe1b3c74c8e8106f238bc1478e9c9bf303cc18e8db69bbf13f428c45cb8c32185c2e58cf399e603cc1848db68b973a84229807b01e60c1430b86190c22083c3b485a70b5608043bb85a90b5a06ac38e819b117a2e4c61386cf1bbe4ee422e84051742142c74f85ca9bbf083c3bb8e7f06b24da400f82fe99e716ac2d68e5a917b03cc18f8db68b6301040ac44e7917a19c2079c6190c2e139c6fc80f31b6e38d41048ddf1c4e17142e68de50b623c246798511184e375c46788d710d21fe4126800509de154c28685ca9bcb01142268de489cf03cc6db8e350c32185c71385c50b9a14242838c270b62011427340f38c32185c71387770ed21c7410785ab040216a42d68149032e069c4b080f3025604a46fc93671cb73af49dc8e7a81e7083c1008149034e185c30c8e27032e1ddc3b4871d0b4e2ed42d58ba90a822e4c2d48baf0b8a17342d693ad0b621014adb80f30aee33cc2e5848b0a16377c613803b277537e62d585ad1d164ee47884dd78b8a17343724dc98b5616b46eb93b91b91377e2d585ad1bf136de2d585ad1b6d36fe71a82091e9616a42848dbf1cce37dc74285110a1e396c7298e6f0bf212541fd883b10d238e46ef8e4c9c0b02c41424ddf9c6a0cbc3678e809b7f38d43b487771c0a)) (q (ReplayFast.packedGroup 6 0x1ba2a1cc0b3096e03827c4d4391f115caea1e91dcae532dec2a18d30a7d71e249f586aaaa6b188ca9a543dae520a3ca1e5729a01a0a5488157278bf6112c02e88b0ae470a5414e90fcae175c8cb855439a872441c14a9010ae4b0a5414d9102ae470a5414d8f9a9f134794849828d22e9232e465940c9f033e042218f889197232cb6b4e0b8156382ab90d0ff0522401ab8fd04f22560a348dd4f7b85163deab8ec2911f354db6031936cae37180c8be57198bf64b32b8bc5ff0bf245eab8ac5fb0c02181c93e5713a2ce125c8aa57118d764c92b87c6bb0dcd5a361cc968cac07580c7d8570d9f764904228921eae173dec1478f78ae130a348f34eb39f163acc7d4570780b622c2a1cc28f28710aee15d966eae0b064c85248b1806e22c41265703a28647341459228ae034b940d554d7919a00e4a6b56ff85164922b7ec04326493e4e0208f92adf7180412656cf9f82493c898922900723904a3888c4ad035bec5fd83a31a115046b6796809c2f1e2c70b9410adf70ebc1cb8bf0ad1b06cc74a5681ad1a5a02b7cd053053644bab7bd05523820a3489856f5a112490c14891dcade71d9ca044d0b8746342ab78c019004e0382b77c2711e555bb6110821b16755bae0da857b1b755ba64c5857b15215b9e29e8c98a7d34fa435456e584e20aa2837c44520dd5b8e121826cadc3182c23056df84524d163c685b9268a545ab6ec0a129015b6e30c8f7281af035406b92e69e6758f479956d983f6082c09256d78f161aaab6ac0a108c15b4e2b884fcada30fcc1f88458ad9f5a34110821b16855b360a28518ad971c8c0da85810ab5576e3b781bf2bb60e42a1fd43f0e995b265f68361168d20ae9a8882b29195b1ea86859a9aef35dc680569983825a624fec9fd12c12fdeb63839b07662fdab63cc4107323492683cbbd06c2341aa79c38f29e60e2ab19d61f2c655b1617f85ed25c95b0e101820b017e4b92b60c0cb20952c3e58783b915d15afe16c88a9104a0dd2b5ec06304b15aee2c9954cacbb5974a4656b9873e0e8460156b7845e505ab5ac32321cd59ae110821715994f2611485b88ef71df43bd966b279209a2087d3e1021d599e175966707195746ae8930e8847018c2114b0d808e0292581cb0d158a0d8458156b38f0a3d02b58d6b1075a0ecc56556b195b60eac57c56af8b3213026efc5971bbd32062a18c80ad5b062c70356ab8276144ab54c019004e036aad1c0132b455a9e1d08bf0ad4b07ec1ac5685ad0a3f52b51c3b31f9d5a862218e7093fb28f41b089fcabb71df43bd813d2bb5572e0e195caad3f011402090d08d4317942f586a0ad3b188421e569b89324352b4cc4f90ae55a5e33393d8ad2b1b3c17f569381fa136a682cd051a7d59ae039966aad2313d429d568f9faa4a1c22592b8ad1b08a410e822316715a2e788938cad1332d46588579195d3efe7df844d08a63ee27dfd227089e3efab43cfd524ca114495c56858326437ab41cf5b193101e6010801d0026098497380789b3b43648728497219d326664c8d9cac4358acb104395872a0eac1d68bf8ad032dfc10b8bfeacf759ec550567f8f1635c2b3ec541185959ee544854114b159e62c485811af959ae3be876f0ef61d9cb355677944625ec1d589c4aceb02bc0568212ace7013c06c532b8efa1decb2c9613265559c60a0837b05f559be3268284acdb02e4109566ba73e09a2b34c0a32c9d599e1018356accb0fdc1f88512acc7004c00e80e0acc3165c2b5565fa91e597696e955eacb7007421c48f58af606d447a544987ee553c54c4be3aa9e2f8ca2454a983f60d5a9aec58726ba52a2b2cc64d0505595e0348188acab19a43358cc0aca72f4422b5651882e16e4a7c9466ac9f05a40d4564d813a05ec97c564b86c60b22b24d64306b5591e279853aac8b1bd407c564384060e42b20c04d02d958fe3228678ac7b090c1238354ac7719347025639835e15cab1bc375074e06cca814ecb8d363b2ab1ac2f3071958ceb1585f0a9e3006c01480e091a71664469534ba9e2542c9a5562f84b658bab18c76f0eea13cc37786daac5f0bbc1aa562d8a7614dc0c28438ac570fdc1f98536ac53091c1fb86d90be1589e1778356ac4b21949f9514fa29e11148a056238db21462b10c6810a79587e2799386ac3b13cc29b561b845e170ab0cc1090425585e10e8accac2b05f4a865613816a0a12b08d2b924ca110c943486190c25152b07c723036a1d2ca1fd43f03bd5836411948eac170de414156098f8e20a2b03c025003e0422b02c2eb264d580e8ed8451238958060c3835aa7af161c9a883b927ad4e9e9d385b6a6bb4d742da4f179e2e45a48508317222d57fe7c1908708a24172afec06d09b557ee3b387750e2d57e60fc856eabef0ebc9114d0586c23412afac5990b7557ce101835aabe308749fcc3a327f14a463c485b89f9b4a447e655ef88a2112c89a55ed9f4644e42289164abd7061413455e98c2e3dcaaf3c045265d561e02e95871ce157961c28212abc7151c69655e18816577e37b860eabbb1bdc207860eabb7050410955d9888e495a211c61f0845575e0c38358abab007c05255d381623ec2ae8c1fb0a7956e616c91eaa9a707ec98751cfa38a473c2228fb0a52711249454fe5828256e2442c88510613f3e0da94d32a093f269498fe51f9e11047e45293a526) (q (ReplayFast.packedGroup 6 0x1af418682e4a79b4f340ab56018e225802c17c731072160b60cd865cab3b016cace582b8c524c9c13457a3817a194c14247e7af46212a327c5650c9d1eae3d587e6b0531c1ca175755844a0ebc0649754af9706cc1d381e0af1716047e756b98f265f2aac0c28102025e2a7dfcfbf1f990e56ac083952d722fbac13c4b30cfd51de41a88650d1203b4a3b80ed106a20cc3e388bf02265dcc0608657098d52c62d594b0b04b1b4c1814fc38a3a3f0c28c53bb8d7604ac9dd41c1838213e42b6582389320ff2b79c37b06051376b7984dc9a0b34145dc579780925e5a088c11103d2045a3e5c3cf02e21f2ac10c2030719607e3c381b50b023a52c0ec0ed2ac553262db94c90ab9606e334974eac6b1cb4b1a5819876e503a9f4d3e927a559b614080b52cd9605e383871cb02b151c2dc58138f126046a5a976aa8eb0864a3a4951944e2894017494f92a2253c017580f84d6337ac06d64b1741602e33b934eaf1f04c4bc753dda7ba4552c04c649091d338e5bd8ce306be3292c03c5eb0bba19fabb3c4c32ece132ab8dc5f92e3560162529166b00719ac3378db48cef17a42ed8676aec30914bb051cd8e0e0d5a176c2ed06a5419e05181a8a04b40948e69143051a419ac00c6190c615ffe08f8b0caffb08841128ac0a7830fec9e08ed285cb186419f8633115e4bbc40a825900160b929b6c23d26d938ae7158512aff71484abc57f98c0a3b34b8757f78d7613babfac0450086426a9a3c60b268d5fce258804f01b55fc611781a6afdf161c10e94eeafdb1bc437585f0afd70f6434e877eafd30cb499357e78b7a07e4282856f0ec616eaa95c1c52a555ec602397b0afcb09ac22d57e391da1d22bf0c79f08355f7e2cc97dd846616f2240c72b0be212042b857db88ea1302becc1c70e660e32be5c22d07c923b6476883725b559861fa86092f954bf63b3876525f958763b384d8aa570704017448789e25874a9585390eda1c3410186810be2121c2b9447b88f65982bebc77509bd14fe26c84db0eea082c29f545d838e5172beac6570989540e13895028e571cac39785f0afa71a5440057d181fa137abe7c6390cf15f3632386490ad55f2e32485f0af931ac43bf487190e22352be3c5a50b4202ac3218472af8b0c84769579b88d65e6cbd557c38d2a5f063c786b4af7f173431657bd81664cc2bddc87f11655ee60269438af6f02cca2757b58652587abd0c5a50b425e82bd9c6bb0b42168c274488d8b42168c35d97ab111a13a2bd5c5a10b3e5eaabd8c0b3005d5ebe05796752646047458657ad816200ba9efc5a10b461aec9ef8402af571cfc2c553dfa7be13a2bd4c5a30b3e06542a5979d10d221eabd3c87f10955e9605680b3100111ae2d285a10c7611aaacdc5a50b46566abd1c87f0a955e86054846ca5ef4bdcbce579f83aa5e74446858caf3b16842d1812b09d55e6e423888aaf3312f406f5797827600babcac7950b755e4e3ca931aaf23017420e578f8d8a0b9297cc4530c6d023e04792f8a99b18ec2384dc18c323702297d291299a14babc6c7910b7d4e1634a93852a315e2eb2c894510015e261eb87070efd380e05e8e029f4f01dc7d35787845e16f2af7c76709bd4b463ca86950b8207f426f514fa5a209a27d0cfa12bde453a7d3c62908713e867d38f9f08863e82a84c3812a11540e0d9950329195e1636a86d10efd4b76384877f0daa14fa365d2dd06ed1b2636586c90efd5e0e10c83bb01920782bc0c2252eff0ec496d54db8432536abbec225072e4b6a9f2c0f527c95dee1d996eaaef31c0c38085f0aeef1a2c46c57758c963a2abb9c6890d555dc63828714a5fb109497e820b09bd5dbe16a976d820e1a7cbaf930aaed71e24aa1408d8a6601d421d408b811a000404557698f2216eabb3c64909215d96312877e98d71a243458c6aaec71e442e0576184860afabafd395057d5d7611288ca8ab314742ac8514aeb7089496d4edf844a1e2c76f92da90171a2c355880b055950a61129429021901c603884d8aeb30fdc28a57578d12232abaad429022d5d4e2ea85df0cf144be149912ead8b091c0bb817b2d895d4621a8071887601c4400574f84320eec0648fce8c9f193c244574d8c8e19e2ba5c76f0ec61ad2ba4d32724f64c72ba3c1492765547e1cb82710f161a2cba382ab03d207b4a8f5747901a4d7c412882f06ee079ca0652cb9e5652b44328810810b02147a54e81845e55220aec6071d01055e0ae800502ad4a56965844b25295d16095812923f130de6d18db10b0230daa9ac64d2a695c5e3039716acd7087cb3556478e12591ab13c70b2c4d58be385962eac3b1c24b0e54678d1e519a92fc03924bd587e01b88c4abaf1c24b0f4cdf8e22575a16dc3ef05b5323e2d08cde8483090464754e1a9d25382ae0c06d2b8120fe338883f07f538de71b8d7e950f2a1c4af56f7ae7e5bdaba1c0472e815caea1e972b21120a348b35741896a4fda812d02505360a5487f5025a04a0a3c803573fae825cfab84d17b2e12425aba0c29d05260a64800573fae4640141479022ae470a6cb91573dae72494c2239268ae77488c732912a9e5b01b47965739888211349455737a2c2420c14691d6ae6b10947ad5733840615bab98c49520e95cbe14691b89ccb181c0228e64ae435c84145829720495cb6021804521414f0e30180432786) (ReplayFast.packedGroup 6 0x205c97a861eabef211c41d9486a64305a428c52a9b0fe5daa939c607290d043e0f18219021d4976008885908e5488e1f289fc9fa703b47e989c928b2265a4f3d2a913ce497424f9060a2670fd41fb859b28ba0f1a868d78d0df141e6990856a9fc31e1447a4fd381d603d44878fcd945627224f3c49713cd3f1e13591989f2f0b2c1424dc187ea0fdc8ac855322d5279e252907884970fc41f98fcd04960c144f38dfd22c128f6175835506a61db4c104a079b8239024f3c24b07ee0fc493783f524ba5b4401485e913ce0b2c29689a5059e0b341428a55123a4724138988d140e154c1de93772446293c1488eaa93cf0fc489e96d11f2e0d844f38a3d14b13e5e1f88fc707e6495402e96d1129a554c0d49279066257dc4bd4a3d8bb617a41f887071dce296c33c8a550cd249da125d6d107e20fcc4e28a3d24aa3f1c89e80371f2e092c7f0836311e249d27cbc3f707e249bc1fa925d138a17b401689e705fe47ec18a831305b249e4868988d0aa6143c9394a3dada227142f6802d1fa628f44f382ff22360d7419f82cb226643da51ed6d107e63f4c8a68f972d7a27147f08363147a45ca7f0d6d1059614b416782cd1fc224727e9d6d1138a3f4c1849208aab31c1c7734fd3ada23f4c4e29875059e14b4aac834d1dce2962c3ad6d11fa62714c3a82cb04b65562c3ad6d11fa627147f0891d059a5934296836312993f86b6889a514aa042c16a9341129a087cc098fdf835a293a7e9c5ed005a0bfc904830913893e5e7cb8fa49f6f143c2644f9787ea3f4c1fb8fdf2da227142f6802d063a0c7c1848f971fce3edc180836f311a154c2878fe0ad7b00e40228fa4aab30d8c1ae894d13ce60a452c5541863e37f2a1ad54101114ba63b687630e31187e30f96bc947b17e44784a39844e1e342dc88a1106e226c3e2889526be28e403d8a3d12a21e3401485e907e20fcc16282852eb64ba44d48a49286a509a974c0290bd20a141f883f319a24ba4a1ac291239d4ba64d28fcf85223caa520ca0118ce2a2a51ec22707e60fc422d807b1473221c4a882c525e226a251acfbd1463161c4834a2d859a14b21e7c3cf07a2266a515c3f307ea5a4a296c52d1481288e0758a05844e044a4f2c5230ab5270e11389a3a5d216da4bcc3a525bd246e11393ea8a5b25e42968a3c90c31664bc3452d923628ac51a87850b0e218451887230a5a61ec511894987e20fcc22b452d836a61cc516821d0b3e0b2c4d183d10b6a23d444a8175110627942ad87070a5a2294773868b1471246e16589a307e60fd407580f51292246a430ca2b146a21841f883f507ee51742cb89c30dea144a4e1ca050fb6270a515c861144f1e442cc96b7310d21867e7867730ea25445158861144e246c2c99558944f0fdc1fa8fcf0cee2544515886128ba281416589a301ea289c2c48219019650d2c3acfcf0cee0fcc1fa986d146a08743c28a270b120b2c4d183f507ee28ac2db8895112e217c9ad88ad28aa52b4518945d140a5f2c24f987090c328c451385890596268c2328861118d3f3e51383f107ea36e6a78934e92a30fcc1fa986c92935a4c51542cbb0ea0b1c520894931260b2c51c85db0bd20f1433c866924852526c499875058e29041658a390f0651645158979005a008c2ed80290bd20fc400d83f507ee517451881b50b0250744a886790cd2541447587e1098a03046dc8fcf146a085c4a48e811479624ec3a82c714820eec4bc42cb859661d2c41d88131062652c48c63b26d9623e3e2889b0b6d62361fa83f7140e5174526588b93be273c3c1866907765e2ac0dca9d154a2a3c3c1981ab1130fcc1fb817102e627d46338a82aabf19a4aaf5875858261d2c41d8831549621e01683f100360fdc28a85130dea05b2c42c68927d6161cc41c57b15313dee7be8f7b1ef145e62a1893ea23b45e4186911cb10362042c08587151d62064c48579130950d6a1a80cb2f9561d61629874b0ff226c3e28cd0b0fb0bac19a587b87ee151c2a08a3d129260f45165875b0ea246ac3cc3f307ee61de0be8538b0eb51645158a390d1203b44bc94dd148161ce382962ab0e30e9caaf54598d3e61c2431c41728b21504431587187e60fd408384e0b0df0fcc1fa869509c1050e1f883f502861324531586d8d2a1362c35c76f09c161a6668946b1e554c0e0839302a2bb0bac8e641e583ca0cea805d00b22b9619e8b48319248961960be81a6b0c71bcc38d586186b2617e31287112b31617610e857b274d0e6e1cd955eb0b7161c10e93d8892302ec24858598c4a1c14acc58418d2a3cb2a70c59729c1191632286470efd609eb3a96189f8719247e186093082609c28a55e586965792c2bc7630db53f0e7e184b30a396156068978a891b175c2464ce5828a4c725b6cb6d19ca0d841af8ca8b0a70c746fe56918e0a5a42c28c7750ece1c72242c10109095c56b8a9717228617d48a0584f8f26605a672cb6306ba2e0264bc1810a752db664b8b6d06c63392bd6c24500da0fcc02397acb09b166c2af8518b0975a642cd584980860ffac23c5f90c323b72c22c5ff07f5610e24b92bab0831b34b304485890a20026fec6071bf95a7634a969cb07f03f4be9583d82fa53e6382853aa7e703b42a093f329f25daac1dd3b908b160e610e857b0b6d60deb979128b06b19ac2c293eab067220c0f6855ab063))))) (q (q (q (ReplayFast.packedGroup 6 0x48ba37fc5430aea23fc9fa46bfab3e5d6a210c3cb191e40b2077c3f307ea14b407785430a8241cc4b08a7b045a58741f240ef8a5a17b42ed85e90bc62a24b5c89550a8e25245254061836a16847e380650aea17b42ed85e90bc603bc10e8ff5059614b48478a89151626acb5c87230f0a552c1e8868f01ea255444a88a11e82151c44187b1114a1f2c2ad80610c361afc37f884b0841423e1f883f30a86150483984572cf541ce1f883f32d72115c4a6409f813e1162836ca8505a6249a7facff5151640e61d9878d043a06d49d385b70292225c9d588ad0dba27127fac54328f623fe1d983ab156225944ef86f52ad903be0da83e707e20fcc5508a8311fe2a943918ff50796086c1d98fd3205a1f844168c8f03be07842ad84d1007604ac893921b01de20ec939502d906a4d5a7fac3f107e614b4b5c895b0a8a115c5274fd387e60fd41fb922b0a4248da7e3c06507e60fdc633962b0a7261ccc3c876503f6488a64ed62b0eca0fcc1fb94d30a7103e63458a7880cb019418280f930e661e427285ed0bb6327270dc7070e31327637c93aa93fb086c0da81de938b1c8c3c3874a8c8717b42ed85e90bc606e61b1895481f3019418283930bda00b42ed85e90bc60fd41fb81b9138a0bfc180945d0c862a244aa870701f2312c11683c881f32a045458723130206d42ba83f107ea0524287871901f21e04541859b043a5f54a1f46438bda0c1401682ff0bb6190c37c83c907c2605a321c5ed060a00b4180837906de0bfc1eb8fe500520fc400d83f70a3205b4b62864313fa1484847916f051a478a4fec3f320e6454c14691d28c870c144fe831f0046176c01485e907e20fcc1fa9135228e395c88090090c0602a424c82950c86521c8a8883b2612211c13b8e0b054a13341e48679045a0b4cb0c49fd87ee148418f915e938b019464e89fd138a143c18f83f307ee48442909204993b019454485e90bc606e42ed85ed12aa3274287871a993b32747408a82993b4eac54586dd276e27bc18283930aea1e1464e859715021c8c3a588e310464cfc5068df506ba14b26fac0290bd20f6c11682cb034e0a149c59642993b16bc89949fd93fa0c744e2c3f307ee446429091128373019418285ed0bb6062c27293ab0df206e42a18305031613944e2819713fb0fcc1fb90bf0a4242ea4e2c9fd029e27144c449fd87ee0fd42f68305005a0c04a2e818b09ca4eac2ed86f905fe1c1c36e83930aea27144c48a8f154a085cb078ee70f062a724e2c36311fb06b429644e5805a006c0b641b980ca0d8c1af852d309e27ba032c57500ca06e427288fd0e362a2247ec1b900ca15d427288fd02d20524c39899130e60fcc1fb8c6713fa0ef44b08ab11436085cb1b48fd805a006c0b69879139513961c985ed005a006c1fa83f709ca0cac73b896d05fe0c04a2e89cf11fa150416489d30e0e03e247ec943036a168c0a489c52da2027c48782191fa6077c3ec875b0f62149447e494387960f44165899691fb0fcc1fb80c920d91d6e44185a30a4214a43ad44e591fa13941f989430a42444c90280452e21250e1fb8dfd223123f627283f307ea0fdc22091ff2226480481c92050c0e1aec9e3948689cb0fc41f983f723f214848fa41b980ca4eaa0aec0c91d2901962f6802d0bb61b742878e1b0df237d417f830106f2277c1fb83f528ba273c391836f30e6272c47e83930aea0f9c1f981b90a4214942728c9d02ba402484f9147220200fc0cb80a9052a190c2e589430e9e1f3c0d4982911d64c243ce807b049e0194078827682bb61cc4e5852107e63f1c7fa819702b93f1e383987313960fcc7e389430a86274c2cc8ee7051a0a6c33e91d09f8f312c115890f019225b264ec3f107e6416489a828d238506e61fb83f528ba273c1c983f10372471c82f828d227506e64ef87230e0e15d41fa83f7205a3b9c4eb93891f8e23ac8079157214620b40cb803f3046156c42281b919393f1e77385db0bd20fdc7e3902b0cf20a3c846502d87e60fdc22092849f8f176c2f483f71dce0a3414d867923c1386e1968df587e20fdc6fa8e1b0a423f1c8889037217200f4ba285cb0f9e1f4443487f509da17247374fc79bea386cbfa84411f8e37f484d4fc788820fd40958fc7200644542e5937d30453f1e22086071ee3065c9d64e1b87e20fcc1fa91ff23ea444c85d90392fea181c7b8937d0b9537d61f883f307ee47e488c9201217e1104c294dcb9b960a5c145902c9b97404414891069b8312fc07048738aea0fc41fb897d14c229ac28c821b036a4d5c0a4959e9033413c92482e9853644aa172c3f12eb104c601485e907e20fd41fb82e51b960c2c18490a5227a45648b5917702621b1428791711b82125471c887310da000c40c885322ea565c8839519050e0b2c1b7835d05d1372e7e3824b1bea386c1358dca9c3737d47e383f31c361fbc4578e25229a55cc8b94e1b87e60fdc97788150c3e5e3c9474df584960cfc1358df52359372e1fb90f72356181cbc78dcb1c35495619883c89f8f092c1f89255067e3f1a92ac3f107ee49bc1f9925504965e3c40b92f50c3e3f1a8cfc70706a90b9617283f1233e49d2b5ec33f2d7a5e3a8cfc2e5061a1af430186e511ae1fe470d917285cb0c34172824b04d637d61f883f321ee46646fa919e85cb17dc18686bd07e20fccb0882e4ad7b) (ReplayFast.packedGroup 6 0x19044aa822100c203041f883f707660d8c4e580ef15061bd428c81492b9d03be4c083b30f0e17a42f185db0bda19044aa822100c226040608029003616642c98a5f01b62a04a7680ef2f151906544879d0c822a0c4e585750bda00b41fa83f715160d744f793b706025174540903913011e767408a888c830734544452581fa1382268c35d13e901962a78f1907f9018603280610832124c2ed85e90cfd07361f883f703990c5e392872314210186030852509a10186030831700ca2524527895114ea105c1f883f32e72494a030c4d1062e019403083f107e6190429284570c86148c2d1851f05ae15d4527967b0a8a256c9db859713ea2a944c48a8f0dfa1e0c39188a9115a1bfc9c4875b8dba1c6a37fc39307665ae4296464387960f4416589b28a4b01942a083170aea0fc41f983f508ae131432b859714b625ec2928a4c8c830c5c032857507e20fd454e8597155a263454984c50cae1496391821d0a3e40e49ec852d0726423a291c6890d16139653a94591365134618b806514c615044a48a4488330fc41f983f709a2139420c849f0c82417a268c3f307ee18fc2688499211a1484838431780ca148c18b85991d02299a18bc0650a4a0c5a320c52120b110661f883f307ea0fdc20c44e5894a125c272463f87e20fcc1fb92710a42495a2e8c3f107e61134aec4525ac36148a18bc493062d148e1f983f50a4a2544a7689490b32164c29185d10a8a24fc4ac89531206105c23280cb20d1174629289490b32148c2c994ed12a229344bd8a49123a119406584e48a4b0f9c3c889490b32164c33b85230a4a15145268a5b14aa25ec33384d108ca2924a2c9409134a52fc48e452592ba24fc4b289590cce1344232895328b250244a094bf1205148e01680230052006c5228545129d13961f983f507ee41a4290907687cf0fc41f989610a8a115c52c431787e20fd4c05406580ca0c5cc3983e70372252452c43e78b3261cc533431787e60194b1583f507ee14e4101876d0ae6124c2cd8c9d00c906e6c3981b90a8e2a820dcd87930e62582097c0a32da101960328a8881df199c542406580ca2a2c1c9857501de2a0c3c88a270b26260452f8a81025e06d45368465283a231c542888929da1f8caae892681df018403280ef1bb214b416b89cb0c864edc1ae89ee81df2a2c1c985750bda176c2f485e301de255411181b909ca272c9d586dd1302088c3c2857507ea0fdc0a7960f150251743ed8a0c83730f6c16589ab07260fc41fb83bd0dea28344c085190292540a077c3f107ee03bc0e689ca81df0b5c9db89ef15161e141c9857507ea0fdc16c8a0d28ba2a044c081b501de0c5cc2e40ef843a1e141c9960f029237d2032ca8900c2019429682d70bda176c2f485e3013e272c1ae89ef276e06e204fc6f5066901963c98a8b013e2bdc032409f93021e143c18a8320da289c07796c114bd01964c083db15160b2c4d5806105ae15d401485e9050a0eec1c4973f2cbe2832030cfc700c22604030899500c2019404f85250a460f9c4c84525a2f22622291c57513122644b5c947b0a5913be10181a689a30fcc1fa83f709a1027e2cc809f127e15144a4897a89a34a9c2909282813f027c4be43e787e20fdcb5c852d075a25b40e6c6f52641027e1f883f52c36602a030cfc700ca0fd4030809f15121e442cc859314be2a2c54080ef025e29b4232941d20922a1406594ed124d04bea2c940912a226ac49394bf150903be1d9812e813f027c03080650b3204bc1d98a6b15621e440e69409019624ea04fc06100ca00b4011802900363f4c3e5809f0932166453383e70a1e1bd44e380ef029e253cb5c822f0a5a312c1ae89e881df0fcc1fb80ee87cf164c2cc8873025f4ddc29640efa18a148486440619f8e15d41fa83f700c203bc5418a81043a51745068a8b0e4a0dd43c283a72c6e208c0a488e327561b743a540ef80c20194077812f0f96073601485e907ee0734290900f075e0a2c16582852055073601485e907e6402414583af1f2e409a097c12f039a0a5c1f34419a4b6148492843e787e60fd41fb91470a42455a0e6c1d30a820fcc0e6852107ce143c14b909e87cf14841f883f307ce0a5c89a43e781520fcc01f849907fa20ec4208847115611c42e385cf07ce0a5c8a943e7a64a0ee437041cd87e60fdc277850f039a0a5c8a541cd83a607342a0821d0a520eec1f883f707ce0a5c89d43e78152168c1f383f7007e12641fe883b1082211c455847108da171c2e785d108321344370879d1ec21eaa277c1d307ee0a5c851412f8a820fcc1fb8fd30152027c01f849907fa20ec420884710d222ac23885c70b9e18fc320923b043a168c2ba85210a4613bc76d812b025e077c86287d90a1e229491987850dc1027e1f883f307ee027a077c3f107e60fd41fb8a8f28ba165c50a8a63154a0e9c7e987cb0932027e9108521243501867e380650aea0fcc1fa81b500c2027c5508a8314ea51644d983d101de5ae4296821b075e254454e878b25b6149407284da81df256c2a28949149d027e0308fc700ca15d4077809f14da0ebc1f983f527ea5a4c493409f80ca3f1c03080ef0a861bfc47f85410a8615d41f883f307ea1d6c07284db12a6292404f89228f970fcc1fb90470a4241323adc78d079608740da92db0a4b16841f983f7106a20bc0fb875b0a4a)) (q (ReplayFast.packedGroup 6 0xfc400d83f507ee033c0b484d10a2a166433f80e113ce299a268c06109a22ac4321867784521e14a5083dc8c872ac406784d1059614b411682cf0cee1e741f286430ec600a42f482850f0a01841fa83f70dfe550ca2e838f112e620c4c881af0f574d6cbc1479d8cee14b416782cb077a1bfe37f898d136e2864138882a8dff01849488897113622b445f87850cd223bc4b4899f0b0e61c233bc52d044e190e16689368c7f29fca2c89bc89cb1a3cb2844d1819e05a403083f107ee2a944c4824b0a320eec04e806102622624014801b125e0364064904f065a40f220cc2cf0a590f9e2d185a115010c5e00d80a50495033e067831715410eae07680eb09c90c5e1f883f308ae018412580230bb600a42f4801b014a53b433c8cbf028503be2cc84c281b7124c2ed85e907e20fd433f8db8819f0fc41fa83f70b5e036c55889910756124c067945d0b36146c0a483171529033e1d58061156226442c38785043a16d444b88ad26b6225441180db07ce14b41d98a1b0e4a5f2c1ba93b301de41ec06794c687cf01842c38785043a16d444b935b07ce052418b84d114220eec20c43e7892616bc1f883f70a36166c1f38393083308743c2806107ea0fdca1580d10e4258e49ae43e787b60b2c03085870f0a08742da889b117e225c456935b07ce267c16788ef14310f9e1d397cb30e2195c90e43ab80c22ac44c885870f0a08742da88951046036c1fa83f707560f9c165852d0832269c530945d291e282220cc419152913461d393b0883301842c38785043a16d444b935b07e20fd41fb85970a3653a42b58149035e07e43b181df07260f921f3c0610b0e1e1410e85b5112e4d6c1f883f507ee299c54a945d0b2e286cba3851a875701842c38785043a16d4450883707564d5c29643ab836a01842c38785043a16d444b88ad26b60eeca949783059e0b34499431780c2161c3c2821d0b6a225c9ad83bb2dd50b9603d824a85b30fcc1fb817302e2290206dc0db15610b4e1428143025f0b3c33c40db81b604bc1fb814907e214520dcc389071607e43b183e4825f1b740308575025e01842ba85db005217a400d82cb0a5a0a140a18dc10cfe372c2cb80ef2e3e0ef418b414380c2092c014949f1f1104be1d88fbc81b7036c03080290bd2143c09890a521820cb486583b105160b2c14290b281df0184bf794ef044624fa06dc5af00c20fd41fb813105ca0cbc198921323da161cc4083a528ba25d2030c02d07e2006c1f983f700c2036c633962b0a7261ccc3c876503f6144c28a816d0662488a06dc06100520fc400d83f701b604bc1f3978d1312144c28a81cd0dba05244e98aa5077203bc54e81b931062a3c39182d90fc223ac4e2874f0a5a195c16980d902850b660da89fd03be14b410c82d3125d06e603083e707ee0fd49c5856a81df04bc03080db07ce5e3455281cd13a6190c4c480ef0b4617b401683f507ee148c3c181b928ba15ac50a83010e424edc4fa86fd2d7d06e6097806101b60f9cbc68aa50f06148c4c481cd13a60ee41fb83f10a261b7432180ef0b46620c54781b50e464e2447588e3105a2794452412f81b616bc0dc80ef0a82036c16c812f12f50b6606d82d907261bfcb5c852d0756036c0e689de85b303bc2a0806107e20fdc16c85130a2a1b740a484191292296a20cc57b043a1e14b0742d981b60184268841905b21e343c2852d2d7251241e344d180c2599216cc2d90833073406d42d98dba03bc2a080db00c20fc41fb85150292106416c8587025e296a20cc21d01de01841f883f51532273cae793d70182195c264841914c10b660a486dd07ea0fdca2e94e90ad63a640d78721276e36ec3ec87e1104623ac3a589df143e53dc50040ef81b601841f883f507ee260428985150dba05240b489cb01de2a0c10e83e71516161c3c283b92c1e2a04a2e8a0d1d3258dc9db82d913dd0f9e06d80ef037304bcb3d40ef87ee01841f8851502d2144c2f685db21a1036e03080db310e2a2206dc061310e0f9a030c1b901de252403080db0a8615044a640db80c2252406d81b901de256c2a28a4e80c3018406d81b9129259ec26886770a5a18fc0e689d313120eac4c480c129e2165c552981f151d19de014801b0ced18fe26880db03722524b3d80ef00c200a400d85410c7e14b433bc2d301b118fe0e6867689a306e406d89492cf603bc03080c10aea13442a08a55039a18fc48e8a2d0cef15d41ed967728f518fe75593d3134a226ca2c87c519a22922268c0db03722524b3d81cd13a601843ce82cd2c9a134429645d18f1a1e1c55240db80c21744a7680290036166406d45d1837203bc1f987ab09261f2c33b87db15522ac4333863f0ba2110494b47db8f56212c03087e3018215d452a8a5b12f6199c3ed88fc90971eac24980610052006c42547e38f961f8a425c0db08b30fc41f980a108b11f8e2c98a948fb7086c3c596a28f571eac3e5c59900c200a400d8ecf01b51eae2cc8a668c830eccc0f41b987e60fdc29c81fb2c561d94030802907e24c3c0dc949f08b106e60dc987314b103be4c0864115060874077852d00c203041f983f515161eac085906d0f96165cb498a6d0cd262123e5ca8315161e144c0821d0aea0fd41fb8a5f0b36199ca2e944114191eae030879d8052006c06c464191fa03be5458981151217a42f185db0bda) (q (ReplayFast.packedGroup 6 0x82c080810503565e5c0d340298c061002011c227292d006e01680f90052176c2f483f107e6006c0118679019e04c41d8806112b62a7404e86691f91018601680612dbd04c6014806105122592067c023005a006c2e880f9019e01841fb8131307a0734552893b15162ab49f981430c7d0736016806107620734b6f892e839b00b40309781106a20cc44e88bf2a8e2a742918e9c80470b4400d802d00c2008c5528a391275008e00d802d00c20ec40118a35125d008e06783f7004660f4016801b0ba203e40309781106a227443295471506254453a841728ce0b144d94023803600b4014806112b619dc4b2401b81f210fc01183f100360fcc0e687cb1d02033a098c02d07b600a4481896512ba08941d886692eae04c44a941cd819e61cc01680f9005217b42ed85e90bc628ac18b895312aa25941d882d112ba1a243348e9d119623240f496248263516416a402d81f20b2c06780610bda00b41f883f3039a092c098826b30520bfc8fd92150886480a165c4190052257429682cd12060b2c4a080eb0d162594a6e893e81f303e422c80f90052253418bc0610513027412540f9805225244a680f900c22474165852d134a0b3c52a81431fbd03e6030824b00f6033c07c8e81149d03e648e822500c21e342dc8317113629243e29459110e2692014c0290c85036e3c78716805303e406d80290bd2047c16182d10512176c2f483ab8cf25caa07cc94901f10c5e07685b285cb5c2c75942bb90361fc206dc94901b603e6011818b00c20c5a06dc0db06c203e4161899b05760b444fc42bb945627ac11080cf00c20aec76789f485771e2c34793ef25222254450935f106e3cac149940c81f303e406d83630576033c06d80f90e0e59141fb83f528ba01841728a99151e620c4c283b31f790b96067915d02de0fdc1fa945d07e6319c1f3822105ca2a940ce898885cb174403093c9019e0bac8cf825b22ba080c4508837005217a414283890726545a169c7910e390aee1fb83f528ba0fcc63383e7139605cc1fb83f528ba273c11089df12da06761e581b51d2d03e606d836306c2033c07c9459033a03b44f582bb1391067606d836106c603e40ce82c31225067606d836106c603e4067819d05770bac12d919e833b036c1b0836301f20b0c48740f9833a03e407280cf005217a41f983f501d603b44cb89a922ba0bac1d540f9833a039415d80f930de0b4448580f5124503e60ce80e5019e00a42f483f307ea03e4172890b121e457417582d30757080c270876f28590b96067819d0e0e28ac16989b32c8a265a169c0cf0e0e03d453a964513910aee0678029137a277c49d80f522ba0bac53f82030576467a07cc19d019e00a416980f913ae26dc8ae82eb01ea080c8cf8a7905770b943b782bb07210b4e067870701ca01841f983f51216243c5188fbd01ea0e4c491986b2ccd03e60ce83f707ea517416989af0af228ac07c8061276a226c45f8e9c85a703d47e6868b07ee0fd4a2e80cf00c245741758203233e093c5158a710af24ed47de889507264d7c1c4826f055106761f983f5133603ac07a89132d2627aa06dc3f707ea51741b780cf00c20b2c296879301b64ddc1f29883042a08c40ce83cf05a60eac49d86cb125e16d41678897126622b41dd952887574ddc07583ab137a0b3ca0089b6879f613c06742d3859614b4067879301b60fdc1fa945d26ee620c0ce83e504620f3c16981710a4a24bc167981a8a4b033c3c983e504620fdc1fa945d06de018429287b1153223d4167878915591ec60308fe1059e5004549452580c224ec7f086ca85a70b4c4fa42d98e0e0d62169c0cf00c228044f98fe130e605cc4f7419d819e1e4c1f28231120e4ddc29240db8a5a033c16583f707ea51740c5802d0052006c1c983bd02da06744b682cd05a603643d8832105b2036c513897c85b326144ca872300c2620c16c47b1819e0b3448387b1019a25f4513852593120b3c29247b180c23fea16cd4ef131106761fb83f528ba0fcc165852d077a20ac63383e7003600a40c5802d02da0e4c10b8873029e0b3406c87d7036a067416c89bd12760f4407580c90f621f640ed47d7805217a414285db125603247f58fef059e0a3c33c8ffc833b053c10b80cf00c206d42c095070fba4d6c3eb88970b6a0674c44817301b6289c52f419d80c206722dac7850b6921ce10b83f707ea51741f98c6707ce14b41de82cb13be273c4cb8943139616040da817310960b34487484b81d6510cbc1482b872620ac4258217079e033c50089f3137e266c2c098730b4206d44f7950702e61f6416687b101d6244a425c21706be0b34167890f13ae0324c45482b92da0d7c4b847e3807250d2365c3f507ee24aca2e891683cf079c36540f98fc603e44d447e38d121a3c4db47db8cae5222292c061131a050c4b442e587e60fd4292419d85ca06723e5c0a51e111e762a9859085a7085c10f8906819f033c5584143844e604a067c0cf02860edc1dd896c8287176c0a1852d005217a416582d28dff089c9d7464380c2092a268c26904d9050e1ed80cf0bda176c37c8143005a0fd41fb84d128ba0c041e1912300c2274c4b685871f791346c4180611f7a2a820a1c5db0036018401485e907e20fd41fb85130b26166433f80e113ce050c4e3897d050a0ee443982ca819f01842ed80290bd2) (ReplayFast.packedGroup 6 0x20a44138823131620b4407882f0aba3cac4838463307e25fa153c0611226243c04f8117048a0a9c5178a0f0f0e09c4b2e968d053643f2153c0611226243c04f81170e4606d41538a0304e2523c414882710461f84416880f11c65e0c2ae84191232118c51b983f0ea33cac51442a7836a244c48782450f0e086c74a97231dd501860308247048a0e2c3b180f9121e0a9c2ba93f1068f1d442c38346854f091c12283890f96030403082a7121e1e1c0d7838b0e4203e44898e9511fe0b443d848ffa91208a41108987127a3a044c747cb922e0186153890f0f0e091c122838903f20e2c3b1872101f2244c013801901b2241cb9f8831115a1d342ba85c100c21d464c18579130d01863a68061068f160454642a7848e09141c481af0f9603e4489890f013e045c1e880270486006451789e312ee16842c082a71232036406780c9109640741a29034854f027c123824512ee243c07c8a2f0b0216843e589e307161c844898243122e0d1c3a88913121e027c12282a7238219a41688a36854f027c08b8913121e0f4412382a705a228dc3c186690e9a47c447f88e2868f091c12283892de2030404f8977121e03e451785810f96278c0fc81af07161d8c3908913022e0f4412184bf0b8247bc8de919314660d1c15387851d4d245e48985dd0bd6091475496f69227243c04f83b1077625da487c09f147e243c1d78992921f045c04f8a3f121e09c450e87cb13fe244c1ae89da9227091c19a86f5155d243e1238243048a460c8d8833f13fe2224557490baa2e5d6c4964909905e4d7c41a83d101d6089446c834903ed241e3c3975b26ae2412481c36112bd23fe1a388a491fb091c0f183f5029254fa47ac8652959231e3ca95f4915315d42bc85c1130d22261238243233d1f2e1238243048a0e2c1c4876d2be51d468c190ef051e46521cec1170486091413883a52305027e166839d013e0b3c3a885dd004e17ac12280190cf20364b7b83bb131d0e761678751073a1f2c4ea439d859e17bc12385dd004e17ac122801922461be43c983e503f20e2433c80d9073a5bda3e5c90d26ee2744a00896a8ea32abc12382432d72027c8cf896313b60d7c4ff474f92e6032448a46cbb00e5bda04fc247013d0e761ce89c1074a276a1cec3b7073a2872354c247048658047c8919f150d178e3c4868927c633422dad0a7061644821ccc4050991045e4448399022e0b0c1608919058a24c42da891501f21b2c494839328f615ec48245b58bc624843448229004e091400c83970d52232a08bc117021622241cc85e3004e091400c82c5058228dc51485b50d530364a1e45b581da1a243c482270d5653049f788c9019a1f1c4328a25022a3a3403d8449082a50cc510411791120e642da87510e9e089c3c685e328f6545c9a288c7106622fc41a87c7048a1aa407297610d06232c356866b287a2974060811700f61f2a354c2270f1a51eca8b9345118e20cc45f88350f8e0914ab18115290a030403d8a5d287a1aa43e5c4532902291a3a7c39907b61d3a3a8c36f07b623d4162875101da1e34a2680c9131516d64448399115216d41c986cb058a285a2dac399111222a4a3d82c50b6a285c07c87ca91eb178c1628a7691531e3411385e3115251eca8b88c7141603e4537857b12fd231e41a88650f8e15d4c0e8edf2eae51dc9788e8d094e01ec20a845f148522a62f183930d96282c12288a929820a4c14c9102915309141488297220522262da83990bc629cc1628a9b05820b0c519892d11120e4c1cb86cb142522261128689048a6074b9288ca90eb4b048b1828f23b121ce1cd8eeb0c8520ae3c397808fbb445c18590a08faf0304a26452d946e1e345558a170bba17ac33c8245078a262cb7b85870a591f2eb748a9a8f631ec44c58aab303e2a423d8c78b0cd2264c54b81b51d291d3e1c986cb0e9e25dc1d18a028e9f0e5c1d789728b6b0e642da8243048a1d3c3b382bf03fa4d9a3a8ca37072e285a3a7d5f50b691b2e123824507120e2c102876f2ec11a660fe94168cef0894bab4643925203e448a45b587320b0c1cc96a9058a16d22f1c1070d3e5d822dac5eb0bba19ec26a45b3b00e5caa26ac2452e550e6626a896713760e641e280f9135a13544d085b30f0e06d42c0815d1212178c77586690b6918fe07c83c48bc713544d0821b12cd0e66013801912ce178c06080d9073226ea2f6c0c9209517a6168867a8bc716cc12298370b66412a2edd72f2095174616880d8873316cc26a89a10f0e607c4d680f9133a5a341cc8587136116d616889b48b6713544d083b1137514b6060968c8a4b091c926912d062a47ba291c58528f51356166890904860b3c4da84d51332091c2ee80270bd600644dd867912ce036433480c920420cfc82044d5848e090c8cf89b888b31e0c334874888331e0caaf4417848e05a419b40f9838e03e21ccc21b07324b6c4178823036626ec392948d082e3a5414a9488882f08cca3e43f78d320afa1fac7510ea61d3a1f9c21706ea161c4149637113a065c2da43f18eda1d941de8af707190f9e20b885f10ea13543ae95a4879f0e341c483cb8ca2381218bcd6f181a16046b142cb8c323c7a144c59b0ab1092e7eb844925110736825923f03aa431a098c21d0436086458540f9848e09143998390819f086c10c891880c3161c3a6402d8036)))) (q (q (ReplayFast.packedGroup 6 0x2484496821d036609c49658f2b08c62044406889d10ca251c412946729061d4c39087290b6e16e449485750a5215ac278892480bf008408b805f14e6261c138821901923caca35949280bf045c075805f00c20e4c16781b112fe030c51441b180c20e4c08b827130d23cac064935f280a25da067c2cf00bf262c4988021153629dc02f8aaa81871e344b7405f8192544a010c027022e0a940108109019e1a8453b8aab1262262c10c81170d1e1694030839300be030c54880f9142e1c940d980c929065824a4940c39262262c10c811701d601841c983d10bba17ac0da87230b02030c51b8787120e0674417816f114a1bec484894313ed030e0308393022e0ef450b80c929064d4c414405f955624c44c582190b4a045c07589010b4e0f442f7802b004e17ac4ea80c307a608d43cc81b1142e06cc02f80cb14ca09d454881c90e6a084c0b781f710520e84553978913ed09d62ca954c80bf06cc10c85a5022e03ac030839307a208e408994b70f821f0c9af882310be4d6c79593e506ea52b4be581db04ea017c16e85810b1205443d188532b2d06c610c811701f22a440da858101925e0c9f094928187275455589311316086408b868f0b4a2404030839307a20f0c51b80f90f0e241c5489451106a20bc41887230b02030c06387e1105a21949af88ad114a1d2c3a681b120f65084a3393e50c3a1ae4c4840cf859e0d1448280cf123224e40308393004e091400c80d9078a03e449487230b0250f4a4443458d9601840138019059e03641e280f911ea2604122943d068a29f44bf878712f523d608b80eb12ee28fc5178219019206d42c0811327c25e0a1a2c245287a01841c98117044a26041a281b51326241c77588350aae23d24c0c11701d601841c98a971306209e3c3896e868b089408b868f0b4a01841c983d10bba17ac1a289930f0e241c3918835105e251c9af88a502de3cac37d89091286209a1a2c225022e03ac1e88247048609140648641205252dc81d901f068a2abc44488268d970b3c365497d822e524ca3687c7143a2324477407580ea3c724bdc5812e9d25d63c4941292e3032c9a9496f819251324b6d1b1221e0a3c8f8496985b639224b3c105005d25960da821d2991258e11393d492c314dc7ad870905fd17a6059804f0962037430586490bd10566000800b02b11ffe10e98348c6f164c2e081fb2a19187e3ff861e8c6b18dc2e2863492bf00d4709495d8c425d924adc4fb0d9e051a00dc01b2f2d256600d97ec92ab006cbd8448180361202395c01b0e55121e00d848692a7006ca95495180365de24a7c01b28d1253600d970081af006c06b494980365b0a4a1c01b1e65250600d95ca80f3006c03c493f80365a2a49ec01b1d9503de00d80f69277006c9c641678036059a49bc01b268524ce00d9390925f006c9cb492b80363e62493c01b19cd248e00d92e6923b006c972468180361a0248bc01b25b100be00d802e8be3006c2f843a187424cfa489c4b31e1d243e1238243065243b2413c0610726045c13889e113fe03e41de896f13e2209c4f14903851e0a6c80d48ff9ffe0a5487548fd8af63a82120c1290d7a090247dd185051a4082413c21b0b02190414a8eea8f9700fc80947b18e0a3b9a3bdc22330291d4603b982a8e9f17ec727439d85660e72365c3c900c11a363c895f48c470504b7945d18c0e5c6a2aec5fb1cdd023e0bc808e8a5b08a4bfe452581665fca176c17f05d913962579346890b12fc06f44198d2e1212081c01b054a045c08143f59bbe14721cec64d26550e6e2a084e486ef188c3bd41bd837a52aa153c0fd1001008e3c4802283cf240c4fd41bb822e04b615282d4813f1a2c3c494bb26e5018608b8247004e08e41228019013e243c489806103ce0e6c15380d92e7e14941a383f5083215443c3890704e20e74392882f106246c487e902326be208c456803d1e56523c1bb874911f625fc0f6812d03763b0c23a82ab04a246dc346925c8a4b027c1538019004e03641cd8913121e045c122852504e2408c296897701922462296c11704e2241c417935f10463caca1d948f13063b144bf452592260a9c04f8061121e045c50189150e9e1e1ca2842a787365f7c0f38061121e045c20c827105a20a9a20cc9730b0e284a1fac9770b0e28ca1cdc913048a5bc436542a780c2244c487809f0bba17ac1228679238219a42968a9a83cf0184489890f013e045c013824500320a9c4bb897304e21c94a8f898b03ce1744b9f41e78e4a1e1c1cd81e729110a9e15380611226243c04f8117048a0fd450182710366523c8de8829104e208c3f0880f11c65e0c20c8919146e1ec43a843f5854e244c4878117048a4d5c417883126be208c403948f0aba0fd4b9f828f2de2165c89643f5822e243c9ab882f26be20c44038823291e157445688350fc201844898247004e00641fa86dd0a4a1f2c06c874f11fa47cc4e045259226243c1fa86dd00c244b4292828d11fa27023e5c913048e17742f5824505a219e4b7b913123e25bc408f8315092612ecb6747b19226091400c80fd307e4f44ba086ca8abb0a9c0308913022e17742f58245237a3cac505855d23820a8433c980727fa1d3a2aec061121e009c12280190cd25cfc50b80d92e8260fa153c09f121e244c03082a7022e25dc4c189730e4609c4a1d81bd2a3e) (q (ReplayFast.packedGroup 6 0x8466c4345868a127470884951dea013c2ef85e70b5616a41688def01ba13f400e8f3726d23c341b98f3e868b0d143248f2686e7169c2d585a90aa614846cd85831b2d0d262fb85fb1cf10d1e7ac8eb8868b0d041a1cf5109363c9a1a0c5a90b5a122c7a884a71c210b763ed86b485571accbe442538ce619d42f842418de61bb42f841f7820204140b341e1827259020efc32103264eea0dec60309421cfc3d2840283770c0c17f832d1df906be4b081810a7104be0e387331dfa0e34bd1933728b900865ef85811999006600c8021127103e613880eb102220d409740218032008410c8992804300640108a1d01f2264c08b80eb035e239403d96e2835f2a5c4c981b5019201841c987c326b607846e4857f154629a43468aae8043006401081b3132504be15587552ef9008608b827101d609140978ea5022e0f44123824303ee05bc010835313fd00861a08020825f045c13880610726204441480c385561d64a41402180c20e4c08b83d1048e090c1228373230220a41a181f6803304bc0108117054a0b5401081af123e24c43348783022e1a2c061890d00c20e4c1de891500324b7a0d7c9310cd21e0c08b868b018624340308393054a0b541de8915120a162496f4021804206bc1a281af123e0b3c48c878700c20e4c496890b0b0608a441888ad0cde21ca0d7c2cf123201840d781bb037a18fc49441bd80c20e4c3c3890b106222b441a87e1125a08a406188f9022e091c12182450e4654842bc88731f7a41ec3a5865f05360a54354890521d643ec488977b04a609020ddc0c3121a0b3c48c8787004201841c982471d8a24144838929043620d441887230b0206d43f088ad03be05241d041af859e246401081af125a3b144828641125106be1678919004201841c981170f0a0f741148831100e22b449a878f2636195c150887304e215e4321412f835e0b3c16e80c30042018408b8019025e0ef40dd87831316285c10c80c9291e533cbe541bb822e06f40dd8ec5068e262c50b8a9b0192523ca6795f0868f01841c981170d1619a4a0792df142506f608b81bd12f606d43349783142e58343ec41bd80c20e4c08b898b037a25ca0ddc0610726045c5488a0f0d1619a496f412f80c227541e3896b0f0619a407c897b13990066013801901b200842ee85eb0aea55341a38475025e131a0d7c061037606bc1a483c501f20d1a1a4c1bb035e01841c9834912ee51ec4c3434980c20f1407c88f5022e03ac0308393104d06be16e8021004e006406c87951d8a1a540d78977145e06d42c097830fb2220ca1084630d3220020d7c061078a0f241c98247048a08943c392db106a20c43f088ad0692260c064837502ba078c0a483a1035e1c841c843a18e961b7419b43758f2a51e21a4c22500c20e4c3ca834928f23baa1a4c24528790d16c03979285bb0914b5485b284eb0324a88423988763c22096c58328f5030e09680c283630b3c1e440c38bba009c2f5801901b219e4123824501860c7c186900302a343ec14a91208187030c0d88151051a073e14a917e82a3030c123904301860c240a890188363091c12291b3061244320a8c027003203620a6c0c12e55030e061812d860a1b2a061c5eb2922009c00c80d909a902ae03d81a880c703ac4b1405f83fa4c3a010c1170042017c0968063044e1e2443340638042030c0968a7d27fe3a34031805f025a089c01087890b3e045c1228143296a16dc2aa855701560304a1e8415022e1a2c1e882470486371435594a711921bec293894702de0d241ad853d13d902ae113811701d61e242cf868b07a23344a5b87c1297214a49af88a5055a0d2430f4063825a00840618a7d27fe017c11381170f12053440888c926e6559403180ab2b2e2154a5a888f0b2216da055c49b093e3aaa031c11701d61a2c40882ad1d1a018c9b993ff01561e24464956507da045c345878911921ab42fa863d10220ab42cf83d1048e009c11c80190ffe0a5414780d909a6400c36187ad114d0536113811701d61f1c089814d019225fa0a6c22701d61f1c08981150f1222742db976b0b3e0f449ff8e8d01521274224814d0a5207dc0e785911116211ca669597013d0536075868b029a23049af9373055a565c39d9306829b1a2cab286ad299a1cecabc412d9272030e010805f0186045c48293511136033e45f88ee8187017c11380210f12045c334949701821a8c2ee85eb048a0eaa02fc0c300be261c010805f13261e0c3cc823500c20e4c08b93ed0cd223bc4b988c301f222b44c188a92a09030e08b80210d4604b202fc02100be030c48a811727da24e2061c05f00420864064897c80bf008402f89390432045c07580f900c20e4c06494932ac61f0442f8aa3147e29f454b945519b629a202fc02101f2045c345805f01d6537202fc78300c20e4c08b89290e461604334936e8043030c02f802100c20e4c067814d02a225dc4b9947b01f20d1c4c94151844e01841c981170192524c3e2889b10664d44a8b8a3e829b045c07580610726261c519896f0f0e2a8a061c05f004201841c9811707a2241449088f9125a245410e85a501ea1a3c07c8929036a15ec06183bd127224349a8878529861c8cb598879112a2594c2e866d0cbe229436f890f08d205440a6861b26d9030e030839328f6246202fc05f004201841c98117120a) (ReplayFast.packedGroup 6 0x214a22451b810a4dd2276c085273d133e042933c826b021409a4467810a2142232c0850efd084e04282128807254438c43ab810a01d421c43438bee119c3724341986a100a107c5f908010806058949e834b1b3c70040859e7e3d2c042844d1cc61d2c04240f3a6660fea042c08506823d143b485ab0eee16a42d680f31dea3dd40d28913097213fc38a8f0d1e4e3cfc79b85211af636642328d8a834b3bd40798f571ea23cfc2fe81a50e523cda0d2c0f31dea3d5c35d83411e8a02147ba8f0d0a42143471a812b0aae13b2079c5551de902161a1808501e6374a042c3431bce0d047a283f9010a37c410785030349021673180450686379c100808506823d142808de32a7a21143ea85cb0a3503ce1a1820101e5083e1a18df10402378c35d863e840310fc1a1820f0ed2169c2d582010eee06ac6f3871d19310d0e1a18f3f03361d547ab8e630756554a1a1cf3f06823d142808e63006e02143aa83430a1637f40428ef7099e38b43db87d10b95133eace982d099d18fe6e38dd3008a190a0d2cdc70dba06940798dd3008a54f442088ab1b86146427194230c7d03ce6e3808506823d142868dc3008203ca2abc6bb010a21a4ac441a586823d1410787690b4e16ac1008777087e155c6e9850d034a1c5464c455787f2155a079cf4b01e63dca3d2c0371ee51e8e25d93128eab114c7a5474b810a37f2394c34109fe3d1236fc6bd067e53643fd97c48c8702146e993251be118fe2d585a91b9e3c6c6f145578aae3d2a1a3c037068e54f22ced53d10e621122abc43f089a1b7a1a3d365068d15561a08d588a575194200451b8a1e370a1a3c0371d6d0d1640184008413009414341e1888e1e8a042c08504120d047a2834703c2364c2818e67068a0c1410787690b5608043bb85550e3214842868e530882357c1a481ab1b8e066c5d443498092028c73b4347810a20321a2c7a50f5a3b52042c08503c307843aa81e11c4208241a08f45060a1ddc107824f06b20c2c726850b1ca6010c7358201034e1da47a5871d01e62dbca718e91059e600c73a4209841239e41908e2084130c7418f8e4483c30d0c2aa8777041e093c1ac83430f4a0d047a2850302920c141008f4b04120d1c18f8e1d1eca3b5409c81e105fe062c0d58f2f0bc23c149fd844d28e60d1479043479e96052410483411e8a140c3bb820f049e0d641008e671bee393402681391cee0bfc0c581ab1e5e178472993fb089a51cc72b8345af7615321a1c3410a1e3d121a0c20f0b4e16ac3bb8345068e20e41a08085049e0d641a1835f19f634042a1874a86871ddc1078341010a093c1ac83470a2220e41a2818b0b4e16ac3a5819b19320b2428d843f0662155c2958e52868320e41a2818b068215d42d385ab06860d242898405193215567b6831f1cd50d261a383430f4a0c140a48209068a062c7ac813b2c8237fa1a1c8391e960d241a2818b01e615d42d385ab0b3a0d0c2aa86b7193210fc3198f4b06920d0424988b51166210c45583fb1da63c122cec839068a062c1a085a70b561014413451b9e960d042498dd31b8e17e43214347868a38d40cb8f3e868b1ddc1078347010a093c1ac8f4b1cc603cc1a08493068a38d441c851125aa1ca428d82c906123ae40228e908a37169c2d4816916810d163bb820f068e021412783591e96398c2fd8e6f063a55dc3fb81270fa616744a583450d9e1ffa1a3cf4b1cc617ec1a084930aea18fc43c8149063a1e9c28d8643068d21e631f8e630aea16ac2d48e35114e0c7c18488791da9229e3bb87690e2e169c2d482c902d22d1c5d7857b176921e678d85128cbf0cac0f0463f90f238d41a084051e96398c2fd831d0aba1e9cabb87f70fea04ac3e988ab02ae07547ab863f1e2a1ba439f865e90f30d0420287770ed21c5c73185a70b5620341648169104d14ae7a585f90682124c735844d07f620f497f8f4b0a5651cc73548738f761972433c4511bf920e63b487770e3920a635e8ed2904f326479f4825908e21a471340218042161c2bc8bdc901b0c7c7ab47ff8b62049c4a5832d05fd0d162d8815702560d123edc19700863dac41c47ad863e39323d2c30d061239e23d1c5210d525294ab74755863a38d23a5c74b1cd51d4e37a87188e97144496a87298682124c77c87291d911cee303831d0c851ca630383090c851bce024816c8dbf3bec2d585ad1df23bb42298f071ba51b2e2fc8e3e8aaf3d2c079834109260b2c45a8843262a3b6414c8f011b7e0c8c2ab46c380864f32354c521260d15562ba83430d6e0d042498f6d1df2155473546a1a99a0034bfb4699806e5fe2336cd690af6304a32fc5ab0b523b4478d8f5e8c87579ca388e248c7f05241948041049a1fd4455863f1eb255ec6ff463f8aea145a31ec02509f9187e56d8ad50af22b5a30ec5f900864cba30dc5430a8e35822f7ce250c0e51c4af340e38d121e249ff80e30d5516ce076868928c5155e0208f728aab180c9e395e68a530d8467a452781620b1414044d5b01a34da253cb210af22c6a245c2c5178d11a65c68b9a86830d042d385a9080636146be85811835100e1ee8c210af230621eec57b0b0e36021a2c1d71dc90d0e715851c86830d041a2867d06850e863dc895e86833c4c1a04345874216b42d4834509123c9a1d5c05b00ba36da1d0c49d1c220dd616880de86e7))) (q (ReplayFast.packedGroup 6 0x327600e843c991f010c7f54c518e1a18aa61fd3dd201930d605f81c3078930c630595909807422c14691de97f30a348e44bef87aa084a56acad505322b5414791be95472a8c7d44aad955a0f225d7c76b0efa1ad20f9c61903e637ea551caa31f6520fe41f828f053246e247dc8fb21f12ea63b28e42971b04d409f851896430f141e482eb07212c6e022984695ef0a3c14d9030956317ec5584adb95b63e6c1498f9c95b70a3c14c8fae95ab44bc8854ab1806e561a557c32d1cfd2ab61958a3a955742248b382972485252e808894b209d2aa649683c4954f403414c904a94cf299c4a641df806a077a552d14922c211247d14aa385163f02550d6ff23c92a768ee828b24852a6e2029238907f440c14991288bff17fc39f883e95333ec41478fa2952f150c6a24a95923a00bc09a81a695270a6c8354a83ab6644e2540ca8115062fbc1d28c0295231af48b44947a492251c8ba4a8fa5760a6c8414a8d8c1a104a545d015052a442a544cc992d063e9cb004a879a92353c60285871a9251ec6934a85947e29fc1ea87b714fe0dfc1d5439595020e52541c39707622fe2540c3af07760e8c6874a7f85060a042ef965a94fb29ec5c943a987520ed41db8c028783191c33f42f585ea0f0253dcd2d06c233ba53ccdd5011527064e08a77931a0c7c8734a758d9223da539c649100129c6504945694df02e4ad34a6d86f20bf42f38e8a94d702e41434a69880a1462533c04d035128461c8872d1421299602695ae94c709ec1e24a6185d60f1252fc6692985297661f85870af230c252dc31f1cc92966388893e94ab33949934a1f87aa1194267c4cf143d293e0b1802e94931db452449e593ca1da2526c6091497191433c46278c4e1c5c3838268947f194451f4a498caa2822523c7332b79291631f937e8bd717ac2ee867893db00744f64a418ada1cd251fc381050528ee1c883c4947311e44004a379c3e10e251ac5d50b5928ce27685ac9463525417f4a2f9bd607f4b0985df0b5928b6120871694571e649d04a27944e3e04228906e94530de49934a27a0b241942258f7e835f4cdc0d74a25a8ba166a510c647143f1cb42f84a1da9621c342f84a1b8b0e2f6250cccb5172a0d7c6784a17a4f247ec93a89cd233128563058e309427088c55b42f985f20e44508c7310be1283e82d8f77032e3e12506d69b21b5282e7f98ffd092e3fda504c70f0e1617c2501c2a5022e0f6413c837f123a084a500c9530ae127fe14385e7060527ee4ac95fa93f3142c38d49f791563b4a4facfa522e6114489e49f38e2611924f8c64b0be127be202867c93db00940c449eb8f5e3a424f4c4650722169c38949e786fe02e471e49e586fe084a48bc0b5021103de48b80f7017d278e628836116a9278601f89a893ab275482549df93be489c223921a93bf1104226923093b7487c92084432459275e01c85f92b0d275691f9235218e056c91d49d381a2033456749d181922fea4e7c8011f4e3c224e6c5f73061272e322867e9393093c06285a7069a19142f849c7849e031410989230b5926ae4e389ab17f5271e1d883af182527064c690a0937f112cac349bd981e0ebc69549bb863a55da4dcc189042526de304867e936b18648c749b38c2e26a24d8d25f135f249441e496b92d649124d6cacf07762c624d5c3bb1a5d26a62fc8edc81bb1b2406e49a7947a5a024d2c78f27165564276826893433b9c38d860912a1267e09c802e933b048408c82129337019cafe49998dea0f224cbc2f504fe00ba4cac3c92b9a0cda4c9c9530add079e0f38a3a8d431a84ac94991827a06224c7d593066d263618e832122d1262e69c836119f126263a28743259122f630288bc930b14842a9884710d2533400684ea93071a0429c49818d7655aa4bfd7a70a911c663bc876b0e3125f6382962c92ef02ec05b85a892e7458495e8315241125ae19490c692cb420c4b0d2bb053645824aec5a705fd24d649a895d20e20a348e8495d851e0a6c8134825a2ce458c3a291288f9f1cac2b8415b8256075401d88250f9e056a4abc6bb1715228e93d86a18d5e3c6a2e9c5fd0c760fb42a986bb1146174c429886f0d41252e14c8947852e424a4a1c0f7005e13f406a895308fa02fa1e1c46507aa0f0a49cc31d061242f249bc47d0ad924d68049151052a4402498c5870af2302a496c1c3037e00ba494c7190e020bfa492d2ff0c69241e0cf81a1120d248605d848e923f16f42dd81fb2aad24660cb90ce922b5cf4b08491387ae05ec10949118d165b92487c3c90715243637a833a92174e9432584c488f713c423d490989e2165caa749078d92513a482c6072bcd240608182be91f30abcbd148f580e601bc109487980ba112c43c48a98076075498f48a78bee4bb243cc193006a0222439c123042521461c282129073180c9e7482780921eb2406c0b90425200e39283a72fdd1ffeadf8d4b0cde35ca3fdc7050e391f463ba8625054e10e2042c0850336065c7c74085ae0a3e9203ac08500e91ede042895c8557021415547ad810a563a3bfc085304d191604286448eef0214af24769810a59b23aac08530491d2e04297ea8e530214bd74715810a4b72369c08512ad1b2604296748c870214bc2463f810a1b222d6c085229d16ae04297888b53021499145a7810a1b4a2abc085126d04fe042813e8aab) (q (ReplayFast.packedGroup 6 0x1dd43bc8a1c92431924490494b97de0bfa193c96b1d5a45a419390a08ca3252c54342098ca20e1c10487548ae71cac2b94d0b8d760d0a1cbc3971a162ff27b2c05b0c323d9213ac22704e93f2607594b28dcf19bc3734d019a7a0d746804fc7941250ba7dec3c50656291a78eccef0591203605a880c9cbf3bc47328e5e8fe70a3c85845558aaa3c72273c4e70fe53ede52397a328b93ece8258faf93a64e3a0efc5f703bd27ee16880190d6a1a4434989fa9f4b03345814fa189260dd264ec41919393c9ebd1972a99c33f248e7828f1f41324e3818f2696d3324c5b48b7906be33827cdc0810ee13e6619f903a93a327445834f9790023434082843a8ef7020411393af0ef514a62948d34936b185c4da4dcb9a5e2e541b08cf095b71e1cbf14735870e1cd2551cadb15452c3e6968dcb05912b36b588b0f15993e160648f81ad92300205bc0b7091d362e1058d8a9eff0eec1d78d409eef02dc1094f758856288450e4991858a5e8a428c99110a13db6113821d15653dae2c08da49ecb4e6c3184f198a3214cc78c4c978606564c64b4dcd866a373419d4f619b8630327afc20b29f12fde23b8800874f2fdc1d34f598a16553215dc36d0576093239ac6510e6910d67d384349eaf08b43cb83e49ea314447db4f4ba51214849574f45860a0f227a0c3e1147e119279fc1fd27b53cde1958f529e674414807829522d909f613e82be9e5f1a7c98181072ebd3cae5048358886b337c21a8f310c4a0d6278fc69f1e3d3c9e382843a9dcb458495d828f23ad2a867728aa105320a3c8dd4f21851e4722772cee522e93c7e08382be9e3b52742f84f198a32147429896c69e2711943db8712966f2cdc9f68b329e1b28241aa41cfa032073c8864f058a06130a780d163093a455277ec66917793bee5c8866917293be61f083df147e107cb2c92d708ca0d444f246e99b920c0a070c0b101c11b8e37485c90dc53bde334878312f5293e0b58a4e88cf04642334ef581623bb6159966e9dcb441c149912a9dbf24f41534edd8b022c9a5afc5410a8e2d7a07dc0fb2c253adeaa793372fb135e66dd8d3c952f35e454b4963997632f44b18aec9a1b24f426c43a79d6e34341d38d409af310fc6bc4edb8f5e5b6a76cc297212d3b56b7c924e9c43179c710494b9a9e349c1d98c04928f11348b242e9928e0ba44a54ed1a3d60c4c8634ead864a5ad24b5c96b225133ce2fd861919e5373e6e78e639d5a398a5c6cb8d07e93b2e8b2908705364b12174c29d05d12aae8b586c522352a9e5558aa705360a748944ec9a2aa127c8b34a919522445a761c60525993ae6b9f96f49d6f2fdc6004eb388f24c2a756c4a32e613aa621384770be10be60df82f894931dd45244ea78baa4f2a6e4c13d1b913a8e29984568923130426f84909d43094c349862a941b1e44c0b4a0ba0160c745058a0d093e12948664aef95e62ad42a18aee9d2f1af47564e798d5e49ea73ad6950d9e2fbe0a0813d17de0bf2735d139300a4032733c5012ecd1b862bc86e09cc7417424e92589cb33c1cacc869b054d31d663a854318ed395e1dd83af19592a5e54b8d48827704ec3794e5382725b32716ce2d2f453936841929d093a4ada713c0451c4d39262c28c129c8b1d64a4441d3a47e42140e990e09c8742440e990e89c7f0e1472c83029217177c2eb85e7121538d6b1183f49af32a5c6bc8b9c9c5b54949864e2b8676298419b4c8f807e323a713c03d00823fca36dc7750ede1b6c49e4e218bb219e270ed6610985384e86f9083253a4adc0ad92ac9c2324f426f45618ad215842614e018c1612bcac84ab19412253a52ec5af14b9275e22189d6936311344d84997848a265a36fc3210dbd1a6618f869892df0ebc4b7402d83fa00b20cec21b03391ca60568728945f112c558472f857228ba36bc2d12c7d0f762c283dc83771b3c0dd438b8e5a0e2a0b2c6d702c911ee397847a926f071449b4dfb82fe50c2129cdfb04a537fe25a97b683030604b484dfb85a200626fbc09b012a028400c802e89db093c276484b8432212a6fac3ed24b91afe10c86be884316042104df18c064f020cec5a103391ca600e872882bb0ebc0ae477787ae1dda49dd63d127537ae9b092ba9bcf02d405c85a89bc717bc9324a83950645826efc7851a8137561ab963d1245374e2b984ff0ae1373e94f90850932499a2b1c59b0ac614624a7d63d129d372e1b18b9299df34b41ae8cee9aef35dc69e4b6999260d741b18b688a5314a45ce4dc98282084a1c5c2f3071536ae01281c31b550e2617883889b8f53140f14dc3968615146154d798a8a35e24adc95b26fd3706340853a9b7f437c8b087a7241136eeaf18b829b73088c5bd4b998ac214623a3c7850e8d2a5e54b85410a8e2e6254bca97170d287650e846492630134070416586fa0bf20afc16502be00ba276c0c509d91fa63f48ef08cdb12bc6484317862e24c43364db792a615b26cdc28d1f5d366680982912211364e14b828b205d362e10180bf12452fce1d48bd507622f921cbc397075e2fca6c0d70d2bda0a2cb014d699de237f472f4d63a37a4144146912c9ab3372cb8f4d398a16115a687d7291a6933ee8ed828d210d0e0e1c183c499f33a8c1468e5e9373146c4dc4cf587920f14175945699cf4764146916299cb117cb4140d781ae5b6265fd3852a32) (ReplayFast.packedGroup 6 0xc46166831102d20f22728c0391ca134066588ca3195e23f45eb4ccd948e0f1a5bfce2b0791027604e9112946b0b341e4444585ca409422289348db3166c811441785865e8a115c76d0ec629320bcc09d02f106ae783950b0e1a4e1a0bcd113260208ac0d5817b02fa05e4106820b199a105c202840b2cd2419c38d850d0aae5e1c166850d0406141c2b6820d05a21b6451a8b7f10e928d643a863d1a01105e889804f045606ac0bd820d0406333416682c3082e247406a9313146a09b220bc061082e0f22889c22b2db206aa887ca8b05ca112c49a44d18bc21342886cee904d944261d883af1881441e837917b0bfa45f2837c5fb0bee17d48bf4cb997ca161466c4b7fa0de2dfc65c438b871617c257bc29d20292a2eb848a8b15ee5c22761c24d2df63b0a847d165258a0a3c8ed4e3f8426372471f4ccd8a220c4604e81a8861f0c3c88b8311225130ee91f90e10646458a36cd63f2ea61b625bfcc3b0afe333231ec5af211e38da296c52d0c792c2e2968b7f043e2c2a0a3c20b028e259a819c28f20652dfe296863d16fd3fde14791b489eb009427a8dc0835f3d6c0d74e57835a0f225f9ce5717e5284e2a18c2c92bb403484583291ff118f61138a12891f18f424742fb85f6257227ec56109f91d2e387874a953f2a7c59c47dd92721f7279fd3811e7e02fa538ca711f8d379ea8091071b111e9e87092bf22c61e9c9054ce989da09a261dd06f17bd2c9e1af8ce8963b051c0fc81a68afb186474843dd8eca3fda1a0c3dd0682306c61d857d185d129e2538b2722122c72253cde7094d44262be8b2ca20f540462085851b6544162c1858917bd379e2c18577165129c64e48a70922f379c0b342b98572245a85fc9510e3940e6896830923dd3f7e7ef8538945b222451645d38936174a2d9c7830b653af64b596329bdf548c1934d85ab4637ba1eec3dd1b0938fe05c8e3e85f300ac17c472f8f0e5dfa13ec0ff04f91936102872e857b193415e499f848e267a4f8c24513e1294e00c82d114a527a61ea89e8939f10fc4e740f7812e03da54dc219286d212e1e8884a945b1c1c51649c78486271a4e4c2471391108610d842093e72a6c64c45ff894217fa36cce212e9a1e6c4f9447d9dda42ea0e9c0a908e1062633e8405031219f481c910106763884ba981ad060a124c21f851302d611f4ae288f7015a115c0e995b71866364a0e9cf5d096e074c75e843c88fb40e433e8189058242fc2614189a2020cd419d90390cfa04e4289816b2b2a1b6423e84c31eba0b54081818903f608dc2dd87650ec655a44934189a74629d4751816b2b8a06240e9876f2a4d11f636c82d50206118404a826b1bee02f423e82bf1e361dbc8528926885310a451c5101a1260b2284bc8ab0dc53dae8da828d208930ce7b58c39188215e461950398cfa12e481c833b060a12fc249843f0a06425a81cd039013642ce16483271cee448a81cc67d097211827bfd0b3064d31967bf8f8093c7278c6324429885240e26ccc7672979364e9338e6522c5358e6c98d991ac53f7e101820b1fbd06267ae8163031229d287eca39087943deb8e8f9ca12f425c732921f21db0a5c82e5097a272425c8b450e9a43e399489450dbaad2082ca9350d184b62402747c0151d1d432677684649ed73dac2c3857b1b59074e25b8e092da507360e681d2a18b192c9de50c1a25237f490f50bfaf46176a85ecd8b06ad14d629a8212a177082423250b9832e066c7ca50b3ab42448a7b6c2231ed942be1358460a147096c16a4e298c1638a4814c0df0bb7428c81485da9eef033456542bd857a584a490c9211eee60226c9cd931ac5429612d8cdea0530a5c1459028a147403488182912251427e135983aa12f40348af803f2e212ec62bb8bb092d71d944b55093b0ce0c6c18f91289b4b30e42bf8da4a123089cb0b508f8b0a15dc619508d94420e3a83dc775120141de4a481aaa0e7116cad6826c9b0b59e46c2421184221df4400507188964a22665c0211995109e213869b09b141be65c85770b0a2f727b0c80109b61a6c21d4c098db205148374b3f967e3d846048543167505960b29671146541be4b3906d927a2002834d05f09fe247a82fc5370a721d94a6941d783ae416e01d80412019075e850803d1ff107360eb81cc9fcf4a547f35049a63a3262729cfa72616370a71ace531c69410e00b95d49fa73f4c2e891450bee4502820d2250bde44b2087c0cb021d40e64b384de85f70f5417d457392a615ca6f1cde322c140be6c18547174128e60178967147140b61788df6a05744a40ec900ca04f17bc90f46218c4256624aac96712aa136a6f7c0191bde2552811c5131da213f26d3c7d502ad36166c2857f1b4d32065aa8c81190d075e0eb81d91ff13b46b55851c861f3b44191830f217940863ac93ea9ed73dac6d9501b8b3214727c7c03900863e3a38ac24f018a1784af587149b873ba498e95ac9af715146bd4c9fad0e327c22684531f89327e934844f1fb10e7e64f839f2d4e304a1cfc3b9073e345a188c31121412cfe6e185470a822cfa807cbbd0b0e2d1a805c7850f1236d24b3c10112cd3fee6e487549fef1d9c3154ff592d614ea7f0cff3051a42ba7efc0bf0d013f4e2e886050bf649fa7e6c17d0a763ab63b2876d0eea28725f7c0cb0221251e4a39138950f00fc806496b8eda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d4c8a296e104da1c6c13493271932378a118ca351cf6192c161808f050a3a3c1939190824b0b1c118951d0249397e29d85390c4a10e2336c60b0cd936f67c18fb1051a3e8a673cce721092ec63c790be8de31bc438d4bafa2264b2224ac4950c39281601b80411f290c8e86f832322c1258e6b6878d1a5910c6113946f1409109e108869b09b218a413642118422177c2ea867907ea08442f285df13410a2614491650bf244e2144c5fb0c0e49a2108c69b1002040410581fd09b210c4153842704220a2458642118d361364218880103fa082c08082110513069c2f281668423109c2ea869b054e1364218880103fa04045d79591269e18a42ef820b0bca3cac1fa807b01ca10bc31282110bc253f48219549051215d48c78dd905fe1f744b142898baa56449c582050ae20a225d7c5e5175e13121fac5e50d36136421382a7086220040fe810107ea2ebe0258dbc87eb1a6c26c930b084e0a9c218842f100207f40808bb1175e17542ef85e10bca397c1fa892f19310fd6249892f29fa410c1fa86f9060a378a72fd3310cfe5caa724caeb01922f5a6dec92f014935a619d8c3782be53f2601d591009621840524bb18d360a9c400930b03fa170c0d682d4975f1a6c2ef97a31fd12ab69c598510ca913de19b81e52b25120627b848094bb0c2490747e98fd216242c18c0c8fd339246b7477d980645a23b9d3271392337a38cca5d186d15de2c38edc88d34ee41aa43c383060d4a103c4690b062ec206dc0c101b61fa46de82072b1a1dcc1e98aad07aa3b8419a839481b71fa438c8ebf01b61fa4106877307aa1df43b581ff040e0f5c3bc83d30182141c286853b0ade17042bb816929ea0f0c89182c88aef3cec1eb83d907a6326405085771aed036e16880c1175e036cbcc8dbc81b70b443f480db07aa0f5c6b4957f1bde0b226b4d58d0fd21dcc10383d3155a0cd23f4c7e9087e0314127826d014655d472f83050a2235a272fc3d707a62d923f4cf3b018a093c13685110fd2144472f8493023e037a72fce5f07ae0f4caba8cee9bdb2ebc6f6501388a617342e486328e4f401c27f9012836f1c9c17081b6a3db098c7e351eba5aa24a215ec4d9057a136a8d9c2af04d9036e3bc80db1bd914d6101820713c9071e29a8464826f04dc0b641c5838e07148d949439b921ba48d9834b0d9104fe09f8942a3cb0ccc2888334a3c746ecbee51e1a39e09e417587750ede592213ec5f1126609f24f6c9ed1019386e3c98e1aa3a72454a858c9e9d5b3ab429b51d183fa082c0d34323864648f28e7c025002a09e44805097a12e21028e4c7511dd11ed62ae81930f69471e2278dfc9c9f181401b8e4e8f6b1ed404551c380da115405251c1b0be0d52426c467109946fe24291bd897e32aa8ddc4b90cf919769cc865ca37312e461851b7a62e055a439c11b10e546d625893129d3f011cae288f7015a16a4a974a1d943a449a2bbcd9f1c0e27cc6408eab0aee539c74f4a058226281458551b3805e0984181410d844a04328d8c25f057d46b612e82d4a3570b548cdc2b504d946666d994dd187138de1a682688c7b18f471b51918e360b228c0d3372a9e53fa02fd18100bd463e3c789cb0d69461607293d0a307143caa64a2d947a599c39882630ec628b238bc7170d6a1c04381825280bf109497e805f09bd0f9e07692f107ce1f028c0c4250ece1dd4ae8517988ea130ca6a8427080e1caa6cdcea30a2527d6aff970d13ea0a5c1488d9b08a6442a864d509219145c673d83f729213ff6168850f0986132c7f7c64929213fae7f78ffd051e3faa647ce27191d36e66dc8d3504422e726dcc2291b7145be69a8b9d06c632ea8b6c7f511561b94ab386bb240d45aeb238f60992b0d841b18c94a2bb1e1c3a65159809a023c0b65157894217ba31bc59309e218dc2e0876d2bf143de58b80c918213fa6b0988008213019c0844c2d8a8a30b20a3c205028d3af62178ebc93eb5c34aff829713e93dee7bd8d9ba1ee0a5c6cd4fd19fd2111c2298fd0a29f1034029514d83d2202a7f4d29908923fa2233c08f08cd021e04393991be5432e3b298569fa7182cad84e439fa654dc7214fd3a196413c0ea92469f731a2c4654f9d9fa63ee48a68e6521de016c7ce514dae1a3ee4aa88e651f393ee67dc9124a29702c49df51478b360d0491f5109aea60b9c8464fb9a31a5c1c7dc4c01a21235041dd8c009e4f3c9c2635145aea6182c2f582e7142145066088d2d1ace19046ba513b9a56303c6b286411ae544d63688518a26745a4964829b211544be545845305c944b620684869b4b600c6c486691b0d18f631e8da48e6b169c39a846484b3186412c46d18a6218943688712a2570a6c8d351278f6e10ea890d7132271409e8139128a233090c03b802ea22b4a347ed91672e4e4b12889d1df051e45a2503d21f24823eec5039190a11b018484651059a565b7c6b54fbf9ade5b7c6974cb9a3fa4a0493e89cd2335289e14e8f9c8347093c06281a3270616b24ffc2e5204a1144545438b865a2842188c3111819027604e8fbe86235b7c5fd40b9817237241c289fe813b473c1488a26811f593404e811f011d05e697d838a811f05e423082cd02f2327c4d58311011e05e464f82c3035205a413682690bc2568490f912925a637f25f9c3a917e5286e50d91051971286e6608a1b1975) (ReplayFast.packedGroup 6 0x127438f97a09a6b07ac7aa8e0f1a6619b47794d339e92398401f8d330fea1d3a699c5a30b3e21fc79e844d0a912c8e2d0859f1862124c25c97a11e861c7e42a886f111e5ecc2c68f3503aa141c7194499893257dcbd040298c0600a438f93248947383c7a184a31de528b6999959a83eb181413e41eb83d607d433e8493096e12f47528f251de65f1c423883b0ebf241473041f585a25e647308ef31e9207ac7528f55008a07d479297c710b21fe43a741f585a212dc06f41ebaa3a03ec06086570ebe16942d081eb03ea1d5c69a8a2d096e4c2c6998b232692363a69ac2c52a3934cebba80fb090a1aba235c49708d534c62cf8d350b4634c42d08d331a6e1e4431b466facaa32f43378cdc80e701cc1308e3ea3872a9c71e85da9243239c4908dce80eb01d421b4a67808e299a8d8c0a304d9463e4bb801a953706d454d515d8cd20ec446551278cd24faa889ca4906ad0ade15b82d4a1333fac14a829b21313b0e4628ec2a2030b5434e91b0985b30b45a350dba1b60b52864c14f218d1ba6108959930d9031606286e8827f031409f4943818a250a5c6c0c5171925de06289769d3f031474f480d818a203250ec0c5143921ce06288729d5b03147564ef9818a3be285ec0c52191119e062846682cb03140b250bb818a449a05cc0c501711cd606287349c7f031471f4917818a245a23ec0c508f924860628920a173031485d4fcd818a3f327fdc0c51ff5037606280dc841303141044f13818a3c4a6e4c0c51b91292e0628a4a845703141154a4d818a29324f2c0c513c926e606289b8948b03145224a33818a28ca4d2c0c5134923d606288f4939703144e5499d818a2672413c0c5104d0eae06283aa80eb031403a47b7818a1eda155c0c505551eb606287ac8eff03143bf4645818a19123b4c0c50ed11d5606287548da7031436946c9818a1b22321c0c50c8518fe062863e8b5b03142d64e89818a3a22848c0c5260916a606285a88b4f03142d3451b818a146a09ac0c50269119606284648427031410948fd836a23f2817c45325253e16a8684f12e653d3606282690b5a04847ae4f47982234546b88b1728ea31c279dc0c917e13c8e0648c0e9d7f023c16a4cf599ea5ae4c148707011e3b9c8514ea9932e527267ad84f0e0e33d2734d0b92d09133e3b684ce9c1b088c10b8c1a988f0b046234b098432086c5bd808f16112dae5ae835d16d5325664a8ce2952b03144068a949bdf03140d48099152937b6117892e9bb740bc6a64c979d5241b2516c0fb01bd262ead6931d27710e2e1c583c4847310fc11c4779881e144a15ed5252f460af23b5cebd1ec117063b995ac87af1c1c51643d380a239da118c0c5046108362c08723106222b4334915c83ff2e6c5cf8b3d15763bdc5d140db8126026449640c587ae0f4c06280db041a1dac0ff87790e3a13fc29d8f3b034e3d1c64c43d793160f4a1eac55d0fea22ac18e873f0dc50f4e2e0957501b608341ea81ff07ae0f4c0d3851102d2376a2e0d575018a036c10683d50ed607fc1eb877907a63cec2e08c992c8e14ec64b85050a0e0cdc6edc2c9077e37ba67ccc112a7230e254fc73f0d31262e28680da928b0fb4054942487b3262c5d340c5928a0f64062824f1bda047c136494587b225147348ebe928b0f6406d82d12f310f661ec807b1d7d14f67c28b0287b3376c7068cf90ef2036c22a820d0a7a3cec7a383d50ed60f644a2958b1e463d3424f80a30e3a27ca092c1252cd62a7a7a3c76b03fe4c3a778c093013200ba06dc0db1e8d37462fc951a81b7374477880db018a00fc79d8e47a8e6113472342df84423ee206dce0d01b60b7a796c2bf1e3e3cb2149c29305320a2c85b4293a14e0a4c84c4a9d953a5c0a813c96709b53fde4b58dc09f53157c7014087889601740434a9d953a0a647fb4a9da1fe0a4c8924a05953a459a3f9d0e50fe6428201aca05214200d47d14a279ef2289c7d44fe98d160ab27dec617088e18ca7cec4bb01bd3dd63008869119e3dd27cbc32d1ec5153e2d781970a9d3dd6337970e914706bc45146e7865217f435d931910d2233c373427d8fea22ac1948e9a804f009c13e4535840a14d272cc5f92d4113d600b84f484131d8c1044c8f81423962483c0db120d1ca606d87288aaf036c2ab4b0b8096470a1c4c3f9191d06fe0df83888a5b2c2c2d7852c857301bc15c40fb85a203ea426c0db109908a611485af2822023c8484f4187aa3dd2248c205092121461ea88509dc324f47cb4eddac7a42f24aac04712a938667de83c88aab01842aa4cd787a63d02604c24718111c56ad6871494eb036c53a42098ede0822537c463284127b62c9976292e710d47ad4231901a0a120e3c7831ae9049610b821904362ada07dc0fb2fbe19f207dc2e71cf6049438d867d0c16192c1188a6f059a1e6c05080fb2b16124c047865719ae035405e84c30aea048c13582c3147e582c4b989ed0e360e4c53e8915038e1a0c5b794111bc635e4a3d88cb1b5d25ce38d80a1011e337c8e08c99122a285c8b089731cc908c61668e7b04620b1e38d9100846319f41189863180108c6182860b0926409a092c64b01f619f42498e7b021608c418282c705ce17543058461193e04944d58f9d1c320abc46d801d30fa09a2163c67d0c9629bc1188305092639ec04782c3050a522cb05801d05ce)) (q (ReplayFast.packedGroup 6 0x15de0d08a948ad32b142a28b248acf241c70a455f8942458a2a5c0371f25133e1688019099e27a2255c041095514fe7ee873f1fb513ae30f8577165215ec59644ab917a1fdc3e987ef10d20ca4bfc93190b024c7a251d52f008e2c34ae2889f0a350d461a8821280e701bc0394499809a09840c393270d92267a24bd5c11619112621186d3004a11246e4448f8162543a244c87304d9120e13682c519d111ae3a5802688930ac4140443181d610c2221c2d1003224aa220c2a5022e24ca211c2b32cb1107669e8b830a8634ea001c003294d106e001884a86b7000ca5b432580061f3218ac0030ec10a8e00188a483c701a4a7e40b7862a0b44336864908ae01b405b89b71c3e006404d81e3091210f46cd82a30ad214c415542a3a932264a0f1c66d0c92115c4db8e1f1d8e10940f18ed104f9078e2419022816f0b3c336864908ae26dc38d80b70ace0aac4c883c507920e44590832b226902de2ba82d1062a19b4324867f1d8e26dc21f86b10cae0e4c231876d0aca4de432792e9016e0df426f8425091e166cb0d85c3035a0f240fd826b0a320c141ad81491f0233dc29e81e30fbe202442e82a31bfa12aa18ac66d08c109f66fb959883df26ac16887e9062e07bc6b78b13181a34a46a480c90f0e513407280ed27a235420f7c3170fd226ac16881ef0b0e2c646978d4f01921e34a2680e501da4f446ab41ef84520c5c3f489ab05a2304c5678bfb180a1cbcb6f88350f8e09f408a807b03de0c543c786f52c9e5dc459f4315ac9e33e20f7c9ab062e2fec3f48c0518261e14114872f106a1f1c0f796df0aea0b441e490f7062a33d4a3f8b3e862b2f5c1688acf23022f9cbec95b91e7509f61688acf01ca03b49e88c0683df0b445678cd1289a461460341eb9ade2c4c6068d290f0e05764b781ed02b9017e1688019134219cc06f40039e7a07bc7a4819703de000c02185a30b3e1134794820e800707ac7858ef303de000c02f843f08aa112202fc00300be142c7a1860d0b4a3c548da841b1e9e3c9497b939c83df38cc1928f491cc211342d1859f2ae2210443f854883d707ac0f780031e6a142471941eb862a07ac13e8f6883d70c542d285a30b3e11040cb81ea862b0c54779441b8886000a18ac003088607be79e83151de6000c306841b083a21ac424842310da214c20a805f1c663a1c0f782431bba01ac23591b5087e566c7a4446b8006017c2858f43009e183427185a51e4a36dcbe3939d092e3a947a7979505cd107618a832488370c54bce83251c650c562d285a10b463cf4220841b09d613a40028314883716942d1886b10de2124420841b083a17146fc431580161724725841c834b18dc3b2846a80bf000c24c8e330a1e1264719805f07f2000c2d085a30b3e128c0d28f4f062a3b8c19885091cc23cd4482883b10d213a42758c430d6e049c760937f25aa3e5cbb4931d2a9e365a18acf4300be0fe42518e0f0b42167c0ec853e834b017c1fc8f43094612647198e0f0006237c420888f062a3b8c0d285091e69069602f8e0f11be20ec43480030b42168c2758c43024e3b040d282951d49126600184991e6a1404707805f07f216842cf84a31e86075429fc75f0b191266707805f007e5e7443788411e92083c79e405f9c1e000c779851100be124c71980030b42167c28585051e865e7c79a405f80be3bcc79e80030c1a10fcac88ddd08a63d22235c7631f09017e1928e0f000616842cf8ef31c6611ac7a181d500be3034bf38c0a80bf383c7a181d5000616942d0849900be5f9c611405f9c1e3d0c0ea80030b42168c02f97e7185112660ea80030c1a16942d085a30b3e30944c38c2f1856109489644978b4a16842d1859f1b1a14fc6cb444988923772235c50b00051126bd484438a0a3cd2192c0030a223bca18ac5a10b3e07643a2858e83d707ac2a585c52fc221ea107c44d041d09f62218a2d171d07be2d1859f032a11243f385a50b465e420f5c5a50b46167c220854b10f621fc3cf88410931000e13e871f1c1e3d540018ef3009e12ec0f58f352f6621b442980e11d4a5f1c9808f2483d709f400184ff1de5000e13e85751eaa07ac7a785fd0e3e383c2d081ef0eae167c730804500063cd418a932f1076211c23582991e4a12d42af8c191afa3a540d68d30862b000c79a8493092e3c947d4828f1d49000e02285a12f664f7c00184930dce3dd47928e33062a0c94059944f1d823b8c047865e84fb3d540f58f4f1e8609f477984a12f561d7e44788410ebd09f67a181eb1e9e3d5438f8e0f111a38cc4bf873f0b422c8c2ea85d708163d2473083291a66126c3738f251e6a4d342788f3d04fa21f478595991bb934ce39f97ab11222354371497f892612c44bf4b23a6263d2459184551e7a09f47854b239bba3d2439f887d1e79223638f8e0f009e3d0c0f58f4f1eaa141c79a888d0926126c9fb8f2492ff5e6c792487d8b46167c229854910fe21f445988d111e51c7e0f58f4f05363982211c5a50b46108a13ec5a30b3e111c38f41eb9eaa07ac13e8ef31a66383a13ec27d080a3cf4305827d0cda3c9421f85a30b3e152443d88472f8e38c4752471f92fe566a24ccdf9083909f613e8d3503d63d547078f251de6180c24c427d9e9234d40f58f550bee383c7928b231bba1c7c7a1850d09fe38cc79a8e6104fa5ed238fc5a10b3e) (q (ReplayFast.packedGroup 6 0x16602b805906b526464008f5f1dc1261e7c3817492ff512c107497792ee059a4afc17b2a5924ce11686e723a239d2495c06d1229241601291cf0601240e1a68ce88a470ebc29148df9eee05d246ec22902622ffa452c4852239227e78b83370591223e9049287255a5af48d0488d808a3e3a43ec043008256a20d2c593034921ee0be949a90e719bc33e92ba90df1e1c6da486da1323fac853828d216d214e6168c1090973f5c83892be8da711941be86d2906f154c86c4813ab221754acc45c3a01616e2267c32b2b41121618f8a5c821f21b4857884b2f2a166442585c3102607f40fc9795099e043c7638e1f090a006430496611c62423405f91c2821f20dc42585c3046a026cb0d84cf0e3621bc6008813106e212c2e1823510a6133cb0d833b02920c1438d886d2f2a12142ba807b10e64e14a458a3d021d21ce21f91291bfa3daa437c71b216521b64259795099e142c286886b8e362176193833b0591214e162884b906e204c267937704d6026c05182d513de212c2cc867c9097204c00c85bb2ed21d9c0c4875f109319f4ba98e211c39133e4098019035a212c33e8e1f0b8607e41e484cf0c1238c41c544cf909206b4425867d0b860f141e481f90d621e5470f88370e36214c30584550a1a28548348e2b099d214e38d8849102606b4425867d0b860f141e480b703fa5f4cb0d8e1f0aea0e4c41b807b08ae594cb0288530a320524087cf8119ee2c0c1ec80ed021d214e2818531066e0df4155484b8b32212640981ad106e0064bca82d5012a09ac72b85bb0b7a1d9c0fe83c5057e45c48e78a4f132920de22f96e108c227bcbca84b90b8607f43ca89cb058a19b4be98809901209b2409c2d10142478c2304809a77214c44c547e794920d523e6c0d5016202b488045fd8bfa1b8c372873f0d764aba3cfc73f247d1d7e7049311120101e621a80788eaf12f433e47538a0a2902399c3c72b761ccca6f8be28e97240c47d47459ff2433c25290e4874355dc3fb800b0741189640983148917182c324848b0c4a2824ad64723811e00642ea85df23d90b2e1608ce882ff0de47458a6d0bce0c047f2801702fe267498841f387923ebc4d580df20a607cc03d82c504d6407480282cb0bf622dc3fc8e6f218e1d2c3a987450f0e31a43918b108ea732d46ba835d2ab233c23a5cd2d1946556438d830925aa40d23a2c7870be62b3c5e2872381d650a22f9c5891b8e4d5a0f9c0df1f5e0f244d58f7d20a6413c35185f320ae17dc31a8723208e1c6c0f945f381be3ebc1e489ab1efa414c82786a30be6411c31a872380ba22bc45a879f0f725fec391904c8e833b1c9bf45f381be3ebc1e489ab1efa1a8c1628741091a07cc2f985f50cfe41520f9cf1d067a07cc80e8ee928fe45023a0cf7d209e1a8caac86352b5a22d480e87b91086016c4af90c70a222374822472392be431c284850720ae26c482246fd807e00e40228f788ddf176c07d8aa68c4b12bc30584e509c70f04155448b858a1392234ca8117e6070cb1a85f104fe52721f3c5e70406082c34080c504fe0e3a1ebd327087a189423443c385a2006437786f712550e6e960874125850e5e13083c2818706cc13880c285e31a8c33e866902ea2dec9ab8833117e20c4403878707760e5c55d80df03fe0324bb982a120aa2e5c16a826f078a0f24083869f148e549c17881bb0e3633da1cbc66902ea2c245bd83bb072e52243ac9446872f15d42c397dd173902060b9821f01020f9a0bac39b17fa05d459e83970fcd0e6e1668c1f0f2605d459e87cd15a20e6c2a187fb182d0e6e3e6839b0eae30721cbc7cd0b5e05d459e8e0d09160e5c3e6839b183a1e2416682c115a260445e343978916307c0ba8b3d0f9a2ff4b6f836307260e5c1eb8bd889171f342d78175167a38341cd8c1d0a86151c60b8c051eb64c74a3f9735082a138c60c8c1518420d0439186892a965accc19889482eb307c67a87cd183e05d45fe8793045a0b043af848b180a150460b9771307a1424c32448b814646c49c0938b146505d65f487cd073630740478ad1044e16bc60f8745182e05d437e8753180a122c9f9852f182a1054a928143178d0e6e16787cd17fa0e6cb6f83b11841122e3e68c1f0a8e150459e874b182d0e6e1cd8c15183e55643c787cd0e3a4e2c3828c170a82150c6028b3d2996028c241439b97fa307c3c787cd07361fec60b848b0a86556459e875397d259a41ae8bd889170b4456887cd17fa1e3411385b92dbe225444d935f0f8a33447e7848a87371f343c682d115a2089c60282c5178e0e6c60b8753167a151c7cd47cd98361f3460f47e786c22fa23e6ce81167a06b45fe8361141a2fa23b0c75911951d7e1678c1d011e2b443abc14305822f1a3a9cc1f0e971c147738c1d1d021d163a288a1106e023c56882250e5e30823a2c08f15a2306c38293d32c2a0d02277c1f909dd1c7e024884d023e23dcae280ad0b511b9e1168c4a8653010419488bd1ee61fd42e689f68cbf32bc68081b517ad193e3b387750ea518de65a86691965187e7c58f7905323df22e4c625086613d401745c599325a0caf596e68b4b019c27045a3aa5e23da2d0c5070a1a14442cfd2bb22c24adc7ea92ad153e4af22c7cd7b1741139e30088bd0e7e139a210cd271a9e2c446a28c051a8e350c07684208b1b005400e89770149) (ReplayFast.packedGroup 6 0x163c16782c509aa5cac3ca86b50d220f24b0583c3075a0cda26ac795059e059c2c78eb909aa33dc29784230d6914bec3e82eb0a220cca1d6c50d2f290b2e58f8d371b0631e4064878d075e51420b3cdd902cd081e172819310d9059e0b38793107e06b42c787fb040e0284025871d00321c6c9c585050a162ea42889067012a264c1658b5d196e32ec2a18872859705d40ff8341029e4382103c1670f261c6c9c59851309e144431f888105fe007c165418f858209a20b3c71b0a2220fc833871b0a0a163cc2897c10a2220fc21f81672572458486f867b00820c74506931d16ba32dc65d8cbd2bd23dcc6dc818f0c2a14ba0b3d38b0e361b7441f867b11121c1c506931d1e2236e4687916f081a142c4c9891716ba2e8c1038b9b075a059a48bc3630a8632da483c93d084e2642440c1a91cd21f745ae4853a80205d241fd38b0e36183428885050dea556cac884130a16004c41f8853309e1e4c165c2cb04d9214e38d81a90cf64c7454b81751332390a41fc71b0c1a564428881a90dea28347ac867a8b1f19f4168858f0c1619fc323866d059e195c087883f0a0e1444286856b0e362c7c6c18d7f1b1234dc11383b1298520fe2c7810f0cfa1acc305867f0c8a0b14167843f0d46419c41f826b10a62204476d5591bb219ea440c9f30e2233da429d2b921be45848d08041063a33ca41fd06708be09b47348077134a2e822c7c67d0d661ac430595912672104c00982c504da19fc70f82690c8e27242d58773239206a47348b870b1e5a3a3e8c0b12ce5187e30f8a2705360a5c7e047cb907e28123d1d64b17791c5e18e8319218d1bf62fc8e4682f35d4c17381788db71f049af8ebb1fd11b3669f964b17711a6e7c8870b1c451a5e96d940d10dd19ee6718c9516d5099e2ea85df04ce3c32310c30d200517b62f68045007a41722f6ca87227117a601e8f8286731bf419c8f9f0066401a2eec5dd20c600f489f45dd808a1f2a0f1c19f03c502ee4b3802f017620022e4d0392081168e3c787168ad357ec34b869b12b113ee5f983c9023900ee713900700764272279c6171ba1030e9af88230185121e05984b72f7217a424382d10032387c7e14487896e192433d85dd1c7617a4bdc80b31f8502ee05d8212886f1c1c4a743e785462252108c2d5057e08141c541678f0e23b44e2411d82ce047438d850b2ed2144486385052716012c030923d247e065c108845500da06ac4c98b408423059c38d851107cd059e108851102ce115421f8507245a491491d92412126185c6854167886e0844243816729fa125e08f86ee886f121c10881670122168c030804b0422141c036801d130602442438167090e0ba4825885321ee17b42b4416780c2067c0498167122e1ca475c4211823a012c1f3845500da21ac1088505035602921f3d0c7245a490491e8447120d084608e886b0c1a012c20984930a0a023cbef8091042222040308c671cbe14dc75681fb0eda12341f38332842304740258061086e542c2e480d50ddd047608e8211218e115421f89068423047422a80610096144420585070422101405084871b0a2602108c4d9204e04e436d411d80c22524108811d092e103c08f89d4892f012c8da87a3127a266c24b851709f613cc4b38f60892f46d44cd93130eea012c28386db092e04e43108954823b2524bd282110096018436695910bae1f440368813005e1a044ea80fd054e0474744934c93ab159c43547d189b25f446c246cd809612c44cd82a713a908464a4804b00c21444282860d2ab646d44cd86cd0422566424b87750fa2275640081f70149125e9c38dc101aa125a4e5c1fd2bdd25262438aa6910327cc91e46e183ee25244008f612c8e24f2243c4871e2a1b8443585072482412c922923b2252424c2fb8e9b007a3b32370c4872372380478a85110a0a431c4ea831d225118b68b58ede8a9306ac58544878c16012c050840508aa48f450a89cb0a92142c2888505090e48b491d85212f3207348258175019a2b4a243c061090e14e44c18ead1e1e080c105864b01be02fa2a4ca150d4648f422a843f248248b492286170bee18b445788b5116e22cc43488810ff222ac2a490c7117a44a22a4c5070a1a48ec91f85210d7613a43708548942b02842028e2893d35e642ed49cb8cda61b24c0ce2d1d71242e5248edc8d9b343426d86cd0d9e051a483d241225248b418e80412bd111de23b8d0c8f9f260445e45a5902a4bbc19f8d5b0016096225dced509763b648bd44bb85322bda1eec06d0b4901d61168061121627a44e58a15121608b40478075033e29d203aca15121609acb5c822d07ca1d9c9bb808f00c247442778def212202c405997a500ea0f7448380df122a103c25e84bb0f9e28b66198874942b06a4b5c890702d2327c1648511212527a600a8a669217241c1168061121627a40248051193d27a600a801323a237ba485cf5713d2241c11680611396242a4f4c67d154d272e00e80931299242e7ab890b1396175c2ed82e7154d272e7ab9545154d242e11680610bb6245448593bd05822a54bd1817d1ec23cc2483cf5726ee5ae404788f3962e35d46b68c11280235c20fbc1f723a107060e090788e7b065c4dd4739811e241a001c7f50fe222ac97f88f30c6a18cc39e8739000526c6302831f2ad6393a4cec31f2bd1000e30986150005)))) (q (q (ReplayFast.packedGroup 6 0x4714211837923ee1d6c43982c9077a49a414487ef0fe24bfc48c86a310361844317491984aa471407d92691cf60b5493682af0a8a465a439c255238a44e418c8309243e0de48fb4423a4d244e412a91c5218a192cbba948b272a108c71e88db0bda0b14400919710e60c7c73d926c90e70074b6d843f122a5d4c21c4387870e0e0419a481b8c961a8c75a82c50c6a00749c2843f087224523adc255238a09143ad926d0c122ec23b5c29b20b9095612a876b0e35205e16085ac8ed709545fb926b2272301c90f876b0a120cc4931850f0dd661449c58873102e47dc12384cf19ea1c1c4268ee71091205e18483c92f1e0f6c40b881b06cd21ce5fb926b180e487c198850f2ed2499c28492630c1244e419e92d523ee0f24184833f07c2465c23287030486254443997cd24b2154c0108cd28ed7301c90f91390512433c60591f7065a246419e9695024e1daa48cd2692272433c2ae87f5103a0c7448c4c0ba19e04a489c82890ed71cf493244899f4e4c2c8e4425597ee49ac89c9269180e487c2448609155e47dc184825505920cc413590cf1f8a09c609495aa84ab2fdc9358c07243e12243048aaf23ee465c19f9139061249a41648331219e01042ae812904aa1fbc40a827105c5122689c92690512301c90f926d063e0b24605919704da122445788b70a8a1fe48fb8e6f0ed51226934919724da2fdc93588a7122a01b414491390c3218bc351843f182a498c18f8c07243e09bc71097532b3210e40468cdf1e3e12248fb86238a8a233cab344898656188c5f3848905a930569349139063e0a24603921f0f9e433c19591f70a8a233c74d4c0ba4da44e4934826b1f8a0c7cb0f87f125fe1fd44558ed324d2404c9324c07851644e25fbc28f2271246648c8368927b0cf419f91972b5a09ac92988791f89246648c92648ed70cac86746e19f460a6c7ed43a78e360e9a13fd5d71d7a24f45fb4147828e41b20fbc6e103ee4efcac0827f0ed5272e2dd89cb0b7918b607e862c980b16ec2de876529512ffe2c4852e81ef372407b4bfd8a0214ea5f7c29b17d30c7418490c287a70cac1e94be786760cdc1de959297c74a1c90492ad257a468418696bc97b32f6477495d717c52f6638d8bd883b7023c6088b171a5a076c6b84be383520584b2782ff17ad2f665528981063e593c1644bd78e362a1c1644bc7962e032c6084bb18c9626841734ba3899e47444a54987862e364a0bac1ff130e05d40cd8e4297431f2c7028aa6973f143c3f94b9d9fb63e8c14d828f2ba63e0a5cdc5bb0b7a1d94b524b9985ca066c7c447d78fae5caa398d12b21e90e36398838c972f131c28584c485270a4c8634b8faac616cc6a0487d90fa42725c3cfc50326433a5bdc46301c5160e2c192ea93471e142c189a296d70304a2945639732158cc26945a96c3231c99c4b5d910a5b2c2a98eea8957459496392b109564afa12bd269232e095c7e24b3f925a0e3a59ed0a11ff20a348584b2d8c3237424edc9db2a165c32118c64b0461212e95f884b1ce24a22594ce1f1c622a044968554964b01b485d4b239b0212f42ed4b21a28a0f121dcc3b9219102065b08cc30102332229fc53f1fad2c7e7dd924108a648f2588c22d20ed29063c990be874327cc70941958c0206541d096fa927f101452042758b0e09d2052d0432a5e0064052893f12ce01b4beb41db8f16089406493c5075e5d544b7883500f607b43f081db029206a2584cd2d0766304257bd75518252bae1358f0895a7175c2f386491a192b46bc984b325a12b3e4ca833a9453603c67b41cfa592073c14d903292a7410c3794281850228a4ad6487b92a621ea55dc6012e312a7eb6e8caa952f0b4464549718b1225c254acc971c21237ec478bee8f571c143c9871c8d23237c34887aa950f1214ac14a6d87be0b52533c49301be373a52ecefd1771295e3898a4a9493066c5c9441b836a106a442d357110a5082520c5972fb5289e05890bc942b023c0fc820314ea4e0a502d57d0f950a46148829d013d27ee2ef8c9c8f1f1e3c02f89fa928718643d78dd08b4757ec2d14151890a18840e7830d02a11a6e34d83589277114c5c9478d9e2224ea2ffc78d1bbd06f62ff85cf0379169687a9165222e27348b44545861a1692040c545010121be2fb8df28e071c0c38e4389855e3be201dc3890075099e2f2826690271e2c437454b88aa204a29ac0450a9513d60fc85348173081405c402b805613d236ac2471285071612381c489fb1b5427e456dab7615b24eac019186d27163788bb0932310fc8e949819fa23f9a4acc6f1217d25561828f7e817307e405c494985d60d4a48bc3c9078a0df419b42fb85f60d3436948ed8bf60aea440ca570ab921ce31f966090a75664886483f99462bac9fa8cb08c43121431090188f570324576469181a2237a33dc0cd01a22b62297ce45119509d613a935103da1eac44b44d581924ffc1e1d3e719a10bc62c1969683ff0f0c5cf8ba305e207fc5ce8ba307862e7c1668853157508761dd821d0b0e19a4893875930b507fe0ba84d5078619f455d852f173e2e8c0ff80df0cd2032430ac593212914be5d185752a9a0f0c1788b9e89ab05d45d181ad16f60ecc9ab83c3173e5f74106859317350f0e16788ed17410eb6b01828d2bd90b2e0ba83ad059e0b14168816705950eb616880df2c36) (q (ReplayFast.packedGroup 6 0xde283800f017e05841648051087e1444286832b035e0934209824b185a3ba464c8981154a3dbc0d697df16c216ec1ec8d0516061d6c3c080ed006e52e4472424d803a1754305826923660b0c207824c849710fc12180510826143412585df0c523ab2125c937087e090c2f884191f4e092c82f8c32835f144412180510bc2179c2ec84130a0e143486585bb193258c4384962d1fee3acc38a41618a2201441828652817f003c00480bf087e09ac288850702d2370c1648aa5063e260205fc43f04d6096c2888bd8801f144438d80bf0a1a1444007826b02c22e4c6ba819b0a7d05860b08507001e09ac20281af263a56b416191b3049b037cb9541af80a2090c286850702c201dc314840b04e602fc0d7800f04d60932139c72b132509364f993b90a1a093498d8d9f026e3f5c960866703362ef2126c40b0c5201dc12185070a1a14441e9813721964b0c90585f1061a27ec52782c8835f18a403b85070a1a090c02881ad0b7616f43b2876303f207ec1e98357132614ecad6843b27724c2c2028e031475058605f85070a1a1444007826b07261c6c22f8161035a16ec2de906913965f74bca81251a5a1e043b181f91822355458b8d711aea50342b78eff28ee10820b0c45f172635b464c82230a6e14e43b68ba9040635c46ba856f14be359a09bc341080a0c5a05fc26b02d2141c2868511017e04dc9ac83c8826f058402891190c5201dc288871b0a1a5e1c9c0824308764ee44fd840b080a12042f8863d0d6e4b0c7eb89b122c502febc398770e36117c6088d6d1abe3d2c2c38d74801f09ac028850d001e141c2888bd70e3604e405f866d1ca615b40d78d671abe3d2c73b978719fd02fe283860b0486014422f8a9f091644642028e3101be3cfc09b80bf056a259c4c5400f86560cc4182865704d60e4c126800f22ca48347ec86bd1361003e1958331060a195c13583930bee09cc54891171f46066cab383430f52022c46b88d10c26208497f800f06d909ce2fb832b060a09ac13986330f4a22cc7da88ab105109ce182826b05c61a8c16886352f3209cc45b42e3860a1d5c6eb88d704e71fe4b0f85e90e9d09367ee92c722d200dc0cd87a52c3e17ec15d86130fee1fc43dc92ff0116003ebae86348013144438d4007832a15142888007234a3a0c8d490f50bee002438d831f059209b419591890d7a003c8d3850d2346000c1a1824d233a00f422a8f15203d003e288800723521c6c87a831f05920cac8c486bd04da002418f91a506860a6c8ce8797203d002600391a50a2246a487a871b063e0b241958507063e114c7d6843f0eb600f43b5901e800f1444003800f05c609b40049133184e2eba004c32b060a41bc23680090d761af440a40098dca186411e88cf11ae234497787f925fe3b0c3178009007a4bcc3f582a504e618e432d91dd1c0a4222236c623222d0b8e003800f0a0e11b424e915f22ce1aec28f88a7116622ac74982e28a3f11b424e800f22ce001c2888619047a111c22991491f4601b4283915f00a21c7c8068bd70a1a267c8b185d3052a455405e9102893b11b4288887288db0144288800f22662ebc233931084e301b44cf400f800e1864288850d0e3609b433682710a0e0b2438f856d001e4b0c95292b52116154c24e8d7f0efa101407d90c513ce16a44a9400f8c16003c4238869063e457c8b19155201a1aec2a980a9093a35fc23684e9080a133428f85211e0e4522007c5f7115e18bc35185f7063e457c8b19155201a1aecbe7800e84e30cac182861904e2483c88b889325de246421f80a11ee65e643fe49198a0e3c543fe875a912717dc4678e9b102b141c9034271860a186444991690bf60cfc13887ef115e0934317803d0d461d5c8454271902a5e3c13848938bee188a003c51122ca4b1c3028893063e0cac9069567067e233c46b88150ff2001c7364893a58e21ce38d8e7c903717d48b347fd800200f47cc82588a8b06542a285112579151636e854506561c6c73e91608a8b06542a285070dba2f8c136879788aa1dae08f8e9e8a8b1b745eb9161060a1514000803d203e40ec843833f000e1ff412c4545a4120c14302824d0fde4ae42a291a08eb718148b6824c8ca739dc54345278a220c4e0b482c685c714348b142718a0e4ad212bc50522bd09563cb8eed0d690656211926b22721dac12a91c5227206541828257243e05fc18491f684af0c6489c4195884649ac89c83131f8a00dc12b819504aa47141898fc510e609c486793a3011e5b549328c9f0e362922138c14922723f1401b828904aa47144ca8b8707b60aea12bc255238a0c4c89c92691f8a587c3f792ef04ae194c058842324d6499c2608931219e09c41ea926c84e309548e280b1062644e49348fc52c3e1fbc97782570ca621cc21184c11262433c7e282e3084649ac93491390cde0cb413891f6832b143c8679265193e065212bc255238a381444982568627095410091c484af0a9412b42e3a4d209548e2913905a2206c7e2852706de0b143ad887306f24e8c8fb90cf02520c4cb0f87ef0fee20543dc893d05c521ce211913924d60a6490f452784aa4714293875a90370b4412a91c5091e1d6e211926b0ed644e2211d1390846487c8768255238a03eca8e848f2365108e2118873227209548e280fb05121d6c737824d219e4e8c2f6475b84aa) (ReplayFast.packedGroup 6 0x4cec182846d1aea35b418b93d888db06541c1c5ef073500b629882d1003209b403698412a161acc16782ab0c86191412989b7070600b4a7e8916805b00b42d48916883314c4162840d055656b48e4837d28fe4de2209c76f0ec61db416e867505a200641e483c5122e287c39685a3082609ac3148f0904c629f2209c2dd05a209b4750806d2a5e275216ec493080a0b14167841908da1204215862904da1acc3db938b00f6043c241839308260c1435886571bc60b4429687211902381c186841d01d61e1c16e8adb285215d436e80c11da213f42894483887e10141678419082611b424086b30f6e10ac9c5810f060a124c6f1830d083a0ec48744481880a115a236c40508ae109c1368095059e106420986b30d6219cc33a82d1003217c431f85a7066a026c55482c5078a3d045108cbf0721109e20290ae8833101416286b30d6219cc33a82d10032028c136845b20e618a453844138ce619d41688019138a1acc3588a45059e104c136809b07921064504894f1d1e217220cc673059e0b4400c89c516c9104e339867505a200644e286b30d62291420282cf058a10fc249826b08b641cc3148a091392287c1e48395224643a2206c6290d621acc16285c087573e9c13643a18ea24ee21b9c1b104230cdc5eb41b1810227bc0a3c081080a0b3c16286b10d6618fc0408a9f0032182c282840d0cda051c33f864503c206c46ec84fa83c3202422f41b18d621acc31f937f0666182c0408a9f0032387c718840d059e0254554838a810319b404086b30d6218fc16880190a163c543059795036219cc12989a1084e1414108854904d63144315876d0ad60c1c0c5837318664a248d192af257e078490543739b7e4ae2183c2d12a5e326475a973684230b4400c81a904da0b3c24482631d5a3264b478a7c836302042859795026e06c433686b30d623c54305858f1862104c70f83c10dea06a4136801300e2120c5448e4c826f020416880191e2a182c19986b10d6629145d885da810314141b9850b0102396c8f2821123ca1064305801909ca388433e8411028e124cba982e71e2a04dc1f083df14960c1c1d58fdf0e26312c1d0430787be006410184ef05820c1c136835316163f7c3894307860e0e82108c67d0822182cb1f975305ce006416a8b21042209745544419aa9a16f40fc8b208103182c272850506e6006428586f50dd64e2c48381372ed213942b5860b05ce3c54ba985db12fa0f241ef80212e6e339c577968916be02021b9c37323ca0b342f58f1516420f144a08ed686e703ec78a8a350bb504de3ee85112246001e1fc800680e301c426c930b0ea10086010800920cd00860108051009606a2010c021083227e40c5871b0a221e9a010c419276e27e4bc6808f0032376438d9851271614143068511307a104c0d384ef035201a40bb856f026e28e427587dd0042332c1b98c9b10c6331a20cc009083111a64e090e12586458c95784218c0a1f3a20cc71b0d9e069c37a895e881f181455d439b928e458207ec08f269e0f4c6938195081e350c07e880109ba290c6a4839b2dbd103e693808f03fe08841688d4b281a20cc45f883510ca1e2c34486ad058631a4a3386170d95102e2f7819487a7023c9a783d30816360c6ed96df1a6d102e1e9934f122a023c0ff8c9f30a2323c15389730a52151c4b243d3a69e13741198915011e327caa48a291e0d0e6e2b48dda872f40843a343578b2e1aba1a1ce9b10e25fda18dc9ab0ca21ffc1888fbf220a1fa4971852f1a510c365de953b1b650c1e6e18537263a14e438682030b590b8e47d874b11fd093654f860b080a38c44f441af85c6092c0b08195035e0c1c288824d0f3e49120d7c0610c16144438d8507080a19f470f82cf058e06bc0b1811d08d237da0d7cc01035d0c1e921851104990b8e2868194849705840ca81d983b21444286824b05c60c1c91f904b0e7e3c549214307849a1d0c78a908485c7092c28681d901820a5c3a18cc4852f14441a1424b8a1a07642889245049a3c5412541d98a1a14441718f1503b2092e922908b052e45a20ecc2e300a2182c20984af0926141c78a824b247a4adc84192ad253a0c6c0ec85530b22222c448884711aa0c1c2e3970e84970b8c028860b082612bc24985071e2a092c2888357023a0c321abc31b0dc6233c46a88d110d2224497f8357203e421c8429075210217dc97685530d7613a42a0858a86af0c6c37188d511220a5c8af916322aa40ac3ce4343823a141c0d7430d8e362c7c6ba42e3849609ce13687cb04022a9a132c7cb2a622a9a126c9890735092e288850d0a0e00241358527035e092c1268fdd258e066c49d424d849a3e8c14b82991f063c547ed424d83362e4c5a3845307764ac434c916484974af495b92ad1faa45843a18698835f3eec894924524761aec4d84161832a001e003800f00061444286850702c23c54135859e82c3003c841800f257a1c6c8b0831f007a0b24195875a817f1b847c140379d96185c549928c8007001c1358007032a003c79c92b9087e3f5401b86570a1a4adc8b085fb0a224af40018e4e806f065400385a1001f0024135800f087e02fc283850d02c20b2419581af006e301482441af8592090c0d78397149d06be21f82c9035e090c028850d0a0e058c527911904ca09744c187130b8a06b4bee97952359))) (q (ReplayFast.packedGroup 6 0x5644b9b85ed032a1a8c1299165229230fc4d94253832a33ec4bf8634828f07dc304801b05a2094c16e84571c6214440a38aaf13d1094e05a805d00f60b446aa8b1704a635d20fbc0b50e360aac0fb82d105ba037a0fbc71b016a006c0fb8457055735d4168871b016a2c5c6aa805d00f6094e11882cf1a5908c6112882b280e4bc20fbc71b016a017403d82d1059e0b140fb858f05ba34b46ba8b1718e2221ca03882a83ef006c05a82530e360b14167805d05a2124c61880a3021e07dc7ad823084a7420c95c9287257a458401e899c84630c3420e8e0718fa52ca0fbc2dd0c161c6c00d8e311c3e3b1c33682d100320174271858f009602d43898fdf0a0e075c33d81f2837f06fc8b241f3a0d6421c806899d211506fe014916883770c141e490928177399405d9164816b0b4400c801b122a182c21f805d2b2219cc4d083f904960dcc8dc97951e2a380402586b10d6609ac2d380b504a6314418386a10a2e2abc08e80751801017602e801b034b5a3c0c3d02f1f96111c7ec40c5863a07548db88bc80bb017406282dd059e1acc1fc824b097219cc16880191cd206a44d085bb15722e245bc896301da25bc59d40c580ba006c168858f059e0b147e9845f1cd206a45ca8ab9169e3f245bc405d832a09b400d82d100321a8c35986b100ba124c33980c5060a05d44d08a4482eb0c144e08a87212604e417d40c59cca3e8c8b280390175017616880df0036116c144819505a21a8c19c805d03163ebc8358f83210e197472c405d859e01741828b0f2ab22da202ec01b018a4a2c84391651fb2017473280cd1161031600d86a30176031471289250fe103167d19149201a03344eb40bb9cca26cc8a440b580323f1ca978ab0805b10fc6fe819480575e94a8a401b805a00ac16e8e1f00364ee421e806d04d9006e01582dd1c3e1ac4087801b0d6602d4b708461059e38c41e0866d2fa608142aa8dd31502451a05ac02b05ba00b400d854b016a4e2c16e810f05a200641e086091d8e1db46f3886b009201ec06f86d9059e0b1405190af270a104c6b183590aca362a05ac02b05ba00b43598ec70d62006c1688019055602d42eb860913423c4c42e804929960b440878019059e028c11b82c702c60cd41a780ba816b00ac16e802d0a961acc70f82d101be1ac4087843f00361a8c718867f0c9227ecbe9820503fa082c135855507ca2a046fb969930960d0449091930bba4894c23924a805b00b401582dd1d8e1094216810f00360b4400c80df02ea069430586092dc2012416782370bb64c3405a86f303ee1eb205aca4f066a203405a8ea3030e03145128512834b00ac00d82dd05a206920bac7b102d21d04163402d8056419c01582dd005a043c16881751616166c78c85150c1214c4271417580360b3c01582dd2dc200b4216842b0f62043c16880df0b360d040ba914f05ba0b4406f8ec708860064359877316523e94828402d805610b421587b105ba006c168801928fe13c4833802d2dc219fc32480df229e15ca016cec7021e006458585190a2a18243a096611c620f04c2581bb066500ae00d82d100321ac435982c500563ba40168673134207cc136885300da3c1c59285e1270a1ba423c84b308ea4dec8118a4513aa06fc2ac41f385a200640168673134200ac358866d2ea207cc1fa8f0683e700ac886402d8056387c429402b80360b3c16880190f6200b466f826d00da00ac30481f32a5e35a45b241f386262172015c01b005a09b403682c505a200ac0f194fd034208c453a85da8057006c168802b034b38c481440dd889a420a015c8c705a20064339896b00360b3c3d8802d04da037400d802d19be1ec435986b1059e00ac42e8c01148a0c1419990b90376176c24984bf208211b418b40dd98020472016c2c50d661ac400d82cf05a2006403b826b081a3e9cad68dc30cea182c304818714aa327c43585030b7600b400a80bb046e593c0f9402d993e21ac168944f005a58141d38fb2805b0b440f9401b80360b7416880df00360b740d282cf01ba337c3d880b7005a028c22a810f00f60b4417a41f785a20b14b0340dd834a006c16e8e1f016e00b404d80a308aa043c036807b05a2006421e97d3059e07f4105896701ba07dc17a841993321c6a17accf71cc6104a0fbc2ed05ea53ea0d2c26b0059006e016826b005a01b41688019058a106400d81a50c163c543368b0b009607dc2a44413960633dc6bb85ff25d5069616286b3005a104c20c801b059e01b451b938505a210cc217961b261e0694a9781fd30125f4a219c51324aa1452217c3c50792166c7db8e19065a158a209c4190036337c3d886b3005a6104167806d07260b4400c84930cea19cc7fa8a1d1f9a07ec0f18413261e291428a83050aea35dc6f1947b1b751066359802d059e01b485d8f072b324e2c3748e1f0cda12cc23a84930b760f241828c33032a17bc8b1402d858a00b41368ee90832370a016d6e1005a1034136402dadc2118413683f905ba3244314807727725a7498595ad0d6627240018372803709b4298853305a2006c2838b0b0a0a4cb448b82aa803714c401682cf086610bc70f82d10556006c586952f08261584733401b8a620aac359802d0d260b3c70f849308663b9c29982d10032586c240801b0e52463c78244818e4214c429983930cae069c10a83c50792) (q (ReplayFast.packedGroup 6 0x6540b082cb03ea459c8aa85f507da18ecc0088af0fd61adc16781f72f82101405a41f78ece110c38e8407016907d600d86a30bf60a6c44090e4828f60040a341ef80365caa0edc619028f09ac87a40dd80ae006c553800d801a421c06e80570036421c0a38f832e5609ac80f861921121a8c006900d0c0e08ec1fc83e916366004249935511ce198445793951f521fac1bc90810d8a40ea0a3c0570d460034806860707f217b40a3807b03b6407c84395ff1ec9076e0ed8057003600341fc972b11f2421c9a78e4083b701ec02b86a3001a0fe441e92ff210e57fc31a405780ae07d400683f90bda421c0f7972b2f4609ac9a781da83df015c843800d07f217b433e826b0926076e80f857d2105016ebd1935480af00347c19083089e0fe423081ef03ea051c0fb805500b6015c80f95ad1dd208c45c9935903b508c6649871d19ea1e045a78efb10162e420fbc00d089e403430383f90bda051c728808883eb07d40069083201a3e0c22798531ff2051c8e383472a820c2480f908b2076096c96a41f5a106421c0fa826b203d07d600683f90bda1bf20f7c00d07f22454835900d0bda051c2ce8f82828f420c00683f903363e0c2f6826b203e1bf4843400da10607bc7fc8197001a42240f78ff9028e422c80688bd12ba1fd445581f521024174371873f09fe4212006c1ef1ff2051c845900d117a1fdc3e9895d0b6200340ab87f511561fbc423860520ba416c32b801b05761b8c372821b0f0e0ecc2e784e52f1641d423881f3892619f20a3d00d03de3fe40a3900d03de0c747fc415b91c25caa0a3c14702b507be0b0905d049609345534147828e41720adc15b032e420a0add5770bf6421a0a3c12b0a0a420208bc2af083d044e00d867c821b006c33c4105820a148c6b54105875e59fc0478b150196514463785af07b6294c05b810482070f6c1dd810d162a023c4698b911d9e1ffc6a5821702066152086c581036a0864bc18f230fb21f7c44187c5283e118ca49811318de03b49858d528207071c69682cf1ae103e605b80b51d7e03e207ac3d101ea5bbc407832481f302dc63880bb0d1634b45c9822122ba35d205dc0b51ae101e608c8121229601e42ab40b78156096c13680ab01f2040c12d82a5017602dc6b6815b147a0a1c08640b7858602dca97410384b60bb4161826d03c60124ab4894902061dd4a93828714d616a4a9740f98156096c16190a50bbe03e4136807b03c656644a48f2f1aaa35d46968231162d03e615280bb01f235b2086c0ab054a045c08680f904b60bb4161826d29fa012483d8f1081f302ac12d815b054a051c08b810d058642945c980b51ae235d40558a3d01f219a4863819303de355434f8f1f1e5e0a1c71e93950bbe3f041ee843a83df34b433b8b1683d72de455c8b9117123bec33b415b854a045c0558a6104b60d541a983370eea082c37b952714c63c320a3c11701760414055825b05860434a97826c821b096c176817b2aaa08bc3ba810d002a2034868410d84b60bb4778826c820b02ac12d8b0f2aaa3e443ba870b120a37b46b640bb816a31c405d81db161d02ee05b80ab04b602ec07cc393134d02ee2d780ab214a326405a8fbf0622087488240b783b602d605b80bb016a258c0758d2d12de304205dc2d1162d02d6b0d82d121ee34b4587801b05a202ac58b80b5058a5e4c6388d551752509c34787c10f8e4d7c07c88d9049e0d541758d14816b0b4458b80b512c635b464c8431016f0b1463840b580360b4405590a5016a2c3c6389605016e2c5c07580bb2f26258cac096810fad02ee4b980aa816f02ac4b980b500365e4c6b680ab161e58146848b79264e0b5c69783f317f502d60558cdf04c61c4405b8963016a0b4458390a518c203ac3888cdf04c602dc6948bfb0176270c2c38d2e81770b444e840b780365e4c9a540b585a226ac0f7947b03d502ae53e808f162e34b46ba80b718e203ac6089357106a1f1c1d980b51a9a2f1c2f9810d029202aa05acd7514fa02d44308d6c816f34b41628d7114fa023c58b8a7b016a35b45848c111dfe353405b8d5526163b1423188851acd02de3c3822525b620d443287c70d12607433b92f11d1a385c063866311e102d66968b0928be304202fc5890c290176304801b1cf65d4c1c5402b843208945fd401b8056017400d986d00be19b4bf2405f8056017400d986d0d46017c24984af15a212dc2598475122a065414485ed07fe20f497f826b062e212a02fc05d016a017400d986d05a20064569867f0cda182424385ed1f5e07ca015c05d003654949c2801b00ba1a5426f820b05a20064569986d0d4600ac2498675095e12dc7958915032a17b405d82cf0d660b7433a82d1003242fc677402b80ba00ac00d869509be041408082d100322b4cc3686a3016a017c33f866d0c1209b40ca85ed03e601244cf8a870176274c05b85da80571a54168802b04d902d600d986d0cda245202fc1d700ba006cc36805f0c1207cc4e082d11f5e1a4405b833a80bf006c02e82d100322b4c33f405d80360b4400c805d016a07dc304814700be26845d886730c92094c22b810f0b1e144428585052f9a09ac0ad8f012019056e15590e3210e4a8495f92b1063a056a155c1d7233a3dcc673831d094e03347fc4253828e017c168801903ee18245d8801b016a2684339864900ba) (ReplayFast.packedGroup 6 0xe2a0c8c9e5222503d6050828505a20aac1fc82c3048e023c3668d0504c20a0c001803504860c1411c810b00ae02fcb958ecb2db25e8c12989bf2c4e3b7c07a832d07ae445414d914881eb08e4155824305a20b0c14282472e565e8c0478d050d9a0284b6c96271dbe02fc1fc82610506000c54b81e50ed22ee46ca8d23042a064461e81b301e90aae050826c850b023c1688d05048e5b5405d828504d6327a142c2c319be09b408f89152e565e8c64742838dde1f2c09081192afa1ddc2ab8332848f2a7c11c82d1011e1b3468280bb0dae0a14377828307f213948dd824b054e0dcc21a8247065a0bbc0d2813f81f62a7cac8811b0246025c0488f5b027e145a141c2d1153e08e40478d0501761b3436b828500ae03ec1d68283122a09ac04b80910bca38ec21a82ed14710a16139811f023209b424389ce8473175411c8a9f01f6182c141811f04da182c07d8a9f0baa0b4404786cd1a0a02ec1308d81122a10ecb0283c485070b4404780571a0a02ec48a83ad301e566211cc5d705a20b0c11c8285003a2e8414185d5011e1b3468296052bc202ec21d891507f218340b08b7e84730b44047972b0472578436642398586175c5d082d1023e1754047826d01761b34682826105561834bf4823885570b4408f808f0c1e0fe40b08e6917710a1e07c8b0e84e72a7c78a4255886e1232118c019008e4c4459f41f78032078c0a941f5a23e40fc14d921883df0de499481bb86f211220bec39315022fccb338c6482a701242bb40b5870a1da201ed02515163e2437e82e2806700cc00d8ecb007a00cc168801b211e123c136403d816a00f4019801b258a459414c9240816b00cc00d8eca807b00cc00d82d104d60b14962908f22ca3f64abe93a30c020de4871920d032604a44dd403789620652019c2c5003600f4b958153016a00f4019803700360b4414780df092605f48ec8b9f00661cec0ca417d85a2006c01b8033007a054c06f81950aea130405988f70fe60c748ab4153816a00f400d81530a160b44292974b009e051c00d850b10ea1e3c61941538a165e520a3c0191eba280205ac03d006600dc16880b50a4a0a3c00d87cb07f200cc01b82d10d4605847ce8146816b02d401e803300360b440ca8baf01be124c52d4147a162477c8ec91d50c76126c27340b5887e00f405a83f904960b44019803700363e743f98baf07aa21d205ac0b5032a113416880df0926378a05ac2cf037500f6168803d016a051c13587d1193d051e01e820104d902d601e801b0162381477a97c10bae0b4405a87d100660b440ca8e6511ee0c144e08e7f127102d67d0803d806600dc14d80dc806700f40be8fa3046202d40a38161214200f40be8fa303ea02d40a381612142065401e80dd02fa3e8c01980370036094c35182cb03263d9487a81ef0c6229e414a88b522061f4c3dc88f90112131c00580c902a6142c4c641ef828e00f40be8fa30d460374019801b04a602d40b090a103263d9487a82c505a2185c8a48077134a06a483f4147807a05f47d180dd0036094c351980508a226bc46640b5807a006c553403d803600f410087cb007a07dc0a390a10e3e05841828331065602d48b48a911be100f60fb814721421a8c7d181ef02c20fe405a8039136600f413641ef828e428400d82d127461f2a0dec5110329051e0a382d1037a3e740ca41bd83de07dc351804306ea124c0de41ef84aa07bc0ca4255828e0b447ce41ef85a239541fc8fa30d4607dc0a480350036094c0c98f6521ea26cc01ec03d229106f613581ee828f07dc0de81950086006c1298401107a4bfc00d82530d46051c00d82530d463e8c97c9160837b458c0de850522c600dc168852522aa126c31d81bd03ee006c12986a322be09cc338882504aa22bc31a42558aa6006c42388692b2e11c471c9103014e445c12a832d1ea509ce45c88bb10d24bfcbdf8b8a837b07dc01b801b04a60b443519169037a0654292827322a906f68b48149008627040de42738e7e18ec24d8671124a22ea0fbc1f71f4608c6229916083ef0e6c21f81f70036610435a87952f820b447ce82d10a4a01b4023801b2e9600648b18a01186502d61fc803700360b448908dff0abd00de00d916700364aec01b81950bf61a8c05a8fdb25f222dc3fc961f049a0c640b08296816b006c01b85fb0d4609ac8d386190c5e22dc3fc824d02c209ca01bc01b17521a8c1fc80371dce4aec226985321ca18d445b82cf0ff202d47128461060a1c7a0fac17d029239a406e803303ea22d43e987b90112022c0058d1883eb1a8c31a405b8c1a2aba01bc3f902fa09b464f8037007b11840fa40378036037414d92c5007a0b1435180372e56016c4d441f580360b3c7d397c3016907bec2390f482fb006c5d486a301ba07bc21f81f5032a092c1358ecb0e6208f430c8253046218bc1688b0b058a006cb9597a301ba2a9c45788b725fe211c3fc824d05363b248aa82cb07da18ec2378f270fda133453f8f0706f205f45fe8a908463006c765823104a717ec40d42318c32006c351862f116e1fe4118824da2ce39bc872423181ba0a6c0fbd149088e45820fac1ef00363b2c226916100362a3a0f7c1ef058a006c06e972b154e3b2cbd1826b26aa1cc40b0861903ea3b220f7c01b17520b1435180dd03de2a9c76597a304d61cc411e861913c2))))) (q (q (q (ReplayFast.packedGroup 6 0x2860ea8b3c81071a2c3c5914d119500d605a82c301ee020c9808034810709cc03c87f301c2423c04191670142114c7724083811e047c007403584e602d403c826d049e03dc007868b017e20bc9af93e505520ab40788079006a003c08587f301c2423c04182530f661e8442387f1049a15743358e0b22a902fe007868b04e6013c05a82cd00f209b407b80d326be230405f40d3801e1a2c0908119049e01e401a808f02164f9415681e901e21f2c070908f12220e4c0418253281a1e845be8b730fe20a9cb4995db049a446433580d503fd02fe007808f1d3a2d24166800f011e04b205ac07904da093c16682c301ee003c047826f01f623e405f868b055220449af8865105e2304069804f023204840588e052afa177c4e38203016a0dfc3ee8333166a4f145ac40d380f200d4168805701fa034c850829b21c9034e007868b01a6459c96296d7063a23b2069c2d100ae003c345808f02160a6c8b291551d9202a474e812301a604b69e28b8482471ef43df88470f4211bc43c946681fb01e437040bf80f209b407d82cd058603dc04782d1169a03f4b6c8ed700ae1bbc76580bf147e0e4c07d808f0246114cb6f8b5516a21e44119839d0b5628ca091c2530216022c3d087f10246093414d90a08247023c007810b0f6a459c08fc66916ad03f603c826d058603dc047804f023204840588e052afa177c4e38203016a0dfc3ee8333169503de1fc8161052e1444166871b1801028608587b5012d024664f807980f21c6c04880fb023e03da048c2c30122047c0508b972f4603de03c82cd1332176a050c71b00f1024608f86ef05a219f408f8091014201e407b8393059a03f416197a304d6239c03c871b0a1e075c01e411b889a065207bd5910c1a1c6a048c39300f20284166816701fa105cb95407980f601e465580970142047c16182cd01ee01e4377972b07265e8c1e94079afbe0284047811b023e048c03c80910586603c64c8f612f465cda03cc2d1023e015c07b8195001e01ec04782cd058601e46bb8b6f13c61a2c1cd8187051a03ec8eb8de523b5048e050811f024603dc03d82d1059a0b0c03c879b122a542cba986ef150a5caa07bc11b025a03dc0be811f0142023c168805704d6337c64c8960825b024407b811f00960fe405082d101f6380430591b91c4217ac6c5862d086a092c1b9813f0246176c6e494e305d63e5a07bc17d059a04b408f804b07f2028404782d103ce34146bb809104961bbc09182c31552278c345818701f6380407b8372830f1bbc1c982d100ae028404789610a8e35e452e8eef119505f608f82cd0142023cbee940923721d943b184fb02fa04741e2850b0a1a0794b954097812e047c37782cd0832025c096c0a1059a023c143409780f2025c13980fb1b79025e03c8fdb1fb2025c7ee812d1f2a0ca47d1412d87f205847dd82991f45025e03c82c31fb23f6c13685111f4617d47ca831d1cde1fd43f8881d25fe39a47ea8fbd06d23f2c19e95ac80f30b3403c812d011e0b0c04b80f5a0e62da204bc079025a003c16880f500f204b41828097032904b624b82d10142047c02b819504d60b0c166803f011e2da4182818680f301e40968497032a0b44050811f00ae00fc18282c304d60b340c3c1870323399487a8b2d22c9061e007808f094a03440c396ed17f5061e5e283931f722fea096c19500f2003c16880d701eb124c335867d1fb5035e18280979cca3e8a03cc195001e01e404b80d7153e3f6c3358fa31cca02fc070830902fe3ed206bc2cd01ae023c58780fb1f623e8c6de828d109a04848df84871f2a5d8c1df831d0d5e197a06bc00f011e3f6c3358fa3017e3994426831d1f29025e166811f0bda01e40ca82d104d6025c87a9165165a124c33e8e6a812f028416182d1023e015c1c9800f011e0a6c04b80d716b6328c16f8c4481af048c08d808f104e270204bc097014209ac08f808f05a22c3c444919f05b23d4c6c58fef2e5501e624b8fa31f76065418c8dfc80ef490408591290f6a431c86092d3027201dc07d91590bb501de04792430536213406e400f859a003c08f86ef0832035a007c00f153e035c07a8ecf05a25b8c136871b032239a42888c9f1ad6150c6ae8dd90a1e06048ac8848801f0b0c00786ef0f962e8408c80b12afa452c03c846108be0784027826d2b5a01dc4cb8dd480f30b4400787cb05861bbc08c914b01ae03d4166808f04da1c6c7d38191030e39a403c8cec801f04b407a82d1059a035c136871b032239a40078331193e32cc1b18d2a83230b44161808f1722327c0c385051b8504b61c980d71d9e0b44166808f08c20fe40018e6917022ecc5dd812d290207fa07ac0f505a20b3406b8ecf1dca4584b9b91d7153e09cc1458c9f220903d6161810b01f603d408c80b1229609b48b08fd525764ae45178299250e48f414093b881eb0b4407d896100ad038654c8fda81af0b34123823905a2023c3668d05050a035c05d80e107f2092c1618aa701ea5644793850b16fd03d6161972b2f4609141688057060a042cb6c96271dbe10d488a829b1549038608f9313009e46d4b7180d50f1a29643ba870f2ea2069206bc28507f2023c1688d050d9a091c161823901420aac13182610506000c07a81210232013c98080d7066e0bac17786d481af090c08c8121065a064410180d701c2) (ReplayFast.packedGroup 6 0x1fe44628f67000a075c0ca97f7260220da14ad0fb052a400a240c4052d5d034e11280d28463223429a887c806b00d411841f7806a07da0a3c0352201017601a81468033006402e41538032054a0f5c03503d511de00c8bb084cb00d4132427f803209fa238c03511e5029601a80a488df0064520446d80323bc2233c0352b85117e00c8b1088b700644244443806a254a21dc0351c9110d600c887a886700d45334431806a29b2217c035107d10b600c890a885700d44d64429803243f2212c019120d107e00c847682f300640bc4419806a2372201c0190805105e00c8976882700d4348440d806a1d7a205c0190fcd100601a979887eb00d42c643f3806a159a1f4c0350945078e01a81e287bb00d429e42b7806a0ada1ebc03521b50e2e00c838a87ab00d47a343d380322a52092c0350249036e00c80da878300d47ce43bf803224b21d7c03521450eb601a94fc874f00d400c8d68873b00d4b394385806a300a1bfc0352355057e00c815e86eb00d45854369806a46b21a3c01922f1042601a8108867f00d487b432980322562192c01914010c6e00c84288627006478643118032264a15cc0350571062601a8188860f00d482142fb8032259a17ac019149d0bbe01a89d285c700d470442df806a29d216ec0351ed90b5e01a89d085ab006450842d180323b82167c03515990b3600c8d0c859700d47ae42c580322aa2161c0351c0d090600c8240855b00d46ff4131806a04c2155c0350efd0aa600c9660854f00d4bb742998032253214bc0352d590a1e01a8b02850b0064b104283806a5712140c0352b9109ce01a952e84c300d447b425980325382126c019125d091e01a93a2848b00d483f4243806a4ea211cc035262108de00c89228467006448e421b80321a0206cc03501b1037e01a80de842f00d416a41f3806a08da0f3c0351585079601a8ade83c300d457c41d5806a2ba20dac03515e5067601a8ab4805f00640174199803217c20c6c0351591061e01a8adc82fb00d4571415b806a2b920a5c035157904fe01a8ac6826b00d4595412d806a2c62091c03515f5048601a8ae0823f00d4589411b806a2bf208cc03515e9045601a8afe821700d458b4105806a2bb2081c035159503f601a8ac081f700d456240f7806a2c1207ac035166103c601a8ab281ab00d456c40d3806a2b5a065c035165d031e01a8b00817f00d457340bb806a2ada05ac03515e1028601a8abe803300d400c40798c1a2abc1b9406197d216d202ad2ab0ae1011603c80190e02616470840018002047403c9241008a10fc4ef844d03c60c24c3080b4808b02843048049023a0c2402a804500c21bf48c340618092018496a86cf1d3204e466f9571107a4bfc9c98611136a09f42f8806d03863aa202ac609003617ec030918d23d24bb496a8e99115e0cf4977825900aa24b488440a1823a48a48ca80450df9000613580a12482047408d85fb1bca463497696db115e00049778259067a0cfc05ad2d523d10286920811d00f24494877844d0c321bf401f86cb1caa401204bc5fb0e790246019800e811f1444b86408781ca07c47584083819a268a007c035181e2c546b9800f04ea35aa03bc10b0196037c06e400f9ae6020c6958c0f00ee35942c0800f00fa2e444308d4a810701dc6b28c0f020635ca03ec21b0c8222141d9849f1dd5003e007807d1aa501de6b980771722025c6a5808f181e021c06580831a5501de04b8d4b0122164cbc696bb00ee34aa04bcd73010e024434680ba810f021c048cd6b1ae6023c13a8c0e811f00d458a4087981e040cb5d8d64801f303c10b8581036a1e1c1d99357001e20d458a87c701da1afc978818d033901f60078b1504421e1c1ed89bd25b620d43e38c0f105a22749a88d6b12e2352c043811500fa020c06387e114a213347628d6528422d742c089fd02962512043c0ed01d6354c6378ec5261629bc6b24083981e08843c383db137a4b6c41a800f162a25c46a5944d010603b46a9408384421e1c1ed89bd25b620d43f08c0f22763b146b585872f96165ca0a8d1280ef04146074035806a065403b80870bde01e40418fa303364582043c2d1010e015c01a8195094a023c04180791fb6066c6f5408f85a207ca03bc079010639a404180970336458418f8083012e066c95e830505860b3401a8091014201dc05a96d500f2021c16696d9011e0b4414391cd0cfa056a05ac079011e03d203bc0350632024404b830500ed028604380351ff9025e01a8091012d021e03c80a11f46021c182831d08ce3e52043c087014201e405a8fa2810f01e40508087237a3f6c335800e8143020c0cd80a0816b00d420540a1810e020c01a819500f20b44734916108ce01341829741253a17bc0f99842810f01e413681210232020c01a81950216090c1448091012e064c01c80a1016a021c0268135005e015447a955109262992043c10b21c6021c86b40b58242023c01a8091059a01e4050845b050e5d8c04180970336066416880d50635028601a807908c20b0cad68121010601e477484991cd1022e10e8b36810700d40ca810b0512020c01a80908107025c728808a806b03dc03c8e69058603dc04782d1016a00d402b80832e5646ec67380a11665020e168803500ae02d403c826d049e0b3407b800f011e5cac32b85db072646ec67380831672)) (q (ReplayFast.packedGroup 6 0x44c249801f000a023c0408b69270206a402a850f062e1722040c0170a220202047c017011e04dcb8640718d1a044a00fc0170036396c0eb919e802f006c00b801f1c420bfa022c00504d9007e00d8e21002e0bf400f82c1028204e400d83c922121824435401f802e011400f801b2ea609a2022c139027a011413680052fe20c1a022c141027204f40938017266e006c21f811309260114a7c871b0c1256141b786792ea611dc4f791090c72192428a84bf2ca60f2426683db007602a403883fd1076211442387f9012e40c4705907c812f2cb42fc8fed1cde3ffa038c07120ca3fcc04b9006815300ec084807102560fb40548e7310b205941468153239505964108805213a43c487f8197047a09dc1b582510021054e04b8fe08257433489b809724c104261fe883b108a211c3fc8109025642d439d910a82572cb42fc90a91cde43aa084c28d1c1643cc596915a808b011406dc01b1cb501160898139002e4cdc5344017808a044c06d812b0212005c012813d028a04e40a0843712b629a2095c01b02560d34135984f2dc2538c52583e103110426022801b0226036c07297530256337c08486090c165b8470d81892ca6026c1ef816d05f62e32084c0e5008a036c180810905b2538c136834903e5042600d82e72ea6080c1a7908d07c2292a072c01b1c41036e022801b075e039406d80a320ce4e04a17817b0e465b8434d870b079227c484640e58036085c1d786090d9e09b4220809b120a0954a4840db80361c6c1e48188808b044c02281ad0b32015e0eb8b9a808b011400286091cfe613c1a140458e36006c71082c7000a09b41e4824f00363f94002865707be0f84160816504c60d2c1a682130c8a03940cc860b193e003c0e3880b02410016089801b0212388400280db060e09ac22183c907be01140a98fe505fe146c66f84671c69011606d8273021200141e482c12a320f1c22183e9060e006cba98e210c12396cc2782ff01020b54102804500ae26443ee843a82a700145eb40db821200141e483df0036388406d8ba32ea60f1c0a98e5b17ad036e084800500365d4c71083c9078e054c72d83590322036c084800500365d4c71083c9078e054c72d83df17ae3f94619851b082e03120c8c0db0212001400d97531c420f241e381531cb60f841ef82c9114a07bc4af81a70ed6339a06dc109000a006cba98e2107920f1c0a98e5b07be044c25f846904d6026406d819117462f5a0c8cdfb05f6244a0a9c3df00361c6c9c5984f0c1239ec6d58ba305f211b2052c06d075901c68308bf9227900366f185ef22ca51cc87a4005860a006cba98e210212044c24980050c1239ec196949106620aa4b1f80810846003403881c11e3e107c1028217305e0f84526985907060f52006c109000a0cc4196808108465cb400d97530512524431c83930226124c32b8991001e0ffc41d88471bb2003201fcd511ade1a243c19371295d00366ba810b1ada3554a07857901c6074ca60400580365d4c084871b000a078c195824b07f217441358353001a0b0401f8991015500fe0f19525020e3c7c0368153075900363b5800d049600fc1fc83050036085c1ed83bd07aa24541cd806d0576062c1d640058212044c0c880a5000a006c5f384f70841029600d97530e360d6413583e9014a337c006804b2b32245419f419180365d4c38d889f0212044ca858005032225cc1758359193209cc1f48e3d2e6d064615f806723a2119c1358190800b001425c851886b31b9c5bf42bf80362f9c27b83f704d619e4305819083e7270416441d983e626e2022c01b008a1e4c5254109803638841fa860904560b9c33c82bf0df204241fb8075309e09cca79949f238504261fa86090036388415f86f92ea60aa40ec820500ce474488497ff08ce0c1c139845b060215d4280830f084a04244c882c1135610ba15fc3f50c12076400d8e210226124c1828333057e08140fe820b00ce47448848467060e09ac181835905b26184b418765122a5cec1f289aa857f006c1fa86092c7e0b9c13582bf042e01d4139949f0bb50fde10b826b07ed0fd643581d980365d4c22384830ed6044c0ec84c307ea0e9e38d82c701ba0e9c495833e89071dac089801b096611a4985899b042e01d41d64469822612e438d8991067e0372223c76b00361444287845a884309ac78f82168323044c249891508462704b968190824331cc636812128022f121f7c6ff2ed50d0e13681d780360eba0e0c01b0cf258fc539412b81464d02062ce79038100de1e086dd006e01040a489c11e2a3b0c3fa88ab0dc61fdc3e987ef108e527c98083e90162062c0ab80df092621d439f85812546565c8ee403782922704019916322d2459400280371e2a459c39f86e311ae234441092ff04d643d445386df222e05148b08447032e45241b6949f2f5a0f6c0568f2d042d00de8b2819500860e6c014400593820014062916322d2457c8b285f71d360fbc35d812b119e235446883430fa6210c97f85510aa622a48aa80dd1d0a459c13590f5047a186431787eb0cb218e430e80372699031600284ab000a01044e08469118a1fdc3e980c5256a172c95e40c5808223143fa88ab0fee210c21085fd2566075c06e80c5032e4ab20ebc0471e2a50e40ca8495253500164e090e721c2438c86e90a10bee3a6c46788d710d2) (q (ReplayFast.packedGroup 6 0x5ce058902d2af905c610f8c131a2e03241e6946d036631cc1ad817302e235848528cf082470d84091867719d503be09283dd050e34145c783d88037044c002801b07f201c425c8191049606a4bb48e690489006e38d80d7007e044c002801b036203bc25997870b7a07f40dc89cb01f2327c10b826b1e5a01b41d68ace83731c6c06b803f01fe264407c40ef822603bc00241b18226039407f8005096e12fc2de85bb03f207f43b18767059615c44008439123e408a0d5c005022612fcaa680ff0c12003401f97690b7a07f40e089db01f1064620080dc8313006c06b8140830b0dd4036804b0a2214143068a8d23a206ac13f8f6082f7164cbc3416b859205ec346816b17a9060e0cc82f7062505ae019816a830300cc10b417b994a075403b8bd482ef0f0c746416b995a32a4653940103a9059606f80dc82c7032406e415381be033406e414786fe051a0a0d1b3042d04f60bb8b1c80fb15fc03e41378c065c3a098c7850b0504ae00d82e6823f006cb1f4109865a00fa083c01b0455040600d8e7a81ff006cba94017860a005a06bc1ad000901c6305801b000a043c038804b007e37641fc824b237216ec3b28385003a01b414284e50ec616f40fc85711e36145c2008f11035a5e1c7c08aaf0399030e1d9820c81530e2c1e440978036116a046c13923d501ce1d180c2808b064c4dd402584ba01ca00fc69f0d3a2642007ce81000900360878005807e00140898405087e0c14249800f08c209ac00f84bf0a1e00ec0ca800d28960ff200fc025007e044c00d800f292211ec6ec8c33007e00140898405087e0c142498d92801f044c0028405087e00fc182849308c204dc080826b0656007a002c045007e00141368dd91f4e069400782c1016d003e01f8dd900360114002826d1f4e069400781c7049e593c6ba8657012e048467c8dc5043a047a022c005007e0094022864b057a09b48d995ad2c0a236a022c03f000a0c1401281130926023405484b309724c2c0228c9f01ae140c28081368153001401f83050226124c05484af08ea327c4c340d79b8614e2054c0a90036388408984c30c1601c420882cd1812394c02240a9807e001400d9753060a00940898493090e12f425f82cb2616011464f826928fe261a046c01b2ea6082c0548487097e070426d8609011a1de2054c1850406506c05482f529d5009601f8113020e10142308113020e006cba98405004a058c0b580d70c1258fc18d965281af044c07f80e5020e006cba99669004a09ac06b8f0302d6058c202843f060a124c811857502020e4c1de832b0582025438d845708521a0c0848a170bde45dc8b98aab1be1042606b801b0cae0c341618d9f1902503c3c189791a3625ec5fa40258226041c20280251c6a0422012c1070036044c06b9753012a026c20286092c7e04ac0128559063610f469c412b8036182417381072922044c06b80ff01ca5d4c6ec826b080a37dc17687130c8a0f841998f1b0a2a12fc2ed4107800a593c6ec8c99000a09b477480ff0582376404bc005034a025a07fc01b042e376400d879b020e03fc71097530c1208ac22082e714961c4c12d82ed2a4e11ac6fb919a820f006c3cd80451dd23884ba983af0e26292c3058915015503fe083801b2ea638843cd80ff213e0ebc3058a5681ff006c71080ff025604c417683c51b9904c66fb826c8257041c00d97531c4204c401340ff820e04ac01281c301fe478413680a303b104ae00d97531c421e6c0958713149604c6305965282572524715818305e9041e00d97531c421e6c08981070d3e5494400847902560a9c78f826d070e09f41768f128257044c083801b1c420f4c30590ae81a704c40694101803659a438d818881af035c0958101022504de0ca972d1cca06fa080c40508ae101400d9753026e1dbcba696e117a24b841a38101293d04de202801b2ea604dcb708bd10136025423a8324826f006cba9963f0cf2192426194d5059610f206bc113003604ac09b86491c42191c2b897cd09f2001413680d70822071403840d7800a09b477480d7007d04de01f801b000a19e4305826d1dd2035e18280050226124c48a819501ae399401c914909e64592095c5970225034e11480d30831042619b803e8153080ca0d821a812f006c00781c70cae0484022868b049e1aac4058dc5119207a408f889d0b85023e1f086d2810355342cc8112803f06545438e650b49005e00f8017150d01c61fc824b06e500fe00f801717ad007e00b803f00e2115c01f8081003e023c00d80951cb60f8452687050c12005c73d97530226026cb1f842905f20f1a040c017007e01c4230403f803e06b40478081000a005c1f0801b1cb6293438282c1012e3c240078609292239ec0548c6b07261b7432b83c7305e291c9c08317007e0b749f540a98c92006c710975305a1025e8e4826c811f023c0408097003e006c3c98e5a812f007c04b83e503fa18240e04097802e007c304801b035a0b9c0dc808f000a044c2498423193e0e7c7dd9241247a281c01c85f91f4e37a4916408f802e01c400f801b0226182472d97531c421e4c3fd83e503fa0f4cb2940718a2206c200fc01b1cb6006c10b860900360b9cc289753003e27bc038809b04d6240478f81812ca501c60899481003f4e2c00b860900360b9c1e4890f072a3884ba982a900e2) (ReplayFast.packedGroup 6 0xc743f94057800a043c02b91bf00f2053c304812b0bb5015e040803f000a01e49bb85bd0b7607e43b180a501ca0e3c02b80f281cb01e401f80050b761d943b18767014a0cd419d80e52f0e02040c48273074d03ce19a95930a25039609c800526ee091c165804d030203941a98926814b00142dd87630b7a07e4040801700f24ddc304812b071e176c6f0843303c603fc540899121d1020601f800500f20fe4200866d00e2092c73481a90676142c0f181cd0756069459d4079800a0204002810f029e001409d80a501fe044c24980f301ca00fc0c083930c120cc4083826d055201e408f8e690b32466c0f189cf03d504ee002803f0e365524080c1f9003103ce00b8181054a09ac0388f1f032a0a24a8589911cca459487a914922c2185c4f540a58202053a035d16100d64284052916480d700dc0de806b001a10fc079814922c903ce035800d087e04ea035c06b07f205841f98493073603ca0b0c26b21ea4594035972d0dfa4582035c19500d6459209dd1672e5a04ec01c8fa301e703cc8b2414983b6052209dc3f902750526129852a814b052403581952e5a251c1078841107a21fc97f8161014a55cc8a441618a9e0012052c06d014a458c0358195128e5d0c89080f2814b01ac0ca89470aea02948b384a101e50296002800d2f0e5ffa035c0370802142c8b3825322c2458c9809155014a14148af806b030a4522035cfbd00d622ba052d16322aa458422a91491f7a22bc12b806b8936261201bc0a5032a4c04035916522d202940ca9161214210048b385f722aa00dc22a91491f7a22bc4598869115655ec88b83c122c61cfc4ab86e322be0c144514037814a06540359169006e4282052c3f9073601ac8b491652e5a2704014406b82c20fe40bf80a500d60eb4006916722ca03cc09dd121055a157a079c1db0d9501ae0b083f902fe029409d915f22c245a4301806b00da43d48a496630d52124c07940a5887e0294541417f8276457c8b0816107f2011c0c581a1033e1ce43648493073645a435d860307f62104455887f0dca15345438271229104ee0e2813b0a060c140b091690ed6458c21f800d22ce157c39f9097308905868b48195035e0584125840108aa441c8b0916522923ef445988ab21261b8a03bc0770bf205fc41c8841115620f497f81d082ff076487290a10536037485085ef060a0c9c78b817f0fe507661fc84931b3a5ef43a241d186425efc769407787f201dc7658201211d01de002871b2036085c0658077041902c60c080b106c20f141e482d506fa0bcc22081d8839709fc0f08cd92552331a0aed849108a0574a6b4107807e035c083810102120cc41e284ef072105760648da6829f003400d412d969219a41534089827e19a40f34087801219a40484059919a21143dd814f03a2072ca6b805901110026048812d001235bc0438b95182605c4697878b1aea5e342ba815c8027004c00e80930531069e1528180810f00246b7818b010e069c9bb83bd143228346ba41a7810e062c09680911a5e35d46e58363196a0bac609919f278a093c12d882f18e64d7cbbb4087831600246b780871a5e35d46e583630e0e591465a4087801235bc9bb83c70582021c6394171801206b46b74087801235bc09680eb01224ddc1de8170801300240438b95025a02440d38c730336050a0d3c2c1034d021e0488789025a07743b883ef1aae04b40758c730d3e089c0489291113221dc6ba81a70f261fec6b0871d0df6021a0eecd7500122e5430d87ab034f02443c4812d1a5e2bdc0048b950b5e066c4d58fbe801304b40ee807b0122002475780c9182500261918d750b5e00142ba83170fd2353c0d38dd9196a460426580090fb9069e60981dd00f604b404880c102221f1441981a7045a4f1469741a79aea07742ba85af062e1fa46a7804704661dac0d3423384664e2ca6f41dd872a07742ba83230b5e06a418b8169196a46041238ccd25a50e560ee85751aea16bc00287e91a9e06a400484ca83bb04b4113809126d6226c3e2889726b606a4609814903b90c8e67a8d7481df0c8c6f14033806603ba0a0c03302810e2e01983f6828f00cc0a341eb806607aa1c3c03308e10e160198430870700cc34b437f80661b320bcc03302f10dd6019881286df00cc6d243698066170a1b0c0330f990d6e0198636856f00cc15b4359806619ba1a9c03307ad0d4601983ae868f00cc38c434380660dfa192c03306d10c6e019900a860300cc77d42ff8066341217ec03316d90bee019953485f300cc3cd41e78066079a17bc03317c10bd60198b5285db00cc6c842e780662e92168c03317710b360198da2858f00cc5d942c3806631fa08cc03302310afe0198b62857300cc66a42a780662d12146c0331915032e01980ca818f00cc06340bf806602fa142c03318b509fe0198cdc84fb00cc68f42638066321212ec033179909560198bea84a300cc5d6423d8066313a115c0331b5108a60198dae843700cc5c04217806630f2106c0331b0d082e0198cbc840b00cc5dd41fd806636c20f9c0331b6907be0198cce83d332d42028cc083c716f46cc85ba83b319540cc41d7846e0d4a0eac0412b69074e2c288de838b06840cf82de8387056404441c18c3e114c17441bf857223d41a88ce883733e34964829b1f5506ce22e8f09012106c655081970525)))) (q (q (ReplayFast.packedGroup 6 0x2d63c98203077e0dec16091cd008e33a41364079806a0ef403c884d04c208b405780ad122616a405a8ea7102e09b205ac035077a01e40088a87109a08b413080af015a16a448982cb016a133a047c217011e07ca05ac2c109a1023e065828d083608aa03cc035077a01e44e0801080f300d416582e301be0ef406d80b506f20decb4a82c1126601e4136834b069a0f7c04782ab0426336c26b8ce51dc901e601a949f00f202ee1ef86c880f300d41de80b512660fa406f843f05c65a5402d80db09260d3c1f08078816b00d41de87dd002102865a080a0806b00d4053c247014d00d616082e310d600d43c983e503f20f3c05a984f2d2902d6486803590d600d416083cb014f4ddc00287ca8143017c1da9403176e3bdc5d54035a6ee0b0416580350142381405a826d091a1d9448183f081430b2c01a80df0142528c002838f03f2080c1df826d07ca0b7c02787650ece029c05d80112cce56b424840bb986630ea050c0df09260b2c28580a10eca0b0401a80b5071e143c1018a1517fa118464c80ee816b0b2c702826d014f177c246966704d1028616580df07ca0b0401a81f9079e0e3cb1d8e0504da165c39a85df1c6d022602f8b5728da2dda041c083054e0b1c02f82750409020e03e81ff0106017c102878700fa07fc0448ec505ce03b44b782a6811301f40ff8251054e081402f80c90c82020e66d821a80ff25c446488eb281501f602f849302a5017e078805f03fe037c06880dc80bf01f409f81e70176017c05080f101864d5a03ec0f103ce336c03e80fc80bf01fc02f85952a9a079c03f805f1d8a052c34480f1027e0eec04480bb024a232a02fc07f011204fc07881ff01be044c068805e80ff03f407881e700fb087409f401180fa05ac0d6801080fb01f4b2580110d1a020a03ec011059201f47408b6680fb01f400882c90f2201fc0538b351dfe57d40ff40a79d02004203ec01104fe0afc17b822f26ce082c03e817b03dd020e01f83db17e60f241ac841301be415203fc011035a05ac03f82210232078404181050cce040c1678bfe81070b24346801080ff0b24008819d035a040c117816b0f2207844f696b701690046008811901f609fc13a82f68023004404181e1014e5952008c011010607840538a1a802301fc0088083014e330203fc08303c1004607d808303c21e2411393d312364fa406692eb1132225444b88a1296a1d743ac86890d0e1a144e188231106201c42d81ed03e2039c074807f095212b41f684510bf203fc083855b08e637d442c885701c61f9417081b700221b1a083c969109e11ca07fc23b047e0a7a008c5f908a20fb407f87f901c6587c14f823f06e20044083847310aa211c455883b026e20e409941078ab60b6c467813681ff216446b8473026e156a071c8050ff209dcb0f829e810703ec3c4866901c603fc113810714364f4ca07891b27d20e5c44b94b5074a1a142fb880710b6311c0668131010612b4073807f08a2047c433829e823f0d1413b410781f603fc071816b0762286ca0740ff81f6087408140e381f608740538102818b1b2c91440a781f6089c00280a717ca19a406281070aea03fc5ed85b316d6038a07fc0fb014e2f9406281070aea19a407f8005282a2f4c1d29242820f2f943c4822727a6449ca5a8689177e50645ed40c5814e2f9433480fb0f12089c5ee954b298652d40838bf2814f03ec0649401014e334c47e857b02d63aac08f40a7814e03eca008475018a0d5c65040c5814e03eca00947528323132053c0fb280227744ec80c90f12124c07f8005198e072c34484d501da530466885e302ee52e423189c30cca196c1ad87c10f9210542ba857b10be07a466980c5073211743578047293e0804650805d014e0f341d1872109a625b4360831481ff03ec1c980ff025208740f083c7280615d450d857b19a650543578cc708c61352094c0ff01f6046413a827e81ff0bdc5f2812901fe0e4c07d86692986040ca07857517ba0f1ca0a8a1a825303ec113810281ff040c07d822701fe0bdc5ed8689025215d48938be4825303ec17b8be5078e19a45bd86ae823f0b0462640ff81f6089c07f410785822efa07fc39305ee2f7452f8be481f7336407d81b502d6089415c878b076219a439788cb10621d6445687490dba464207dcbdf05820ae40da8c490d1603aca6e8cd8816b041403e80b481e70ce42228935151613cc8124077931e145a021cd071a8100de020916513820104079800d220e10fc0ca90a122ce458472e803722d201dc02193c32dfa1a9435381972a661cfc39b86b90d8601941f3897481e7010400691070e36115407990a1138245248b28037032e3ef406e80a3116a1f4c202824302ad03ce8b0804194ee003421f80f3008203ec6fe927481f75a7c53b8f732db63b0c2e6826b0fea27dc8d7404181e610fc22a92bd25724a1c86f8041133903ce07d80f30e360034872840506dd03ee0798a770e360b2419b800d081e10fc07d8dfd21a503ee164800d087e379486a826b21565b6c71387af051e0a940b9956081e7065c53b871b00820034207807b1d860aec05187f705a203ec3e9878b2eaa055a063c1e702320d7c06340e582523dc2031cc8d01ea018c6d940bd863a21b2052c19501ba17b47658b2d0e6101e60ca80792e56131405e90bc80f321340358a271cca) (q (ReplayFast.packedGroup 6 0x74002800704d6013c03c80591f122ab48978405016d013e05383c9014e0f7c0088025003a01e4002800700b23e24436819706160c840e7804f00a21b3c4998fe50106017c47a818f309e2ed402d8bbd099215d4c0c4051817a0a54030404f8baa177c2378ea68063014c89784091725009600e807909260014003804f07b63e240128031009201441728b99204a0b04227971701e60ffcad68845067a20841b5402580f2001400380591ea20164003801d004a013c002801102a209ac09c845f02d9013e01283c9014d00960538393003a01e4002800700b20cc40128181064a0d441358f890e362e6489780b7009e2e0c6bb828727ea15d41cc404f9e7e057a012c025067a0f6c00380a7003a001419881cf06560c1403c849300b209ac1608a8b05ca0d9c40f881d108622cc720886f204a24d402891c9080e10b2012c007014e00740028331039e0cac182826b05822a2c17295ad20de24d48878df307d6185c03a401d80f200140038059055e060402780970c9a007402a8025011e08244a58a3107c613b202ac5e10bce3f8a012c0111ea2255200ec04f003a023c19a800700b200147a88078803b0c1404b82af2b5a0014003804f097609ac0c083db003a4b54837861f05d2066c1b6881d0fea22ccb0f8fbd2252402414e9150803b013c435801d0dea0abc0c0804f0eca0f9411680970c9a0164ad6877509c2001c13580050c3e09bc174819b16aa2ed45d3805f048a61a200ec007012e045c1578181009e21ac10480b9060a1934ad6826b00f2124c02c801d07c61e4c2d680250c22015496780050976187c0e082e90352066c748885118661e9412287270a6d007610482af19d2007423e4097855e0604c278005000e0abc027826b0c3e09bc04b82e903362ed4041805f16aa03ac36d809f14460a6c1489128812f0abc13593410301013e157818107120de403c8005000e0164262804f080a122203cc005012e029c03c82af030256b41c483bd06f2004405487751dda515c747806130a20dba054c097014e01e4157818107120de41d095ad077a00441f08a3f00b220042d593bd091a05d2053c007000a2a9a04bc005000e2a9c0278079800a01be003972a809f0abc15e8a3f09ea06041c282fb07c206fc66b404d851e0c2418e90ac800f001c02690ae800f001c027807904d601bc1578141006a55f203cc00501be12fc06b803f020216f2037c26b000e01640378aad00f2618c120846f028d01e602783c900de0b04c27809680df09ac0378079007200d40d682c10352025cba48c991dc9025e01a8039002209ac02680072b0a56b40308ce1010d01e603783c9009d01be135806f06860adc0268059139e03e203bc669008501be027826b000e0cc40d4832d060a01341f081ad0582472406f82cb19c206cc2498171010e071c090806f2d0601e4732917480df013c1c980070dba33a43908749019e23a2027c04f006a38bc003804f0072023c367826b009a4ddc0029715006a0f6c54e829300ee124c551806f032623344228821012e0c141718303067a0d9204bc03505c63d8a047c333061e004203bc04f04d64ddc002803905262a8c0c981a900c501be5518a9d08a22b5492091e70516571a027c181055e001c026826b00de037c0d5800d164626aa026c401009a013c037c181055e1f2a027c04d080200d41608a04809b037c0278283009a001c2008059092601bc01a83e107be06b41c488f500ee09ac0d4808f309e016c99389f31dc9023e285826919d2177c2f0875280ef0b04037c04f0506001c306818104be0abc054404d8a22001e003886b00720604157804d08021f2a026c00710d600e40c082af04d60d4438d814f153a2a8c550844f08c202aa003c077000e01dc0a7804d0506098406f806f00b2183c0584079a4ee3c8489e4077842201bc0c082af04be0adc02c83c9078a245c1798077237e0f0403c407780de0f2402c8181055e097c1a882b70a3a100403b40798caa183c0cc40778422037caee80770a2e58a41be865480df0b041f0807900de189c056826b01be0e7466d8c9f215e0e1a03cc03904220f7c1f08035058201e4109834b06ee3fea03cc03904220f7c6e48035015e072406f859701be02bc1ce805909825534002405980f2016425b84b30cda025c0a7405984d601e404784b1032a029c47c87f300f2023c25897150926029c11884b5018223e439d95ed0e764cbc42287d501c221d472e81930fc6002c0ac805902a900a6545902513fe0ce401440b5835a0602053c07911f2029c05a972b0166098205ac4b7096619b404b801a814f109c03c408f91f25caa03cc11311f2037cb9540758f4a22bc0a6901720023a5c801406380fa07fa01cc039109a08b416f819f0072037c01a83c7290201d201cc0a70662013406c80b301ae08e401c87930c9e618c9748655080500e6053816900720fa421f807b01be0b8c0d6804d01b202cc198832b00f20e4c05680d7092608e41418305006a03041ef82c104d60b7caee816f081626e412c8c33011e018c3c18d1d0cd21d3465c88e90bde4d8a01cc0a701ae037c02680d906620cac03c849304720c146f18195173a2ebc8e38039089e2a44992407987f210141254035806a0ef417182cb00f21e4c9c580b501860e44c2796951251030e3c98703040209b48d9984f1e99) (ReplayFast.packedGroup 6 0x16cc0178c8318f6534463b404580a200fc6318015006a056c0028bcb019241541dd804480a300fc63182630cd20112027c181002b06b400a804b00be0bd45a88b5728022cca025c007009d00560258015008b06b46444015808a012c38d984f18a60d7c00a404b80960f3439281ad000a01443c18669074a014c01d822305e21e4c004843f0f561c6c38e86dd0df6116447588e31bb22274151868700aa10141e380c52481015663a976b02f9014e02583a5035a01443c18725079a014c3c980090e361c7436e86fb08b2238c151868918f62f2c0ad83a50cd21e0c002802f12f631dc49f8c8280a706b4643405184c600ec3d5871b05861b742a1880304b9012e62e804b18bd013e8d88008809707940258c5904ea2f0a025c1ad18be2f0c62a828503ca3bfc3468c56808b00ec646403f87b6060201dc03b017e08740c6403b84ea2f3a019cdd9002100c61ba831b1a7900be3c186670b1201fa015c22703a500a634583d10f061c9431294e4804b39940ca4021800e5db200fcf81050e0bfc02194011aed007613381d72c5e009a009c01d2235002e02b90c321360a6c7f840098012004c1e48dd90015007602b9217053640f200dc05723fa40dc14d91108013006400983df00160024010805708ce0fa4034806705822794b9540098032002c3c9800930b21c72004c9150011005637a80108027004c00c876b0016023cc28801b002a060200dc7932d7200d4c2783070ea9002e00c801f004a006c00e83e90016060400383c501ba54941bc91c107b9007e0058181004a006c00e82730726015c00383c9078a0de413d801f03ae099c0c1804b2bbd009600e83e900ae5caa00fc033050e03b41ec401d801606040048057000e026400e949f0402103405987670ede007c1e0805d0b7e28b200ec0572e56002c0498181056207dc00e801b00160024003802906f23e4401240298036002c1e2402583020ac404c8379070209e4501846d045e04f40c082b305f211943688914803b0fe400d800b0302015cb95824b078a0de413c821108da141409e401b8016060400980158ed6023c43586cf008e001ca4f82e30596103413987750ede50bc493401380ae2a9a005c2c1035a002c009813501aa087407a4013801206b4005800f0d1603ac8cc8789044e050c3bd94b50a8216dc2ba900f186608b4009824d002a10d4b3e821d1b41003e0058c87179e0874646400b8452032c10b827503e5002600481ad0016015c00780df154d003e005801903020a9404384931356015c00391312482465408e85fb128648a2005c0090726002c00c82d30e0e3a041f48181054a021c02b800722ce3b2c12991a716d20c1476d400b8302021c0488007021634b401583830cee20c46aa88071e3e09bc19f82a08013007400480870dba006403d801b0122015c012800f0582048400588ef006a230c01488ad295e15d47934029870e015c00381670149003e04880d3001e1d8456d4025801202444d583bb08560b046068bc5044e4cd2007c00f0121007638d83868037124c17781648033001c136400f97f60874694400b81224fb4688821d17e1001e00386dd029e00c40374007801e0064003972b0016003c02c8191261600347d38aeb001e053c304810d00b2002c089930b001a3e9c01f849303220ad400c80070036405480390090c2e404406b8e9107160ce200dc11303220c142498019000e399483290592e42185c822833103aa3fca005c0b5001500660058007055e00740c08799046a4ddc1358a3f005213b400886212306068c66d8a0f00c5003e00580070032003c00d81cf1d720cc48c183c88037006400582af0302460c00582af03024ddc014801104d6007400c802f2392003c00381b900360a6c043917d0896454a00dc48522fd003e005803f001e0abc0148024801f0064017800b007e001c02c826b00360cc419786090a224ddc7bd817903024c2c7d3809d2d0202dc00781eb0336356200dc019003600be0058031021e00ba018c00b055e02d2017c007039e14448574019803200740a6800d00320074003877d00320074005800700b21b3c017826b0c1a3d640a381990062020475c403182122ab402d402f8032007400585af000e016401d802f02120cb4545902510da3e24008844d032e282c032402f80320074005800700b24ddcb9f818106a209ac98581a913ea024416b89ab024607aa00ec00b055e0074012d37703010076014837907123d4a00cc019060a00fc00e826b00322fbc03081a9010a57b42308300803308440478007002209ac00e8053005206a400c820700fa009200cc0d7064a0b1400c4029855e06041de8388804b5c54003886d13fe0b94103815d204900761b9801d03020abc0a6401d835a002e1358007003a0014012886d00160f6c027830505ca081c967836d103e1f4c3dc81c3003a0014003912f1f11002e005801d000e060415a80a700b230d2005c005003a001c012804f060a09ac0058a8b039e00a481282e510da077c837832500f200c47998045024e10440174031800a0074003802504d6002c1038211064a01e40a281a91f121c6c018802e8053073c1fc80288017001c00e8005004a21b4135820705ca013c182807909260144812971513fe1f8c00587db1f11014602782b700a218fc37682f880a3060412f860d0332))) (q (ReplayFast.packedGroup 6 0x1c01587ab0235001e0018005000e337cc278296801b000c0028135309e0452002c003035a0034004800106be0012006c00d003e0042006c00300120004018801506be000c0048031002a007c003800d18722fb40a18cdf1425003600180090062005400687ab309e33f468185430285003600680090076003a008c003042e613c12a400f801e020c00f80030002085cc27835f04a9003e0018031001219a4002821f0016066c99a400d835a000a005c0570045001601080028003000c0d680030062002c00d80030012005400780110cd2000c004843f000e00140cb8001001a00e45534011806603d2007c03301950036000801d004a009a005c003006200cc0048003002a007c10f8007042e310499a807b04d9000e0018f450025000e001802f0011000e0058017001a00240018035001e00dc6a0400d8016005c38d98510012000c006802d007e003e33483b7003100360d38351233e0b6413686cf001e026c11b400b800e09b4004800d000600cc0058029008600641dd8f80801709ac004800d00060044540800a807f00fc1b18b26807f2e141ae8b70802b0a9400a403d860a031a01bc3050f4500d6182837e801f0c14482800e805b0c1417e4011947a0042015c305050100961958010800300048534023800245d200ec33100210066000913080070f246ec8019013609ac051818100060094011832b0662183c00e8d77050e00ac7c04025813610fc011832b0662183c013802906de075c189802508fe1312013c00122f64b2488b89cd21f1008eb8a8305013610fc01b832d004600a4b17826703ae1bdc013402980ee0bfa011c00122ea445c8a180e5214d000e000801901460fe403591610006428406e81970489006e0009160802700041d49128801744a4000c01900460044004800b0e2e00041008319061200341a4896c80030024011801100161c5c18c826b06120c7c00688190002003482b829b259100060008349053640d2005c00900260fe4001800a80270024051802300161c7c024801300220024006826b00360b0400a835f069212148c180290502007c5f6402980923a3c0eb401b802206045b782490036075c1aa8775239e0f1200dcf370079002e011801b001600d41e3400b8012008c008801b07c20f7c18e8309001a02f40dd800a8037008c1e440138046002438d80290a121c7c024938b00220c24006826b0a1e025418883c90f2606b4c27808d0492004c00d81f509961bf41a0918a8053002438d80230022003404d802d079200d4c2782392b0a00a2016c0090046004418e8309001a02f40058f5306f21e4c1ef8448805301340304023805a05a4011802d00520fe403880490496000c1324029805200b418283ad00da24546fe824a804b0034a4f80b30901008e011840509260c14011843f0049008e01683ad00da124c182824b07f2008a016c00901460024016800d008200fc0318dd9008a065c1b790e4808b14141358455001a0c1406f82e900b6223a01fc009080a00b60048029860a00b2011c9151cc9007e003801f04d900861608014803f032406e803f004600ac00f803504fa0084014800e807f008c03d80c90056007c06e8035008e008401f800f00523482011c0c901ba008c015801f00f600d4023803f1a4200a4018403f819204443e388c9000e086499a8e9d001e1a0c206402380f6032408887c326b600ac00f800704320bb4076802301ba037c01a8047293e09f401493f9001e15d4206876f29bd00c6160800e8057007c03d80090192086408882750f8a226c018831b06d200acc1c82c10146003c18680291a4a36b44848d8880630024051801f00120014c2787ab05820054c28816305c6527c01f96570175007e03d80090192001c0c080a30136007cc288044803f032400382190062007cbaa8cdf022210743e2889b0b7234f2022c40d01b900fe0038047040210340d88039030100a6064821901d6524c03987c0804707f41dd80c9068e2a6c1664015802a00ec011808300be018c007802905ba1e240a194b527a600fc1868b49168203244848088807f017c0419401168d00a6041868b00be03ac5db86690f0600fc02f4023801e00ec041868b00be03ac00a802300522edc3c18669007f536c5a14029b09e020c02f8063001e0b743c494b527a615d46ec87331681008e00a879307ca07e400780830d16017c031800500522d0c0968b491236008c04585750182014a014c7930e3a1bec1f281fb000e0b6410a808300be001400780c9007e2edc33483bb0052415401a8b74807f017c064800f1d5650042ba8b410112376475b403b81460062017d6690021005600a8a2b00f900563cc8cdb274207fa007c0b5030200ec00a800f077a0044017804b16ae613c1af8c52805f012c01f803b072600bc59982f528c2017a01fc01500760ef4008800f0f2600bc38e870706be2f0411e9401030d00ee017803f00760114c278180808b0114017803f009e00ec028801103021e4c1f2812f03f2015402c80a105e90166008804f00760ee4194808d0719015612e8bc90af260640c6405386521bc41cc85df0bce4e94a4e4051805e00fc6ec803a808b00bc01f803b2d72060201fc181001e1e4cb5c83e516ae07ec00382d918a637641af8010805f00fc631801502b6098c02283931796322410c80c91dee) (q (ReplayFast.packedGroup 1 0x4401e4003800606b4004803b000a000402f835f001a001c0058669001d0046c278002801f000c00280f5309e03da003c0030002001402f835f0a86) (ReplayFast.packedGroup 0 0x1400180cb0006002400280010076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36963 : (runProg 6 (evenMask 217) (s36963,get4 s36963 0) p36963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h60 h78 h82 h84 h86 h88 h92 h104 h106 h108 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R Z6902 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R Z4468 u126 126),Z7599,(R u79 Z746 79)⟩,⟨(R Z1736 u42 42),(R (R Z5146 u60 60) u78 78),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2548 49),Z6058,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z159,Z3730,(R (R Z7016 u40 40) u104 104),Z159⟩,⟨(R Z1070 u86 86),Z4676,Z7768,(R Z1070 u86 86)⟩,⟨Z1911,(R Z5497 u60 60),Z1911,Z1911⟩,⟨(R (R Z2805 u86 86) u126 126),Z6264,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z341 79),Z3963,(R Z7193 u82 82),(R u79 Z341 79)⟩,⟨Z1286,Z4835,Z1286,Z1286⟩,⟨(R u106 Z2168 106),(R Z5648 u60 60),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3045 127),Z6564,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4168 u78 78),Z7294,(R u79 Z551 79)⟩,⟨Z1482,Z5009,Z1482,Z1482⟩,⟨Z2358,(R Z5810 u126 126),Z2358,Z2358⟩,⟨Z3264,Z6722,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3587,Z6930,(R u65 Z26 65)⟩,⟨(R u15 Z764 15),Z4514,Z7691,(R u15 Z764 15)⟩,⟨Z1789,(R (R Z5164 u78 78) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2632 113),(R Z6104 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3764,(R (R (R Z7046 u40 40) u82 82) u104 104),(R u84 Z186 84)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4716 u60 60),(R (R (R Z7800 u40 40) u104 104) u116 116),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1941,(R Z5531 u126 126),Z1941,Z1941⟩,⟨Z2855,Z6320,Z2855,Z2855⟩⟩,⟨⟨(R u88 Z393 88),Z4018,(R Z7225 u82 82),(R u88 Z393 88)⟩,⟨(R u28 Z1304 28),(R Z4875 u126 126),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2191,(R Z5704 u126 126),Z2191,Z2191⟩,⟨Z3124,Z6600,Z3124,Z3124⟩⟩,⟨⟨Z602,Z4326,(R (R (R Z7378 u40 40) u104 104) u108 108),Z602⟩,⟨Z1507,(R Z5027 u60 60),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5862 u60 60) u126 126),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z6755 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z6969,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4552 u126 126),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1820,(R (R (R Z5192 u60 60) u78 78) u126 126),Z1820,Z1820⟩,⟨(R u49 Z2717 49),Z6164,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z247,Z3826,(R Z7102 u108 108),Z247⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4747,(R (R Z7828 u40 40) u104 104),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z1971 u104 104),(R Z5558 u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2927 49),(R (R Z6423 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4064,(R (R Z7254 u82 82) u116 116),(R u65 Z449 65)⟩,⟨(R u28 Z1344 28),(R Z4916 u78 78),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2247,(R (R Z5752 u60 60) u126 126),Z2247,Z2247⟩,⟨Z3195,(R (R Z6638 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),Z4374,Z7442,(R u79 Z657 79)⟩,⟨(R (R Z1548 u86 86) u126 126),(R Z5089 u78 78),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R Z2504 u104 104),Z5958,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3392,Z6837,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3682,(R Z6996 u108 108),(R u1 Z103 1)⟩,⟨(R u84 Z951 84),Z4604,(R Z7745 u116 116),(R u84 Z951 84)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z5454,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u22 Z2763 22),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3868,(R (R Z7154 u40 40) u104 104),(R (R Z298 u78 78) u86 86)⟩,⟨Z1254,Z4803,Z1254,Z1254⟩,⟨Z2029,Z5598,Z2029,Z2029⟩,⟨(R (R Z2986 u42 42) u60 60),(R (R Z6506 u40 40) u104 104),(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4116 u60 60),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u106 Z489 106)⟩,⟨(R u28 Z1400 28),Z4975,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2327,(R Z5778 u126 126),Z2327,Z2327⟩,⟨(R u63 Z3247 63),Z6669,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,Z4422,Z7477,Z695⟩,⟨(R u88 Z1647 88),(R Z5112 u78 78),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2531 113),Z6006,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,(R Z6874 u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3531,(R Z6908 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z750 79),Z4480,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u79 Z750 79)⟩,⟨Z1751,(R Z5151 u78 78),Z1751,Z1751⟩,⟨(R u113 Z2572 113),Z6068,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3741,(R (R Z7020 u40 40) u104 104),(R Z165 u20 20)⟩,⟨Z1075,(R Z4688 u60 60),(R (R Z7778 u40 40) u104 104),Z1075⟩,⟨Z1918,(R Z5505 u126 126),Z1918,Z1918⟩,⟨(R u63 Z2814 63),(R (R Z6268 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z3990,(R Z7198 u82 82),Z349⟩,⟨(R u28 Z1290 28),Z4850,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u106 Z2172 106),Z5653,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3056 127),Z6572,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z562,(R Z4176 u78 78),(R (R Z7325 u40 40) u104 104),Z562⟩,⟨Z1494,Z5013,Z1494,Z1494⟩,⟨Z2368,(R (R Z5816 u60 60) u126 126),Z2368,Z2368⟩,⟨(R u63 Z3272 63),(R Z6728 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R (R Z6939 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u15 Z768 15),Z4522,Z7695,(R u15 Z768 15)⟩,⟨Z1798,(R Z5178 u78 78),Z1798,Z1798⟩,⟨(R u113 Z2636 113),Z6126,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3771,Z7053,(R u1 Z201 1)⟩,⟨(R Z1151 u24 24),(R Z4724 u60 60),(R Z7810 u108 108),(R Z1151 u24 24)⟩,⟨(R Z1948 u40 40),Z5539,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6328,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z4030,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u1 Z414 1)⟩,⟨Z1308,(R Z4897 u126 126),Z1308,Z1308⟩,⟨Z2198,Z5713,Z2198,Z2198⟩,⟨(R u63 Z3140 63),(R Z6618 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4340,(R (R Z7382 u40 40) u104 104),(R (R Z615 u92 92) u108 108)⟩,⟨(R u22 Z1511 22),(R Z5045 u60 60),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5866 u60 60),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,(R Z6762 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,Z6984,(R u65 Z63 65)⟩,⟨(R u22 Z881 22),Z4560,(R Z7725 u108 108),(R u22 Z881 22)⟩,⟨Z1827,Z5427,Z1827,Z1827⟩,⟨(R u113 Z2732 113),(R Z6174 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3831,Z7122,(R u22 Z261 22)⟩,⟨(R u88 Z1217 88),(R Z4753 u78 78),(R (R Z7832 u40 40) u104 104),(R u88 Z1217 88)⟩,⟨Z1975,Z5573,Z1975,Z1975⟩,⟨(R u113 Z2940 113),(R Z6432 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,Z4080,(R (R (R Z7258 u40 40) u82 82) u104 104),Z459⟩,⟨Z1361,(R (R Z4920 u78 78) u126 126),Z1361,Z1361⟩,⟨(R (R Z2263 u42 42) u60 60),Z5757,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3199,(R (R (R Z6643 u40 40) u104 104) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R Z669 u78 78),Z4392,(R Z7448 u108 108),(R Z669 u78 78)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u126 126),(R Z5097 u78 78),(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126)⟩,⟨(R u49 Z2511 49),Z5968,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3399,Z6846,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,Z7001,(R u65 Z116 65)⟩,⟨Z969,(R Z4618 u126 126),(R (R (R Z7751 u40 40) u104 104) u116 116),Z969⟩,⟨Z1886,Z5464,Z1886,Z1886⟩,⟨(R u22 Z2768 22),(R (R Z6214 u82 82) u108 108),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u15 Z305 15),Z3877,(R Z7163 u108 108),(R u15 Z305 15)⟩,⟨Z1261,Z4815,Z1261,Z1261⟩,⟨(R Z2104 u42 42),(R Z5607 u126 126),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R (R Z2991 u42 42) u60 60),Z6530,(R (R Z2991 u42 42) u60 60),(R (R Z2991 u42 42) u60 60)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4132 u78 78),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u106 Z501 106)⟩,⟨(R (R u28 (R Z1418 u20 20) 28) u60 60),Z4981,(R (R u28 (R Z1418 u20 20) 28) u60 60),(R (R u28 (R Z1418 u20 20) 28) u60 60)⟩,⟨Z2338,(R Z5782 u126 126),Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R (R Z6679 u108 108) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4436,Z7578,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5118 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z6014,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3464,(R Z6882 u116 116),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R (R Z6912 u82 82) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z754 79),Z4496,Z7622,(R u79 Z754 79)⟩,⟨(R u106 Z1756 106),(R (R Z5155 u60 60) u78 78),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2594,(R (R Z6076 u40 40) u104 104),Z2594,Z2594⟩⟩,⟨⟨(R u84 Z173 84),Z3747,(R Z7027 u108 108),(R u84 Z173 84)⟩,⟨(R u22 Z1084 22),Z4698,(R (R Z7788 u108 108) u116 116),(R u22 Z1084 22)⟩,⟨Z1923,Z5510,Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6288,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3998,(R Z7217 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1294,Z4859,Z1294,Z1294⟩,⟨(R u106 Z2182 106),Z5668,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3063 127),Z6580,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u28 Z573 28),(R (R Z4184 u60 60) u78 78),(R (R Z7346 u40 40) u104 104),(R u28 Z573 28)⟩,⟨Z1499,Z5018,Z1499,Z1499⟩,⟨(R Z2373 u42 42),Z5832,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3296 127),Z6737,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R Z6943 u116 116),Z35⟩,⟨(R u79 Z792 79),Z4536,(R Z7702 u116 116),(R u79 Z792 79)⟩,⟨Z1810,(R Z5184 u78 78),Z1810,Z1810⟩,⟨(R Z2670 u20 20),(R (R Z6142 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3794,(R (R Z7075 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1158 88),(R (R Z4732 u60 60) u126 126),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u88 Z1158 88)⟩,⟨Z1957,Z5547,Z1957,Z1957⟩,⟨(R u88 Z2889 88),(R Z6338 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z426 1),Z4038,(R Z7246 u82 82),(R u1 Z426 1)⟩,⟨Z1333,(R (R Z4903 u60 60) u126 126),Z1333,Z1333⟩,⟨Z2229,Z5719,Z2229,Z2229⟩,⟨(R u127 Z3165 127),Z6628,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4354,Z7412,(R u15 Z619 15)⟩,⟨(R u22 Z1515 22),(R Z5050 u126 126),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2466,(R Z5870 u126 126),Z2466,Z2466⟩,⟨Z3347,(R (R Z6786 u40 40) u104 104),Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,Z6988,(R u65 Z70 65)⟩,⟨Z934,Z4577,Z7733,Z934⟩,⟨Z1834,(R Z5441 u60 60),Z1834,Z1834⟩,⟨(R u113 Z2744 113),(R Z6194 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3843,(R Z7132 u108 108),(R u22 Z267 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4759 u78 78),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z1990,(R Z5579 u60 60),Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z6444,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z476,Z4088,(R Z7263 u82 82),Z476⟩,⟨Z1387,Z4962,Z1387,Z1387⟩,⟨Z2295,Z5764,Z2295,Z2295⟩,⟨Z3203,(R (R Z6648 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨Z684,Z4406,Z7459,Z684⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5102 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2520 49),Z5990,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3417,Z6855,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,Z7007,(R u65 Z127 65)⟩,⟨(R u22 Z1025 22),Z4632,Z7757,(R u22 Z1025 22)⟩,⟨Z1896,(R Z5471 u60 60),Z1896,Z1896⟩,⟨Z2774,(R (R Z6222 u82 82) u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u15 Z317 15),Z3881,(R Z7178 u82 82),(R u15 Z317 15)⟩,⟨Z1267,Z4821,Z1267,Z1267⟩,⟨(R u106 Z2110 106),(R Z5616 u126 126),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3005 106),(R (R Z6542 u40 40) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4140 u78 78),(R (R Z7283 u82 82) u108 108),(R u15 Z518 15)⟩,⟨Z1452,(R Z4990 u126 126),Z1452,Z1452⟩,⟨Z2345,(R Z5786 u60 60),Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R Z6702 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4450,Z7586,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5128 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2540 113),Z6028,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,Z6888,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R Z6916 u82 82),(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z4504,(R Z7630 u116 116),(R u15 Z760 15)⟩,⟨Z1783,(R Z5160 u78 78),Z1783,Z1783⟩,⟨(R u49 Z2598 49),Z6094,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3760,(R Z7038 u82 82),(R u84 Z181 84)⟩,⟨(R u22 Z1094 22),(R Z4708 u126 126),(R Z7795 u116 116),(R u22 Z1094 22)⟩,⟨Z1931,(R Z5519 u60 60),Z1931,Z1931⟩,⟨(R u127 Z2847 127),Z6312,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4006,(R Z7221 u82 82),(R u88 Z382 88)⟩,⟨(R u28 Z1299 28),(R Z4867 u126 126),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5696 u60 60),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6590 u116 116),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u28 Z582 28),Z4318,(R Z7357 u108 108),(R u28 Z582 28)⟩,⟨Z1503,Z5023,Z1503,Z1503⟩,⟨(R u106 Z2385 106),(R Z5855 u60 60),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3300 127),Z6744,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z6962,(R u1 Z39 1)⟩,⟨Z811,Z4544,Z7710,Z811⟩,⟨Z1814,(R (R Z5188 u60 60) u78 78),Z1814,Z1814⟩,⟨Z2700,(R Z6152 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z237 65),Z3810,Z7097,(R u65 Z237 65)⟩,⟨Z1167,Z4741,(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),Z1167⟩,⟨Z1967,Z5554,Z1967,Z1967⟩,⟨(R u49 Z2914 49),Z6412,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4046 u126 126),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u65 Z440 65)⟩,⟨(R Z1339 u82 82),(R Z4910 u78 78),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2237 u108 108),(R Z5730 u60 60),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3183,(R (R (R Z6633 u40 40) u104 104) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z631 15),(R Z4362 u60 60),(R (R Z7437 u40 40) u104 104),(R u15 Z631 15)⟩,⟨Z1519,(R Z5054 u60 60),Z1519,Z1519⟩,⟨(R Z2479 u40 40),Z5930,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3357,Z6829,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,Z6992,(R u1 Z90 1)⟩,⟨(R Z941 u20 20),(R Z4584 u60 60),(R (R Z7741 u40 40) u104 104),(R Z941 u20 20)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5450,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2756,(R Z6202 u82 82),Z2756,Z2756⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3854,(R (R Z7145 u40 40) u104 104),(R (R Z294 u78 78) u86 86)⟩,⟨Z1236,(R (R Z4766 u60 60) u78 78),Z1236,Z1236⟩,⟨(R Z2024 u104 104),(R Z5583 u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),Z6496,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z483 u42 42),Z4104,(R (R Z7267 u82 82) u108 108),(R Z483 u42 42)⟩,⟨(R Z1392 u92 92),Z4968,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2317,Z5774,Z2317,Z2317⟩,⟨(R u63 Z3238 63),(R Z6654 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,(R Z4417 u126 126),(R (R Z7470 u40 40) u104 104),Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5106 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z5998,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,(R (R (R Z6866 u40 40) u104 104) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3721,(R Z7011 u108 108),Z139⟩,⟨Z1063,Z4640,(R Z7762 u108 108),Z1063⟩,⟨Z1901,(R Z5479 u60 60),Z1901,Z1901⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6232 u82 82),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z331 79),Z3895,(R Z7186 u82 82),(R u79 Z331 79)⟩,⟨Z1280,(R Z4825 u126 126),Z1280,Z1280⟩,⟨(R u106 Z2116 106),(R Z5630 u60 60),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3013 u126 126),(R Z6552 u108 108),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4148 u78 78),(R Z7289 u82 82),(R u79 Z543 79)⟩,⟨Z1478,Z5002,Z1478,Z1478⟩,⟨Z2351,Z5803,Z2351,Z2351⟩,⟨(R u127 Z3259 127),(R Z6714 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4460,Z7591,(R u79 Z742 79)⟩,⟨Z1712,(R (R Z5137 u78 78) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2544 49),Z6040,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,(R (R Z6894 u40 40) u104 104),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R Z6904 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),Z4470,(R Z7600 u108 108),(R u79 Z747 79)⟩,⟨(R Z1737 u42 42),(R (R Z5147 u78 78) u126 126),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2549 49),Z6062,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3733,(R (R (R Z7017 u40 40) u104 104) u108 108),(R Z162 u20 20)⟩,⟨(R Z1071 u86 86),Z4680,Z7774,(R Z1071 u86 86)⟩,⟨Z1912,Z5499,Z1912,Z1912⟩,⟨Z2806,(R (R Z6265 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3976,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u79 Z343 79)⟩,⟨Z1287,(R Z4836 u60 60),Z1287,Z1287⟩,⟨(R u106 Z2169 106),(R Z5649 u126 126),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3049 127),Z6566,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4170 u78 78),Z7296,(R u79 Z555 79)⟩,⟨Z1483,(R Z5010 u60 60),Z1483,Z1483⟩,⟨Z2362,(R Z5812 u60 60),Z2362,Z2362⟩,⟨(R u63 Z3266 63),(R (R Z6724 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,Z6935,(R u65 Z27 65)⟩,⟨(R u15 Z765 15),Z4516,(R Z7692 u108 108),(R u15 Z765 15)⟩,⟨Z1791,(R Z5167 u78 78),Z1791,Z1791⟩,⟨(R u113 Z2633 113),Z6112,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3765,(R Z7047 u82 82),(R u84 Z187 84)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z4718 u126 126),(R (R Z7801 u40 40) u104 104),(R (R u22 Z1102 22) u24 24)⟩,⟨Z1942,Z5532,Z1942,Z1942⟩,⟨Z2859,(R (R Z6322 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z396 88),Z4020,(R Z7226 u82 82),(R u88 Z396 88)⟩,⟨Z1305,Z4878,Z1305,Z1305⟩,⟨Z2192,(R Z5705 u60 60),Z2192,Z2192⟩,⟨(R u63 Z3127 63),(R (R Z6602 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z612 u92 92),Z4328,(R (R Z7379 u40 40) u104 104),(R Z612 u92 92)⟩,⟨(R u22 Z1508 22),(R Z5028 u126 126),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5863,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R (R (R Z6757 u40 40) u82 82) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z6970,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4554,(R (R Z7716 u40 40) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1821,Z5420,Z1821,Z1821⟩,⟨(R u49 Z2719 49),Z6166,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z249,Z3827,Z7105,Z249⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4748,(R (R Z7829 u40 40) u104 104),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z1972 u104 104),Z5562,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2930 49),Z6426,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4068,(R Z7255 u82 82),(R u65 Z450 65)⟩,⟨(R u28 Z1349 28),(R Z4917 u78 78),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2249,Z5753,Z2249,Z2249⟩,⟨Z3196,(R (R Z6639 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z658 79),Z4380,Z7444,(R u79 Z658 79)⟩,⟨(R (R Z1549 u78 78) u126 126),(R Z5090 u78 78),(R (R Z1549 u78 78) u126 126),(R (R Z1549 u78 78) u126 126)⟩,⟨(R (R Z2505 u104 104) u108 108),Z5960,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3393,Z6839,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,Z6997,(R u1 Z104 1)⟩,⟨(R u84 Z952 84),Z4608,(R (R Z7748 u40 40) u104 104),(R u84 Z952 84)⟩,⟨Z1871,Z5460,Z1871,Z1871⟩,⟨Z2764,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3873,(R (R (R Z7155 u40 40) u104 104) u116 116),(R (R Z299 u78 78) u86 86)⟩,⟨Z1256,Z4804,Z1256,Z1256⟩,⟨Z2083,Z5599,Z2083,Z2083⟩,⟨(R (R Z2988 u42 42) u60 60),(R (R Z6507 u40 40) u104 104),(R (R Z2988 u42 42) u60 60),(R (R Z2988 u42 42) u60 60)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4118 u126 126),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u106 Z495 106)⟩,⟨(R u28 Z1406 28),Z4976,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2328,Z5779,Z2328,Z2328⟩,⟨(R u127 Z3248 127),Z6670,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z696,Z4426,Z7478,Z696⟩,⟨(R u88 Z1652 88),(R (R Z5113 u60 60) u78 78),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2532 113),Z6008,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R (R Z6875 u108 108) u116 116),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R Z6909 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),Z4482,(R (R Z7614 u40 40) u104 104),(R u79 Z751 79)⟩,⟨(R u106 Z1752 106),(R Z5152 u78 78),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2573 113),Z6070,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3742,(R (R Z7021 u40 40) u104 104),(R Z166 u20 20)⟩,⟨(R u22 Z1081 22),(R Z4692 u126 126),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u22 Z1081 22)⟩,⟨Z1919,(R Z5506 u60 60),Z1919,Z1919⟩,⟨(R u63 Z2815 63),Z6272,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3992,(R (R Z7199 u82 82) u116 116),Z353⟩,⟨(R u28 Z1291 28),Z4855,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u106 Z2179 106),Z5654,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3057 127),(R (R Z6575 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z565,(R Z4178 u78 78),Z7328,Z565⟩,⟨Z1495,Z5015,Z1495,Z1495⟩,⟨(R Z2369 u42 42),(R Z5826 u60 60),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3273 63),Z6729,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,Z6940,(R u65 Z31 65)⟩,⟨(R u79 Z789 79),Z4524,Z7697,(R u79 Z789 79)⟩,⟨Z1799,(R Z5179 u78 78),Z1799,Z1799⟩,⟨(R Z2645 u116 116),Z6128,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3773,Z7058,(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R Z4726 u126 126),Z7813,(R Z1153 u24 24)⟩,⟨Z1949,(R Z5540 u60 60),Z1949,Z1949⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6330 u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z4032,(R (R Z7243 u82 82) u108 108),(R u1 Z415 1)⟩,⟨Z1320,(R Z4899 u60 60),Z1320,Z1320⟩,⟨Z2204,Z5714,Z2204,Z2204⟩,⟨(R u127 Z3162 127),Z6622,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4348,(R Z7383 u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1512,Z5047,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5867 u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,(R Z6763 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R (R Z6985 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u22 Z882 22),Z4568,(R Z7727 u116 116),(R u22 Z882 22)⟩,⟨Z1828,(R Z5429 u60 60),Z1828,Z1828⟩,⟨(R u113 Z2733 113),(R Z6182 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z262,Z3832,(R Z7123 u108 108),Z262⟩,⟨(R u88 Z1218 88),(R Z4754 u78 78),(R (R Z7847 u108 108) u116 116),(R u88 Z1218 88)⟩,⟨(R Z1976 u104 104),(R Z5576 u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2943 113),Z6436,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z460,Z4081,(R Z7259 u82 82),Z460⟩,⟨Z1381,Z4952,Z1381,Z1381⟩,⟨(R Z2264 u42 42),Z5758,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3200,(R (R (R Z6644 u40 40) u104 104) u116 116),Z3200,Z3200⟩⟩,⟨⟨Z678,Z4400,(R Z7450 u116 116),Z678⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5098 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z5970,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3403,(R (R Z6849 u40 40) u104 104),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3699,(R (R Z7002 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4620 u126 126),(R (R Z7752 u40 40) u104 104),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1892,Z5465,Z1892,Z1892⟩,⟨(R u22 Z2769 22),(R (R Z6216 u82 82) u108 108),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3878,(R Z7173 u82 82),(R u15 Z308 15)⟩,⟨Z1262,Z4816,Z1262,Z1262⟩,⟨(R Z2105 u42 42),Z5609,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z2994 106),Z6534,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4134 u78 78),(R (R Z7278 u82 82) u108 108),(R u106 Z505 106)⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u60 60),Z4982,(R (R u28 (R Z1419 u20 20) 28) u60 60),(R (R u28 (R Z1419 u20 20) 28) u60 60)⟩,⟨Z2342,Z5783,Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R Z6686 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4440,(R (R Z7581 u40 40) u104 104),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5124 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6018 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R Z6884 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R Z6913 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z757 79),Z4498,(R Z7623 u108 108),(R u79 Z757 79)⟩,⟨Z1761,(R (R Z5156 u78 78) u126 126),Z1761,Z1761⟩,⟨(R u49 Z2595 49),Z6078,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3756,(R Z7029 u108 108),(R u84 Z175 84)⟩,⟨(R u22 Z1085 22),Z4700,(R Z7789 u108 108),(R u22 Z1085 22)⟩,⟨Z1924,Z5511,Z1924,Z1924⟩,⟨(R u127 Z2837 127),Z6292,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4000,(R Z7218 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1296,Z4864,Z1296,Z1296⟩,⟨(R (R u106 Z2183 106) u108 108),Z5669,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3068,(R Z6582 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z4186 u78 78) u126 126),Z7349,(R u28 Z579 28)⟩,⟨Z1500,(R Z5019 u60 60),Z1500,Z1500⟩,⟨(R u106 Z2375 106),(R Z5833 u60 60),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3297 127),Z6738,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3617,Z6945,(R u1 Z36 1)⟩,⟨(R u79 Z793 79),Z4538,Z7704,(R u79 Z793 79)⟩,⟨Z1811,(R (R Z5185 u60 60) u78 78),Z1811,Z1811⟩,⟨(R (R Z2671 u20 20) u60 60),(R (R Z6143 u40 40) u104 104),(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3797,(R Z7077 u108 108),(R u65 Z227 65)⟩,⟨(R u88 Z1159 88),(R Z4733 u78 78),(R (R Z7821 u40 40) u104 104),(R u88 Z1159 88)⟩,⟨Z1958,Z5548,Z1958,Z1958⟩,⟨(R u88 Z2900 88),Z6346,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z429,Z4040,(R Z7247 u82 82),Z429⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4906 u78 78),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2230,Z5720,Z2230,Z2230⟩,⟨(R u127 Z3166 127),(R (R Z6630 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4356,Z7422,(R u15 Z621 15)⟩,⟨Z1516,Z5051,Z1516,Z1516⟩,⟨Z2467,(R (R Z5871 u60 60) u126 126),Z2467,Z2467⟩,⟨Z3351,Z6791,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3665,(R Z6989 u116 116),(R Z87 u82 82)⟩,⟨Z935,Z4578,(R (R Z7734 u40 40) u104 104),Z935⟩,⟨Z1838,(R Z5442 u126 126),Z1838,Z1838⟩,⟨(R u113 Z2745 113),(R Z6196 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z269,Z3847,(R Z7134 u116 116),Z269⟩,⟨(R u88 Z1228 88),(R Z4762 u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2001 u40 40),(R Z5580 u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z6446,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z480,Z4092,(R Z7264 u82 82),Z480⟩,⟨(R Z1388 u92 92),Z4963,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2300,Z5765,Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R (R Z6650 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z688,Z4408,Z7460,Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5103 u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),Z5992,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R Z6858 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,Z7008,(R u65 Z128 65)⟩,⟨(R u22 Z1027 22),Z4634,(R Z7759 u108 108),(R u22 Z1027 22)⟩,⟨Z1897,(R Z5472 u126 126),Z1897,Z1897⟩,⟨Z2782,(R Z6226 u82 82),Z2782,Z2782⟩⟩,⟨⟨(R u15 Z318 15),Z3882,(R Z7180 u82 82),(R u15 Z318 15)⟩,⟨Z1268,Z4822,Z1268,Z1268⟩,⟨(R u106 Z2112 106),Z5619,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3006,(R (R Z6543 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z519 15),(R Z4142 u78 78),(R (R (R Z7284 u82 82) u108 108) u116 116),(R u15 Z519 15)⟩,⟨Z1468,Z4991,Z1468,Z1468⟩,⟨Z2347,(R Z5787 u126 126),Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R Z6706 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4452,Z7587,(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5129 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2541,Z6030,Z2541,Z2541⟩,⟨Z3491,Z6891,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,Z6917,(R u65 Z23 65)⟩,⟨(R u15 Z761 15),(R Z4508 u60 60),Z7688,(R u15 Z761 15)⟩,⟨Z1786,(R Z5161 u78 78),Z1786,Z1786⟩,⟨(R u49 Z2608 49),Z6098,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3761,(R Z7040 u82 82),(R u84 Z183 84)⟩,⟨(R u22 Z1095 22),Z4710,(R (R Z7797 u40 40) u104 104),(R u22 Z1095 22)⟩,⟨Z1932,(R Z5520 u126 126),Z1932,Z1932⟩,⟨(R u127 Z2849 127),Z6314,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4008,(R (R Z7222 u82 82) u108 108),(R u88 Z385 88)⟩,⟨(R u28 Z1301 28),Z4871,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u106 Z2187 106),Z5698,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),Z6594,(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u28 Z585 28),Z4320,Z7360,(R u28 Z585 28)⟩,⟨Z1504,Z5024,Z1504,Z1504⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z5856 u126 126),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R Z3316 u126 126),(R Z6749 u82 82),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,(R (R Z6964 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4546 u60 60),(R (R Z7712 u40 40) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1815,(R (R Z5189 u78 78) u126 126),Z1815,Z1815⟩,⟨(R u49 Z2706 49),Z6154,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3811,Z7098,(R u65 Z238 65)⟩,⟨Z1168,Z4742,(R (R (R Z7825 u40 40) u104 104) u108 108),Z1168⟩,⟨Z1968,Z5555,Z1968,Z1968⟩,⟨(R u49 Z2920 49),Z6414,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4048 u126 126),(R Z7251 u82 82),(R u65 Z441 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z4911 u78 78),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R Z2238 u108 108),(R Z5741 u60 60),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3188,(R (R (R Z6634 u40 40) u104 104) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z632 15),(R Z4366 u126 126),(R Z7439 u108 108),(R u15 Z632 15)⟩,⟨(R u22 Z1520 22),(R Z5055 u126 126),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5934 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3359,(R (R Z6832 u40 40) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z6993,(R u1 Z91 1)⟩,⟨(R u84 Z948 84),(R Z4588 u126 126),Z7742,(R u84 Z948 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5451,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u22 Z2757 22),(R Z6204 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R Z295 u78 78),Z3855,Z7150,(R Z295 u78 78)⟩,⟨Z1238,(R (R Z4767 u78 78) u126 126),Z1238,Z1238⟩,⟨(R Z2025 u104 104),(R Z5584 u60 60),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,Z6497,Z2961,Z2961⟩⟩,⟨⟨(R Z484 u42 42),Z4108,(R (R Z7269 u82 82) u116 116),(R Z484 u42 42)⟩,⟨Z1393,Z4969,Z1393,Z1393⟩,⟨Z2318,Z5775,Z2318,Z2318⟩,⟨(R u63 Z3240 63),(R Z6656 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z692,(R Z4418 u126 126),(R (R (R Z7471 u40 40) u104 104) u116 116),Z692⟩,⟨Z1606,(R Z5107 u78 78),Z1606,Z1606⟩,⟨(R u113 Z2528 113),(R (R Z6002 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R (R Z6867 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3725,Z7012,Z141⟩,⟨Z1064,(R Z4644 u60 60),Z7764,Z1064⟩,⟨Z1905,Z5484,Z1905,Z1905⟩,⟨(R Z2802 u86 86),Z6244,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3903 u78 78),(R Z7189 u82 82),(R u79 Z334 79)⟩,⟨Z1282,Z4828,Z1282,Z1282⟩,⟨(R u106 Z2119 106),(R Z5641 u60 60),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3018,Z6556,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z544 79),(R Z4152 u78 78),(R (R Z7290 u82 82) u116 116),(R u79 Z544 79)⟩,⟨Z1479,Z5003,Z1479,Z1479⟩,⟨Z2352,(R Z5805 u60 60),Z2352,Z2352⟩,⟨(R u127 Z3260 127),Z6716,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4462 u60 60),(R Z7592 u108 108),(R u79 Z743 79)⟩,⟨(R Z1733 u42 42),(R Z5138 u78 78),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2545 49),Z6042,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3498,(R Z6896 u108 108),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R Z6906 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),Z4472,Z7604,(R u79 Z748 79)⟩,⟨(R u106 Z1749 106),(R Z5148 u78 78),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2550 49),Z6064,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z163,Z3735,(R (R Z7018 u40 40) u104 104),Z163⟩,⟨(R Z1072 u86 86),Z4684,(R (R Z7776 u40 40) u104 104),(R Z1072 u86 86)⟩,⟨Z1913,Z5503,Z1913,Z1913⟩,⟨(R u63 Z2808 63),(R (R Z6266 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3978 u78 78),(R Z7196 u82 82),(R u79 Z344 79)⟩,⟨Z1288,(R Z4837 u126 126),Z1288,Z1288⟩,⟨(R u106 Z2170 106),(R Z5650 u60 60),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3050 127),Z6568,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4172 u78 78),Z7305,(R u79 Z556 79)⟩,⟨Z1490,(R Z5011 u126 126),Z1490,Z1490⟩,⟨Z2363,(R Z5813 u126 126),Z2363,Z2363⟩,⟨(R u63 Z3267 63),(R Z6726 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,Z6936,(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z4518,Z7693,(R u15 Z766 15)⟩,⟨Z1796,(R Z5168 u78 78),Z1796,Z1796⟩,⟨(R u113 Z2634 113),Z6118,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z189,Z3767,(R (R Z7048 u82 82) u108 108),Z189⟩,⟨Z1129,(R Z4720 u126 126),(R (R Z7802 u40 40) u104 104),Z1129⟩,⟨Z1943,Z5533,Z1943,Z1943⟩,⟨Z2860,(R (R Z6323 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R Z401 u104 104),Z4026,(R Z7238 u82 82),(R Z401 u104 104)⟩,⟨Z1306,(R Z4892 u60 60),Z1306,Z1306⟩,⟨Z2193,(R (R Z5707 u60 60) u126 126),Z2193,Z2193⟩,⟨(R u63 Z3128 63),(R (R Z6603 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z613 u108 108),Z4332,(R (R (R Z7380 u40 40) u104 104) u116 116),(R Z613 u108 108)⟩,⟨(R u22 Z1509 22),Z5033,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5864 u60 60),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,(R (R Z6759 u82 82) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,Z6982,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4556,(R (R Z7717 u40 40) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1822,Z5421,Z1822,Z1822⟩,⟨(R u113 Z2727 113),Z6168,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z256,Z3829,Z7119,Z256⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4749 u60 60),(R (R (R Z7830 u40 40) u104 104) u116 116),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z1973 u104 104),(R Z5564 u60 60),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2932 49),Z6428,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4071,(R Z7256 u82 82),(R u65 Z452 65)⟩,⟨Z1355,(R Z4918 u78 78),Z1355,Z1355⟩,⟨Z2251,Z5755,Z2251,Z2251⟩,⟨Z3197,(R (R Z6640 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z659 79),Z4384,(R (R Z7446 u40 40) u104 104),(R u79 Z659 79)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R Z5092 u78 78),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨(R u49 Z2509 49),(R Z5962 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3395,(R (R Z6841 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z113,Z3686,(R Z6998 u116 116),Z113⟩,⟨(R u84 Z953 84),Z4610,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u84 Z953 84)⟩,⟨Z1873,(R Z5462 u60 60),Z1873,Z1873⟩,⟨(R u22 Z2766 22),(R Z6210 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨Z300,Z3874,(R (R Z7156 u40 40) u104 104),Z300⟩,⟨Z1259,Z4809,Z1259,Z1259⟩,⟨Z2096,Z5605,Z2096,Z2096⟩,⟨(R (R Z2989 u42 42) u60 60),Z6512,(R (R Z2989 u42 42) u60 60),(R (R Z2989 u42 42) u60 60)⟩⟩,⟨⟨Z499,(R Z4120 u126 126),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z499⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z4977 u60 60),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2329,Z5780,Z2329,Z2329⟩,⟨(R u127 Z3249 127),Z6672,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z697,Z4428,(R Z7481 u108 108),Z697⟩,⟨(R Z1655 u92 92),(R (R Z5114 u78 78) u126 126),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2533 113),(R Z6010 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,(R Z6876 u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3538,(R (R (R Z6910 u40 40) u82 82) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z752 79),Z4492,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u79 Z752 79)⟩,⟨(R u106 Z1753 106),(R Z5153 u78 78),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2575 113),(R (R Z6074 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3745,Z7025,(R Z167 u20 20)⟩,⟨(R u22 Z1082 22),Z4694,(R (R Z7780 u40 40) u104 104),(R u22 Z1082 22)⟩,⟨Z1920,(R (R Z5508 u60 60) u126 126),Z1920,Z1920⟩,⟨(R u63 Z2821 63),(R Z6276 u108 108),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3994,(R Z7201 u82 82),(R Z374 u24 24)⟩,⟨(R u28 Z1292 28),(R Z4857 u60 60),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u106 Z2180 106),(R Z5661 u60 60),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3061 127),(R (R Z6576 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z567,(R Z4180 u78 78),Z7343,Z567⟩,⟨Z1496,Z5016,Z1496,Z1496⟩,⟨(R Z2370 u42 42),Z5828,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3274 63),Z6730,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z6941 u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z790 79),Z4532,(R (R Z7698 u40 40) u104 104),(R u79 Z790 79)⟩,⟨Z1800,(R (R Z5181 u60 60) u78 78),Z1800,Z1800⟩,⟨(R Z2668 u60 60),Z6132,(R Z2668 u60 60),(R Z2668 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3774,Z7069,(R u65 Z221 65)⟩,⟨(R Z1154 u24 24),(R Z4728 u126 126),(R (R (R Z7818 u40 40) u104 104) u108 108),(R Z1154 u24 24)⟩,⟨(R Z1950 u40 40),(R Z5541 u126 126),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6332 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z423 1),Z4034,(R Z7244 u82 82),(R u1 Z423 1)⟩,⟨Z1321,(R Z4900 u126 126),Z1321,Z1321⟩,⟨Z2205,(R Z5715 u60 60),Z2205,Z2205⟩,⟨(R u127 Z3163 127),Z6624,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4350,(R (R Z7389 u108 108) u116 116),(R (R Z617 u92 92) u108 108)⟩,⟨Z1513,Z5048,Z1513,Z1513⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5868 u60 60) u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,(R (R Z6772 u40 40) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z6986,(R u65 Z66 65)⟩,⟨(R Z888 u20 20),Z4572,Z7729,(R Z888 u20 20)⟩,⟨Z1832,(R Z5430 u126 126),Z1832,Z1832⟩,⟨(R u113 Z2739 113),(R Z6184 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3837,Z7129,(R u22 Z263 22)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z4757 u78 78),(R Z7852 u116 116),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z1977,Z5577,Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z6438 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z465,Z4084,(R (R Z7260 u82 82) u108 108),Z465⟩,⟨Z1382,Z4955,Z1382,Z1382⟩,⟨(R (R Z2266 u42 42) u60 60),(R Z5759 u60 60),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3201,(R (R Z6646 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z679,Z4402,Z7451,Z679⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5099 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),Z5978,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3410,(R Z6851 u108 108),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3701,Z7003,(R u65 Z118 65)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),Z4628,(R (R Z7753 u40 40) u104 104),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z1893,Z5469,Z1893,Z1893⟩,⟨(R u22 Z2771 22),(R Z6218 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R Z7175 u82 82),(R u15 Z309 15)⟩,⟨Z1264,Z4817,Z1264,Z1264⟩,⟨(R Z2107 u42 42),Z5614,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2995,Z6536,Z2995,Z2995⟩⟩,⟨⟨(R Z506 u78 78),(R Z4136 u78 78),(R Z7281 u82 82),(R Z506 u78 78)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u60 60),Z4988,(R (R u28 (R Z1420 u20 20) 28) u60 60),(R (R u28 (R Z1420 u20 20) 28) u60 60)⟩,⟨Z2343,(R Z5784 u60 60),Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R Z6688 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4446,(R Z7583 u108 108),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5125 u60 60) u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z6022,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,Z6885,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,(R (R Z6914 u82 82) u116 116),(R u65 Z20 65)⟩,⟨Z758,Z4500,(R (R Z7624 u108 108) u116 116),Z758⟩,⟨Z1765,(R Z5157 u78 78),Z1765,Z1765⟩,⟨(R u49 Z2596 49),(R Z6090 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3758,Z7032,(R u84 Z177 84)⟩,⟨(R u22 Z1086 22),(R Z4704 u60 60),(R Z7790 u108 108),(R u22 Z1086 22)⟩,⟨Z1929,Z5512,Z1929,Z1929⟩,⟨(R u127 Z2840 127),Z6298,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4002,(R Z7219 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1297,Z4865,Z1297,Z1297⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5670 u60 60),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6584 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z580,(R (R Z4188 u78 78) u126 126),Z7351,Z580⟩,⟨Z1501,(R Z5020 u126 126),Z1501,Z1501⟩,⟨Z2376,(R Z5835 u60 60),Z2376,Z2376⟩,⟨(R u127 Z3298 127),(R (R Z6741 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,Z6960,(R u1 Z37 1)⟩,⟨(R u79 Z794 79),Z4540,(R (R Z7705 u40 40) u104 104),(R u79 Z794 79)⟩,⟨Z1812,(R (R Z5186 u78 78) u126 126),Z1812,Z1812⟩,⟨(R (R Z2672 u20 20) u60 60),(R (R Z6144 u40 40) u104 104),(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R Z7079 u116 116),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),Z4737,(R (R Z7822 u40 40) u104 104),(R u88 Z1161 88)⟩,⟨Z1959,(R Z5550 u126 126),Z1959,Z1959⟩,⟨(R (R Z2906 u104 104) u116 116),Z6406,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4042 u60 60),(R Z7248 u82 82),(R u65 Z434 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4907 u78 78),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2235,Z5721,Z2235,Z2235⟩,⟨(R Z3175 u126 126),(R (R Z6631 u40 40) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4358,Z7434,(R u15 Z622 15)⟩,⟨(R u22 Z1517 22),(R Z5052 u60 60),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2477,(R (R Z5872 u60 60) u126 126),Z2477,Z2477⟩,⟨Z3352,(R (R Z6811 u40 40) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3666,Z6990,Z88⟩,⟨(R Z939 u20 20),Z4580,(R Z7736 u108 108),(R Z939 u20 20)⟩,⟨Z1848,Z5443,Z1848,Z1848⟩,⟨Z2750,(R Z6198 u82 82),Z2750,Z2750⟩⟩,⟨⟨Z277,Z3848,Z7135,Z277⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4763 u78 78),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2002 u40 40),Z5581,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6448,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z481 u42 42),Z4098,(R (R (R Z7265 u40 40) u82 82) u104 104),(R Z481 u42 42)⟩,⟨(R Z1389 u92 92),(R Z4964 u60 60),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2303,(R Z5766 u60 60),Z2303,Z2303⟩,⟨(R u63 Z3234 63),(R (R Z6651 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,Z4410,(R (R Z7461 u40 40) u104 104),Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5104 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z5994,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R (R (R Z6864 u40 40) u104 104) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3716,(R (R Z7009 u40 40) u104 104),(R u65 Z129 65)⟩,⟨Z1037,Z4636,(R (R Z7760 u108 108) u116 116),Z1037⟩,⟨Z1899,Z5475,Z1899,Z1899⟩,⟨Z2791,(R Z6228 u82 82),Z2791,Z2791⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R (R (R Z7181 u40 40) u82 82) u104 104),(R u15 Z320 15)⟩,⟨Z1273,Z4823,Z1273,Z1273⟩,⟨(R u106 Z2113 106),Z5621,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3007 106),(R (R Z6544 u40 40) u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4144 u78 78),(R (R Z7285 u82 82) u108 108),(R u15 Z531 15)⟩,⟨Z1470,Z4998,Z1470,Z1470⟩,⟨Z2348,(R (R Z5788 u60 60) u126 126),Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z6710,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4456,Z7588,(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5134 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6034 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3493,Z6892,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,Z6921,(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R Z4510 u126 126),Z7689,(R u15 Z762 15)⟩,⟨Z1787,(R Z5162 u78 78),Z1787,Z1787⟩,⟨(R u49 Z2609 49),Z6100,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u84 Z184 84),Z3762,(R Z7043 u82 82),(R u84 Z184 84)⟩,⟨(R u22 Z1096 22),Z4712,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u22 Z1096 22)⟩,⟨Z1933,Z5521,Z1933,Z1933⟩,⟨(R u127 Z2850 127),Z6316,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z390,Z4012,(R Z7223 u82 82),Z390⟩,⟨(R u28 Z1302 28),Z4872,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R u106 Z2188 106) u108 108),(R Z5700 u60 60),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),Z6596,(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z587,Z4322,(R (R Z7363 u40 40) u104 104),Z587⟩,⟨(R u22 Z1505 22),Z5025,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2401,(R Z5858 u60 60),Z2401,Z2401⟩,⟨Z3317,(R Z6753 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R Z6966 u108 108),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4548 u60 60),(R (R (R Z7713 u40 40) u104 104) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R (R Z5190 u60 60) u78 78),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6156,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R (R Z7100 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1171,Z4743,(R (R (R Z7826 u40 40) u104 104) u108 108),Z1171⟩,⟨Z1969,Z5556,Z1969,Z1969⟩,⟨(R u49 Z2921 49),Z6416,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4050 u78 78),(R (R Z7252 u82 82) u108 108),(R u65 Z446 65)⟩,⟨Z1341,(R Z4912 u78 78),Z1341,Z1341⟩,⟨(R Z2240 u108 108),(R Z5748 u60 60),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3189,(R (R (R Z6635 u40 40) u104 104) u108 108),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z634 15),(R Z4368 u126 126),Z7440,(R u15 Z634 15)⟩,⟨Z1527,(R (R Z5056 u60 60) u126 126),Z1527,Z1527⟩,⟨(R (R Z2502 u104 104) u108 108),Z5954,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3372,Z6835,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,(R (R Z6994 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u84 Z949 84),Z4590,(R Z7743 u108 108),(R u84 Z949 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5452 u60 60),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2761,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2761,Z2761⟩⟩,⟨⟨(R Z296 u86 86),Z3861,(R (R Z7152 u40 40) u104 104),(R Z296 u86 86)⟩,⟨Z1241,Z4800,Z1241,Z1241⟩,⟨(R Z2027 u104 104),(R Z5585 u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,Z6498,Z2965,Z2965⟩⟩,⟨⟨(R Z485 u42 42),Z4112,(R Z7270 u82 82),(R Z485 u42 42)⟩,⟨(R u28 Z1395 28),Z4970,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2319,Z5776,Z2319,Z2319⟩,⟨(R u63 Z3241 63),(R Z6662 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z693,(R Z4419 u126 126),(R (R Z7472 u40 40) u104 104),Z693⟩,⟨(R Z1630 u24 24),(R Z5110 u78 78),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2529 113),(R (R Z6003 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3454,(R (R Z6868 u40 40) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z146,Z3726,(R Z7013 u116 116),Z146⟩,⟨Z1065,(R Z4646 u126 126),(R Z7766 u116 116),Z1065⟩,⟨Z1906,(R Z5486 u60 60),Z1906,Z1906⟩,⟨(R (R Z2803 u86 86) u126 126),Z6256,(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),Z3918,(R Z7191 u82 82),(R u79 Z335 79)⟩,⟨Z1283,Z4832,Z1283,Z1283⟩,⟨Z2135,(R Z5642 u126 126),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z6558 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4156 u78 78),(R (R Z7291 u82 82) u116 116),(R u79 Z545 79)⟩,⟨Z1480,Z5004,Z1480,Z1480⟩,⟨Z2356,Z5807,Z2356,Z2356⟩,⟨(R u127 Z3261 127),Z6720,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4464 u60 60),Z7595,(R u79 Z744 79)⟩,⟨(R Z1734 u42 42),(R Z5139 u78 78),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2546 49),Z6050,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3500,Z6899,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3528,(R Z6907 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z749 79),Z4476,(R (R Z7612 u40 40) u104 104),(R u79 Z749 79)⟩,⟨Z1750,(R Z5149 u78 78),Z1750,Z1750⟩,⟨(R u49 Z2551 49),Z6066,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3739,(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z164 u20 20)⟩,⟨(R Z1074 u86 86),(R Z4686 u60 60),(R (R (R Z7777 u40 40) u104 104) u108 108),(R Z1074 u86 86)⟩,⟨Z1917,(R Z5504 u60 60),Z1917,Z1917⟩,⟨(R u63 Z2811 63),(R (R Z6267 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3980 u78 78),(R (R Z7197 u82 82) u108 108),(R u79 Z346 79)⟩,⟨(R u28 Z1289 28),Z4849,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u106 Z2171 106),(R (R Z5652 u60 60) u126 126),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3051 127),Z6570,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4174 u78 78),Z7321,(R u79 Z557 79)⟩,⟨Z1491,Z5012,Z1491,Z1491⟩,⟨Z2364,(R Z5814 u60 60),Z2364,Z2364⟩,⟨(R u63 Z3268 63),Z6727,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,Z6937,(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4520,(R Z7694 u116 116),(R u15 Z767 15)⟩,⟨Z1797,(R (R Z5170 u60 60) u78 78),Z1797,Z1797⟩,⟨(R u113 Z2635 113),Z6120,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z194,Z3769,(R Z7051 u82 82),Z194⟩,⟨Z1142,(R Z4722 u60 60),Z7806,Z1142⟩,⟨Z1944,Z5538,Z1944,Z1944⟩,⟨Z2870,(R (R Z6324 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z406,Z4028,(R Z7239 u82 82),Z406⟩,⟨Z1307,Z4894,Z1307,Z1307⟩,⟨Z2197,Z5708,Z2197,Z2197⟩,⟨(R u63 Z3137 63),(R (R Z6604 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4336,(R (R Z7381 u40 40) u104 104),(R (R Z614 u92 92) u108 108)⟩,⟨Z1510,(R Z5034 u60 60),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5865 u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,(R (R Z6761 u82 82) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,Z6983,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4558,(R Z7723 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1826,Z5422,Z1826,Z1826⟩,⟨(R u113 Z2731 113),(R Z6172 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z258,Z3830,(R (R Z7121 u40 40) u104 104),Z258⟩,⟨(R u88 Z1216 88),(R Z4750 u126 126),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u88 Z1216 88)⟩,⟨(R Z1974 u104 104),(R Z5565 u126 126),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2935,(R Z6430 u108 108),Z2935,Z2935⟩⟩,⟨⟨Z455,Z4075,(R Z7257 u82 82),Z455⟩,⟨Z1356,(R (R Z4919 u60 60) u78 78),Z1356,Z1356⟩,⟨Z2260,Z5756,Z2260,Z2260⟩,⟨Z3198,(R (R (R Z6642 u40 40) u104 104) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z660 79),Z4388,Z7447,(R u79 Z660 79)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R Z5093 u78 78),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨(R u49 Z2510 49),(R Z5964 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3397,(R Z6843 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,Z6999,(R u65 Z115 65)⟩,⟨Z961,(R Z4616 u60 60),(R (R Z7750 u40 40) u104 104),Z961⟩,⟨Z1885,(R Z5463 u126 126),Z1885,Z1885⟩,⟨Z2767,(R Z6212 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u15 Z302 15),Z3875,(R (R Z7157 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1260,Z4810,Z1260,Z1260⟩,⟨Z2102,(R Z5606 u60 60),Z2102,Z2102⟩,⟨(R Z2990 u42 42),Z6526,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4130 u78 78),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u106 Z500 106)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u60 60),(R Z4978 u126 126),(R (R u28 (R Z1416 u20 20) 28) u60 60),(R (R u28 (R Z1416 u20 20) 28) u60 60)⟩,⟨Z2330,(R Z5781 u60 60),Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R (R Z6678 u108 108) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4432,(R Z7486 u116 116),(R u15 Z726 15)⟩,⟨Z1659,(R Z5117 u78 78),Z1659,Z1659⟩,⟨(R u113 Z2534 113),(R Z6012 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,(R Z6877 u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3540,(R Z6911 u82 82),(R u1 Z15 1)⟩,⟨(R u79 Z753 79),Z4494,(R (R Z7617 u40 40) u104 104),(R u79 Z753 79)⟩,⟨(R u106 Z1755 106),(R Z5154 u78 78),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6075 u40 40) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨Z172,Z3746,Z7026,Z172⟩,⟨(R u22 Z1083 22),Z4696,(R Z7782 u108 108),(R u22 Z1083 22)⟩,⟨Z1922,Z5509,Z1922,Z1922⟩,⟨(R u63 Z2826 63),Z6280,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3996,(R Z7216 u82 82),(R Z375 u40 40)⟩,⟨Z1293,(R Z4858 u126 126),Z1293,Z1293⟩,⟨(R u106 Z2181 106),(R Z5662 u126 126),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3062 127),Z6578,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u28 Z568 28),(R (R Z4182 u60 60) u78 78),Z7344,(R u28 Z568 28)⟩,⟨Z1497,Z5017,Z1497,Z1497⟩,⟨Z2372,Z5829,Z2372,Z2372⟩,⟨(R u127 Z3295 127),(R Z6731 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z6942,(R u65 Z34 65)⟩,⟨(R u79 Z791 79),Z4534,Z7699,(R u79 Z791 79)⟩,⟨Z1808,(R Z5183 u78 78),Z1808,Z1808⟩,⟨(R (R Z2669 u20 20) u60 60),Z6140,(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z225 65),Z3793,Z7072,(R u65 Z225 65)⟩,⟨(R u88 Z1156 88),(R (R Z4730 u60 60) u126 126),(R (R Z7819 u40 40) u104 104),(R u88 Z1156 88)⟩,⟨Z1956,Z5546,Z1956,Z1956⟩,⟨(R (R Z2885 u24 24) u40 40),Z6336,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z424 1),Z4036,(R (R Z7245 u82 82) u116 116),(R u1 Z424 1)⟩,⟨Z1324,(R Z4901 u60 60),Z1324,Z1324⟩,⟨Z2214,(R Z5716 u126 126),Z2214,Z2214⟩,⟨(R u127 Z3164 127),Z6626,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4352,(R Z7391 u108 108),Z618⟩,⟨(R u22 Z1514 22),(R Z5049 u60 60),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2454,(R Z5869 u60 60),Z2454,Z2454⟩,⟨Z3341,Z6782,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,(R Z6987 u108 108),(R u65 Z68 65)⟩,⟨Z917,Z4576,(R Z7730 u116 116),Z917⟩,⟨Z1833,Z5440,Z1833,Z1833⟩,⟨(R u113 Z2743 113),(R Z6190 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z265,Z3842,(R (R Z7130 u40 40) u104 104),Z265⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4758 u78 78),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z1989,Z5578,Z1989,Z1989⟩,⟨(R u113 Z2947 113),Z6442,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z471,Z4086,(R (R Z7262 u82 82) u116 116),Z471⟩,⟨Z1383,Z4956,Z1383,Z1383⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z5760 u126 126),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3202,(R (R Z6647 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z680,Z4404,(R (R Z7454 u40 40) u104 104),Z680⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5100 u60 60) u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z5980,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,Z6854,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R Z7006 u116 116),(R u65 Z126 65)⟩,⟨Z1023,Z4630,(R Z7754 u108 108),Z1023⟩,⟨Z1894,Z5470,Z1894,Z1894⟩,⟨(R u22 Z2773 22),(R Z6220 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R Z7177 u82 82),(R u15 Z315 15)⟩,⟨Z1265,Z4820,Z1265,Z1265⟩,⟨(R Z2108 u42 42),(R Z5615 u60 60),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3001 106),Z6540,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z512,(R Z4138 u78 78),(R Z7282 u82 82),Z512⟩,⟨Z1447,(R Z4989 u60 60),Z1447,Z1447⟩,⟨Z2344,(R Z5785 u126 126),Z2344,Z2344⟩,⟨(R u127 Z3254 127),Z6696,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4448,Z7584,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5127 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6026,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,Z6886,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,(R Z6915 u82 82),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),Z4502,(R Z7625 u108 108),(R u15 Z759 15)⟩,⟨Z1770,(R Z5159 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2597 49),(R Z6092 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3759,(R Z7034 u116 116),(R u84 Z179 84)⟩,⟨(R u22 Z1093 22),(R Z4706 u126 126),(R Z7794 u116 116),(R u22 Z1093 22)⟩,⟨Z1930,Z5518,Z1930,Z1930⟩,⟨(R u127 Z2846 127),Z6310,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4004,(R (R (R Z7220 u40 40) u82 82) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1298,(R Z4866 u60 60),Z1298,Z1298⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5671 u126 126),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R (R Z3119 u92 92) u116 116),Z6588,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u28 Z581 28),Z4316,(R (R Z7355 u40 40) u104 104),(R u28 Z581 28)⟩,⟨(R u22 Z1502 22),Z5021,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u106 Z2379 106),Z5853,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3299 127),(R Z6743 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3619,Z6961,(R u1 Z38 1)⟩,⟨(R Z810 u78 78),Z4542,Z7706,(R Z810 u78 78)⟩,⟨Z1813,(R Z5187 u78 78),Z1813,Z1813⟩,⟨(R (R Z2673 u20 20) u60 60),Z6148,(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,Z7080,(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),Z4740,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u88 Z1162 88)⟩,⟨Z1960,Z5553,Z1960,Z1960⟩,⟨Z2912,Z6410,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z437 65),(R Z4044 u60 60),(R Z7249 u82 82),(R u65 Z437 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4909 u78 78),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2236 u108 108),(R Z5723 u60 60),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3182,(R (R Z6632 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z630 15),Z4360,Z7436,(R u15 Z630 15)⟩,⟨(R u22 Z1518 22),(R Z5053 u126 126),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R Z2478 u40 40),Z5914,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3355,(R Z6813 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,Z6991,(R u1 Z89 1)⟩,⟨(R Z940 u20 20),(R Z4581 u60 60),Z7739,(R Z940 u20 20)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5445,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2753,(R Z6200 u82 82),Z2753,Z2753⟩⟩,⟨⟨Z286,Z3849,(R (R Z7138 u40 40) u104 104),Z286⟩,⟨Z1235,(R Z4764 u78 78),Z1235,Z1235⟩,⟨Z2022,(R Z5582 u60 60),Z2022,Z2022⟩,⟨(R u113 Z2956 113),Z6494,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z482 u42 42),Z4100,(R Z7266 u82 82),(R Z482 u42 42)⟩,⟨(R Z1390 u92 92),(R Z4965 u126 126),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2304,(R Z5767 u126 126),Z2304,Z2304⟩,⟨(R u63 Z3235 63),(R (R Z6652 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z690,Z4412,(R (R (R Z7469 u40 40) u104 104) u108 108),Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5105 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z5996,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,(R (R Z6865 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,Z7010,(R u65 Z130 65)⟩,⟨Z1049,Z4638,(R Z7761 u108 108),Z1049⟩,⟨Z1900,Z5477,Z1900,Z1900⟩,⟨(R Z2800 u126 126),(R Z6230 u82 82),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R u79 Z328 79),Z3886,(R (R Z7183 u82 82) u108 108),(R u79 Z328 79)⟩,⟨Z1274,(R Z4824 u60 60),Z1274,Z1274⟩,⟨(R u106 Z2115 106),(R Z5623 u60 60),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3011 106),Z6548,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4146 u78 78),(R (R Z7286 u82 82) u108 108),(R u79 Z539 79)⟩,⟨Z1471,(R Z5001 u126 126),Z1471,Z1471⟩,⟨Z2350,Z5802,Z2350,Z2350⟩,⟨(R u127 Z3258 127),Z6713,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4458,(R (R Z7590 u40 40) u104 104),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5136 u60 60) u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6036 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,Z6893,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3586,(R (R Z6925 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R Z4512 u126 126),(R (R Z7690 u40 40) u104 104),(R u15 Z763 15)⟩,⟨Z1788,(R (R Z5163 u60 60) u78 78),Z1788,Z1788⟩,⟨(R u49 Z2610 49),(R Z6102 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z185,Z3763,(R Z7044 u82 82),Z185⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z4714 u60 60),(R (R Z7799 u40 40) u104 104),(R (R u22 Z1099 22) u24 24)⟩,⟨Z1934,Z5522,Z1934,Z1934⟩,⟨(R u127 Z2852 127),Z6318,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4014,(R (R Z7224 u82 82) u116 116),(R u88 Z391 88)⟩,⟨(R u28 Z1303 28),(R Z4874 u60 60),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2189,Z5702,Z2189,Z2189⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),Z6598,(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨Z593,Z4324,(R Z7365 u108 108),Z593⟩,⟨Z1506,Z5026,Z1506,Z1506⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5860 u60 60),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3318,(R Z6754 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R Z6968 u116 116),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4550 u126 126),(R (R Z7714 u40 40) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1818,(R (R Z5191 u78 78) u126 126),Z1818,Z1818⟩,⟨(R u49 Z2712 49),(R Z6158 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z244,Z3823,Z7101,Z244⟩,⟨Z1181,Z4746,(R (R (R Z7827 u40 40) u104 104) u116 116),Z1181⟩,⟨Z1970,(R Z5557 u60 60),Z1970,Z1970⟩,⟨(R u49 Z2926 49),(R (R Z6422 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4052 u78 78),(R Z7253 u82 82),(R u65 Z447 65)⟩,⟨(R u28 Z1343 28),(R Z4915 u78 78),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2241,(R Z5750 u60 60),Z2241,Z2241⟩,⟨Z3194,(R (R (R Z6636 u40 40) u104 104) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),Z4372,(R Z7441 u116 116),(R u79 Z656 79)⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z5088 u78 78),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R Z2503 u108 108),Z5956,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3373,(R Z6836 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3680,Z6995,(R u1 Z102 1)⟩,⟨(R u84 Z950 84),Z4600,Z7744,(R u84 Z950 84)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z5453 u126 126),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u22 Z2762 22),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3866,(R (R (R Z7153 u40 40) u104 104) u108 108),(R (R Z297 u78 78) u86 86)⟩,⟨Z1248,Z4801,Z1248,Z1248⟩,⟨(R Z2028 u104 104),(R (R Z5586 u60 60) u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2972,Z6500,Z2972,Z2972⟩⟩,⟨⟨Z488,(R Z4114 u60 60),(R (R (R Z7272 u40 40) u82 82) u104 104),Z488⟩,⟨(R u28 Z1397 28),Z4973,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2326,(R Z5777 u60 60),Z2326,Z2326⟩,⟨(R u63 Z3244 63),Z6668,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z694,(R Z4420 u126 126),(R (R Z7473 u40 40) u104 104),Z694⟩,⟨(R u88 Z1646 88),(R Z5111 u78 78),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2530 113),(R (R Z6004 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,(R Z6869 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z154,Z3729,Z7014,Z154⟩,⟨Z1069,(R Z4648 u126 126),(R Z7767 u116 116),Z1069⟩,⟨Z1907,Z5496,Z1907,Z1907⟩,⟨(R (R Z2804 u86 86) u126 126),Z6260,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),Z3958,(R Z7192 u82 82),(R u79 Z340 79)⟩,⟨Z1285,Z4834,Z1285,Z1285⟩,⟨(R u106 Z2167 106),(R Z5645 u60 60),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3042 u60 60),Z6562,(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4158 u78 78),(R Z7292 u82 82),(R u79 Z550 79)⟩,⟨Z1481,Z5008,Z1481,Z1481⟩,⟨Z2357,(R Z5809 u60 60),Z2357,Z2357⟩,⟨(R u127 Z3263 127),Z6721,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4466 u126 126),Z7597,(R u79 Z745 79)⟩,⟨Z1735,(R Z5144 u78 78),Z1735,Z1735⟩,⟨(R u49 Z2547 49),Z6052,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,(R Z6901 u82 82),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36963 ok36963)
