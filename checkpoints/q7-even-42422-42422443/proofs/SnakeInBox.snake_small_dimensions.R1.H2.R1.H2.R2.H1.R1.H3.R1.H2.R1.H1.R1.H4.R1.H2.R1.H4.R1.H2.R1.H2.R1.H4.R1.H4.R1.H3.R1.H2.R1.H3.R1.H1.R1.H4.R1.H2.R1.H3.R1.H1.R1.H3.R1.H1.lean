import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s38779 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 8560117993903508357140) (lf 57349)) (node (lf 4362346525) (lf 1135030264486920288) (lf 4362346525) (lf 4362346525)) (node (lf 121509793849485) (lf 123159664394326) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449927727) (lf 882810541734133802) (lf 7449927727) (lf 7449927727))) (node (node (lf 1188972292462395396) (lf 3228003) (lf 9002857875967457067046) (lf 1188972292462395396)) (node (lf 1548429) (lf 7896134284241535614992) (lf 1548429) (lf 1548429)) (node (lf 64327403610133) (lf 981897982155374670) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712130743) (lf 107764958199876) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520417976457) (lf 1008895936393117712) (lf 9003001997752602951730) (lf 88520417976457)) (node (lf 66524279136297) (lf 1008892084881096732) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103322218715) (lf 9150593984532266614870) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067049149) (lf 127550597431391) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550643867) (lf 1080963977066709046) (lf 9002956967253887303740) (lf 12550643867)) (node (lf 1614019) (lf 11677630510) (lf 1614019) (lf 1614019)) (node (lf 827461) (lf 1044912086343999500) (lf 827461) (lf 827461)) (node (lf 3285391) (lf 6936642381429482881036) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 3195211) (lf 8117450179329202356244) (lf 1204359)) (node (lf 1466531) (lf 9664004112) (lf 1466531) (lf 1466531)) (node (lf 999912930287337614) (lf 8265006136212335362102) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8657969261) (lf 1004410480989077554) (lf 8657969261) (lf 8657969261))) (node (node (lf 13624270987) (lf 3285391) (lf 1098969576329019430) (lf 13624270987)) (node (lf 131403384938639) (lf 9150593946049359642640) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038389123694614) (lf 1080983771027472474) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 113643749955258445950943288) (lf 108858899685446) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 882806689282687032) (lf 12013723795)) (node (lf 102816351084699) (lf 12214255656) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 1004379691844468744) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 666607517547266056) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 981890282822516800) (lf 945863679793578052) (lf 85837127537679366701088780)) (node (lf 47834057990151) (lf 8265123225404600696878) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 1004406080929234964) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 9002812825677532119052) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 81371108933652) (lf 4630618117)) (node (lf 127005338427527) (lf 13691387920) (lf 127005338427527) (lf 127005338427527)) (node (lf 63227623530515) (lf 1135009369000935482) (lf 63227623530515) (lf 63227623530515)) (node (lf 16846315731) (lf 1004423675531460664) (lf 16846315731) (lf 16846315731))) (node (node (lf 13758472331) (lf 3375485) (lf 7305793452179133595690) (lf 13758472331)) (node (lf 11289920815357227327506) (lf 113260167282716) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 104576584825608357357961290) (lf 9150548944137946316878) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315186360) (lf 115461539430482) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1237015) (lf 131952334995496) (lf 9002956965054864048184) (lf 1237015)) (node (lf 12685107357) (lf 112163071459368) (lf 12685107357) (lf 12685107357)) (node (lf 140752589668512) (lf 74773166751752) (lf 140752589668512) (lf 140752589668512)) (node (lf 2023615) (lf 9002812823478508863496) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730837) (lf 963883583041880142) (lf 1098987168514900038) (lf 121508719730837)) (node (lf 15637979273) (lf 138550948364346) (lf 15637979273) (lf 15637979273)) (node (lf 136905372803303) (lf 105013293449236) (lf 136905372803303) (lf 136905372803303)) (node (lf 3260709) (lf 9002893890470824935436) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 6936804525309719674918) (lf 9597689991)) (node (lf 32438747488267) (lf 7600923328666862616592) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056095482002) (lf 8265069192104676802624) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863588) (lf 1004411581708681284) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301985295) (lf 13691543619) (lf 8560118010396182773810) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 927853683893977116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 1135024762163740756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 127558314950744) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805747849) (lf 14631329882) (lf 8560172059089269456956) (lf 10805747849)) (node (lf 1564847) (lf 117653516222504) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 1004393985764278284) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 8117414143935113560072) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 981902379597906006) (lf 9003056058540317540434) (lf 1319067)) (node (lf 120410416455883) (lf 16644669560) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 1004413778718703654) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 747678909252026388) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 90119) (lf 3195205) (lf 7305757411287486660628) (lf 90119)) (node (lf 6510092321) (lf 1135043458626453624) (lf 6510092321) (lf 6510092321)) (node (lf 112713499443340) (lf 123159932829786) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175194319) (lf 1004418177033715754) (lf 16175194319) (lf 16175194319))) (node (node (lf 1122439) (lf 3424615) (lf 9002893904764476096550) (lf 1122439)) (node (lf 61026049810471) (lf 963849490866536464) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 1135020369486250062) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 1098986074036666436) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 1134996725959720976) (lf 7231970454783723536440) (lf 1204243)) (node (lf 16711622839) (lf 8043744272225569259548) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 9298167939321234718810) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664395965) (lf 134153237332076) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 963872585778118714) (lf 1098981670956761148) (lf 12550627467)) (node (lf 1613893) (lf 138550143057966) (lf 1613893) (lf 1613893)) (node (lf 134155989721284) (lf 1098983321835044876) (lf 134155989721284) (lf 134155989721284)) (node (lf 3178761) (lf 7748299120674179547148) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3342667) (lf 7748524305053594992660) (lf 1335435)) (node (lf 160535408869380) (lf 112159850037264) (lf 160535408869380) (lf 160535408869380)) (node (lf 7584096335) (lf 1008906378532257846) (lf 7584096335) (lf 7584096335)) (node (lf 140753663541480) (lf 1004423675128807474) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 7231952432688632627242) (lf 7453250302387237781643)) (node (lf 1974447) (lf 10469310492) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951382) (lf 1135030265090900064) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955257345633878072) (lf 1004418179181199434) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161436819) (lf 1080953531236483100) (lf 8117459206319666413624) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 13825065000) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 1004393985495842824) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 6789149491433807593480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 1116998271643877440) (lf 990899676335767620) (lf 86322065875085)) (node (lf 12027736546106338197510) (lf 12214501430) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 1004411578487455764) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 7453313345080875483148) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 1098959680724369428) (lf 9463472261)) (node (lf 1035927981061849222) (lf 119856431841296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102157552558725185994768402) (lf 9298167921729048674362) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007157) (lf 1099000916973879352) (lf 2007157) (lf 2007157))) (node (node (lf 112710479126669) (lf 3506557) (lf 882798992701292586) (lf 112710479126669)) (node (lf 133603213598867) (lf 123155772080156) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 9150566958536455831630) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 1044950569250971730) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237139) (lf 12215148598) (lf 1098979471933505592) (lf 1237139)) (node (lf 16980123837) (lf 113263388508200) (lf 16980123837) (lf 16980123837)) (node (lf 876647) (lf 1044940126038065160) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 7453313342881852227592) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615939732) (lf 1117005968225271886) (lf 9002956974950468698186) (lf 8117414157133615939732)) (node (lf 127556637982856) (lf 117660629778496) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175145189) (lf 1098959680724262932) (lf 16175145189) (lf 16175145189)) (node (lf 3309863) (lf 1044912086343942156) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3244381) (lf 7748461264554416341030) (lf 11208351879)) (node (lf 1342130966965346314) (lf 8265006115321614434320) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 48933972369429) (lf 1008911876090396736) (lf 48933972369429) (lf 48933972369429)) (node (lf 138555110105316) (lf 945863686705791044) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 11745222795) (lf 9664225296) (lf 8560136024794692288562) (lf 11745222795)) (node (lf 135802102669491) (lf 1008918477186793500) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 1135026961187029076) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 134148203937855) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 828750302433935496) (lf 16107044931) (lf 8117459208518689669180) (lf 828750302433935496)) (node (lf 96718788228421268288241696) (lf 138546787287080) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 882782499154460684) (lf 1990819) (lf 1990819)) (node (lf 17249018097) (lf 882780299661443080) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826977) (lf 1117010366271782998) (lf 1098999263142838360) (lf 1826977)) (node (lf 120410282221707) (lf 119860592590926) (lf 120410282221707) (lf 120410282221707)) (node (lf 1126030764498567338) (lf 122606687289382) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3309875) (lf 7231889370199221420052) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 8117414150532183326740) (lf 548883)) (node (lf 15100813469) (lf 7084252365015470014480) (lf 15100813469) (lf 15100813469)) (node (lf 1695823) (lf 131956428636256) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1044928579018416170) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 3309929) (lf 945847188461338662) (lf 2885787659)) (node (lf 11745452199) (lf 1116971880478834704) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 131955086458964) (lf 1761367) (lf 1761367)) (node (lf 66528440393817) (lf 1004413780866187334) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3422740499) (lf 819744752848519196) (lf 8117414170323392626744) (lf 3422740499)) (node (lf 33539064487979) (lf 8855419025868775440412) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053652125) (lf 9298276029010826690656) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153060609606779068) (lf 6124949611188743929864) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1286173) (lf 1080966176089964602) (lf 1044938474891575356) (lf 1286173)) (node (lf 11953940565910645915652) (lf 1008918478394753070) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 1004393986301149204) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 9002677717688710758412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3244369) (lf 9002920916466635718676) (lf 7158066364012550996100)) (node (lf 25841275035655) (lf 1080943082922639376) (lf 25841275035655) (lf 25841275035655)) (node (lf 184725470445646) (lf 918839889582620730) (lf 184725470445646) (lf 184725470445646)) (node (lf 7986896947) (lf 860290895269298232) (lf 7986896947) (lf 7986896947))) (node (node (lf 1206973497100812292) (lf 3252619) (lf 8560118005998136262698) (lf 1206973497100812292)) (node (lf 131954281660560) (lf 1008892084880736284) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526426882133) (lf 981897974504915022) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956283625) (lf 1004423676739420234) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1243008891726479364) (lf 1335336) (lf 8117477220718175928376) (lf 1243008891726479364)) (node (lf 1548349) (lf 16107044904) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 882810539452432392) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 8560036922513145774088) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730843) (lf 13691805780) (lf 9003002007648207601732) (lf 121508719730843)) (node (lf 13893165191) (lf 138550679928886) (lf 13893165191) (lf 13893165191)) (node (lf 62129454243881) (lf 1004418175557320724) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490077) (lf 8560117989505461846028) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3178841) (lf 7453250308979743342630) (lf 13221601413)) (node (lf 7046766631) (lf 138548129792016) (lf 7046766631) (lf 7046766631)) (node (lf 133605361377491) (lf 963882483328925760) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528306045013) (lf 105015977639996) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13758472325) (lf 3408255) (lf 1044928579018358826) (lf 13758472325)) (node (lf 1089973376418857106) (lf 837755298235498524) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733373595) (lf 9298167932724164952142) (lf 121510733373595) (lf 121510733373595)) (node (lf 8255135803) (lf 1098993770618060882) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 12886237248) (lf 1044936275868319800) (lf 12282159251)) (node (lf 1564735) (lf 131955086458920) (lf 1564735) (lf 1564735)) (node (lf 13060808272824844976194) (lf 74774039224328) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658067553) (lf 8560117987306438590472) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 119857706909780) (lf 1044946171472969802) (lf 270359)) (node (lf 58829979639883) (lf 136352327729216) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 1004400584578973734) (lf 1925227) (lf 1925227)) (node (lf 3260715) (lf 9003056020057410568204) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 828753598149492774) (lf 13356032135)) (node (lf 12550758539) (lf 927853683088670736) (lf 12550758539) (lf 12550758539)) (node (lf 64327135158341) (lf 8043744292016778559552) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 107758515585092) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 878307490117713936) (lf 882803390747803698) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 927827290783072284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057749) (lf 1117024657037197396) (lf 68725987057749) (lf 68725987057749)) (node (lf 68726792364093) (lf 1044956066809110620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101165808402568) (lf 16912449603) (lf 8117477222917199183932) (lf 101165808402568)) (node (lf 17248559293) (lf 1008926169741606952) (lf 17248559293) (lf 17248559293)) (node (lf 7852597349) (lf 1004413776973873164) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 1044909887320686600) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826971) (lf 1008926176385433690) (lf 9003056064037875679324) (lf 1826971)) (node (lf 129206509461643) (lf 138552290541646) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314408036) (lf 1044926379995160614) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 9002812830075578630164) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 7305793440084505690132) (lf 1204357)) (node (lf 15100813457) (lf 8043483056850111528976) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717255) (lf 138554572243056) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974385) (lf 1098983323848310826) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 3244397) (lf 8560280133385698639910) (lf 10403029131)) (node (lf 16040452263) (lf 9150548910053085855760) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 1080981572004216918) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528305946681) (lf 990900776048754758) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10134659219) (lf 927831143905607708) (lf 7305793459875714990136) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 9298167905236374257692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9298167940976811278492) (lf 122610311200831) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1056887) (lf 8559919828922833928200) (lf 1056887) (lf 1056887))) (node (node (lf 51129237020685) (lf 927847087293972544) (lf 909834882774548548) (lf 51129237020685)) (node (lf 15369543813) (lf 1008901980485746734) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 1004400583371014164) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 747674509863337996) (lf 3293453) (lf 3293453)))) (node (node (node (lf 73733) (lf 3162451) (lf 945837292856688660) (lf 73733)) (node (lf 56628540203047) (lf 783705505637187600) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 8265006138411358617658) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 1004418177973239864) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940491) (lf 3506553) (lf 8117414162626811232298) (lf 9731940491)) (node (lf 63225878437907) (lf 100066027552796) (lf 63225878437907) (lf 63225878437907)) (node (lf 1549291054346977364) (lf 1135020364117213262) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 1153058410315284712) (lf 122609103372362) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1243039678521843716) (lf 13691543592) (lf 945857082723811384) (lf 1243039678521843716)) (node (lf 68723839311901) (lf 927841584031383592) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589668572) (lf 1004413776705437704) (lf 140752589668572) (lf 140752589668572)) (node (lf 2056415) (lf 6936741458422261956616) (lf 2056415) (lf 2056415))) (node (node (lf 121506840682637) (lf 131955086876784) (lf 8560199086184591867974) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 117660227125306) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282160193960349040680) (lf 990873288258060308) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522847) (lf 8117414146134136815628) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3293529) (lf 7453286337776762372134) (lf 2617319431)) (node (lf 7046897705) (lf 7084387473004291375120) (lf 7046897705) (lf 7046897705)) (node (lf 1089990970954113218) (lf 1135019269169315904) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13724936101522781798484) (lf 1044957721713770556) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3154255887) (lf 3539327) (lf 1098971775352274986) (lf 3154255887)) (node (lf 30239992635415) (lf 7600923335263932383260) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 981902372551442516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 120952655151192) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 13825761358) (lf 7453367414664683094076) (lf 14429905047)) (node (lf 516143) (lf 963883575726948392) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 1099000913752653832) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 7305757404690416893960) (lf 8658034753) (lf 8658034753))) (node (node (lf 221199) (lf 131954482479188) (lf 115455969394770) (lf 221199)) (node (lf 12175256455500754599946) (lf 14362968150) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960523) (lf 1004406082137194534) (lf 7449960523) (lf 7449960523)) (node (lf 3408175) (lf 7231871355800711905300) (lf 3408175) (lf 3408175)))) (node (node (node (lf 22541129293829) (lf 3490145) (lf 846767995316830246) (lf 22541129293829)) (node (lf 8633913991695749628042) (lf 1080976070419546128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672078421) (lf 9298167925027583557696) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986667575) (lf 1004423676336767044) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 79170474893328) (lf 9002920932959310135346) (lf 1140957193)) (node (lf 9076653868811560468630) (lf 9150512887853136592924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861204) (lf 8855419057754612645974) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852565098911132447113276) (lf 1098999263142838335) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107144219) (lf 112162401181750) (lf 945859281747066940) (lf 6107144219)) (node (lf 565315) (lf 100067235512366) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 105012756414476) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 1044909887589253128) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 1080987068958376032) (lf 1564815) (lf 1564815)) (node (lf 8634058123378647646346) (lf 16107044948) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1639378441600868452) (lf 1098983323579875366) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3375425) (lf 7453313349478921994260) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 828743702544842772) (lf 90117)) (node (lf 6509830173) (lf 1117024659922944112) (lf 6509830173) (lf 6509830173)) (node (lf 121509793800333) (lf 131955757547606) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449731119) (lf 882798991828877354) (lf 7449731119) (lf 7449731119))) (node (node (lf 1188972292932182022) (lf 3260771) (lf 882796792335859750) (lf 1188972292932182022)) (node (lf 12617859212) (lf 8265069165716397735952) (lf 12617859212) (lf 12617859212)) (node (lf 64327672045637) (lf 1008919579919646798) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 107759388057668) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940489) (lf 1008913528579162128) (lf 1044932977333436466) (lf 9731940489)) (node (lf 66524816023593) (lf 1080949679992766492) (lf 66524816023593) (lf 66524816023593)) (node (lf 123709890977949) (lf 9298167937122211463254) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224719069) (lf 127558314983528) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698127515) (lf 864793393975787578) (lf 990895278289256508) (lf 14698127515)) (node (lf 1630403) (lf 123156980039726) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1044957718492545036) (lf 16443580645) (lf 16443580645)) (node (lf 3293443) (lf 7231790286609372577804) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335431) (lf 3244363) (lf 8560172037099036901396) (lf 1335431)) (node (lf 19596115972) (lf 819734300642836496) (lf 19596115972) (lf 19596115972)) (node (lf 1071978770998050958) (lf 112162400534582) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 1004411580500721714) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11476885643) (lf 3457393) (lf 6936777505910978658346) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 9298167898639304491024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 1135026966556016730) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 122608834936902) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161207443) (lf 981874339434151964) (lf 9002893914660080746552) (lf 14161207443)) (node (lf 138001260109995) (lf 12482723880) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 860268901815189512) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 8117233999950018412552) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280084) (lf 1008911880586788928) (lf 8117513256112264724548) (lf 85837127663781805736280084)) (node (lf 56630687883271) (lf 102266795671606) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911015) (lf 882810540257738772) (lf 16040911015) (lf 16040911015)) (node (lf 3178773) (lf 6936804511016068513804) (lf 3178773) (lf 3178773)))) (node (node (node (lf 172037) (lf 3391829) (lf 1098959680724205588) (lf 172037)) (node (lf 819750800901554310) (lf 113259361976336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 63228026216531) (lf 8043744288718243676218) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 105015709368376) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940485) (lf 3391869) (lf 7453367404769078444074) (lf 9731940485)) (node (lf 102816619585683) (lf 10469670940) (lf 102816619585683) (lf 102816619585683)) (node (lf 104575551798932480008470554) (lf 9298122896727891165262) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410180968632) (lf 115455096979538) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5838659591) (lf 138549404860456) (lf 990893079266000952) (lf 5838659591)) (node (lf 16980091067) (lf 927847081589604392) (lf 16980091067) (lf 16980091067)) (node (lf 843877) (lf 122604674023432) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 6936804508817045258248) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730829) (lf 1008919577168183374) (lf 1044943972449714246) (lf 121508719730829)) (node (lf 15570878660) (lf 13691781184) (lf 15570878660) (lf 15570878660)) (node (lf 16175145191) (lf 81371108990996) (lf 16175145191) (lf 16175145191)) (node (lf 3309861) (lf 8560181039900245147660) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3473755) (lf 7231952430489609371686) (lf 10134560903)) (node (lf 58827831894059) (lf 864770298930003984) (lf 58827831894059) (lf 58827831894059)) (node (lf 51133264076883) (lf 8855365002464456196160) (lf 51133264076883) (lf 51133264076883)) (node (lf 138555110105330) (lf 909834889686761540) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9731956875) (lf 734172510832263184) (lf 9002839868166017318962) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 112160655704092) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810525) (lf 1008926169741606996) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 12818677848) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416458901) (lf 15033720928) (lf 882808888305942588) (lf 12416458901)) (node (lf 1581121) (lf 119852807913512) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 860280996711710732) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 8560136001704948105224) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 1008923975214694486) (lf 1098993765584830546) (lf 1319063)) (node (lf 129206509478091) (lf 16913105020) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 945860936248999974) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 9002758786880050085908) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3227973) (lf 7453331363877431509012) (lf 155655)) (node (lf 1319069) (lf 702640709391581200) (lf 1319069) (lf 1319069)) (node (lf 120960038027404) (lf 131956025983066) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175194287) (lf 105014769680426) (lf 16175194287) (lf 16175194287))) (node (node (lf 1122437) (lf 3178857) (lf 8560199068592405823526) (lf 1122437)) (node (lf 61026049810447) (lf 981863889644453904) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632900) (lf 117661435084884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577650871) (lf 1098986069003329604) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 89620666974236) (lf 7305757431078695960632) (lf 1543675923)) (node (lf 16711688377) (lf 8265105201110486532124) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218701) (lf 9298239996915272777818) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975708) (lf 134148204101727) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111115) (lf 981886984287633466) (lf 8560280145480326545468) (lf 14698111115)) (node (lf 1459221260487139394) (lf 9297996778346138517550) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1892455) (lf 1098955282677751820) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 666609716570521612) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3490127) (lf 891794095985967124) (lf 1597579)) (node (lf 19596607492) (lf 927820693310341136) (lf 19596607492) (lf 19596607492)) (node (lf 6510206993) (lf 8043744286519220420662) (lf 6510206993) (lf 6510206993)) (node (lf 1990771) (lf 1044957721042681906) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 3277173) (lf 7305739408983605051434) (lf 1155085)) (node (lf 1581201) (lf 864776894657396764) (lf 1581201) (lf 1581201)) (node (lf 1108007568553853078) (lf 1117024662674407536) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554793) (lf 111063492919370) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 1116982328255512604) (lf 8560181064089500958776) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 688168) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 1004396184519131144) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 6936723444023752441864) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186389) (lf 1135012670153392192) (lf 1044942872669519940) (lf 103914386186389)) (node (lf 12027736550504384708614) (lf 123157516910646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9076870068535266164902) (lf 1004413777510744084) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227927) (lf 7748461250260765179916) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10000343173) (lf 3408215) (lf 6789167522324991524902) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 123154966773776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438002440724053245970) (lf 9298276008120105762874) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306159701) (lf 882810542942093372) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13758505101) (lf 3539325) (lf 8560181056392919564330) (lf 13758505101)) (node (lf 837769598262853778) (lf 131951865233436) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003542139091) (lf 9298140911126400680014) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332443) (lf 1044957723190165586) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237127) (lf 12214362166) (lf 8560280143281303289912) (lf 1237127)) (node (lf 139101174472861) (lf 13690896424) (lf 139101174472861) (lf 139101174472861)) (node (lf 942183) (lf 1044909887320743944) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 7748461248061741924360) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615939724) (lf 1135020366734786638) (lf 1044946171204403274) (lf 8117414157133615939724)) (node (lf 15570878600) (lf 119859653066816) (lf 15570878600) (lf 15570878600)) (node (lf 16712016101) (lf 1099000914557960212) (lf 16712016101) (lf 16712016101)) (node (lf 3506473) (lf 1098955282677694476) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13355835527) (lf 3277149) (lf 828753596807315494) (lf 13355835527)) (node (lf 12550791339) (lf 8855301925681393827856) (lf 12550791339) (lf 12550791339)) (node (lf 51132995625029) (lf 1080969471202066496) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 945863680263340100) (lf 2023543) (lf 2023543))) (node (node (lf 13892706443) (lf 819744752043212816) (lf 846774593728774194) (lf 13892706443)) (node (lf 101717107859607) (lf 1080976071224852508) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605909) (lf 1080987063388209236) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727329366109) (lf 134153237332056) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87970997764232) (lf 16644333688) (lf 8560181066288524214332) (lf 87970997764232)) (node (lf 11806492703664705601568) (lf 981902372551442472) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 1004410478438940684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 9002893888271801679880) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 1117010368419266646) (lf 127550597431384) (lf 1269911)) (node (lf 129206375243915) (lf 123159127523406) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727060930667) (lf 990896932522786854) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326259) (lf 9002776801278559600660) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162439) (lf 8560136008302017871892) (lf 9518817189505810874372)) (node (lf 1319057) (lf 918820095554453520) (lf 1319057) (lf 1319057)) (node (lf 5302214727) (lf 136354475212896) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 1044957720505810986) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 3342697) (lf 990883183661350950) (lf 5033271307)) (node (lf 11745452175) (lf 1134986279256752144) (lf 11745452175) (lf 11745452175)) (node (lf 48934106587207) (lf 136353133035604) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440295513) (lf 1004418178912763974) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5570224147) (lf 837759151358033948) (lf 8560136028093227171896) (lf 5570224147)) (node (lf 32439015923739) (lf 9298140883638609985564) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135030266232520908) (lf 9298276037806919712880) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1139548161054572732) (lf 6789032397843495747592) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15944730714125) (lf 1135009371618508858) (lf 9003056046445689634876) (lf 15944730714125)) (node (lf 11953940565910645915652) (lf 927837186387722286) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986798631) (lf 860280997248581652) (lf 7986798631) (lf 7986798631)) (node (lf 3178765) (lf 6789149493632830849036) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3260753) (lf 945837291514511380) (lf 1089541)) (node (lf 56628003282983) (lf 1116971880478474256) (lf 56628003282983) (lf 56628003282983)) (node (lf 184724396556304) (lf 7600923351756606799930) (lf 184724396556304) (lf 184724396556304)) (node (lf 7718199347) (lf 882810542673657912) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094371930122) (lf 3408249) (lf 828755797172748330) (lf 1206980094371930122)) (node (lf 1466419) (lf 1134992876326158364) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 1008919572671791182) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283577) (lf 1044946171204460618) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981046450943836164) (lf 548904) (lf 8560199078488010473528) (lf 10182981046450943836164)) (node (lf 35738222026781) (lf 16643981352) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510321753) (lf 882780300131205128) (lf 6510321753) (lf 6510321753)) (node (lf 2105535) (lf 747672312182259720) (lf 2105535) (lf 2105535))) (node (node (lf 88521223348365) (lf 117661435977814) (lf 1044942872938086468) (lf 88521223348365)) (node (lf 15503909063) (lf 105565599039546) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642281) (lf 105013293285396) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 828739304498331660) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3211609) (lf 8560054953404329705510) (lf 13221666949)) (node (lf 57728185999399) (lf 7084369458605781860368) (lf 57728185999399) (lf 57728185999399)) (node (lf 120410953375891) (lf 1008918479602712640) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187077582389332) (lf 990896933999181884) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13758603405) (lf 3441023) (lf 1098971775352111146) (lf 13758603405)) (node (lf 8929061901273685835922) (lf 8264979100320919928860) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 9150666037728258162766) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 1098993765584724050) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 13087801408) (lf 9003056044246666379320) (lf 14429642899)) (node (lf 532543) (lf 136353133035560) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 122604674187272) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 828737105475076104) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 123156241842260) (lf 1098989367538319434) (lf 270351)) (node (lf 50033081278475) (lf 138551351017536) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255283307) (lf 860288695038050342) (lf 8255283307) (lf 8255283307)) (node (lf 3309867) (lf 1098955282677858316) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 9002839861568947552294) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 112159850397712) (lf 15772115115) (lf 15772115115)) (node (lf 46734814781461) (lf 8265105220901695832128) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 122608700555332) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842263877932630150) (lf 112161125957648) (lf 9002893911361545863218) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 8043708243428550230044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767837) (lf 1135039055815114836) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672658419804) (lf 1044957723861254236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101165808386184) (lf 16913031292) (lf 8560199080687033729084) (lf 101165808386184)) (node (lf 12953526433) (lf 1080987063388209192) (lf 12953526433) (lf 12953526433)) (node (lf 7047258181) (lf 945860934504169484) (lf 7047258181) (lf 7047258181)) (node (lf 17248821441) (lf 74774039166984) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237135) (lf 1117012567442522202) (lf 1098999263142969436) (lf 1237135)) (node (lf 8634058124478226456770) (lf 14362001492) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1639371844329750628) (lf 1044957720237375526) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3391803) (lf 6936804515414115024916) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 7453367392674450538516) (lf 1335429)) (node (lf 15101075617) (lf 8264843985735028801552) (lf 15101075617) (lf 15101075617)) (node (lf 113813078204559) (lf 138555109113976) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211053) (lf 1098971775352168490) (lf 7584211053) (lf 7584211053))) (node (node (lf 11476770955) (lf 3260781) (lf 9003001991155533185062) (lf 11476770955)) (node (lf 16040452239) (lf 8265123208911926280208) (lf 16040452239) (lf 16040452239)) (node (lf 103367511432038939215151174) (lf 1117010369023246422) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 70926621024345) (lf 1004423676470984774) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10403094675) (lf 89620667334684) (lf 7748515317645549535288) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 9298275991627431346204) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763637916) (lf 12818677855) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056879) (lf 6789068426640514777096) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569877) (lf 927848738507571264) (lf 8560199085085080240196) (lf 51131384569877)) (node (lf 1026932878448541828) (lf 1080959575597416494) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577798375) (lf 860288693830090772) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 8560036924712169029644) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 9002956945263654748180) (lf 4630585349)) (node (lf 10847144907794660253702) (lf 100065222246416) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 50033618231379) (lf 9150449853951027707962) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662515) (lf 105015709204536) (lf 16443662515) (lf 16443662515))) (node (node (lf 112709673787531) (lf 3539321) (lf 8560136020396645777450) (lf 112709673787531)) (node (lf 1378164162030911539) (lf 102265050841116) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 1549304248956297302) (lf 8043744299713359953998) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9445854497302812360888) (lf 1098989372571549770) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312403) (lf 119857706909736) (lf 8117513249515194957880) (lf 10537312403)) (node (lf 1423205656064114716) (lf 1008906378532012072) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 123709958095008) (lf 945860934235734024) (lf 123709958095008) (lf 123709958095008)) (node (lf 2056383) (lf 8560054936911655288840) (lf 2056383) (lf 2056383))) (node (node (lf 121508719763613) (lf 136353133650040) (lf 945864779305205830) (lf 121508719763613)) (node (lf 15637995717) (lf 123157785346106) (lf 15637995717) (lf 15637995717)) (node (lf 13282196222757368004648) (lf 1004423673115541524) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3178789) (lf 8560136003903971360780) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3342681) (lf 8117369124431514189862) (lf 4764803079)) (node (lf 7046766601) (lf 837748701165731856) (lf 7046766601) (lf 7046766601)) (node (lf 981902380672499858) (lf 927847081992372288) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028083) (lf 105015977803836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301739535) (lf 89619861889040) (lf 6936804531906789441586) (lf 5301739535)) (node (lf 65424633258023) (lf 864776895999770652) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191345281055680184474) (lf 1008923970718318676) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 122610311200856) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659209) (lf 1597524) (lf 7748515319844572790844) (lf 10134659209)) (node (lf 1581247) (lf 1008919572671741992) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 860268902083624972) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 7453331357280361742344) (lf 8657969249) (lf 8657969249))) (node (node (lf 778267) (lf 136350381572180) (lf 1098993765584666706) (lf 778267)) (node (lf 12175328513094792527882) (lf 14631403610) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255266891) (lf 882810541465698342) (lf 8255266891) (lf 8255266891)) (node (lf 3440943) (lf 7748380189865518874644) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 8117414160427787976742) (lf 9740061023700435124228)) (node (lf 1548459) (lf 1117004867438575632) (lf 1548459) (lf 1548459)) (node (lf 51133264076821) (lf 9298276011418640646208) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130803) (lf 1044942878508122180) (lf 16712130803) (lf 16712130803))) (node (node (lf 2214731789) (lf 107212048072720) (lf 9002956961756329164850) (lf 2214731789)) (node (lf 1515577) (lf 9298086840443081441308) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861148) (lf 9150566962934502342742) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852675792886373586534460) (lf 1098999268176199772) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389979) (lf 981884785264377910) (lf 8117513251714218213436) (lf 6107389979)) (node (lf 581699) (lf 102266258800686) (lf 581699) (lf 581699)) (node (lf 893029) (lf 76972190007308) (lf 893029) (lf 893029)) (node (lf 3219847) (lf 1098953083654602760) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 1117015863829921888) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 16643981396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 1098969576328912934) (lf 1957999) (lf 1957999)) (node (lf 3408193) (lf 7748461254658811691028) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 9002839851673342902292) (lf 155653)) (node (lf 4362346513) (lf 1135039058432458864) (lf 4362346513) (lf 4362346513)) (node (lf 120960038027460) (lf 136353804124246) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194347) (lf 1004410480452206634) (lf 16175194347) (lf 16175194347))) (node (node (lf 1188972292932182020) (lf 3309923) (lf 8560172046994641551398) (lf 1188972292932182020)) (node (lf 1433647) (lf 9150512881256066826256) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 1080977173957705806) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 122608700719172) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715085) (lf 1080953530431176720) (lf 9003056040948131495986) (lf 10805715085)) (node (lf 12953526455) (lf 1116978477548601372) (lf 12953526455) (lf 12953526455)) (node (lf 139103053766861) (lf 8855446081551400173658) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224719037) (lf 1099005860212703327) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627475) (lf 112162669617210) (lf 1044938474623008828) (lf 12550627475)) (node (lf 1663171) (lf 131953073193006) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 76973062479884) (lf 15638241477) (lf 15638241477)) (node (lf 3318163) (lf 7305577262904345001996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3260747) (lf 882786898073387028) (lf 1597575)) (node (lf 19596607528) (lf 837748699420753936) (lf 19596607528) (lf 19596607528)) (node (lf 1071978770998018190) (lf 1117004869988712502) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194345) (lf 1004418177570586674) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624369291) (lf 3482023) (lf 9002812842170206535722) (lf 13624369291)) (node (lf 1581231) (lf 9150666003643397701648) (lf 1581231) (lf 1581231)) (node (lf 1108007568553951430) (lf 1080987069562355808) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643491687329514818043960) (lf 1098987168514957382) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013756563) (lf 1008895937198424092) (lf 7453376419664914595896) (lf 12013756563)) (node (lf 138001260109979) (lf 12885426216) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 1004384089891045384) (lf 778327) (lf 778327)) (node (lf 974959) (lf 9002677715489687502856) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280076) (lf 1080969474624847936) (lf 945863681135755332) (lf 85837127663781805736280076)) (node (lf 12027736550504854511682) (lf 105565330604086) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 882786897200971796) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 7231952416195958210572) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 9003001981259928535060) (lf 4630683653)) (node (lf 1035927981531652258) (lf 9664364560) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 50033618214931) (lf 8265105217603160948794) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 122607895412792) (lf 16309182643) (lf 16309182643))) (node (node (lf 112709673787525) (lf 3416479) (lf 882798991359115306) (lf 112709673787525)) (node (lf 133603213631667) (lf 117658213859356) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 8265123242996786741326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 122609640079442) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 11678277678) (lf 1044936275599753272) (lf 5838921751)) (node (lf 139100906021021) (lf 1008911876090232872) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 990896930509520904) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 7231952413996934955016) (lf 1958079) (lf 1958079))) (node (node (lf 6936696433977169445004) (lf 1008919579315667022) (lf 1098987168515063878) (lf 6936696433977169445004)) (node (lf 13289160840) (lf 113262583201856) (lf 13289160840) (lf 13289160840)) (node (lf 16712016103) (lf 122605479493652) (lf 16712016103) (lf 16712016103)) (node (lf 3326245) (lf 8560235083095773691916) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 7305739406784581795878) (lf 11208302727)) (node (lf 1342130966965370923) (lf 7896071233846752313360) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 48933972369477) (lf 9150512907644345892928) (lf 48933972369477) (lf 48933972369477)) (node (lf 136355885498596) (lf 909834883244310596) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 9731956871) (lf 89619861667856) (lf 846774592386596914) (lf 9731956871)) (node (lf 101717107957927) (lf 963882480913006620) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817045) (lf 1080983764853276756) (lf 53332555817045) (lf 53332555817045)) (node (lf 9298289549712696230074) (lf 7248535640) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416360585) (lf 15033983072) (lf 9002893916859104002108) (lf 12416360585)) (node (lf 11806208975238779568160) (lf 123151745450024) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 860285394758287372) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 846751503984590856) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 1008923977362178134) (lf 1044956066809086040) (lf 1319055)) (node (lf 113813212455051) (lf 13825114190) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 1004418176765280294) (lf 16846250155) (lf 16846250155)) (node (lf 3227955) (lf 6789167512429386874900) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 548871) (lf 3260741) (lf 7748479269057321205780) (lf 548871)) (node (lf 10805813393) (lf 85771570872336) (lf 10805813393) (lf 10805813393)) (node (lf 990904631520952460) (lf 136354072559706) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943823) (lf 122606955724842) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187977) (lf 3211625) (lf 909818391442309158) (lf 1187977)) (node (lf 11142328850567594852366) (lf 1008885487811330064) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762089264516544363790356) (lf 119860458373204) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9150697582724241866934) (lf 1099000917779185732) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 10940022812) (lf 7748479288848530505784) (lf 3422724115)) (node (lf 136352328261814) (lf 9150548916650155622428) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890863261) (lf 9150666047623862812768) (lf 123709890863261) (lf 123709890863261)) (node (lf 1153060609606975676) (lf 134155384815724) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698373275) (lf 1008908582051905594) (lf 990895279363031100) (lf 14698373275)) (node (lf 1459212463387459588) (lf 864786791604420654) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047274567) (lf 1099000914021089292) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 8559955859918876213260) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3178833) (lf 9002902902068126203924) (lf 1335443)) (node (lf 1368103) (lf 79170474672144) (lf 1368103) (lf 1368103)) (node (lf 7583948817) (lf 8265123229802647207990) (lf 7583948817) (lf 7583948817)) (node (lf 7852679251) (lf 1098983324385181746) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559941) (lf 3309941) (lf 7453313361573549899818) (lf 15944059559941)) (node (lf 1974465) (lf 112160655343644) (lf 1974465) (lf 1974465)) (node (lf 9076798001593970114710) (lf 1135039061183922288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 122609103208522) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 1116999920441557020) (lf 891813888537444408) (lf 1220629)) (node (lf 9224227824150619963546) (lf 14362001448) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 860288693024784392) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 747672310840082440) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230805) (lf 113263389204558) (lf 107759388000324) (lf 121506572230805)) (node (lf 14430101703) (lf 131953610063926) (lf 14430101703) (lf 14430101703)) (node (lf 1908841) (lf 945860935041040404) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 828739303156154380) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 6936741474914936373286) (lf 13221568645)) (node (lf 3825541159) (lf 131951059927056) (lf 3825541159) (lf 3825541159)) (node (lf 102158438020455122562727954) (lf 927853686309896256) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867109) (lf 882808887433527356) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537246853) (lf 3359103) (lf 909820589123387434) (lf 10537246853)) (node (lf 1089973376620322978) (lf 136349911810076) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733439131) (lf 8855446074954330406990) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 115455969452114) (lf 8255332411) (lf 8255332411))) (node (node (lf 1499287) (lf 12483584058) (lf 990893080339775544) (lf 1499287)) (node (lf 16980091037) (lf 117661435084840) (lf 16980091037) (lf 16980091037)) (node (lf 942187) (lf 1044957718224109576) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 828737104132898824) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414155484147122316) (lf 117658683621460) (lf 111057922883658) (lf 8117414155484147122316)) (node (lf 15570862216) (lf 123158187999296) (lf 15570862216) (lf 15570862216)) (node (lf 16712081641) (lf 860280998456541222) (lf 16712081641) (lf 16712081641)) (node (lf 3162411) (lf 9003001976861882023948) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3293533) (lf 8117396146029278461990) (lf 11208417415)) (node (lf 11745452171) (lf 9150449830861283524624) (lf 11745452171) (lf 11745452171)) (node (lf 64327672045651) (lf 1116998268757901376) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147507) (lf 1004418178778546244) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745222791) (lf 837759150552727568) (lf 9002857882564526833714) (lf 11745222791)) (node (lf 135802102669479) (lf 1117004868243882012) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398294557) (lf 1117015860944044116) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 134148203995224) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101165808402580) (lf 16644595832) (lf 9002902924058358759484) (lf 101165808402580)) (node (lf 11806492703664705568800) (lf 1008923970718318632) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 891789698409218060) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 9002956938666584981512) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269903) (lf 1135024766928781398) (lf 1099005860212703320) (lf 1269903)) (node (lf 129207314800843) (lf 131955220676686) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930661) (lf 1004423674323501094) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424567) (lf 6936777493816350752788) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 846758101054357524) (lf 1106053)) (node (lf 1581217) (lf 7600761199080276983824) (lf 1581217) (lf 1581217)) (node (lf 7449731147) (lf 138553498501216) (lf 7449731147) (lf 7449731147)) (node (lf 16040714415) (lf 93465736896554) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 3178861) (lf 1044926379995103270) (lf 5033517067)) (node (lf 16040452267) (lf 8265105194513416765456) (lf 16040452267) (lf 16040452267)) (node (lf 48934106587159) (lf 138552156323924) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528306077785) (lf 108858027212870) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3422773267) (lf 864780749122306076) (lf 846777892263657528) (lf 3422773267)) (node (lf 67623924949035) (lf 8855446047466539712540) (lf 67623924949035) (lf 67623924949035)) (node (lf 1008927827197264028) (lf 107764958093380) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1153060609204125884) (lf 6936606350433440595976) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 18143888187405) (lf 1135009369000796218) (lf 891820484265033796) (lf 18143888187405)) (node (lf 15369609413) (lf 963865983540953134) (lf 15369609413) (lf 15369609413)) (node (lf 6912794663) (lf 1004396185324437524) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 7231871351402665394188) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3293521) (lf 8117513229723985657876) (lf 872488965)) (node (lf 30239321546759) (lf 1134986279256391696) (lf 30239321546759) (lf 30239321546759)) (node (lf 184725470298128) (lf 864793388674187322) (lf 184725470298128) (lf 184725470298128)) (node (lf 16577896691) (lf 1004410481391730744) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206980094170578948) (lf 3424633) (lf 7231970447087142141994) (lf 1206980094170578948)) (node (lf 32439284424723) (lf 95667980976156) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769429) (lf 1080977167783460942) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641238713) (lf 1044957722653294666) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243039678052057092) (lf 102265520603176) (lf 909828287046959160) (lf 1243039678052057092)) (node (lf 68723839311931) (lf 16912449576) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838169) (lf 1004410478170505224) (lf 8657838169) (lf 8657838169)) (node (lf 2056439) (lf 9002758780282980319240) (lf 2056439) (lf 2056439))) (node (node (lf 103914654638229) (lf 119860459233370) (lf 9003056050843736145988) (lf 103914654638229)) (node (lf 14430036103) (lf 13691732026) (lf 14430036103) (lf 14430036103)) (node (lf 13282196226605860044900) (lf 81370236518420) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 9002839847275296391180) (lf 3359007) (lf 3359007)))) (node (node (node (lf 882786900221427845) (lf 3227993) (lf 6936777503711955402790) (lf 882786900221427845)) (node (lf 57727112241161) (lf 819734302656217104) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605092909203) (lf 1080976073640771648) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250681444) (lf 1004423675799896124) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7526974222789667537028) (lf 3473791) (lf 9003001993354556440618) (lf 7526974222789667537028)) (node (lf 1499191) (lf 9150422815860589019164) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 9298239990318203011150) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 1099000918718709842) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 1671331) (lf 1098979471933669432) (lf 12282159239)) (node (lf 516155) (lf 138552156323880) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 1098983321566609416) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 9002839845076273135624) (lf 8658034801) (lf 8658034801))) (node (node (lf 778273) (lf 123158389325908) (lf 990907372917162066) (lf 778273)) (node (lf 58829174300683) (lf 13826097230) (lf 58829174300683) (lf 58829174300683)) (node (lf 7315742795) (lf 1004403883113906214) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 6789149498030877360148) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3408225) (lf 7231970444888118886438) (lf 1122313)) (node (lf 15771984011) (lf 963882480107700240) (lf 15771984011) (lf 15771984011)) (node (lf 64327135158293) (lf 8855446067257749012544) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896951) (lf 990899682979577924) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187857) (lf 927831143100301328) (lf 9002902918560800620594) (lf 1187857)) (node (lf 9076653869361651925142) (lf 8265069172313467502620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 1135043453861691476) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 120953527591004) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 837769597188259894) (lf 909830486070214716) (lf 1269787)) (node (lf 17248559289) (lf 1117015860944044072) (lf 17248559289) (lf 17248559289)) (node (lf 860261) (lf 945832893937762316) (lf 860261) (lf 860261)) (node (lf 9482761497348356702400) (lf 1098953083654438920) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564823) (lf 1135026963804553306) (lf 1099005860212736104) (lf 1564823)) (node (lf 8043708269824413548682) (lf 14630469716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1639378441600868458) (lf 105014501408806) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3277117) (lf 7231952420594004721684) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 7748515297854340235284) (lf 1597573)) (node (lf 1368227) (lf 8855139796094808195088) (lf 1368227) (lf 1368227)) (node (lf 131405532684431) (lf 918839889314185270) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211049) (lf 1099000916034355242) (lf 7584211049) (lf 7584211049))) (node (node (lf 13624254603) (lf 3309933) (lf 1044926380263669798) (lf 13624254603)) (node (lf 96218744414351) (lf 8855419019271705673744) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 1135024767532761174) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 1044943972181205062) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 107212853379100) (lf 882806687940509752) (lf 12013707411)) (node (lf 103916399648923) (lf 112161863352360) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232406172) (lf 134153237332063) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1056863) (lf 6936642379230459625480) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569869) (lf 105564055699520) (lf 909834884116725828) (lf 51131384569869)) (node (lf 1630279) (lf 1116988373153251374) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 1004403881905946644) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 747674511205515276) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 990873288056700948) (lf 1409392645)) (node (lf 10847144912192706764806) (lf 102264245534736) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 63227757764691) (lf 112162668970042) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880275) (lf 122607895248952) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 3187075) (lf 846770195682263082) (lf 10537246859)) (node (lf 1378164161762451474) (lf 105563585773596) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1794139) (lf 8265105228598277226574) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 1098989367538212938) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537312389) (lf 123156241842216) (lf 8560235107285029503032) (lf 10537312389)) (node (lf 12953559227) (lf 864793387331960872) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564941984) (lf 945830694914506760) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023663) (lf 6789203534629336137736) (lf 2023663) (lf 2023663))) (node (node (lf 103914386137229) (lf 138552156643452) (lf 9002956972751445442630) (lf 103914386137229)) (node (lf 13356277897) (lf 131953878499386) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860044840) (lf 1044916484390510612) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3195173) (lf 9002857861673805905932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 801732000385220646) (lf 2617434119)) (node (lf 10920940896786378440712) (lf 9297996761853464100880) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1089988771729391762) (lf 7896134310629814681664) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104933028069) (lf 1098983325056270396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154239499) (lf 89620667195420) (lf 7231952437086679138354) (lf 3154239499)) (node (lf 65424633258007) (lf 8265006121918684200988) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029675162) (lf 1080981565829988436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 127556167467096) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416376981) (lf 14362632278) (lf 882808886963765308) (lf 12416376981)) (node (lf 1564859) (lf 1080977167783411752) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1004384090159480844) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 7748479262460251439112) (lf 8657969217) (lf 8657969217))) (node (node (lf 188431) (lf 136352529055828) (lf 9003002015344788996178) (lf 188431)) (node (lf 12175328519691862294538) (lf 15034056800) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7181262891) (lf 1004410480183771174) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 747678907909849108) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1188959098322862084) (lf 3162467) (lf 8560136018197622521894) (lf 1188959098322862084)) (node (lf 1400973) (lf 1135019265948090384) (lf 1400973) (lf 1400973)) (node (lf 64327403610181) (lf 113263388557390) (lf 64327403610181) (lf 64327403610181)) (node (lf 16712130791) (lf 1044942872669577284) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 963859940119330832) (lf 990889780731117618) (lf 10035172900632860393480)) (node (lf 35737953558569) (lf 963856087936303132) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839492374438441811996) (lf 9298140915524447191126) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 139105067245789) (lf 1098999263142862940) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361555) (lf 1008906383028650038) (lf 8560235109484052758588) (lf 10537361555)) (node (lf 614467) (lf 105564793733166) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 122604942458892) (lf 7852564549) (lf 7852564549)) (node (lf 3227907) (lf 6124985642184786214924) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 1117015865977405536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 121509793849541) (lf 16912449620) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584211023) (lf 1099000915765919782) (lf 7584211023) (lf 7584211023)) (node (lf 3440961) (lf 828743701202665492) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 7231970434992514236436) (lf 548869)) (node (lf 6509830161) (lf 1135043456478969976) (lf 6509830161) (lf 6509830161)) (node (lf 990904631520952460) (lf 138552827412566) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194343) (lf 1004411579963850794) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731907719) (lf 3342691) (lf 882796793678037030) (lf 9731907719)) (node (lf 25841409253391) (lf 9298086833846011674640) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045589) (lf 1117005970976735310) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 1098986069003108415) (lf 16577781975) (lf 16577781975))) (node (node (lf 720655664502898824) (lf 1116982327450206224) (lf 1098976173398786098) (lf 720655664502898824)) (node (lf 136902151184567) (lf 1134992876326518812) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733389981) (lf 9150593986731289870426) (lf 121510733389981) (lf 121510733389981)) (node (lf 141304224522429) (lf 1099005867393450088) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698111123) (lf 927843788759089210) (lf 103361341489212) (lf 14698111123)) (node (lf 1728707) (lf 136351119769646) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 122604942622732) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 7453151215494289850380) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3293515) (lf 9002893894868871446548) (lf 1204363)) (node (lf 160535408869380) (lf 864770297587630096) (lf 160535408869380) (lf 160535408869380)) (node (lf 8781650092016033906830) (lf 9150512902146787754038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 105015306551346) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624500363) (lf 3178869) (lf 6936804527508742930474) (lf 13624500363)) (node (lf 1433745) (lf 9298239956233342550032) (lf 1433745) (lf 1433745)) (node (lf 999917328870719638) (lf 1117015866581385312) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445145505848) (lf 1099000917913403462) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161240211) (lf 1008913529384468508) (lf 891813887195267128) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 1671208) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 860278797419986952) (lf 778319) (lf 778319)) (node (lf 974943) (lf 6272640657369000624136) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736230924) (lf 1080971125838446656) (lf 9002956971651933814852) (lf 85837127663781805736230924)) (node (lf 12027664488512300269574) (lf 13691699254) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 1004410478975811604) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 7305739392490930634764) (lf 3293461) (lf 3293461)))) (node (node (node (lf 565253) (lf 3490133) (lf 9003056024455457079316) (lf 565253)) (node (lf 1035923583015338118) (lf 117657408552976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438020456222141603906) (lf 8265123232001670463546) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9224480056519836713138) (lf 1098979471933562936) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537279629) (lf 3441021) (lf 8560172049193664806954) (lf 10537279629)) (node (lf 133602945163411) (lf 119857237147676) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357895706) (lf 8855419053356566134862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 1004423677276291154) (lf 8389615707) (lf 8389615707))) (node (node (lf 10256777044238822162438) (lf 1008913530592428078) (lf 101162318233656) (lf 10256777044238822162438)) (node (lf 12953559197) (lf 1135012667535654952) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 1004423672310235144) (lf 942181) (lf 942181)) (node (lf 1827007) (lf 7305739390291907379208) (lf 1827007) (lf 1827007))) (node (node (lf 8117288054694580748428) (lf 1080977171206242382) (lf 8560235117180634153034) (lf 8117288054694580748428)) (node (lf 127556637982856) (lf 12885590080) (lf 127556637982856) (lf 127556637982856)) (node (lf 136905372803301) (lf 1098983322371915796) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 990868890010189836) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3539291) (lf 7453313359374526644262) (lf 13355786375)) (node (lf 1342130966160039946) (lf 8043645186436697161744) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 64327403610195) (lf 9298086860234290741312) (lf 64327403610195) (lf 64327403610195)) (node (lf 138554908754148) (lf 1004413780731969604) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892722831) (lf 10939924496) (lf 8117414167024857743410) (lf 13892722831)) (node (lf 101717107957911) (lf 981896879422521372) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 1117012562409111636) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 14966161496) (lf 2072701) (lf 2072701))) (node (node (lf 12416458889) (lf 16107462768) (lf 891816086218522684) (lf 12416458889)) (node (lf 11806492703664705601592) (lf 136347495596072) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990851) (lf 882810539720867852) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 9002857859474782650376) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 1080981571400237142) (lf 120953527566424) (lf 1564833)) (node (lf 129207314784459) (lf 117661569302606) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772246187) (lf 105014501244966) (lf 15772246187) (lf 15772246187)) (node (lf 3277107) (lf 6936741465019331723284) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155659) (lf 3293509) (lf 846758099712180244) (lf 155659)) (node (lf 12953329821) (lf 6862891436130552741904) (lf 12953329821) (lf 12953329821)) (node (lf 120960037978252) (lf 138553095848026) (lf 120960037978252) (lf 120960037978252)) (node (lf 16040943791) (lf 1004423674591936554) (lf 16040943791) (lf 16040943791))) (node (node (lf 1138699) (lf 3228009) (lf 945847187119161382) (lf 1138699)) (node (lf 11142328850567594819598) (lf 1080943082922999824) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762974726248130400518164) (lf 123158993305684) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2039929) (lf 909835982755938374) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 13087506460) (lf 846777890921480248) (lf 5570207763)) (node (lf 1531963) (lf 8265123215508996046876) (lf 1531963) (lf 1531963)) (node (lf 139103322218653) (lf 9298240000213807661152) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345000124) (lf 5460866824533992112136) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8043618171440365453450) (lf 1008913531397734458) (lf 9003002003250161090620) (lf 8043618171440365453450)) (node (lf 1459221259480481796) (lf 112161863663662) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047274535) (lf 860278798225293332) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 666609717912698892) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3211601) (lf 909808494495481876) (lf 1597587)) (node (lf 30239724216359) (lf 1008885487810969616) (lf 30239724216359) (lf 30239724216359)) (node (lf 7584096273) (lf 9150593966940080570422) (lf 7584096273) (lf 7584096273)) (node (lf 7852679219) (lf 1099000916571226162) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887580933094851559428) (lf 3342709) (lf 828755795830571050) (lf 9887580933094851559428)) (node (lf 1974417) (lf 85767544438812) (lf 1974417) (lf 1974417)) (node (lf 53332287348821) (lf 963883575726997582) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456441) (lf 990902975072010314) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46731190509573) (lf 1134996726765027356) (lf 909828285704781880) (lf 46731190509573)) (node (lf 9224227823600260169882) (lf 15033172008) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 860290892048072712) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 8117315064743311228936) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230797) (lf 13691543636) (lf 1098986069003272260) (lf 121506572230797)) (node (lf 15503843527) (lf 136351656640566) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 945837291984273428) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391773) (lf 8117396131735627300876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 7231889380094826070054) (lf 10000375941)) (node (lf 2751782921) (lf 136349106503696) (lf 2751782921) (lf 2751782921)) (node (lf 102158438020456222074355730) (lf 112163071623232) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867093) (lf 1004411581171810364) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112710479093893) (lf 3383707) (lf 8560199070791429079082) (lf 112710479093893)) (node (lf 1089971177395601554) (lf 138548935098396) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003542139083) (lf 9150593980134220103758) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255266907) (lf 122609640243282) (lf 8255266907) (lf 8255266907))) (node (node (lf 1761431) (lf 13087752250) (lf 9003002001051137835064) (lf 1761431)) (node (lf 1135012671898730652) (lf 123158993305640) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 942147) (lf 105012488142856) (lf 942147) (lf 942147)) (node (lf 8658067569) (lf 8117396129536604045320) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615890572) (lf 117660831105108) (lf 1098989367538155594) (lf 8117414157133615890572)) (node (lf 1663051) (lf 131954281152576) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 860285396503117862) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 1044912086612508684) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355901063) (lf 3342685) (lf 8560118003799113007142) (lf 13355901063)) (node (lf 15772016811) (lf 9298023783451228373008) (lf 15772016811) (lf 15772016811)) (node (lf 51132995624981) (lf 1135012667535818816) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147495) (lf 107764958036036) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706439) (lf 864780748316999696) (lf 882803389405626418) (lf 13892706439)) (node (lf 135801968418983) (lf 1135019266753396764) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 1135030259721961556) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 134155384815704) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101165137297544) (lf 16912769148) (lf 909830484728037436) (lf 101165137297544)) (node (lf 12953559225) (lf 1117010363385823272) (lf 12953559225) (lf 12953559225)) (node (lf 7315726437) (lf 1004411577950584844) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 990866690986934280) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564827) (lf 1008926174237950042) (lf 134148204101720) (lf 1564827)) (node (lf 120410416439435) (lf 136353267253326) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 1044940128051331110) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522871) (lf 7231925398996240449556) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 9002857866071852417044) (lf 1138821)) (node (lf 1843361) (lf 702640712344371216) (lf 1843361) (lf 1843361)) (node (lf 100949364644899552838074382) (lf 136355548954736) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855513644349823500462) (lf 122606955888682) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722763) (lf 3195245) (lf 1098969576328855590) (lf 9597722763)) (node (lf 11745419407) (lf 8855401004873196158992) (lf 11745419407) (lf 11745419407)) (node (lf 65426915254343) (lf 1008923977966157910) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528306077753) (lf 122608834773062) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570453523) (lf 112161126055964) (lf 9002857885863061717048) (lf 5570453523)) (node (lf 67623924883483) (lf 9150593952646429409308) (lf 67623924883483) (lf 67623924883483)) (node (lf 1135030266232520860) (lf 12818571352) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056891) (lf 8117197971152999383048) (lf 1056891) (lf 1056891))) (node (node (lf 33537050976269) (lf 112163072270400) (lf 9002902928456405270596) (lf 33537050976269)) (node (lf 13758931077) (lf 981880382318870574) (lf 13758931077) (lf 13758931077)) (node (lf 108203214782563847118569510) (lf 860285395295158292) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260685) (lf 7453232280287582666764) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 8560235087493820203028) (lf 1409359877)) (node (lf 30239724199943) (lf 95667175669776) (lf 30239724199943) (lf 30239724199943)) (node (lf 184725470445584) (lf 8043645209526441345082) (lf 184725470445584) (lf 184725470445584)) (node (lf 16846332147) (lf 1004411580903374904) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206980094371930116) (lf 3449251) (lf 846770194340085802) (lf 1206980094371930116)) (node (lf 63225878470707) (lf 783712102706954268) (lf 63225878470707) (lf 63225878470707)) (node (lf 12691900407449987498068) (lf 1117005965339295822) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 141303956185273) (lf 111057922941002) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182981046450943836164) (lf 105564055535656) (lf 9002920936257845018680) (lf 10182981046450943836164)) (node (lf 68723570860061) (lf 112162400288808) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095537184) (lf 1004411577682149384) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 6789167505832317108232) (lf 2056431) (lf 2056431))) (node (node (lf 121506840682645) (lf 123158993854560) (lf 1098986069003436100) (lf 121506840682645)) (node (lf 127007486173319) (lf 12482936890) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807751488355205487820840) (lf 122605479329812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3490079) (lf 846753701665669132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3277145) (lf 7231925408891845099558) (lf 1105927)) (node (lf 3825541129) (lf 9150404794865009737744) (lf 3825541129) (lf 3825541129)) (node (lf 133605361344659) (lf 1117004870659801152) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724918087124272316500) (lf 1044938474623066172) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1171471) (lf 3506559) (lf 1044928579286925354) (lf 1171471)) (node (lf 31339772796967) (lf 918839887569354780) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 9298276019115222040654) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 120959097602136) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 1671363) (lf 7305793462074738245692) (lf 14429642887)) (node (lf 516151) (lf 113255335444520) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1098953083654496264) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 7231970428395444469768) (lf 8658034785) (lf 8658034785))) (node (node (lf 221207) (lf 131952334995540) (lf 1044950569250914386) (lf 221207)) (node (lf 12175328519692063694914) (lf 1671252) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742763) (lf 860290894061338662) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 6936723450620822208532) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541129293831) (lf 3440993) (lf 7453331373773036159014) (lf 22541129293831)) (node (lf 102816082649227) (lf 1008918476381487120) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076869) (lf 9150593972437638709312) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986798647) (lf 990899676537126980) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973581) (lf 89619862028304) (lf 8560199075189475590194) (lf 1140973581)) (node (lf 9076653869361651826838) (lf 8855364982673246896156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 8265123247394833252438) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672121417788) (lf 122610311331932) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 864791194952532022) (lf 9002920938456868274236) (lf 3959660571)) (node (lf 9445602264933595545760) (lf 1135030259721961512) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852630117) (lf 1004418175020449804) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 8560280116893024223240) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 1080987066810892384) (lf 1826967) (lf 1826967)) (node (lf 8634004080183119200394) (lf 15033172052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639378441399517284) (lf 122606687453222) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3350935) (lf 7305739396888977145876) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 882786896731209748) (lf 1138823)) (node (lf 1400995) (lf 9297861653864642740240) (lf 1400995) (lf 1400995)) (node (lf 1071978770998051014) (lf 7600923349557583544374) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194665) (lf 882810542271004722) (lf 7584194665) (lf 7584194665))) (node (node (lf 11476787339) (lf 3342701) (lf 9003056034351061729318) (lf 11476787339)) (node (lf 131403384971431) (lf 9298140877041540218896) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215052822) (lf 1008926176989413466) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943320) (lf 1044957722384859206) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161191059) (lf 963859940924637212) (lf 8560172056890246201400) (lf 14161191059)) (node (lf 138001394393267) (lf 95663149137960) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826911) (lf 630578720997998600) (lf 1826911) (lf 1826911)) (node (lf 1007735) (lf 7231790284410349322248) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 963875884313002048) (lf 9002920942854914785348) (lf 85835946946058649289785356)) (node (lf 56630687948871) (lf 1135002771931168814) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257831) (lf 860290892853379092) (lf 15638257831) (lf 15638257831)) (node (lf 3408145) (lf 6936741460621285212172) (lf 3408145) (lf 3408145)))) (node (node (node (lf 106501) (lf 3277139) (lf 1044916484390453268) (lf 106501)) (node (lf 100617059360903) (lf 105562780467216) (lf 100617059360903) (lf 100617059360903)) (node (lf 63228026200147) (lf 1008908577555513402) (lf 63228026200147) (lf 63228026200147)) (node (lf 16577880243) (lf 990896933730746424) (lf 16577880243) (lf 16577880243))) (node (node (lf 112710479093899) (lf 3219847) (lf 9002857878166480322602) (lf 112710479093899)) (node (lf 1378164162030886930) (lf 13691486236) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 51133398278219) (lf 8855401038958056620110) (lf 51133398278219) (lf 51133398278219)) (node (lf 1121531563521933496) (lf 1099000918181838922) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85771907383428) (lf 123158389325864) (lf 945857084065988664) (lf 85771907383428)) (node (lf 139101174472891) (lf 1008908577555300392) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564941984) (lf 1004418174752014344) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 6936777487219280986120) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 113260637093966) (lf 1044943972181147718) (lf 121506572181645)) (node (lf 15637995657) (lf 136351925076026) (lf 15637995657) (lf 15637995657)) (node (lf 13282196226605860028456) (lf 1044957719029415956) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3227941) (lf 8117450174931155845132) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 9002812839971183280166) (lf 4765048839)) (node (lf 1400875) (lf 918839886764048400) (lf 1400875) (lf 1400875)) (node (lf 1089990970752647314) (lf 8043708263219759530048) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 891820484734795844) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3154239495) (lf 10939293736) (lf 828760193877082162) (lf 3154239495)) (node (lf 93696104730989123407855654) (lf 9150449837458353291292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224371956933029609626) (lf 1117010363385823316) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 127550328922200) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416376969) (lf 14362894422) (lf 8117450201319434911804) (lf 12416376969)) (node (lf 1564855) (lf 1117005965339246632) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 860278797688422412) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 846751502642413576) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 138546787287107) (lf 1044950569519480914) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 16107798640) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 1004411579695415334) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 8560036929110215540756) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9740061023700435124228) (lf 3195235) (lf 846767996659007526) (lf 9740061023700435124228)) (node (lf 12684976269) (lf 927820693713305616) (lf 12684976269) (lf 12684976269)) (node (lf 48933972254741) (lf 963883583645859918) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130775) (lf 1044957722250641476) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956877) (lf 963877532305375248) (lf 1098976173398622258) (lf 9731956877)) (node (lf 66524816023607) (lf 981870486714220572) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709890977997) (lf 8855446079352376918102) (lf 123709890977997) (lf 123709890977997)) (node (lf 139105067245757) (lf 1099000919389798492) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361547) (lf 1008913531129298998) (lf 945859283089244220) (lf 10537361547)) (node (lf 680003) (lf 13691633710) (lf 680003) (lf 680003)) (node (lf 958565) (lf 1004423672578670604) (lf 958565) (lf 958565)) (node (lf 3252619) (lf 6789068428839538032652) (lf 3252619) (lf 3252619))) (node (node (lf 2214830097) (lf 1135030262339436640) (lf 2214830097) (lf 2214830097)) (node (lf 112713566560397) (lf 119861129461846) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 1004403883382341674) (lf 7584210991) (lf 7584210991)) (node (lf 3473729) (lf 8117396136133673811988) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p38779 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x155c1c992a108e24a0c89c912f08be175425e83dd012a09fc857477f8f861e1440787bf0efe22642a791450b0a44741bc80470b0645248a3856d0dda0e4c2fb92830baa44ba3bdc05b0101153e2a78f4d00721dea955c61f0be11b0e3dd82288d7f1b0c39686be911b1d8c385477b8a9e3d342b6914704b6089c30f856d0f7a1efc3bd877f111a22642dc928f8a9217ca942d2950f7d4a0e244848308e23ff48a19139023e4a0a93ec25b044d49ae3df877f0f2a1f1a41fc6eb0bed1f1e01a878181f202c22a7d26b2292156c2ab8781004e023c41f854b0a9a18bc86f928f223a451c2a7912f014e02748578fad007e4a143dd87790f8e1f34134927d061e41ac169825105aa4acc11e454f8f02451c9359149107e18b489c854f0a9a023c013856d0ab2155c22f84bd0c3e0f7491785f2a51f0e2494752a590164a4e30f877f113217ca947d26b0b5a162241fc83f228d4a0e2ac855708e24a0a41fd26b0b5a15b42c4883f06fa17541de91270c3e16342f992898aa249fe44a88bd10f920fe3c0856d225e02747d6883f20d649f43e687790f764ab293ec781225e029c85785d7011e007c2ad855304ce0a14123483f8f0202747d6803f014e42bc2eb85ad24d616242b6858f04a2089c3dd877910fa15441bd92b08f0349ac8a4856d0ab615642aa928f254a4474026914700624a247fe8043255649f4835858f25261eec3e087790f0221f445592af228620fc1be85d50aa149f69359149251e156c2ac92a5223a013401892ab25123ff402191470ada15542a9927d24fe091c85782850bae08ac3dd87c10ef21e043e688ab04ce4abc04a9143107f44bc1fe883ea55718b431791390252437a93ed2891ffa010c93591490ada08a43e0878111561efc3bf8899254a44748a3927d255e4aac8a152af8dd6121c32c527da5123ff4021926b229215b411487bb0ef221f43e08781254a44748a3927d215e175c957912f06fa15442c692b0a55f15b42ac8555107f20fc1fc527da51e156c2a9927ca5134a3c2ad855924d64524952911d009a00c4084856d0aaa047486f862f251208943dd87790fc60afc18792af215e09e495a829120d54ad62aa926b22924a3c2ad8559254a44740268031023a437c084862f0ada4a2411287bb0ef21f8c15f830f255e42bc13c82850f8e163c11d92b380be4ac61de9126a55f49ac8a4928f0ab61564952911d009a00c408e90df0c5e04242b69147251208943dd87790fc60af416a811f227221f41bf85530bae15442c7824920d54a26947855b0aa638ec71e825120d6091c14b9288a55b00fc11552ab87fa44bc954c61f254f17542f952a5808e0de49359149254a012c7fe9277101e1e143e1926ea54b011c947926b229215b42ad855900624a8440787850f864a8e023822aa5430de493b83931ffa11c408f9138a53f175c2f9529d8dda151294dc20b02d94a3e032906b0ada09448a3928f04494a661c785f7252f202c94ac8b111314a4e2b68251044d4a3e032906b04a215b494752918dda1962947c7bd0ef622340339127251b1634945c61f0b7149ae9358587223a011c94252898ab61564025803102c2046293fc55b0aa6094493f526b8f861e144078587223a011c1bc856d071d20fe41f848708ea450c2649138907f20fc455926b0cb21bac8a15287807e45242b6822b06f215b42ac85570f761f0c3bc8785103e203c1c99277090611c47fe91432272047c22f84bd099244bc04985d507b94a162b6822aa50744e4264845ea503207c45e8806a4ff41ac93ec291048d49ee0208581044d49e60b0815b03f949de2be804509120e4a93ac5670aae49ce201839aa4e3190c37182d0a4df15fc115526d8d160564254526b897a132489c837f0c5a043c2265269826e499e3e087a591421e92932c81f117a1e4a931c6ab0d621d22930c199016d497e36b84dca4af14a42a045f9870a495a2fac59f05d601b412445458bf215142fa525d82c6496e0ae81fca4b317542fb52578bce029c1fb52558a9216e208cc11b023207f2211c615084548162978615084d1c560d481b3017a07f408c92048e271c4c3958714a40b087406a8031035206cc902521584424852919c007000648ca929c62f057949462978422a49f48840fe47c98f92206e438881aa45b48b43e6524d917a207a925c3810735204e3bc8812a4570e049155249917a1f32923c027027d491640a8820a487000c920c5d704cd48fe0a781fca47b175c2ea90c2a4771e0441f5239800e000491bc58d075148d63bd888c8fcf1e043f348158ef62052919c5d507b548c61ed87d3904e1f4a917c81f245b22f444a522b8b0e0e6a914c11d027d209e3c288268fcb22f43e347cf8fca22c43e75227823e04fa912c15302ae00c2911c15502a200c2910c14b029200c290fc6d70306137290ec0710491486e29583e108450dae1a9836aa433027c14982788cd3047416746638cd2155c331521795222a342598a88a42b047431d82cea427078c0f581caa423082c0a68170a41f05fc0c183f8a41b1ccc39881ad036e07f2905c1e503da072a904c7330e5609c419652078e661cac0c0832aa40b01b40fe5203a40612d42588cf6a407341c2578cfaa3f301448fc5201809e04fa8ffc46508ee40d28fec37908fe0e328fdc039008600fc78751f987fe0e6a8fbc20906d1) (ReplayFast.packedGroup 6 0x4d861c39360a5cf16a497353bb8ebe4ada996c5dd26594c6e076931aa5c30e1497052e3870a4b8a978c64525e14b061c292c0a4ef0de493b53b98af64ab2938c22124e14b361c292cc903f0dec40f527580a249d290fc509243d0a8e1b082a2884f14bc21351f9870a47e226cc52b09b10fee1c283fa87eb0e141fa43f3870a0fca334c2210cd110862978420883f14bc20f44258a5e1092179c35f05e50bde1af82f685f30d7c17c4459870e1162197c35d065d0ca61ae8328864f0d741934249843a0922122c21d0489092e10e824aa433087c90c42cb84420b2a167c221059d11861c3846088b70e1c22d4243843a090a256c52d095912ae29684aa895314b425442f186be0bc217ac35f05e90b4e11082d2859b088416642d184420b4213cc21f04f10ee61c183b887ef0e141fb43f9870a0fe222fc38708bd129629684a4894f14b4253437786b60dda9dbc6092435138629584e089bb14ac26e44db8a56136a26fc52b09bd483e1c2920e8a7714a429d45398a5214e229fc5290a7d4e761c1939ca7330c249cc535b870e4d6a936c52d24d94a1e11092868beb08742fa53b580a648aa123c5a9048d4ece8418fe3212e11fc84453b1808a0e429d7c10f26394eb62c185cf2757157c330484f90f6213a3f6c8b70fd94ea63718c0ca74f09ac19353a583020712456c16507991e9e32b8391101e22b209cc8710f4e04e29d1c06927364b3a9d0c21702e14e7e032807107910a863a482a103f94e7603885a907714e6e07680e900610e461bc8390804b158401292cea7330d7c340814d05e94e5e290875f0a6d48260c49208a72b4e143145391a722119c240847d20394e4e199938ea7234e4423a8471203d4e468198489234111761c3845ca1074e4484184891fb94e46240847d1fb14e3e279936ca71b053c9ba538b84020ccc0bb81a283a31d5c29293890876217442f88cf118a21cc425931903a212723d9c8050f654db6104936ca71305ec368843b09894e1e36c832896db12d42588b6ca70b181c302856aa7070d7c0a682f0a6ff05f40184f2390ee22d645b88b49e2f148410184f30a6d3c3e9bf8f17033606747874f179e46065c78b53818b3e173a9bfcf1d1e2a06647b0537da04e46bc23491a6a6f71cb439a870aa63b0de40228135263a0e4222ec64508b94de60bf80bd03894dde3b1870ca6eb14b434383b309554dce296921d26ba1a1c25553719b963b542398e8ca6df085c0b6445d825211729b6c5210ebe14dc95d836aa6d705e421d84c2a6d30e142f3856aa6cf0a0c14882450486157400f82788a7b14a410b87650a7949ce028927286570d74195536583c207ac0b4536388be11640a984aa8fab1fdc3ea439b87fa0e6a9b0c11f08bd4d7e9ac935d80ca09229adc52b0a5a11629acc5a70b461d229abc20b02d14d4e1c3811f08b945ee9a9917aa6ab1b64195517ba2f611a48c1535388f611bc0cd9178a5631d8c95853518ece0dda9a7c38708b91e3e438878ea69b084c0b8534b829a0bda8cfd1970826467a9a4c21d0b3e09129a3c0d9051d0cb61ae832ca68b0d7436c832ca68706040e5519d8bae17748ce53418c26183c2b5438d86f20e3299fc09104d14cf62b98390a677175c048930b04d24ce69248792a66f1cd439586c0a66b1d3c37a5333829e12a2918c37d0bba48c4996533180820e4a997c1e103d605aa996c09504d10e4e2bc8392901f21c4407532b83c207ac0b85329821e010c23a926f264f499c09a532590e21e9a991c55f0aae1b4c2e793218c4e18943a4531f8e12198a98ec8110f531fdc3d4521d8b52487298dc73b0e6e09041515319896a14da98bc35b0ee6086c1bb53158ee614fa989c7670e214c462ff835901b20a3238ac0d3018e02f438a806900614c3e1bc8579071d4c362bb803904554c2e04887c6913315dc37685f68f9b15ec44a8899117a22c43e687bf2613490c11553078af6175c04892ad04ce4c1692487baa60718bc240810d026a0af43f187a2a6034b4c3b08748a5ff0e0c297852d077115063b98540a5fb1abc35b8748a5f70a8c05080f107ed4be604a82668fc722f43f145418a52086c2a052f784264bd60738106a5e7095c127906282e715fc2bd91b682df05bc0f18172a5e304a423042e186ae0b82977c03b071e01f4976c77910114ade1a992b6a5d700ec1c752e9870601ac07883b8848f08740388299048d4b9e172921ca5cb00c491182c705e94b8e04e83f4a5c3060c0bf83f4a5bf10bc2148a70a5bb0d4c3ad92b925864b6e3fc87d7919e1f5a96cc1e703f2041a96bc8750f5f23143d752d5829e05c2969c6d50da615aa968c5df0c2d4b3e10e8246a59b02741fb521d843a4872965c5e307ee0fcc01486db0ad54b262c186b50b9d4b1e36b85090e214b160bc84c6a58717fc117828e884714bc0788422a58302741fc52bf8a124af61a68712a577200443cc87b10f14ae61ab82fd256f08241b652b5809e046401852b386ba1b84958c6050e914a86295835d0dc61d22943c64502520b3a0e7c6350ad619f433241cd839a07840e7527f8aa249fc2fb52838aea08a240fc59500be0eaa3c5c24f0f0b089c03f877f8f7a1de645f878a8a9f15b42a791450b0a4474023822b0a9e45142c191490f861e14407877f221e1eec3bc881f0b0a44748a392871f5a0de4023856d0ab2)) (q (ReplayFast.packedGroup 6 0x80c198942917a24f9c9b688010f421fdc3d881a726c602ac1a18bbf02ee4e2ca1a870b081e102c1e083e30cca35140e79322a86b14146068bfb0da211a4262534b9836500c609934b06e2500c6099425149e10ac5f7860917c20cc4a148bd104124f9c3fd88ab10021fdca1a8c1b0ea24db4a1f841f01a650dc1de8408a87f0f3c1f08c0d0d8e130437a846717f550de198942917a2500c6099425149e10ac5f78be104124f9c40087f70ff250d460d83710682034c1548bbf170e1b2406c943708160f3c1f08c0d287b05ec263543784120d4c29081bb0a0e50dc606814102f61e1aa1dc96d12d60e5ca1cc13b006150de0e0816aa86b500c609942917a2082460d837106622b3427a936d27ce20043fb82af149e10aca19cbe117de1824a18841f26fb0eb49be5431879e0f8498c8c0c834f01d407c81a5034e05e40968c0d276e50be0f281f302d550b62cf942b80ca4b3aa14c2ad06e1509e3058628a84b0abc1b854238b3e4b3aa10c75306d5504e27184ff181a2fec0bc86c7098a068c23a86f4a6c74d8c07e540386e24fc63b793c486e30dc4a0993f128060d343ba540d8306137aa01d41318262f849f8872f182e0dc43ba870706622b345e893ef10021ec43fb842f0852293c5f7940d01ce49441f0940286e30dc49f8541397c2504ca0fc50d283b084429d541b83da041aa09cc1727e21dcc3b28c1b17c21cbc1989412a833085c29d5413959a2f4410093ef10021fdc3d887fb1156504ca0d8a4f085a2fbc29d81e528324942a0dcacd17a208049f788010fee1ec43fd88ab2826086610c853aa8330f3c1f08c0d282f05e427794158d8e131aa09c4e309fe30345fd81790d8e13140d18475266950365668bd1066250349b6541187c2137aa07c08d25ed50361a180cb177e102c0bb938b079e0f845fd8c0d08d2130aa05c50b0a7150262bd9407a772501694285f6a80713a4606540187ca02a29ffc07527fb0e741e253fb875a10829f8cc1717c24fc49f98c1327eb10a45f7821327e94fe61d6842527ef1cf425553f58196023497a53f38432495a9f8ca4f085e4f1460953ef84024fb63ae836aa7d71d249f4c6350cc9143e28793dca7cf1d7c1b552d7a5ae06929f2c16f029a0c329f1c281081d4f862798bfaa7bf032c20753dd842214fa9edc2af149d4f660bc86c727af10ec26253d5855e305a9e9c4f717f54f46301828ea79f167c9ae523ba47620329e6c6c709894f2e60683cf116d4f260f98170a78f22ac43a53c5842e495a9e1c21124ad4e9e207840907c2145a9bed37d18094e8e0c18c0c80c7018403181fc8f071e0c3da538998260aac9b5d36b149d4df62578bfaa6e7077c442536b855a10bc60b53678c1210929b1c1d903494d7e2be87a6a69713c45fd53478c1218a299ec3ad09554c6636388b6a62b1d4427a8536a5f704a432282d0a5f30054010813ea5df1bd42bb86f68e2b013c38a42a186c20a82975c38726c54b9610e9366a5970d7c972529986f24a620e8c67103a14b161af934aa57308749af52b186f24bba957c38525f51e2e01c878aa4c308749d15237843a4dca918d39126f947f6291936aa3ef1d5c98c48d9807a498246bc577255d20fe2bb883e91ab0d749d348d38a464e22468c03b2679233e36a92b0919b0254918439b870a0e6a462c359268d230e294931487270de41c948bf86f24baa45ec5dd25f122de29192c491630dec91b48a5808649ba43dc75f257121c61c292ca86db0d4c1b6428d86b20a321efc37d07bd0e961bd83a487570dec1d542e386ae0b8a147c359051d0f6e1be83da85bf0d5c16f486586a647da1b4c35306d10d9e1a9836686cb0d4c1b2438f86f20e3a402c04523f90e2e1bc838a88970dfc22543a786f60e9a1d4c37b0751111e1bf8446889f0dfc227444986fe1122261c5230985131e29184c68983148c26047ab900a1eaa401c80510051fbe40287ee8fc320143f041df90f6077a423c87b108d1ec643d87b0905721ec41547f790f621923d0c87b0f41004e3fb80128f8b1fdc3e2479b8fee1e6a3c8c7f70f211fae3fb87ea8f0721c43c1486d90e221b242cc87110b120d643888348f3321c43cc48a3914a228a3eec8a50fb9165e45b8596908b22dc422484d916e2132455c8c51185217e462885e9087231442147f3918a1fca440c8cf11011e1e467878690bb233c42e4849919e21223f8c8cf0fe1228645088aa90d7228443548579142215a3fac8a10fe921a64588868906322c441848239162208a3cac8b10f29214e45f8852905f22fc41747b9917a1ee23bbc8bd0eed20e645e88388e532354394488991b21ca2443c8d10e51221646b87289107234c3944881919a1ca22cbc8890b2d1546441855090ff22042a8487d90fe15423dcc87d0aa11ede44385508f6b22142a841df8f6e077a3d5c7b903bd1e1e3da81de828f1eac0a340138f0e004a3c1c78300251df63be80128eef1ddc00953c1881e0fe29dfc57704554ef6029924a86330d5418c431b86aa0c6a262c5230989126e292849a893b149424e44a18a4a128224fc525093d105e293841687b30df41ec43dd86fa0f721ebc37d07ad11361bf844c8a6f148429b51ff88fe47fa9cbc209272d4e1e1ae9386a4bf14ac92f535186b64d429aec21d26b949ce1c09272a66714b49995369843e4da29aac35d26a9) (q (ReplayFast.packedGroup 6 0x1bde36386f6a4e30b44938864509b94f1e32184dca753054417853a381a60d049a1538985e21a14168537f81a607129bec11d05954dae0ac84aaa49f053c2554c1b8a6e4f1c37a47ef8fde222260bc387070a136a170c67905c1304e1f4818b09bd2f861f08be0981b051433c9372980b0b4417a4bef830e07f25f0c72b0e5e2f4626f8bbf83da49425d7c37103492b360a7933c949f07b426f496da46a21f24b5c79b1021069e91a880881772ebc9ed80bb034e306c105896a834f02ec5668baf180a304c0d38c0c92d702ec5668be1034e2efc5d7896b066a0ab45e8496b949e02ec1068acd034e25b44b58be10192021e0e6920b0396021c0834a4f81762b345d78c051826069c5278bef183630363b193eb0e761c425f7ca4f01762fbc0f2820f181a2f425f7c0bb159a2ebc6028c13149e10ac5f78be1034e25b44b58c17019e02fc9278bd126d6303605d8acd175e3014609820727ce1fec45588010fee21e43a8842b17de18245f093b724a23034273943f272d493e05d8acd175e30146098a4f17c2305c05f80cf08562fbc30481a712da25ac1ad9221249e4dae0f680ef28720722927c52f084a07f41d8937e982f2ebc05d8acd180a304c2158bef0c12069c4b6896b039a482c0e593a31f7210940be817f01f20ec4018804b1ec13016108944c977f2efc0699342975f305c5d78a4f180a2fbc05d820d159a069c4b6896b17c2032497a81cd0396021e025808728e9301605d820d159a10a429d8c12975f2b3405d842f283a304a566cbe1017614346098acd27ea4f52566cacd0176144460d850d1826069c4b6896b149e10bc2158c1717de14bc3048baf17a20cd45df8181180a18a42e185c91ca615ac72ac6e104e60cb2729c35d28c530162868c130a22306c5e88335177e034c2158bef034e481c904820b17a20cd45df818106ba14bc0d3896d12d6071408e813d244200c407781fc97f7012c0318030975f02ec286936b18252b3605d850d1826144460d87510a0e30343638bfb09c6069c5668bd104124db41b584af10021fec60287f7115614b40a7820b0dea119c26284c102ea05ec1e78bbf06ba07f45d78a4f0192038c07281c5287610225d7c42f0856305c5f7860916670eb420f4acd817614349c44219a312403c244915c81772ccc5d780bb0432304a05dc0bb17c103167b0824f20f502ee59980cb0176306ca4c8bd1175e2b340d38e5306662efc36c87110ec6031460b4e538176306c5d78acd29322f4410081a727ce20043fb80c5182e1d8c388840b28a21b1436b93ca818b10a49d48bee81772f84566949917a208040d38baf067213d47298e550ebe2ccc4b6896b26fa02ac08280ff018a02eca3f8175249d4df659993a917de10a49ea4bafa6fa2f845d78b330a16304c2148bef01964ea6a078b32975f2f84566949917a2080460d942110021fdc19c84e316665244609936d175e4df660b82af16652ebe271842917de039ca18937d08412cce9d48b33149e069c5d78c170ec6522a5d7c42f0a7a304a5c3c6d728212cce9d48a4f29322f845e8850b182610bc2158c1717de1d8c30493eb0c520d841af85c3170e2ebc186824516660bf41178dd2a753306c5f08a4f282650cc60993a9182e4f4e3b78538a753504c566949917a20804a1088010f621fdc2168bef294202ac9e98339040250c40d2945302f2510c9d48bbea9432b349e9842d17de504c566949917a20804a1088010fee50c42055413a866304c566949917a20804a1087fb115620043d887f70ea60ce4a098be0a8672b34a4c8bd10402508440087f710f210bc21584f5272e50cc60b549f87621082a4ec24f20fd52661559499149d4fae0d3896d12d610ac5f7852f0c1218a42e185c925a64fac3865499a9320ab460b549ba69248741e55499885e15046095497829a05b2a4ac7652789524e2aa85650cc951e61389478a92350843a988010ff61fdc3d888ab2825523e4268876a91b0ec4212548b8e221c4c39b86d30c5252262c18664a90f142c29f548590be21d2a41c2110a1a5132a40c555258151fe1b581a528fb1ec4400540b8eca502aa3dc6190561143e3b2850e847f08fca3cc2c3006151de1359344a89f05dca27547582fa05fc018544f866e513aa21c17502f2510aa39c183039551c631c9352a8df06049a2546d8e5a1cd4388546b8f36227aa34c0d32686072c388817f0daa519e13c8282a8cb1a0c3a454638dba0caca30c63f0e91517e301828ca8bb16eca2dd2350f7951662f28278a8af1b8419653a3834e138c27393a3039551563dd822aa8a705dc19981a4a8430ce4a105363866e4d8aa28c1a709c613a438886d71819513e364831aa89b1dbc29f523f8a5a48faa25c75328930dac37b944791561feaa22c13d2871510e26f8c0ca8831e6c3db543783065042a1ad235112d50a63e28810a84b09bc2f45403a4460bda061c6e309c102e606180b900614f8628e84de893f19e40a2849ea6c71b240bb835509ea1d44101852110e621d43f887af11560c6c18c81a3034a1bdc37a92ef0122175c317810d0be6225492487e30f72099c15e86770c0222029a5c14d05e94c8e02780d49a8b1b740c282c9065d0dc63d988ca834f4d2c1a68acd2806304ca128a4f27c225b4a018c1306e24d2c5f0876308562fbc30486290b8625ac2e492d30a5e) (ReplayFast.packedGroup 6 0x352435a830caadf1d1c127804729ae08ac08195751a7534c6ab694d70e8e359c7348da3008655bcab995750452093c698557588ea043c9935573856654ca698c1031a6101ee02c807aaadf3a04ab782811c9555be02194d71cd20d741af822b0f761f0c3e087bf24924c94450929525223a2431d82d30032009cab781910336035473a84011cc655c413e8e00aae3175c2fb8337265955be0878130a52311d43169290aadb0d741af937caa5b0d741b0952caad355a4023874704a255aea7c9282aad3535c734837f0e8e163c128835d06be0d84165937d059a009c6d1862b0aca010c13c92831c021eec3dc85d71d0154f61b0835b0561546625f83dca50b4a142f954fb80b654f23a3d4fb0e8e1d1439995190c520d841ad9560aacf02d42779258aacb02542ee956388260f6aab0c0cb056149ae048926aaabf1e643e347cf86221f3a922c4132466491491c555baab62272aaec56f0b1a187c2dc94350be5556e3cc950caab349141ed47478e8e5464a6187450e66555e1b0835b25b218a4158555586c20d6c96c82b0aaa718e49a75551821e04d2a87c5d52a1d553e3759298aa0f1bc4a83554d86223802a7dc7472a1653eaaa5c56504f15526087835d06be535c169863b1da1551e04880931c02548c73152ed80760e44976807eaa8b206c3da554380760e3c40895418f220202a87c6190be553eea8794fb2a7f15d42c08e7aa9f7543ca7d8746aa7b104c1d4553b8f8a0892a9cc4c908b154de1af835b061950a60239428aa6b0d741af8361059a0b2c2af8021049554ce1ae835f1d1237e470f5531902254be3e293b8aa5b026c13c550d812202c2a7dd50d29f6530c698552b900e0e3aa14d429071d54a63e1880f261d543603a950d078d549e3e28226aa4b00e4113805b0f861e3c040552386ba0d84a90c5e7014e09e2a87c74706be0d84a8785530489547e01c9282aa3b516c2dc551b8bae1ee2a8cd50b0e8d545e20980932a2b17741ed55138032492aa88c7770d85543ea878746a8bb15d4a2e92829b1f04346c7550f86be0d849258015048554361af83610b5201c4125550b86be0d849a455098b9a1ae277dced71df61a6471f55078af608ac9429258aa0b007c06a550387225406a658810a9ff1eec3e187bf249a1e6494a83db016210b42f954fd8b0253ee023822b29f31f0c407838ea9ef51f40d154f58b0a4ef2a79c7c329e31e6405a54ef8b1a0e92a76c4c9258153ae07c807ea9d302542ee83dca9cf0ccc19c8c40a9cb066458054e38d2a120432b54e18c3e17caa6fc58724e553761e0816aa9b718e432f54d9808604d2a6bc35d06be5356094864505a5534e2c280512495534694a85f0a993375c05847cf8006001413487cf057d5316264851aa8f70cdc2fb533f8fc222226fcc63b059937d61998bc09bdf51ac05a4deb812202d26f3c6e70ccd378e1888ddb8bae4cfa6ebc7950f7d373e0df920095772af455d8335159d373634a80ba9b1f04d493392829abf010c693c13524ce08a2596c633022e112a3a3c35f0e8e0d845bc835d17462cb46938dd7050209ec6af8df51b9a00fc9dc826304c21f0c3df8799252a0d741ad85f7016a1b9c0c8834e9a4f0d7c1ad8ba506ba2e8c39d873306620cd41998bb115721c442888ba6965b15ec6fa4747a9922cb46f38d2702ca363c3a38dcf0aea15fca6247478e8e1d0423f847b08d212046ed8deb1bc637e42c3804d0c72492c33383bd0a0a4baa6e7cb2d1a4e05946c78dcf1ba7010c09a87a50f8208aa6e7c35d06be042408682cb1b9d349e6f3835f165a532434781f506ba079c693816b00724df46e78dd31bde1ad46fc857f0c5e51eca67c657115e532e3e2822aa8f70d841ad847d08f2376c6f5858524e64b642e682b09ba700e41ad94c90d1e0d842ba825b25061f0c3de878f246a02142df80f528f52cb66e981f50e66079c3a0835b165a0bf412c82571bde349c6f39257179a2f1c25794cb17912cb6a6481f50e66079c3a086c102e22cb492b8b2ea99b18e49b04b2d9bce07d43a08b2b095e2cb4a65c3bf095553261af835b01760c346e982ff06022c92a63c7330e821ae2a62cdef0d6a37e2a61c35f06c253060328242a6ff07940f6937ea97f011ca5ec38b285350a411354bb88aa12b2a30c64328c152e60218222a96f1cb425554b5a8720feaa59c14f02d552c60508097081152be04094ad8efe08a2a55c05900760204976838ca953063437184dc98371d4460d54a78ed61af2a52c0e301ca00c29eec76b27b9521e3b29486a94705dc364831891870d0c9a2421b8436230aa50c68905f1526633c814505c5524627a81a4a91b13d45b452b58136087c95a548b89de13b46775477840605e427492d7a5ae14daa37d46f22a21a648fa546f8d2a1a748aa5463833606747c5545382b212b2a28c6710d4551360be81c4a887049c09181fca87f0d740c081fca87b03bc304948ca87706041964cd3996e10ac5484aa588563192542ca851a1a2a942158cd2950b2a14217842d199d2a165508429150950e630a80f108495006075940085c3051417054338fe61feaa18d2db0519504e1a2946ea7cf08249f354118da250f29f5d3eb14f54fd60c09354a7d7329c2178caaa7b718ec33253d5840a4c443ae87d70ff20db29e5c18128ed4f1e9e3818705954f1e94393c70599)))) (q (q (ReplayFast.packedGroup 6 0x2d4779879b0f32227c3e185f7107e089c3738f070cc657540b28ee11a9a124cade55d58e621cfc36055c99e06573c70995c92ba71e64ae8c7c32771573e295852f2b9b029c2f383faab9300fc781950d2b9239fcae680f91a995736ad68ee109260ef474f55c986fe14a429595cd08d611c4ae48ef2ab9b54c499855cb823a56d631d82d09cb33964781527787fa56d272cce59007a043c096837f2b5a07dc0f48ee102d6124c2348e9f02661e941de880d266239fa72cc5290a5606440cc81971de6396493b95c99e0e571e3848516a4ef0664779819108ea571c0cc8ef3032214a4295851503323bcc1fe92771cfd571e294852b2b771b9c28b55b58a5614bc1fa83f3002e155492552778a5a14ac022857d24ee204440687a9114204d432c8109021e18ac2308ecaab6314b42959594a957093ca5555ab89263a7aad4c52d0a5e56a4ad58cbf2b6256d2ad9d5b32b7636faad9d59d2b663b82ad6d5ad2b8b1d0c3988628ab8712e4ae0c853101156fe296852f195e50c62158a88a56f1d7c95b80e10c0650c2adece9f049e4e746f94a758a5a29d4296852f2b7a10ac63f55bd8a5214b464b55b388ca3b2aad6d5ad0a5214b464b95ad2b6614b4297842918fd56ee24484731e0e56e6acd8ecaab6f1e543c655b38a5a3262ad6d5ad0a5a14bc65f852919fe56ccadac42b152d56ce06595b183f607a4ad355ad8a5a14bcad68429085e2a0406595aaab5f0d3438855ad8a5214b42978cbd085a2a5406595a8ab5707ec29681e90a5e10a421795a7150156a60fd85290a5a07a42978cbd19fe10b454a95a7811a041aad2c5290a5a14ac2978cf719f210a465d55a3a88e1bd2a56d4ad01095686232959d1aed567e08f8460ab3b14b42959596ab3718e49ad5599838a1452acbc11f08b556561c392f09ac335bc9ce8d60ab272c1cac8c4e715fd563e371818d065951263a986c728913c8e2ea8d238af2348a351c52109e2193c8fb8f230d4556363b486c0834f069c2dc541b83c2506a11dc05f0475562e2cf947eaa33024ca8c54ff81261754a7f55898f4a1e5aac3c7690d72561639e8628ab074a24a70557d8872138cabe55818d2a12daabfc6d709b155f626c84bf191949a60cb9269045555ee2498e5b191555e634a85b4aaef179c1fc55758ade4a34a2dd45b044d55ce14892ceaadf03e405b5569812602c2aa4c5130a3a54b60c184e0aa2300243e3550380160202a7dc0930baa0f6aa76c58d00b60ea2a5ec58d29f551fe1728248a8a71b6438653278f5204d2768d3272771396e0a784a69bcf1a2ca294d9b8772019c1e64d8984e2062419347d1822e0afc5d4822a8a8f010c188810d04d21f4492487e70f760afc2a3822a9acb160402382269ac718e426493609ab7011c2c09502976f011c1c64b818b024a8a09cc75906d235cc351407b827201ec5c04ba98fc61eea5c0c2811acd01ee09c82811ab6366c03d8d651b12358c0868581008e0de43a3835d06be0d845d48bb717020adc11782290f761f145d14d89821a366c6c44d9fa8421e1c3fc4d898e8e0d741af836117522edc6c48b809b3711fc6bc4d97840251fa6c4c2610b02011c1bc822f046e54421c9c11707252df6384834e872718cc22641398272392c023858104561f0c4078e5b0726367c23f8e50827301ec0f381ef0272359c6b28d5b038a011c2c0822b0f761f0c3e2932516f92e8e3a3835d06c2365a5bec10d06f22ae45d18d8906222df46b14d898e8e0d746c44b7d8e8e0d741b0835b056e0ccc5be8d97847208dc3db87770ba2023c13c4ba3821a04c209cc07b027201ec70f874706ba0d7c1b0827d174638026c9c00f057d04e61ae8d9b0272365c5db83111b2504e62c0804706ba0d6c5db8bc7066608ac09c87c29b37366c6cb847f1c4d36b62eb85f69b37366c6c9847f1b5937063e19325026136b613e8e0a9b2716040238d932a5a37042e885550aca08ac3df9295113217dc6f38dc69b371d1c1ae835f06c22e8a6b9c80311752e8e1888b7b96f635cc5d14d8986c22dec6b9c22f1645355620094ec8fd70afc3f587b69a771d641b64d318fc60af255cc35d06be0d6c5d18ba506662ae261ac33718691e9e39d87330e1901ee03d85810af63a0203dd56d1a6201ec3d38d891a6255b403d87a71ab6011ca6b95731ae51e9e3d38d3b1a9349dc40887c5114934ee02394d706c20d6c69d839110164a54ab782b104fa3c2430c929f1c3134ee23f84731d81349e00c802701a9348e1c892970be51e9ea6b8dad1a4655bc6e3862d08e2349c34780470f4d349ea9b8d9a9a471d1c12694d71b5a011c11487c3101e0e442328db280f755b403d8d5b01ea1d1c0818d230f1701643c5407b8e8e352412680f51a62011ca6b82290f864c943c7807b1aaa3b446938473020634ea693d4bd0e8e011c1268d26a97b0424aa44ed1a9ae122408195511a7535563a38047049a08a43e1932529ae35cc08784730269352669880472ada55a4a6b8d491aaa35cc6ad95751b1355bc6c44d55808e55e40468d55091252f26aad56f01ea535c3a38ed11aaa11ccabb5575aaea08a2abcd4d71b5a55bc6e3847101ea1d1c0818d232aef01649764d498e8e093c6a48d5b0206348a6a4c04729ae35246b9956f1b1255ceaba88a4aadf0d741af8df89a931d1c127956f02060d7c1ad8d2d1aaa) (q (ReplayFast.packedGroup 6 0x194c6dd81c71b413646296852f0b1e16346c8939d1b5136866e583a30e6214a439f8db70d721a5423c8e4919da13a45824ca18baa3712329c3d11942194c6d08ee12b3a1cc439f852b0d723894a8c84bf08c6339aa8cc5291daa11e42998cec9de734fc1de8e929c4b14ac7778ec508da3892770cca107a2194c6d0959d0a5214b42958ee11dde3b542318ef29dc302ac1d186951d8a11b47704da1ab3a3682a5ecd39077a3a42976c52d0a5e163c2c68de1273a3a42057c191085602ba958c52d0a5e163c2c68f079bba4e74730465399420f441d187310e7e1ae43298e671d1a39cc34a84791c9212fc75ad59d1cd939262958ce68ca71cfc1e887310d7232841d1857300823ad41c888071026392432986970d2a38f478381651a86095402c80f925d93c1e1d18de91d5a0594a5e8d429bd314b42978de9273a3a5a724c3a31dde01042b98eb507223afc40887910e7e1cc435c86530d3a39247838df30abe4ac40b28d5904b61dea958c52d0a5e366c7534f079dde14a4296852b1daa3bce25f8ce30966336275ac48308ee3bba715c52d0a5e37f49ce8ea68ca7194c75f8eef08ee56742958ed51c4b12fc6734df38a5a14acacf4653808215cc39c87310a5214ac2418391101a22846f98ce719da139c274865319ea2c14315862f0c5a1c3c1a28ecb1c4937ce24185730a5a14ac08f84610c56195a650c3d11be6567476383a30e861cc4296852b1dee18a430f8ca1193210ec6484df39dfe0e8cace8ec71d6238ac73c8edb08ce37ca715c0ab0712101a3eac52d0a5e163c2c684459bda4e7474d43d181560e8c3ea8e2b1e0e3ad473c840700820e8c2b9959b1d8e024c1be852d0a5614bc9588c8b191a31f41c88443088a0f4440387770f72015c1d08ef2a56301041d1959b1d8e024c3a187310a5a3bdc958843b0c3e18a464c52b18baa15cc1ee924d2a553ad678380930e724ac4a8c85730082550475a838f10221e6c05a95678a5214ac27684f3193d3ad6acd8eb51d9d5506235957caa33566c05587390a5207a40f8852b1cda12fcabe8c9f09e213cc6518ae7069a072a958c0ab080d3c1eacd8ea91d62399c23580ab0e721cc4294852b081a323464784e709d23254ad78ae29c574ed4055840a9be7024c1be852d0a5e38ac7838df31d353c1e05581fb0a5a07a4295852f273a0ef46f681071a8e016412a95bf006a03e403f8a8b0f1211143bb4e2b815607ec294852d03d2336c2498e9b077a041c7158d469dc312fc0fd852903d214ac2978cb119c614cc209842b1d2e3b845454da1815607ec294852d03d23aa47568eb108c614cc66d84931d220ef40838e2b1a711f56acd80ab03d207c46dd8dab038e36c46e2856f0baa5464414924d0faa1f1444a92590dce1bc46d0827b1b2a376c01f8227061e09646ce834e9e0715d49564d9d86de36721c9c4bf07253ad60208391100e2044405924d0f364a5475a4ef38b164bfc74d4ecb823a0b4275ac0930baa0f74049956691071a7c45a88829d3f56dc03f4e7fa9be14a40f481f10a564ed4acc4e2b81f22a32709c53319b537ce2498413195d36fe20092e29a9b017c2ca83a891af4d6c2ab924a904b1df43c6c82329f50f4e03392fe87473c0c1d18e7f0af21d0c398852d0a5618a43c688d707a62094765959d08b636fc084931c904b3c0c1d18e7f0af256b42228443104a35346f98807071537ce78183a31cfe15e47098eb50baa0df492683db08263a7c03392ff0b161ee2412cf03074639fc2bc8e131d6a17541be852d0a5e00ec45f8807249a0f6c2098e9f273a37cc02c877687a71e3478183a31cfe15e47098eb50a5214bc00483d3196632d42178a7f256202346a6478d874656cc73f43a38f1a20941d18d838e721cc4294852b0806144c28a81c30e190e8e3a187310c520e8c76595ad1b0610ec7098eb503f614a40f4852f1c5632cc6758413085a3a7c7708a8c9c571d0c398862907463b2cad68d830876384c75a81fb03d238ac209842908563a7c5478ee1877a041a715c1fb03d214bc65a842f2b4e29fa6c1c3a31d961e3478388d708ce3b8246bc52f0a5632c42948ce30e861cc431495d6904b0e8c765878d1e0e3c0c7098eb50e721cc42958ef30e1611b425f86eb19d10e8eace8dbf1c263ad4296852b08b64d6c010855f0aae4bfc74f83a308261e347838f031c263ad439c87310a5e53ec6c192731de61c2c24386eb19710e8e295852d08b600849ad855f25fe3a7c2ab801924961e34783959d1b7e0e049788e2b021a18bc78185771c263ad42ea837d2b5a2094413882311421ed446b83a31de6100c6c18093007a1df23c6d5b91dc2161cad681f70a5a07a429784931d3e4e746f983bd1a9a05ac0b8805900a64ed4aa092ff004204fc127878d006a034c6c1478d81021e343ca819101a655bc6c1554180b2384c75a8f030baa0df42af858b0cca0c2490a8e2b0af600e412786332a821edaaebc42919c9575600c845aab9314b4295852f07ea0fcc01395ab8aca1182709c52d0a56384c765852f2b560fec013845aa64f4c9c40855ab9c263b2c2b2935a9c2756b4295852f1c26360c971809d07fe0fec2ae852d0a5e3b846cd95aaab7b14a42958b0719d213a46774e59860a0dda709d5cf01560a0c01f8e591b7e3c0c2bd95cf1c2602442eb95ad0a5a14bcae481910382) (ReplayFast.packedGroup 6 0x163c71b8e2b2b361f546ea8465256138de2c6858f0b5a119c2408e371ba91f562c6858f0b5a566c6ea846908c602bc3ea94df1ac137962c6858f0b5a37a46f280af1ac239146ea8e7f08c6119423387d52562537c7154e7f8b1e16343f585ad04b237a434e873f0e621b045b34e458b5a379471bd59d10f93746711939d1ba137960fb81e9025a05b26eac52d0a5e37949ce8e929a6f4bfc02b80809a5314b42978d37273a34a26e2c6490b1a163c398873f0b5a1ae46e68de88fd714b42978e37273a3752361c7eb0f7200143614d9984b6547a6b0c52d0a5e35826c8c03900b252ba695c25104b634a243fccb109e2332a43ecdc5074615d40578d5d0a5614bc73f8d2b1b9621f46d592e31d7210046d38dbb008e553a43ecd2b074615d40578d5d1cfe36446e58d9906fa21fc94a887d246a187c2da85ef1c8a1bac6d38d831b7534ae73f8d2aa52714ac297809d07f539fe2ea85d71b56573c6ca4d2b9a5602bc6ae83a30e861cc4294852b1cfe369ca6f8dbb1d7236ac25f86290c3e34142998db69d7314ac29783ff25c539fe2ba80471b41391643f87b5252a203c2f7864f07153666296852b0c5a18bc6d895951b31387644585b49c2f15bca8d4dff859e0cba69cceb9097e3b3a695d59b1b6134962778ca189ea338a057c3a31a5602bc6e28ca11a4a56747674ca18a5a14bc2c7858d1941349601f8d391aa6349412d8e251b3b1f0c3c794ea9a7314ac29785751b3a204c01f85291a72089c3e187bd0f32203c91a950d071e16e474283bd1d4610b421783a5198a10ec6594d3984b234e26cec03f0aea1eec1138e2504b2354c69cc1651c892a761728242815f2a7469585d7012202bcae7803f074615d405587430e6253843148895113a227c92487990f8a0a0c133950d044e0a1407a82591b3a0ac254ecd2b015e2a74295852f07e615741fa801f0746175c2ba8d3925261efa69cc5d7007e15d41138e2504b20944a708091112a49241338285259e34a40b28dd4953b34ac2eb803f074615d454e8deb0f36227ca704a9d815e34acae783a301560a0c54e85d7012200fc1d185750e861cc4294852b0c52187ca708895113a227c92487990f8a099ca868227050a03d412c82b106920dbc7208e1d1a1613a46874a9d8bae00fc2ba959d153a0ff469c8da1a54a0e3a69cce6d1d1a4ac41bf862d2b0534ae05795cf0156365414195cf007e385c1d18da11bfe383c69c85750e861cc4314861f1c3a151444f87c5044e389412c8d2a9c3b14a429584ef09ea34126ffc3a30aea573cace8a9d1c12387473f83fd1c0a11c4a5f825904b634ae6958dfe9cff14a429585149a7300fc2ba95cf0a5614bc955803f0aea089c12c8d391bfd368601f85752b9e14ac29781911cfe36846ff8259044e4aae3e187bf0f324a5405a808f07f61744a704e7f832200fc2ba80ab03d207c40e595d12b9e1e644078e7f07fa0e3c7024e7f8a5614bc1fa808f016936860c8803f0aea573c295852f0382383c69c87c30f7e1e6494a80b5011e0fec2e885550aca17dc41f86e70cce387269cc03f1c4a34ae0b28d2a92d7547411345b1882635321e8c96b016902be73f83d1015e368469c85d501260df401f83a30ade5674770822704b2094495585b12a564b940b28e38aa5715bc7159519a5524bb62098895249a53ea972c62d25c916c62ea856f0b1a16c42f9889d101e0e3c95883bd02ca38da972c56f2b054aae71293bf1ab139fe1e880af1b4234e42ea8093007e0e8c2b78e7f1dc314a429587c30f7e1e649554e7f8746368469c85d51dc202ac73f84089dc315bc294852b0a261b9c221889f0bed39fe6d083a30ade00fc113825104b2389454e8d390baa024c1be959d01561d0c39880531cfe161c3148ee125ca064428880b50886199c3c9889f0c5617cc2d887b8a5cb1ce40fb81f10e7e04fc0b2811d1baa0cac17a92e49a7300fc6d093b90746567475480ab0e861cc43e1880f25da34e4a8c8e67077a3a447568629092656a2a8cc56f071d4bb63de923525da15bc12d928aa5574a5405a85f7032256ea781d46b0f8d3b862b785290a5a34e469f80930baa187c9548895113a49343cc94fb07ba55a42158ceb087633fa724c69d1509368601f8da09c4b15d493e4da19b42354c1d1825b0aea089c3e1878f1a4a02026d0c3a302ca3914398873f0d823b9c34e87430e6214a42978629011a2a12692c52d0a5e016c02c8ca19d464e746fb4a9d838214a429595c68ca70b5c6ee44438f8a3c0a21fc2090ebe0db495d9396815f0e8c6d580af087e369c2b98041071e201c926841329f6371221fc37d074636443a187310a5a14ac2978413087e3714314856f0baa187ca7d8cc7197e20849268827072a48d444a87b5196a16d42f7862b0886192c34786e726b6197c81d443f8a5214b42978c7f190636dc2578c7c815f07dc0f48da9015e369c1de816a815f36ac329837d074636442b98041071e203c6e285d5153a1ed4373862b26b636c421f80ae953b202c94a85730baa4aaa057c3d11b560e8c02085730722201c926809307b620443cd838901561d0c39885290a5618a4204861f0a3202bc65246539b52194c6d383bd1a4a02ac1d1874303f61cc40f4852b020e371431480f90c3e2a72329c3a3012615cc020838f100e493465083dc87a302ac0f481f107a2))) (q (ReplayFast.packedGroup 6 0x2bc0cc812d07aa071c3f34cc79b06566c66383d329be3ae43a187310a5a14bc2d6862919ba3b1c7588ef71a53187c2098493197d33763a187310b5a18a4294852f1c0e34e466e8d291d513376296849308c63372703ce070e861cc42d686290a5214ac767861f0a663412703c52d0a56124c2318cd8998f360ca6f8eb92b360f4c295852f0b5a3ab476d8ec5097e5714773861f0826331a6fbc5d10baa4a4c7564b2d89262cb26f9c10d26393796182816c96c32d842598b649bc3566c73646618c7619826ecd593160137463ab94769b8b32d4675842b151d360e1e9839d0b5a0f0a6b0d4df1b0534a6299861f0826333266ec61f19b91f9e2998b008aa30dbc186443d84d6230a1eac3d52b3610f423f84731d8910f61ea959b087a39b42348e7287ab010c2ba843d07a60dec3ea852d0a5614bc6948ddd1d1a11d4736838725e2116c9ad8e210212009c010855f0c5615941fd8e6707aa34d49ae82d5259e0af43f38551052217747024d298aea10f409683d306f61f54296852b0a5e12249b88dfd070e4bc422d935b1c5e042401380210abe18ac2b283fb1d7e34a415e82d504910f562ba837b00b649f43dd88130eee1ee41ea94ec9a531f9c2a885d51e1910f61e9843d0aae4d6c2c38d291b0649dc6e284751ac110f61e9843d24e649dc6e8848108d23714acd8d609ba315d47568d7d2a323b9a6e2c5751aee3aa4a8c8ece9ac33afc6c6952b1e1934a66948eff08ea3b1a694c48708de3b52468c81b0f8510f621e959b11a23bfc2408eda91a3121c23d8eee887b10f4225c47b08de3b1221ecec708d23b6a1e9c5ad089621f41e9959d1ba90f4e2d6844b015e35841e98d29007215d43ea837f087a38ac31688d11b8a1ee43dd927c9b8b17449498de51d212346296852f273a10f4715862d06fe16b422580af1ac215d43ea8df711a21ee44458dd091a317442ea92931bc110f61bf844b087a16b40578d610a5214b4295852f11a225b42c38eb924e657146e2939d1bc237b46f484bf0a66338a6e2c3d31a5200e412d85750a563a8c6e28e91097e187c67248d1889610f41e98d2904b615d43ea852d0a5e234440492351ba24e749458ea29ba30f4c694825b0aea1f549458df692db14b42978f06887b16b443e852d0a5e56746ea8dd1273a10f46ec8e60887b16b40578d6110fa56746ea852f0a5a15d46e8939d1be60dfc1e98d290072096c3ea83891d7237147518e912b8a12fc2ea95a5251610f44b64df39c5611b42388e9b1b0639826e8c5ad10fa56746ea8dd11c56119c6f44dd18b5a21f4ace8dd5015e35846e88ddd1bb311946f44dd18b0e49cc6f684631bd137167308e9b29be49dc6b08e911d46089c04985d51dc134de172830c8fd7499ca6c444b87a604b421bc1e903ee05aa1e9c3d30fd635821e9c43707a6393c2ba8ea304f6381c2eb94e10887110c44f43d38fd635841e9855f0b5a15d422547eb8fd610dc1e9855d0faa4a4c74885751d464aa444f88970f8a48d42dc8d37008608aa3f5c4370c3e3a8a225c0af0896010c0cb84619b8208aa225c52d0a56042408784611ba910de6e2959b0a5e14b49ce87d5077a37746f485ad1ba221f423f8573008a0e44404923510164a5441788071072375408787eb01ea37dc30f94e10b6a10dc2a684b308951fae2d68dd110fa3754087852f0a5a4e741de8ddd1bd211fc2b980450722202c94a88110f8a0f4c2ae8df31ac249a46ec827b0e8607ec2d682a324f609643f5836f2b8a0ac26f9c573252637849548df69ba314bc296939d077a37746f483d30aba16b4096959d015e37546b08df708ca4a4c023861f1e4637826e2c3d30ac21cc4296873f0a5e16b47158dd11b8a4e741de8de90d72377434a847d1bbf14a42978ced011a334a6e8c52d0a5618b43178dd525e237426e2ce2b0ae20f4c2af855d0faa16b46ef8dc5015e21f46b08df325263754748837f0f7237962ea8ea29b8b38ac2b88de929c622bc3e28dc49bbf15c44538ddf29c637a26efc88b0ae21f542d6887d1a6e05943f586970b7537162b888a5044a34de2d6887d04b237921e9cdc51ba234dc3f582590aea56c46ea837f07a61f542d68ddf1c0e39147308e371ac23ae474885dd1cfe38ac31687b90f76089273fc7310e7e161c36093da9c6f37146e88d370fd609642ba95b11baa16b4057803f1c6d39166e28dd11a6e1fac12c85751cfd377e6e28dd11a6e1fac12c857507a6377c032821d0b5a3914057887d1ac2012c08e809b00620e047308e7f808e55aa722cdc51ba256c46ea8d370fd6010c12c85751c6f08a43e193251bd2388e0878469026937161e98ddf00ca07dc39f82b31b8a0bd41244dc587a6377c9ae942b1c46010c2ba82851bbe38dc6b082911c0e024411587bb24921f8c133854d1b8938de02182d50a5216b46f483c3260638aca6f8e9b08f614cc5fb4e238b5a39126f2c1650fd534de1e98d369ba314b42978dd08fab16342c787d51bd1371616a82e51c46043415e47d58b1a163c3ea8dc51c5534de6ef806528fd1f562c6858f0faa566c6ea47d59c6e1f546f2858f0b1a34a42a1858b0b5a00e412d82290f861e3c69b83ca9bcb37942c6858f0a96162c2d683bd1bbe4d74032947f05aa388c08b82bd0fd24c94a6c8e4582ca21f271bd2b10faa37942a185ad275e22b443e47d58b1a) (q (ReplayFast.packedGroup 6 0x1a92b3ecf4d049e41aab35c3332cd559ee12d824f20a559e602c857b0f0959de20c92d0aceb48840b849cd93b6274c25989cc9edb119423e8f6cabb30884aec56498c8a5922b39c57b045159c62bc8172acdf178430b566d89d23232b35c1771b2d59a68b39185230e546c7db5667802a58ca352c7590d4a0db2b32d44308b5598e3ae836ca8531604a1449e9895e12d44f4566183c607cc083449b8ce2126ab2fc38307020f12569d65f066a0ce4569565f98920ccc58c565d81961022b2dc26b03020d041964c4b8d8e05e427784c49637155c1684ad596360cd419c8ad496372c6c1998c4aacb30d349635657941e29bab2ac1eb03e602a491056538e8a1d0c2f082792c72027c0fe56518c9e12d42788c1aa88312ccac146a59ae61a923f9c7f32945296602f823c94230d3439b872f0a221c42336c66d0cde5102507ca0f14220cdc52c564fa6ea15aab1dc7592c75593602480d4941f0cd419c8a0ea8a335cca284c378d8e30dab25c18106820caaaecd5d900615926094845eac8f2204374869eac8b10bc62a564386924c4ab20ca510672283200dc01b00520352b1fc3b100e50cee378833aaa0b0054a82563d807e3e2ab1dc74d18f157663a2874302425762b1cc0a32c5958de0238043203d58d63ac836898732b7461c833718f158ce2d083b88fdf14943f756318c760b3ab17c0e7084131d63ab875918e9560e3ac95828f0b00e43c2562d8bc209e238cd6050e3158ae19582789a231d4c688562989de327ab13cacb06662ef2125c7450e6e1d0c397824aac4b0cbc1a756238bbe0fdab10c099012e07f29d7d3af1451587e00a813eac3b115c26e424ba6b2092a432c4f310c9586e0ac960305f1586634b91e8988f1b1c62356178b5a1a9ab0acd9b0785584eac78514ac23157c2b28616ac1f078c254560d85ea0bcc0aa92ce86e313dc1b8560b843a088417948c191821bd2b04c52527b21b1c443c85f110d581e2cc85ce9c9f18447275039a07211948125605870e0e0c252560384420e1c322856a816f0bfc05b534d829a0c249a64719a44a12aa354c6390cc91a9635487190d4958060c1845eabff0cd436495fd8c9e1bd2afdc0f303f957e61018a10abef141426f55e38956578c25255f5a69e13821b8c6f506e2068aaf9c64f16551fbe36487eeabe31424a0655ef804e008407955ed82b20be29d7c531275d57ae0a2849cabd31cbc39e86b88fdf0d5c33c87ef2931579e3a884f10a6d579627a833910c9578e0a9845eabc307ac17c55df89be13640c3934eabbb4d8499942e38fda0b8aaedc58d28b952b601c94acabb304940fe55d5831a061422f55d182b20bdaadfc8b50d3d56ee01f8fb2ab7322d435055b7a9a21efaad9c895113e49243e29243044d08ee2ca823a863b049418e4dd7807e375ca8655af807e02cc6ebcdd7044d2fb6270851694632fb4526842b182128ae5188a2b2b5b10a451755a780da0922ad2d2fb05f15666282870a8f0704343c15595831a0cbaac9c071259d55ae036956a98c7318c2158c74ab070da4abecd730d4d55be33986a2863b0c74168556b85d60922aa7c81307554aee92488bc90cb4e5c95d8864aa831a5c8f740b78ce61a9a059c0b7000602caa95c4012599440e1889102aa3f048416742bf8c5e043415f41a7834e0e3a09bc137001e02d2a3fc5570aa60b94a3f802105a54d6e0be812a8e2b087438a47d18c661f42768c03f1da108fe110823ea5d74d6c97552cb8ace4b2a94cc57925314bc634192f0aa3700fcaba528b8ade4a2aa8cc041071d1a8e3a686a2a9c300d4ab754c38ade53826c7c0431b1d5246101949083a312cc0e852b9a9864ae2957c361255d4dae23e936a9e4704947914e1389d2384aa89c03f044d53b60218228a76315cc9d8528d8ade4a32a75c57924b14aa62b792a8a91713a4a4553d989da4f628fec4ed23f947de29091f6a5870d6496154e38b02538aa5dc6832975528e19b94a2a7970d0c9e55421840250825c3c505170d50de2839436a6630de499848658ebe219290fc52b243d538e023838ea8ef51dca718993066624baa71c3350672244aa3bc98313560cdc48a53af969210ac5a75371812249029b5c57d07214c0e26483f8a5e315a42b3922500620ed425552e5823204fa043c20d010d4ac61f280eb08414aae345936aa54b16642cd8748a527167cab946a3896a1a8a93ec18309b949ee0f581e3038d49a62ef83faa4cf01ac0fe441781c2180c20b4f2383e207bc783d46105a1360e2598d82907b21a441e4d018a4214946804ee186662b22748c333158939fe2f380a70a2214241fc4e4f8c1a15aa722c4ff07c22f8429f81e103ca137c39b92509c6f1cbc39b870a9c571d8435c4bef8a562fba6f0c469090211fc6f08e8c9c2705e47034a97950210a454b4e07840606926c1c75728a134e62098c8499bb116c663c5572a25235e296852b2baa235a3f3c3d303d207c42d68d83198e1f9c6be80af025a0f5466e81c70b5a02bc76d81990e861cc4294852f16022bc43148429160533763a187310a5e16b493b8ead1a723b9a3f3ccc71b06566c1e987430e6214bc2d687e719ba35dc76380af24ee0f547548ecf1a7318a4209861f196933761e98cc70b5a124cae295a88fcf0f4c3f38463092614a42968e128fcf138c663959b0a5207a40f885ad1aee) (ReplayFast.packedGroup 6 0x4046e48d1d1aae00dc29385211012207440c88170f22215c4188e47086218649c083bb1bf63a94127877a901334746ab88051d16149c29288089c8f1494290868f09763bb268ec8051d163474723882d102620147458ed3077a3a92769c5270a4a53ba723c8051d16386c68ec3c11e0920160808dc90a4a14844028eec901b0964a76480588fe570c402444981260f62080cf0b08923a2c68e8f0502023af429385230a4a17541eb8821102a2032404c3bb101134760808ebd1a3a20b470dc5270a423c2c30f84309a3b149c291924d07ae1754785410188923a2c02983811a3a149c28f85211da60ff4785839b29ea154c2b685551c8e3c143de88970c3e10c441688132ae6362c04e92cd037e03540738d99253e355c70d973502024ad2ab9d5f11b324a7c1288d571c3637ecb9a95729da7112474580530702148c77e8f0b2e72492c2ab855b0b0a3c1430f8eed2e7a32349b084631da55cf677e85270a423bb4a0c8c8f19063294231943d07de3b4cb9dc11f00615ce677e84491d16014c1c085270a4a1484b9c83e907ce0f84a0c89c3196632f49128eed08c63b4c228964f87020e54b275739a8323bf42248e8b0a4e148c292852119ee331467183e500a63bb42318ed3023e4bc49b057378ede4d1a723c4491d16149c2928521102a20bc218861f1e0a20361e083bb1aae2026752805b074d13362b6924a8893149c2928581099a355c2248ea500b60e9c4098807117d112677684cd1aae5ccc6fd80710706087429385230a42538c4038809249a20e4417843301f2362c02784490062023c04e83d91d79112629185250212047c7698465089113360258d1d0a4e147c292852129c6201c406881310ae05940ad81611c8e3bb425d84b90d3a119423b8f051da63bf41c3811f077e3a94266881f074a07f46fd858b24c15cd6293852500ae019c1d38ea4ae27149c2909712ae67093ca144d91849e3642b98c63305794af628892bc899b133422f845b2e5f1a0c927572d8baa0f72b95c3bb07fa58bab94c6ed0aee17c2b93c42f085a2faab92c65b0cba393aabbc35f0d021d222e3c0a72aed17062e385c10ad55c8e3978424ae431a1c255571fa8c20b32a67c57f299d5c764b9895b2e37193c05d57198c8218f43a457178d061d2432084acae27538cb898430ae2b167c12457139062202a31ac6370c6a1d22a28c2050eb251441b657118d8e13ac379570f8b9a18a2b86c32b02561b8c36e8458a7a303849e84e3d8a5a14ac2978be717d210ec5f24e3b9c7a38ec0fe570b8c065c2611788c4ae0f19f433d856aae0b44e48a4847122395c0e0a682170d024e64184816d2b96529ab80c30925895bfe33f96fd875a4cf4b7dc1f308495be62e6958ca4cb55a493294faadeb1714b7a56f78dae1b4c39a8e2b0cba578c1d992d2adeb172c96956f38ec21c2ab78c3ad28715bbe2a2946b016559c6b3885f0addb196c71556eb8e8e094476e56e98cfe12aab73c3391b2d021622b84e0810702140008082adcb1dac29c56e38b4a1d22b70d32f038d5b7e09e813b06c24e6c0fe817f28895b7610e82a2a277119c89d56db840a0daab6cc4eb0876477299fc52706b2180c99f828e9b83010c6e08228adaf18e422c46a586061a92abed57d06d95b562f183f2ada708541bb56d18e6e1cac31455a582b24aac93694692b495b3e10a834926a15b36b6585c325a55b2e39b872b0b9218a2b61c5c70b824b4a61cc14d05f130ce3f383a2968f085c413c76b24ad1ed65fc8a45085a2f9211ac1170c660dfc3c987990fc61ddc3e182bd046a088a220c37f07b620a4413801308821ed259ec3832d852b6656c8c33066e319a555caab168e0cdc59e4ad395a630e2b64c29f2d592c4627984e5162158ee2bc9518a52315dc94841d189ca07429b5c7572c7531d63aa8c74807700ec9b555f18af6544aae8c76b27e5564e36b95f0a9771a2cae854698b52564a9fac153297530961a293f4983b1444a344b37966e309460e8c56984b0bf41818c24983b0c0460e56c7a28a094483556c584b2093484a56c38b4215aab60c7570a6d5afe94b838aad7b094483956bba0da09448a556b9843e0a0ab0dd61b24d95ade0af81fc8b33166430b56b58fae4b0ab59c3ad25555ac6918939108fe119481d56afa30a094483c56ad80ca5a3ab55d19304a24202b54d1b504a24222617d1f104a2426a610cc2105fa0c0c6174f2f9e5e096c12790988b47168c12256a78baa175c85656a5a106425a59bcb5316820bfc59b56a3ad46095c1268f32ad473d4c1279070ad433dc41288f2ca6734c2c99c93709ef35a8484e824f1ef15a8612d82511e65308663b830118412cee5a28b3b05fe2dd2b4fc20904062aaaa8ac0952a295a76234847b23b940d6240847908ce40d27bbc4811e3d3cbe79782511eed5a6e1278f9aad33095c12790729e333c441288f18ad2f3244647842918f95a5639b872f0e191dfe01c807d0efe08aab49c70d29be1c42b3cc78b2cf215fcb44c57523e93cc6b49968904b209347985689ad123d42b49c25704b6093c83756918aea15ec2c091b2ad1f168c967568d8b460a64967568b902616c2b44c2511e515a1e128945cad0b14140c74f3b9e760944793568391425a063168658acff59fc7b182511e5559fe127825b20f94a0694083daacf3093cb3c46a58b66))))) (q (q (q (ReplayFast.packedGroup 6 0x12c5b8822f2105293eb90933d0e7a1a0c20f886b87c615aa42ac1f30959214620f84210e6e293a41ec4d909b61cdc5df40c3831a030a419cc9b193a193c64544b78a4e148c25b46df8db61b7c2b5482d8c12494240cc57f08da1bbcb4044fb968e33ea27cc59b0d0615aa25dcc890c9e321a25bccc90c9e332a219c29128d10e2e080838b0866187c2d680830a4e148425b881909f613e44168ed30976205a416ce5f1d1e0e6c02683ca89f7187c2938521086220b4419881310d63b4c68d84791d2913e62b88ed9107a3a6225dc831086112de080838b0c3e15c42938521096e1a54218882f106a225c448928f0b6912de1c584331ce212dc1de8d40896f12ec1c544498dd61512219c61f2e250e2e080857108660e2c74144339dca12dc08085270a4210cc23c8ef508060ff46c28eb70892208440a882f09f510ce25b81010a4e148468e885110aa204c92688311da610cc75084f91b0a0ffc75b8af91bf5335e026924a999f36e42408ed890b711e42438db4896f333c04181010a4a14849de8dc31dca1a5424084b710a2216c40987c51da63a8492583bd006638946a84ccf9d0604042b8838b87163b9264cc03f24dd2be62938523012a17741ef444f8a4e148c292852119ee0eb466243d98eca4fca1ccc1c1027d020e1ec81010732020c25d844e90af15242f748198a4e148440c8431106f20bc41044bb8c3e149c2908431106e1f146cc4083873204041ec844f0c3e020c293852109762be420183ff086220b4419924d10ae206468e84791d5d2be61ec858502020e6425d8c990d2a020c22780ab0a4e076c38e8ccf0ede1504314853927861cf439b860909c60a0435c870d19ae2be463286ed1b2d333e08083d9073212ec64c86950b0a333c29385250a4232f468086091a971da43144ccf82020f641cc84bb19321a542c285270a42352c1de8d57199e18249b3862903e652da6abc7691aab19fc35c4d4b8a4e14841e583ad190532661ec83950732040434a83d9089e187c2c285270a4a32646428cab2bd25bfa25dc44f0c3e35042938521086220b41de88131da63a52227cee50976214442d88130f8a3b4c7508d99089d347ea93881c89771a5429285210975347629285212b0121a63e292ac810715b40418d850c3e21a468f803904b659cc3de92350b7e1a546bd4869877a35b46bd883d8b1a3b4c34a83a790263872041c56d255a0e9c3dd88131da63a8404183bd04b63542041c7bb10263b4c75087c30f1e0ef46a880f9010513ee76984331d4213e607c844f877a35421d3c5270a42187c6d2843087330f642c2810109f636041ca8585074e3bc44348f01073220f476486eb0a46148422787c310da13e423c8ede889f22949138dbc874f16144348f012772161401f8f010ada149c29087bb0f861efca7f8813107220d494a8eb3086603e46a585851e0215b429385230a4a0ef474e83a5074e15242a5800b0bee113c37394c51d9121a601f8f010a4e14940c888690f761f0c4098799016a53840048d4b074e0ef474e4869807e4efa27dc3d90b0a3c042b6810109f6100c1ff8ef11d661bac40c924d112a496227dc3d90b0a3c042b6810110d2064468e84fb1de1347629185210386372472b86ed1946140c65444fb8a46148437584fb10d6226c13e85f70bae3842434c3d900a2161478085530202149c2918869011e027475985d507be493444a88990502395a434cf010a4e149406a80f5054e040c6a5930d2cf21eec6f88813259e51a402b8e1a90b3096411443d990d20f6408085270a423a0c42c8d1d105a22542198d550802355a6aacd1d114e22543d18d551aaf39942ea8281113239326aac0f50aaa02746aa8e6b1b16355c06a4d1d8aaa493441c88191cca355468e8e6a90b30f6442c8d689b4b54bc41b485987b23a0c4348101277239c46d285250a421f0c42c84b89b4b00fc2ab856d0902119c6d28e6b26c213247328d33a9fe4ee2434c3d9020239dc75e8e7d1d06380c6b48e8b1d061bac2b685270a4217dc2a488691d4a10ca434c5270a4a03e469983bf1ce2397c23c83a51a3621a440b4e0387b2040473b8e830dd615b413e8e030bae17dc745c89d10da3a2a75ec3d9020239dc74185270a42187c2188ea5906621ac745cd1b08f239c21c5c5250a4211f434a838b2b8212da6e4c5230a4214242878c9e8893149c291844887b30f646e48e4790221f145c04e158c5e0aea6fdc27d1c2937262b688bf1aa2011c98743d987b2040268dc5230a4220121ecc3d9008e538c40887c5277d0f662b680471b92538c4038811249a1f144098ecd1c8e0f644528dc287b3346c2ad85590a4e148c28f804b023e00c404783d91bf63ada723c5270a4a015c03383a71d41386e1d38e9c9bf7029405092789b9311c41c8923b088f148c292862d088d362e0df81c31b4a4a447264d578066013c6d284752aa1347631685230a4a111c2338e70907b148c292862d08da347441e84469a3b148c29086eb08da13e2404c09d0061201637584f88ef7025c04e92508203201474581011b92149c2918d1d1aae1dec7828809105a20dc409924d0f363b4c7528e1b1b1603e46fd8e4708923af2723c3fd11b23bf270dced31d4a3c2c40c8ebd07fe37ee12d85270a4a2d241d68b4c9033149c29185d507ad20263bd8e1b1e091dee4028e8b0b0a) (q (ReplayFast.packedGroup 6 0x76c0ea871d0a4a30ac65d8c5f188a138c6388ccb042e209c6648cb1192e1434579833906e2346c09682fb1937053c9b74c978496149c2918c8098e32e8412585270a46142c6404c45a8322e82615cba1182630ac0414c438a065072615cb470cc5304e3b28c1297d713743958538977f014c09f4baf809604fa5d0c5210a4e092c5f5418b83162e82404c04910112dc62b2866696d719fc9274b09829e2156105816a8e4f060c10581c68d432ebc37a424b8496162c350885504961cbc39580830e4e2c245f083e10e06494466b865f03ca07cca3886b302d92c262928d0719391c9e68385250a42092c04185870e3a07540ed87230d42325c395864917c20f84a1b84e30e0610245858d0301562dc467f87712dce31ca350c24b0e4e1dcc3508b0910aa148c2928bbf05f630aa393c24b0a46148429287268d43092c29185250a421a84393c58b19ed1a86584852504961dbc291872719f21dcc63886a10106310c2c18f010b662daa393c58b04951a8604186490e4e075438e861f0d41310e125876516121a3c42a865f010530ae396814f042e57740b64b098496162c29185250a4233dc3b58cfa90ab092c42a87730eca1dac64d80830c761cb432487230a46075438e8525188a33f46388cfb2832138c5848d1b05f60bfc9a58c2a9613148c292833106720cd458492071885346e37a94472c6921562908c9b0a46092c396872f010618e42928cf7075a215264dcd0704961cac39780830c72335c1f08c9b09ba07b421285250a420eb464b4d078496020c661c76b0eca198a64dc24b01061cac397863919ae0f846228c9b1985335e20f844f24a1330e2928c9d8a42325a64dc24b01061c0c3b58662988b092c0418639185b1cb4999485590aa109227dc3ad09f5304e2808538977f31c41818b6a8c6f18dc31c927c96e3138c1f0850708122c2c0558b7106620cdc62284bb831a030c22e84ba96e32ebc99a48cb831a12ee371832a896f0c2cb6944ad9196200c1b5424ba78a12dc25d81e503e6092c25692570a4614846838b338cfe4cf2256c4bb03e6020c34783ad177e4fa499e438b8786335c1e5424b8976092c43584ad16e22ccc20f83ed0d0e020c290838b177f161c2c183c28d430db46b986a096e3092c25d84ad09f62cce39a84a3089d12b60fc81f30a3e1d241d684ad09a6107a435c24b07c22cca42dc895253d20f62ad85690cbd20ce31c93328977092c1d6842487170e1431c84c90ad614e44db424b8e7a2b32080c4510951020e1c593c507165064125838b0106149c27f8c7d04960e2c27f80830eca1dac08085270975020e041858b8e5e1cb4b7e40838716092c29385250106162c3b58cc11c8a326a2c5d3c50715020e1c5824b0106040429385250b1620cc327885b0a72495c28081e5198620f4928485b820220cc327838b0496149c29287651986391464e483d90b62dc2419c5270a4a32bc125838b1c8a1494645458b8d1e0e2c12581010a4a1cbc29c84ff0a0220ca25bc5250a423002223c30b05610e2e292852110d60e2c1d68c00871721ac080824b0716111c5b885250a42107c210873d03e64cf4600444790d61494290858b088e21ac29285211825111e435824b010614942908387088e21ac29285210b150e2e435824b01061494290883d0716162c1c085250a42111e66d845113a612da1c5c5250a4221ac1c5883d0202111c5df83bb182713ec66d4bbf8a4a14841e5858b875a336a223c5270a4a0ef41e094391d3a3b24223883b102a0e9440f858b285637c241ec38b0202304c41e83c1177d304e0808083049621ac42d8c2d0716304c68d83bb083e108439e81f301d603bc99e886b0702092c04185250a42278c727845700620e5c64b4d1b9dbe12046de4c1390b60e04292852100a6047c9258d1b10a20eb41d889e300621b7c6094d1b823e014c283813e9a031cbc20f4ccf875a2b3439e841e907b0404041824b10d6216c1c585250a42346c41e9273277a340468e84671d92333c69e4d1d90d60e2c29285211dbe3504667c3bb2e5603e427d8a9490b70f84925805310b6333c2648d1b9a36120423a8ec29a3736d42338dae9a0335d42338d7a985b0e04435824b01061494290855f0ac60ebc30884b7083e0f8464b4bbf9dbe119c7644ba1830e00c25b8cb7108fa11e42338e77099239aa5b8ce7108e2120c76184c91db121ae290852717d512de727841f084a0fb40f997210ad5113e0f6841b09c1092e29385230a4a148412584b719ee331422784fb894e12940f9873d084912de2918525096e13ec2928523292a12dc67e8bbf020112dea4a824b020221ac5b88a4f075a12da527c8270cfe583a435d4950496040443584a9094a078c41383ad149d21ae29385230e5a1cf492b81e510d64944658486b84961cb492b81e3094e0e0c29c93c30d0e19fc3419495010621ac0804369a8fa0da2435c523149e146c4e8886a8497148c292824b174230b4a4a8cfc985b092c2928523174204049e2876b19f62efe3278cd89743092c0808b71075a2e845a38a4e974352541254b71842e209c92b872d0e5e1d9425596fb149d2be61d786110849293e2938523096e32c2125c5210a46338c29085230106040464f85210a46149c662844f28722e842928cf7255630b44f783872562293c0f9922502ae10941cb824b078a) (ReplayFast.packedGroup 6 0x18bc2bc83790e8e345c1a885d704561eec3e187bf24921f8c3dc8799252a16445c592531c2a003c08a831504ce08cc1408d791bd600342fb4b8b8e8e08e49b88dcf1af10aee0238d5b08e23b04a6b8e270c5e19242bc83790e8e1cec1ae873306c20cc437693bf0e1a1eec3df87e3252a53ac75595231c16175c18882bb0f7208e45c54c818aca117a63fc52d28c931c6a3082d298bf0a5c9674c4580965cea421c1e703ea05aa247c537091e210c43a4c2b8ea605e42778d9698370f9caef4c138db24c4a5d4c5530abe199a5bec76d041e0d1c1bb42bb8c5e0c4415d4b7b860e2de634086c0952f131426186cf07b52a0e26584588ac315ec2b04a818aba1594168960c94eb57cc59a494b97ae5c6c5f14117822e5cc2499c11717525cc242fc73d2d5a0bda3dbc5810aea447a318d24b077a155caf14593a23a44e42398ffc8ac300fc69942b98aba15542e7423d8ac215642e742378ac6156c2e74231843e5b72111d26d24390656955946929750446a3a81c4801b00fc11187bb24924dc414385d70af61efc94a87e30fca1f146eb929f03fe1d3c088823d001a017431887b68223152c2c982bd110a04440ef40118e8e0d741af836100222dea0c9d2490f764ee2008ca750326359c01f8010832709f4140885e802329d41ae836100220c44700952104fa398c7408d670baa15ec9dc9547280e1f0c19b94f0802300443a38e4b04f60a047008d671d02551c9dc93070f76064c11b822f12661dda0c9c2811ace3a049dc87bb04f6380498395470e8e0d7c4a5877704622c82008c36106be1d1c53a819300220ad415c8b79032a392c13d82811c02359c74082630af64ee43dd87b904662c820caca75022e39a41ad835f056a2e9439d835d0e660d841988311066a2ae47008bb12a42564ca66870c832729d43a3835f03263a240ca8e33049a0b5c590419594ea368c086807b0e8e0d741ad95370d6a39eca9f8e6f04a2363c6e0847b0322065c73a8b7d1c95064e53a8da3021a01ec68a874706ba0d441ad86490afe18bc45287bb0f861f043df92490fc64c944509295057a0b6c16c81310322065c0ca81931c9609ec1a78e011d021b9c18a85d726e259c432a8289050e1d549b94a7586ba0d7c70f953329aa4df473493291b4518c6318937290bf5534725484b807a065c05a477f8af64a14af845b98b1e16e2310c04b25ca06b493c45db8bb241048d6847323b1176681c847f08d2469229ac14d06be1d2417c83251e45147e5718c9509ea323a24cc58f05ae094c2dd888b0fca1f8c11e800b0579125ea358dea888b02443bb4135ab1204d21bfc37f074615d429a85d90c3e3bda1bfd4fd1cf20eec74d851f29fa39e41bf8eb91d621264294852d0a5e104c2228cbd18fe32fc21780cb152d11161bf94fd1cf23ae47588413093214a42978445199a3b6c2578cb4888b0dfca7e8e791d723ac42098ef71a321ce439885290a5614bc310861b088a176c662828101a63b6c659871115ea125cb048cd08bb71114a7e8e7906fe3ae475884130a5e10bc76d84af019629fa222d4fd1cf20dfc75c8eb1082611142ed85290a5e320c217877e893312642edc57b1ded126630c837f29fa39e475c8eb10932176c6a38039044e1efc94a92a71ded176ea7e8e790c32126454185d986fe53f473c8eb91d621f542dc888b1126204c3e282271b3200046a383bd1d36104c4584499893214d61d1884b04b609640218c1b1a8d1266a7e8e7906fe186475c8eb11dee17542f98895249a126428fc3c11a8d1266a7e8e7906fe3ae4758852d0a5e093c6f6939d1d36104ca8a827d1c1d101e72388be86ff3464294851f0a5614bc6bf803f06fe351c540884b077e3a6c6098e790b02217c1c88edb10221e6c61580f501f603dc6228eb1080e024c2098a75016a2e846408c83092e12642ec85db02f214d49b94c459afe00fc6098e790b02217c1c888110f3630ac40592952b9e383c07a85290a5e3bdc207929f25be10b46414c2b816254340498e0f2b9e3ac260dcdbb02ca3902609c37f1a8e35fc01f8a810782212a540c37f1a8e35fc5408e79077a3a6c77b95f10f7a48d41e0928d07452d6e2178b5a95070f041d14a819afe00fc2c082270f86203c540885f90be3bfcacd8ec708ca3b6a42fc48908e2217c6dd4a81a6623bda1bfcd7f06fe3ac4ae78e0f1dee209e93593b88f2b0a1499c437f86fe3bfc2bf8d7f0a5a14bc3ca824f1bda4e7474d80751afe07ec294852d03d214bc07c81071db6104c5418a81095e29fa3cac4450f0300fc6ce822686ff0dfc222c52d0a5e016402d844486ff35fc39c81f118363ac4ae78e0f0122304c73c85872b363b1c1bf87810212209c08b87951b75306e6bf837d0126304c73c8781104e306a3cace2900a6572c31d813f065a0d143334781807e1df43ca878098370f3c6dd840b2769304e01f8581117e20443cd878097d711a46574ba1a502538a42fd59d1d8d209e087810d104d212e1d1825904b609447208d4718663bfc425885f07aa533c34a8eda90bf05946dd484b8c5e18b4413ce292b623b1a391c3ff00a2035238ec4f50406306a108c1830422140c0e4461389d6234a293c67f09490dc642f884a84970d84309874883b7080c96b41d59826161c29d853903c21daca6d8bea81072e842a0824b0106192439185270a46))) (q (ReplayFast.packedGroup 6 0x253a6c7c20102f2068a4dac6c70ea61bd24d3d43329450e660178381003a0e1c4d383992d61269e2b385590e12199a4b9c1f10e91258634082f292af5a0c44d494f881226c242dd24910b5243e6c98d8e8bb7255c2ed890f069a159c2ac8667283e25cc4ad89651c1e13c470e8dc0921f159c0178559003a04fc48786671c1e256a487c5db003a00bc09f895b134e1c2470745db8702176c8ae94e310221f141c08b8122b9176e4da8dbb0ace00bc2ac8381003a0e1c4ab890f1bf625844ad813f2c6e383c2ed86650af63724115895f0f8610ec40794e32341243e4878385070e25cc19b8339129e254c06185410a2d36ee4d38956936b0e041c28dbb136a53f48cc4dbb87020e1ca7e91a0936b26d44ab850712b6258421d899b12bd26d61c08385182e38cc25f8dbb136938ce1c08e29a9fa46a2713c5cd0785389601c857b250a089a70fc24f21293876017801d0731386e2bc85f3252e22fa70ac7350e561af2708c347056929662ca8a589c1f0e041c39391235e382e821847323b5380e39a870c819303242074e01811a597a6fdc5051bc514de27a82030ea212bc9ec94850a6d37d61c183851b7123c615388f09be30bb41244ded84b65a6a1a5c20f06964d42478c2a511e1378e1c283872afd375e6eb84f709ea27526ebc91d09e2249a6e4c67f2c0923c615488f0934f0e041c2840493370e0c1c38e5a91e3109c4cd89a7085a23c26e1c381070608f611e83c2884f18541c1838501e2109a6e0c381070e36f68ea91a908e247a26ddc0d30819305e0c18c169b6736cc1c08385081a26c26dcc609083d36d607892049b67034c4d84dafab6a4bec092925e82ab0c1c340835f05ea0bcc0fb81552d1a1d22460c6c727b21d34327885d1181369632084589b470c24a4b4d7b9af62d3a6cec20b287d364e19c8aba9b1f37d455d4d8b89ee2ba26c2c3352ca136063a484d30e1d35fe1a093a49af72ab4af28b549af30c149c14d75a4f2071a0edc4f303b535ce05283fa9adb57945054d69ac4257ea6b3c68b2c35358e31c86669aa31cac3234d478ec21b026a0c4c90a2d34f60df941c96bb2d742158b729a6725c4094926c9a3b1dac9e14d1b8c72117a68cc09f014217a268bc73d0e5e1b021f8c0eb07e1345632d865d0ad5341eaa091ea96f71db45bd4219843233f667e900708fa405a67ec47f090245925b7c4b5095e2dba67dc76728a533e688d8467224533de813847920413336666904108fa4122666c47f091247ba2d2c5a50cfe0ee2664c3b90aba0fea65dd023090246d264ec4c90a312f061c183b302a62f0264bc69520e52f0625484550ad5288e51382ff14452ec61888d9304d10fc61f8925097471604a5f4b8b8c1258ca5c4c14f16e319fc2544ab98a22103a55ac301174926560a695a6893318bc24c49718d1657b23fac4c92c91088e111939c8f4f178c26783f88f2f548413d832a8e1f5c6422f46ef8b0e199a361c4c908bd16463409700896f12c435343dd8bee48b499642bb82ee0cdc0d242b58eda12da0c9c55516e100360068e51056a0aec7058091032600fca7993b91dc50aee006827b1ca1064e771800d1ca2064c15ac2811af1064e2bd835b06ba00347288191069e064c373940683270d741b085d70baa382ca908eaa801b003400881e703de0cc40c98db3056a0cec15d8197033635e4a6f8ed686770724a6f81c485772ae43a38361156a08bc55442b5832636cc1ae835f06c23bac021857f056a08ac3dd87c10f8a228477186ed25222f044b88bb117123b04a6b8e27021a18bc188833a856b0cc43d3423381a6072a0c9c35d06be4df4713800d0022014c0c98587056a3b5ca6f839b1dc635e4755857b007e08ca15ac00d0022064c2c3873b0e66079c0f784e30a7e0aec15a86f11dc50aee198873b0e661c4215ac4e30cce2ff460a863909ca13746074193801a004402983310e761ccc0f381ef1dd60aec760811f027e064c76b870f03961bbc0698be283270aec760811f1dd615fc1ae835f26fa389c31783310e761ccc1b08dcf1dc61c346bc86ed178200fc937819312e22ec45c482b50f761f1419dcba31c150aee775835d06be4df471383310e8e07d439d87330e820d841ad843909520cec76b8ee30e1a1bb45e08bd317fa301c199843b05762b3c60795212a590cee2bf833109c61bbc40c870f17622e24457822f2a750aee7288e0b0622003400887470e760d743998ee3050649cc2bd85d729be16143868eeb1dba5bac31786ed0b1e2654361411588064ef2006cee306ba0d7c0068eeb022a37e47134115822a49243dd85792545045615d80ab022a382c2bc8389008e01ec11587c10fea0f740c881bd037e394476b831106750f7608a8e0b0af2011c11587bf252a0aec055838900f600347758dad0dce0f7472883110de21f449968ed71d82358c75543dd86ba0d6c1a743518f321f0c11542bb9af201042bc94f92771064e0c98de2822b011c13d8e5106c20d74a908eab001a3bac2bc811504fa35e4119c0930baa4ee4a0387bb0f8649343cc83dd016a12f419b94cd0fa23b0208ac27b1ca20d841ae95211d560e246d9810d022a02ac03d41159af2024c0cb80b50f2e1e94098400d86ba0d8415d8e51001a382ca90827f1d5615846bc400d857639440238d5b091236cc2418ed708e23b0408f94d71c4e) (q (ReplayFast.packedGroup 6 0xca439b82310f5a1f5c42e93d1263226641e7925093ef0aac4fb4b618442087410f8329064e1cd4af04a09885e239a4a0c20f28e52396472842f12812806055828293ef0ab42a0896313df239c217896693af088410e8d789393087410f824f2099271e10a935092fb0bf49c1897c93875b14b634945844208749c142db933a13c427989ab069a245216cc31505b20b6c9b94231928a0aa411849bf896a579a482c7630c5123d6492833313190c6e47788ed0666238a118c9bf06362514118890511ea270c216890091eb10bc21488f4920b0c6c4a28231120a271c21589f6937f0a9c4a248f7a0e209448a8485b91ee27bc42d892491ef23dc49184e5123523de27484f313a1216e27689d286372514153831a8ee70814b31431b90b623dc0698221278a1cac10f821d128a1cbc15181ed065e1dcc3b2831a91ef23dc11093c50e56087c10e89450e5e0a8c0f6832f0ee61d9442d89bf063751dc18d49bf8a1a482a47bc85b283e0cc418dc221278a1cac10f821d128a1cbc15181ed065e1dac3b987650e960aa4118883d11ee272418d89d7085a26fa4e4c919085a24a218dc945055208c418d8a05085a272a18dc5630ab6251442d82a90b9e08c427b831b139210b44cc49c989ee4fbc3fd88ab140210b44e44a01843a57fc3278935185e26d427f898a91ef241447788e3121223dc48388ed27de13dca2395fe863751dc4a282a9134a24a4502831b132127f627f83fa937308746f68f18935b3e4c1278f1291e70be4186485b928a0a9c479885b27e226e242dc945046210b44d6423181e21854118437186e2234a064c67901910c6e36481770ea60804a10966b28961fe43fd87f111560c6c977885b26e127e627789b493e7034cb5c49f1843e27b606382829243063449049e787c22f4238bc60f05451bee18586628c63013431846f98df61c5c37c49e5803a5b0c99049dd85860cba4eccca7190e10a465549d5803a1da42e69394939f06fc04e9322938b2db45b049c18b1e15d412885ba93772fdc4d9c42f148926c60f281ed073647e40e3499b8cfa16aa4c7d39124625ac4705497f8ea6568c1b34965850207224afc0d526460124a59495b84f60cba2e0c01d0dba1b842e0495388fa119c8d1494788f211dc23191a6927f13b427b84f31a1124b619b8bd2924f080c10081ff14d12486110821f0dc60cba48ec1f31665240e10081ff11dd23ee30488f18ed25c3a443c01b2d711e7600e81f301d603bc0b88c4502d91b162c593468c272ff419c8ac28bb7506c0e2401d803a176a2fec7692a11009633c80248acf4934a8a455986a605e46cf4427842a0c143b3833f06ed075e21d849d03ae4f321c3c6d906864dda1c2c27d28750e0e14087128703034c20442e18d9208246c240c9804a0dc4309402f8ce2221c4694025887657aa00ec99b004a0e0cb728381003a0e14500401d870200941c196e513aa0324493802f003a378c4f884ed05c10e1601283832dca0e044ea80c9005e00746eb82e1827e0b821c1c02528320e046e089ba870324b44dd42e1804a0e041c3823da3fe408423491a2819308f44af802527ba259401293dd13aa0e0448e89d9136210bc06488fa847b08f44ee8025182e159c2ac83870cca36cc25889fd13e614f4504971d2db108f64e789e5283e26ca015c463203900964ad899b005608f44e089e713f23704055838107060e1449f8e0112060b8449381ff078a01d421689c5084e10844a3802501ae164407e897f2d6a1e72170c5fd11e214941c28387038606bc49082b512fe254c33c875d040a0bf41b687fd0ff21fb444082e10d8a0acca96832b13e21b444c749e79382266c01584af13b2266c680802a93c30a0415a49c187020e0c713895b133600ac6e0899b13ba00aa4add3f1168e370a47fc339185500ae01589e512b623fc21789e71bea10ac4e0495b847a0e041c18103078900ae0158e1c924306fc0dc8da2805736ec11e802b003a383c70089210a1e142c06a4921847a02ac015801d12b627b449080d5067213fc61589e09c1f2d1c6ddcdbb13c933e667c847d08ca45026fdc20b038a27ae0f5816c93bb12bc25989dc939f273c25a89ea9b8337ec4fe48f186a60d6447889468bfb17f42ff89c5084e251a680ce01085e12bc47d49bb937627941c1838527e2279c70088ff085a270468093c49b7736ec4e0965f011a10ac47f49bb939e12d470789ea847b266c11e895e92b7273c4f584b513ca14344d94399a30211948b2423d847a0e64719492d895e256a48ec3810706389a1ccc3990962247428689b087332d1c496850d137508f61cc8dc10d1e0e041c193f104790e666e08399096637ee25889d4873337044cd83991bf6279425a89ce9bf737eca4a89ec9bf706444e78dfb067238762a089529b83266c70e8dc1168e27aa6fdc02f070200746fd8e41027e401a6e0ce1d073237047238217168e254c19c8a090eca495a725c7f92cc5391e15a80ba9b8338741cc81911b8239045a389dc9c8300bc00e83871c8138764cd8e331c3939066fd8465027e4032719c95b12cb12bc4b24e1d93d62794707c381070636ec4e08429078617344f34dfb87020e1c6e4c46908fe456a6e0c38107060e1c8ad849322ad36ee1c183851b7658bc47f4dbb885e37d44f34d93a9ee5b6a4a7c6810d790e661cc8381070a) (ReplayFast.packedGroup 6 0x269415a8a028283275c0ba89a3124a26dc110821d12e2278c2928201043e01dc9c3898d02ee08c414180ab0196240406c814110025b6c1b2875905f625844fd414180ee08c41ac8221043a1ec40ef81a5028222da0bac221043e01dc9c381d102ea074c14180cb0516244c471817b0856248c5c38918851705d4110821f00ee4e1c0bb817911da262c2158b87130d074e110821f00ee4e1c4c28177122d07464eb823103a203640e988ef055e1e7a0e9c23103a203644eb81d311c60abc3e841d384621bd40e893e710021ec43fc875f050e037406f80d903a614840cf821d0dea08c4143822120aa0a2c10f8077270e0d644c28315110219ac61c419f843a088482a80770dce087c141907f0156032c2eb857b033e236c2fb810d00864a543be41d193ae088410f8077270e074448989830ebe261414180ab140a365c3b1885a83a314844eb8221043a25c403b823106b20a1410f89030ab60ac43b182830156006c42d89091236080c0d287870f5e05043fd82f927ce51b4340899f0a0a26a44d081d11339246e110821d12e2245448f936d0966164449549098f5a1fe4703890890b701dc27187110dae216a2adc2af0ab608742b1821f0506040cb3f85910b9d24269f38914920724dc3af969f1216148403b823106b2088410e821f27ce200414181df01560504b3588b785f2138ca36488789d222da37ac6f5055a258c37a82ab13dd20f64c8842f11d91bd637a89508f3f28144cb46f58dea1e7c199890c8fa3281448b479f843e0884851821d209a08c4142855b0ac61e7c1588a051272272412682511e72429c85d81030782173c9648f9f216a1a3c85f803f216e18bc23e94ce8f3f087c03b86e70c3242f42bd8545113a227c40787c5044a087c10e904d1392094479c90bb0782538c85a46f58442087c03b938712991a46118822f126d19369f396db12010aee411951480ef1bd403b89f7055e281203bc6f50d220f3c3e889f704620a1410e821f056227cca3b8283015620f403b8915125e238c3a980d9040a0dac40088790f4203f403a967f0b9a4fc4495892512fa5b0421584b31232333c48f407780ee25ba03cd22f0a8901de4fb89030fa208c414282b10dea27cc41e821f050602aca3b8691079e087403b898311de1b240bb82bb00ea01e4b3f85cd27e226a44d18dd1085612cc4cc8ccf133d0aee11888ef01b2260c481821f050602ac07e879f0f5e26ac15d40798c32087403a89c913a659fca7486270b9a49349e289a9112a268c3a6929f09ea1934350407793ee240c3e88231050a0ac437a89f3107a087c14180ab28ee1a44a108c2b10021e8403b88ed01b203f44e485dd012a53a43e9826880ef50843fc87f110021e843d88c2b13ee240c1be8231124205dc49d94a3289e13d40cf809529d22404086882301b203f403c80770ef920f64fb9477126e250c49a890b124224ec27a893c8deb1bd44fb89968deb1f4437a893913ee08c414282b1043e0a0c0639477110e27dca3b89bd130a26dc48b84f512411bd6157821f0506305c00d46918fa22424348883d13ee51dc4f886f4907b20f44fb8231050a24bc4f889ca907b27d410f89ed13a2242c10e95d1125620f44c9891a93a30abc2ad856313fd1bd64e882308d231f4434886f513ee51dc10f89f3050626f419a8a008deb27dc37a947696c310a4a0789988d2324244fb8691122a27dc37ac21f0506034c4cb469192121a4449796b901a626f2348c9090ea61bd43fd88ab0d225ae44be80d3136e13c44d749d3843a52724bec92509e2246a37ac221043a0d9c9f382fb12fa24f2348c75312121f444fb8231050a087410f8b610dea0a0c0558691127a263449280c70562240406c82052db620043d080fd00ea59fc2e689fb2bfe274a348c21f05061d4c290820926da4f9c40087f90f42305c34880cb122d1a4648580ab04620a1410e88e30562006c06c80fd0d2210041279076982f087c14180d312a91a461188359043a087c83d90b905120a1c1278251110203f48c586910b9a241a5b0c21f0d92244c1418a0181a62612484c7d1121205dc4a6490993ee2424500880128422542500c7b113ee1f440c8947712122d8410f8c171402268a60bc7b1043e305c4c68a019402524260bc92109ea13dc4e94bd18ce222025b0c9f70fa20644a3b93f116c2281449c4b61910e28161188285043e558414148878ab608742b1821f110e0a0c081967f13ff57442e749ab89ee26724c9c64f2d5524ee3b7892109c614e2490c75302ee087c490490993ee1f440c89477132624240bb89f71356087c49d89ff0ebe248249dc90913ea0abc0bb89f71356087c49d49f5846227dc4e8c28513974fc4158493b940a1d74490ca011b2d2426271941913fe13a44fa89bd1242272c215842912120abc502492187c214cc8b747d192de1f44110821f064e060448647e18fc2219a3e8c921067227dc4a846338c661f3c3e8492193ee08c449089d1045e24ea490c221043e0c9c0c08b61124225dc4bd8bd1122124ee110821f064e060449089371276242c5e8ca0118552746110821f064e0604486892117a213dc27789d097a327dc4908221043e0c9c14180ab02ea2f444d087532dcd2f4610e907b13ee2484110821f064e06041418bd1015605d40d289030196146a5e8c0ab1856087c110832703da)))) (q (q (ReplayFast.packedGroup 6 0xd943fe87f90fda1f5ca4c93d112ba25641f8c67f15990b6e11b80fb0a42001c1a6800704160dbc17d8747066208c42b4802d12a225bc3a983670ffa1fe43f687d729324f444ae89591712117c0c1891d247d08de07d82370612252211bc0bb000e03ec1b7830d046e0b6a18bd30b28d617ca16dc00701f60dbc118828505620874110814d05f21cb439e8629043a088407d800706de053417c866b04620a14158897105f60cc42d693f105b623bc47e89010412510216dc0fb000e0dbc118828505624fc410e8221029a0be44b882fb096e1cf4396866b133e0b6c4d14237843a001c14080f5055e08dc0468317137219dc7bc40fb800e148410e80fb07e21a44838857b05023e4c9dc87bf252a02ec37a823720de16cc4b346f5843a087c8258619253d1a4618080ba8c9b16b448240fb81f608741108961129103ee00382810a42087410f80fb0c9a412c7c990710cef00fcae9950c8c9b03ec003828105fa239c15782ab134a2d1c5b089a281f7193400382810a42087407d8f9d04ae09647888f9b07823e540238287aa522e0207dc23101b203e407d82870b0219d65c087c3101e5462143c521043a19d41438f33210e09641e0909c8ceb087410f8f27209e09641e09052850f020c11885d706b200fc2bd93b928121eec3e187bf24921e6494a8ddb1bd617cc36481770bfe1d3c96187d9050e1fca326c68f000e0a04290821d043e412c7c99071007e175c2bd864d2a6219d41c790628ceb0ef41e0906520de187c2c694c3286a16d2326c0070a4208741408f9301f23ca22adcd1711e11486290821d0442156c0a682f90c031cb49e245218c02001c290836f0c9a268c10e82210ab625c44cf82fb04620a1415888ef029a164417c866b0e5a1cf416dc9a909661d5c10380070c5216b435388b910f20b6cb60464d8ab6001c290836f05f60cc411882850c020ac425b890127ce1d7c3fe88b5043a08844b888fd029a164417c89070cd61cb439e84b32c2e18a225bc00706de08c414282b1043a08844b882fb066208141b287fd100222d443c84b7029a164417c866b0e5a1cd439e86290c9a27a44e6464d8b5a1d7c2b486a7272e138c00d870b13b613c450344b7800e0cc417d820506ca1ff445a821d044225c44f18007066205342c882f913f619ac396873d0eb218a42d69583096e2732300c55b043a08841578591046e25c418c80230ac60234a0783b90795156e118822f12911486118822f07e325144a4431b84a2400218cc281000d0c5e10e821f2cf63cea014c02908110c562e6867f2b190c4e7c982511f610b7e0f7897285bb08141b642d9867227e215bc47912a50a2e1b1890e82ab1db40aa40df8ad2037a144c18513b9098e3208a8284c31b5cafb42398aea20320e9c09d0e4502160c3808483a319ecb76419f8c1a0fc20bdc01d050a08c49cd4175869a30720a0c57b2b65037e34292ca81bb1204b4e40b781de58fa03bc759016d00a6207850707f5006e2e69488800f25544f98077292a258c00382ab1412006c4b3400780361e7c10f82830442087c03b9387000e23d400d80290666264406e842f06350376110821f00ee4e1c06589848053088410f8077270e001c47a801b01be24a200dc0dd000e1bd4110821f00ee4e1c11882ad055e0a0c18d801b005223d40a0891312160c4411782fd10f61ff43fc87ed0fae0b7c39288c4828308c41998935045e0bf443d87fd10021fe43f687f70fae526421588c51312261c4668721199e221c0ba4029855e087c03b828300360ab430c80dd000e1bd411093870dce08c4014821d134624544c18937062208bc82e8545112a227c92687c51702415c391840320b2416c27494e881bb037414580dd0f3e275c4a440df885e245c065831a81bb243410f8077000e08849c383331299001e110821f00ee4e1c0a08963000e25d448880dd12ee1d7c06f8763050602acb3584e309d21c4436b897a81bf28144bc40dd85560ab4475842f1301001e4b1817b0dea088410f8077270e001c48981d101ba260c15582ad10790376110821f00ee4e1c11880dd045e24d206ec221043e01dc9c3823127ce074c400898503b2036406f80dd0f62067a0e8c221043e01dc9c3891312c61bd4118821d0e3617fc30182891322261c15682af13060a0c32680ab003620043d888cd1c2641dc0bac3e11315001e37a80770dce08c4110821d04c6074482a82b702ea180483f857b0bee49fc44f8007299505d6110821d03a2415437a8315062608c4131896302f614841ac823904c20a3c143817505170ab44a842878fbe1f740ef82dd0e51098610e82310dea038403b86e70052087c141907f0af617dc44a889f249a1f14a8a8b81045641dc83a80390e46040c7954239844208740e89055056e1bd418a83130462098413189630a420d643af93e703a620043fc80d901be1ec4440867720fe15ec4b1817b0dea01dc373927f11ba067c47041d3a7ce4b6c14741d18dea08c4131896302f6148403b86e706b20884144823903a2074c348875f27ce1fe41438177062e237444090eb0cea15ec93f4287a7ce1fe43f88231047208bc18c86cd044201dc37390eb0af6237c93f41d3846208bc15582ad11c90746118822f050e0a24290835906260b643af8175055a24da0bdc209040e080c48a82ab11c505d63af87570eb6) (q (ReplayFast.packedGroup 6 0x18b423389870cae22bc3e28975131b08cc1bf8d611a424ee46a949759a6a011c4ba4987ab3a34fc2338986927b0e8c49e8c32845325f4114898b8176261c294852d131312d42588c00930f14a4296898597ee12cc5f9496d878a16742e747e785220a0a21bc5570b9d08a634787e70d6a17342e58039086e26044c2857f1ab624bc32b88af0f8a08a412793fd12d926166ad8e8c930337844c08e8d1b961194ace8ed49303378423e84671d6a369a21bc23306fe07ec0f4852f077610dc75392771ac23afc6c68107082603e4521443783ee07a421b898102d510de119837f08ce49dc6b084372b3a260e7678ea90ac235da4c0c23306fe07ec29481e9022a2fdc5fc810713651f9e34787310e7e0e8c35c87d50fce24f401c945c92fb07dc0f4817092f70c0c56a4979a8460aa49c049778abe19924bacd3526be35624b9c37906f639824b7c0652b15259ead88e2e92b314a42968959138a258e5b78b748ca738d40fb873f05ea38849e78653022d25862ce83b892bb0c2c1a7495b92b60d3a4aac7d52af118ce1888632927756ac1fd49298926207a39cca1f1432139c50d444b8562095613d82a2846708cc4aa892909c61ce439893e30e2108ce0fb81e9127605ac4ae83c1074630cc1288255046614a4295844a923f247c65949598a5214b44e28b66927725742c38955046624a427187390e621cfc295852f00a624ec1e081650d821c4409f8665004e15941fd895892932c0457e84b3160924ee4ae893b0a5e14ac119805303ee07a40b8813f004e161c4a486650aca0fec4aa892909c61ce4398871112b30a04205494984aa257411985290d6a0e8c619893d155e13a45b2493d845a34aa49dc23300a625740fb81e902e204fc01080270b0e0954294852b19c624f435a95c5127524f6295852f196214b466c852919c61994673855f0aca12cc97f83fb1d2e104c756444b955e2d942748b6284ab2574119895904aa11bc231844b127a0eec1e081f703d214ac2978db71d2e2efc01381710d6a5224209856507f63ab249ec95d08960954231846f0466566c49485290a560e8c05795c51dce35f41ff893d0c3e2c44682444b84aa11ac2318e7284ab2574acd82551cda11dc762425592ba566c4aa844b0e6236c476287430a521cfc2978255078202340b283a3120a1b047248e3884ab2574acd823312b2112c6d88053027e3b142998021004e3b3c0fb85290a5a07a4295852f1a7e05c44b08e931baa33244a483bb0746187c12a8b7292c3566c295852f073a104c1e58ea90d6a0fec2b2948888972574acd844a92bb1cc439c84e30e162556119895d12aa56f24aec5290a5624fc4ae84e509d62c624aec52b0a5224fc58984f1161d25664ac84ed0a5214ac2978af309e633124acc5290a5614bc57a84e515e5255611985290a562554ac88b0092ab14a42958d2492a710ac62d49518dd633ba4a2c0432d0d21fe296852b0212043c22d8ed4846708cc1a68951128a13ac43f85291829251643f85290a56302243fc233069a2544272887f055e25124a8c52b17ea25445fe834d0465254629484e717ed08ce49484e303d207c4119494d897e338a4a4c92909c61d0c39886290776101243fc52f10fe13942738cb908562a4a43fc52b0a5e2524215887e92932a2c2788a9e928b14ac297893b09e2342c2148cca927714ac29795d7196124a639c89290e62138c388893a925324a41a6893a9287320c2168ca4927b3ab425f8ec4927714a42958937926e327c65484eb191d24de49b84f109ca328a49cc93515de139c5734937992a139c646493589d213d465149298a5624a4498c93109e659b2498cae709ca2b8a497c62d0c5e24ae73695b11c4124a62948ae90a52559c6474925896a3c5a491c3090d021644360859f28564b3c0b7921125f1036e06d945e918f034c0e641d791921fdc463884d03ad248605181672d6d247e215842d19d524766b3891ba8d24aaa32cc62f0aee1bb42eb8659114e49243f18bb091cb23940a984a692334a1c061491781f624c248ac6d72b31244e290816a9223160c333490f80de499a486c5cb0b8a0d92485c18d0dc652a422e832a92131c6c0e3490791b6071a481c72b0e6e170431449018416072247ec20b26ca071247ac2ed0d1923be077803091db081cb2848eb8e1218e4aea935491cf10b4ad648e5894a4aac34182ce91c70aa4a9048e183ca018496a48dfaa8a0ea235dc6d70e1916fe39e872f0d7516f61a681cc8a87167c10e85830d62498c31a85e506c902062df85430b7900de01b80808b431684b71437186e2009200ec01d1a29237600e8c449013007440446df803a1b7a27cc01d09f1062e00e818a8223007408848db803a51d245bc01d2de9221e00e96f690f70074b61485b803a5c1a41fc01d2dbd20f600e9402901b0074b9247f3803a5b323f6c01d2ce91f6600e95d88fa30074b2a479f803a51e23bec01d1c9d021e00e80868e530074a524725803a5112391c01d268108fe00e823e8e3700745fd40b9803a02e238ac01d24c11bd600e93848d23007438a4677803a4c020e7c01d039d162e00e92d28ad700749114521803a488225bc01d244900c600e803086cb00742b542db8b164f1211bc6590a9a20fa07dc23705aa001c07d836f061a08dc00380fb06de0bec290833104620b6c4a8890d0402) (ReplayFast.packedGroup 6 0x262e48b8783009e1c9406a45018eca140429f498789ee0af237cc64f09ee1be24c1c17b05452606036806903f918360f692e1241e1834212497d882610c24bac5811be525cea5d845c92cf1cfc0d481fc92c712acb7493e892b303c49b34955814607f238ec6c9066e1c7249ec67f0d8124be5e6833f177524ae2bd8224921f2c8405d82ff1649004e009890e8a87004c2a145a180261682490c01312412426009890891af004c4f248cf80265c7a454c0131ad121fe0098d7490fb004c6c0470f80261c3a41fc0131b39206e0098c708497004c1254535802614d2310c0130c41201e00996648fd3004cb8b47d580263c1a3d2c013107d1e0e00996208e93004cb8c4635802618d23a1c0132aed1cfe00992e48e63004c93c471b80264a92350c01326411a4600994608cef004ca1f46758026510a32bc0130e35194e0098e5280c7004c03142a180260a822bec013119d152e00993588a93004c95c452f80261a42295c01325f914a6009867687ab004c93143a380264aca1cfc01324b90e46009925a8233004c08c437f80261d220fec01303f90da64b18b66857b1d34afe425382ee1b24350423384020ccc1b4938a8453082c93d816c83f70c0c25a843e83ef003c00280b083e31dac6aa41e98a920f6a009c0130b0219d415e8013072207a46ae95a11af907a615e8013045225d40f483bf03e236ac6d4841329c6201c926951504fa36520f8c23306fe14ac29481bf0a2e1b9c009804703e23b9c6fb929883e308a413e959d03d20efc4ba801308ca094c7678ea91c12104c2ea8095174107a615e887d2b3a004c1d18389045207ec0fb81e903e20594a14825104b230cc67c8e3a8723356c00942bd8026011415e810f08e60e36993838c857b0e44114839f077e004c02283890a5e15e49878807249a152c15e959b1d263aa420985d507b6003c1ea8de126390af62a58013008a14bc987880707223afc76a82bd12cd152e00980450a5e4c3c40887c5072225d42a593b91b19152e4ba8013008a14bc98788110f8a566c9dc8d768a5f0e44786959b1d9d0af6086839104520e7c1df8ea70826204c3f1924d0b6214bc6fe857d057914be2a6854b0a5d15f616a93ce8a5f0f6c00483a88723004c2be804509120e4440887c51702004a1e9c61f253d0e7e00983a3073e0e2412883d30a5b0e741e143d59dde566c762439fa852004a129c01307122604232897c815f321c53d842b194d004e1cf823306fe194c20183fd127a0e7c11483c10026094c23380af04521cc439f83a30d721a546ef425380260e7c119837f0ca60ff411483bd015e1d0c398852d0a5e3a9c7868ebf0926104c1e083a30c52187c65f4013873e08cc1bf865307fa100c11483bd015e195c7538f0d1b1a3afc76a837b0826024cace94fb04a6372c1e0887f105200f41d1801300be0f5232bc39f015e08a4398873f0cae56741e083a310fa1ae434a84811bbd195e1cf823306fe194c1fe84031305194e329839f04520f0439880af0e7e1ae43a18629074614a429786570c3e3c3434a89d88caf194c1cf822907821cc4057873f0d721d0c31483a3077a14bc65586951d4e34e475f8eb92b9256a42498ed48ca70e7c11483c107461f543a187310c520ef4057852b0a5e235c7778e971d8a3b9c1bd862d0c3e34e475695cf07e638342e886528acf159c3dd439f873e39ca329ce17112a530a1d0d3b9007e53221cfc0af13023a3449782290e6214a4296873f073e0e8c35c85710d2a195c67688a9011a48d490b842f12a90e7e11483bf073e0e82220c5950f710e8605789811d1a08a4398873f1c6a1af434c8dde873f02bc7468e611302094c2098e671d0a15dc4ba8d6b2b9e381404885d7045214a429681651b4e023401e839f2862336a1cfce6112e602bc746892f09260e7c1d087831255094e2978be4815f08a4acd84411cda02bc6b589751cce094c1df8e61082638f2129c4410ca638d41d18c3304a639cc398873f0d822562329d59b088239b411481651ce6369c0878de1008653643d287c10ca611041148e7302ca369c6f0959b1cda043ca6c87a310720efc2c186b51cc22cb49ed8e208ca70e8c6198251250502be055959b088239b411481f70e7e39cc4c38da7015e0efc2c18e6113164f6c0b2865305ea1fa49e7881b125237724c5c4411ce6566c7368229077e398424986b50e7e5be4ad4498788823a142208e731bc2566c736810f1da11106119837f2b3608a429783bd009a537c2c3839b07820e8c61995c50faa261c057803d131a262c74b8ee71d5a017c2ea856f0c3e024c20984411969263611480751de63aa4767878d8b62104c3c68816931708a4119837f0782566c1de94df009a161c1cd83a32b8a261c03a898b297a1584751498b845208cc1bf83c12b360ef4a6f804d0b0e0e6c1d195c5130e02bc01e8c33125220743d48e22930f14b42978d7d1b0e35c46bb8d291add24f649e8ee692fb566c749497584660dfc295852f1b7d08a611489751ce6350c01c823306fe14ac297897d1afa03e44c38ead07fa0fd4773808f2ba602c24c3c5611dcd25f64ba8e73046635841bf49759a860e241e2839d2e6637a249ecd7d0ac23ab2114c97d045225d46ac898b0d1e1ad41d18c33127a1f544e0945d1126011c3e2898d1a6925d60fb81e902d615fc324959d1a7e))) (q (ReplayFast.packedGroup 6 0x386e2eb8e1a9d270614b8648c189da2302747c68b2b493a3610596e08f3f08843cf4087800e021a745c42328d13a2652f88ed18a53a169d78b4e928b163c4a24e8398ae31643278c4e9b1b03cc0fe4a19830a2862680c4771b1933de6478c7d085629ca3d0c7a11a0233da3e5c20b26f227ba1c6c04507191e868d491af090e407a07ec0fd0f421f2a73ece7d1fea11a488d49fd93fa1022740d0832111369e48b8da69243027c4904d8d88fa363273ec46508fe3fea73dcc15179a0ce45644e7985ea582c2b54db79b6e08741784e77964e39345e14e758eae31ea739d35309c120f6b05883c9433001c50c832c9ce304940fe4dffaad251ac9534729800e1ca20c4c027031237fa737c14f249e1d046a14e6d979a3b845dd4e6b8eb208ca50cc27314320caa496c92d176539a625b84a89b4f1bd46d34e678dbe4f826a7c00710f61ad49bb4aef814609e2298c53115dd2aae1458aaa8077353c01d8f089ccb19d43874aef8a3e13c42798aee9cc72dac0a783bf02e1398633f8d469a8b35141bf4e5f8ec61c4272bc60b0b45152610e873519ce1522729c981259d39462e483649c9f18d4a444e4d860602ea724c6d926ed391e36b837e9c7b1d8c71e4e418e6e1c4271ed6d10e21387eb50825b1c3d38eea7e8f569c73556c94f4e3584ae09347954e339c66096412b8f629c67444c12d8f429be737cc12c824d20f938be78e824f1fad389e3ac83669b0b1cd46c24d2f8e8e093c6974e21932e0c749c14d2d8e8e09346964e1d8af25afc2f94e17913a203ca714d2d8e8e093c6964e13a5e63d12707c55324953836adb822a9c17095c1268f2c9c1308b4122854b8e8e152a703d5870cba2752702c6c712fd3806314934724d1246e48d89709bfb0f2c6fbc06f02d51fbe11787ee9beb424c8f281a7235137ce830825122250ece1d983b5199537c60c584da9bdb52345574deb88ba263a6f4c325024a0b4a64fc32d030a2704194499d831626725bac0e1267d2d16a0d92d925ea35c2559c4f309e22aca498c931193e323c2768ae8967f2d145ba8b3f15621d64b354de38c6a197a6a1c7e92e420d92343c6871a8537868318251223d2d0e12c824d213d2ce630596ac85ff2ce417f8b429af735ec5a04ddf86ba07f26eec7630c521cdcb494dd7809e1cfa6eac7330e8a18a2589c4e5162501be037814f0771372e3969584834f011c2c78251034d370e2a993aa9b8302940c583fa9b7f41c489691351b77177404a84132ab216c258ec521006204640b64ab586be0d9467386912c1924765a08b4f16924adc58e483786be1a2c48e85e506fd10d620994fb106e10d235dc5150d761472487c90f01760c0c55a4db799ce0bd26d9cce7269536c60f981e502d936ae2fa816a9b53103c27f95cc9b4f17a41b24bc1a5e22f049fa4d9f8dc21b744864d9d8e364b226cbc7550d4d365631a86649a730cbc36e8d389b1b34048224ce3a91624fc6714d538e7a1cbc35e43a386ba0dfc1d18d529b0f1d040fa84aa9b0b17a427c4d818dba0cba6bcc7351af135f642d86b89af317a467346e38dc656526bbc76d127935d60c281fd02420cba6b8c013077135be3a4934e9ad70f9492846979f921a5c7e54d69804e03ca1b4c9c506d134964c082428e031c046924d63abbe11626b0cce706fd35763b087429ab3152c1244d5585da0dfa472d28711c9354e36e83649a8b31fc34383649a870ecc2d548ed88563132351c20711da1c7c35145bf803a16fa69fcd45065e34e637083649a6b085439f4d2b86c216849744a8d94fe10a45464d07a8de341a694c675269d3496383837e9a433eb434a8fb088af115c28b4d158a3a35042044d0b8912121c8d44d0188fe120423d91b099cf1a24342836499b314840fe4ccb8dbe33260c584de997f1d8414282310d5a092c00e4ca58bc60dfa651cccd235931c635686b306fd21fe105887e988b233c0954c3386fe0cbc348868c985f128c22c4c2b813e03ca5fdcbfb1856464c34c918498571a5c34e9188983b082c0e24c17a9a2223a5fdd11722261a5488744998d2e15c424c4bf38b56162a5dfc0070ec61fcc3864ba18b4e37c2502ca051f752dce8a3900308f645325b7c7610e192d9e0f68b6383ca07225b0c1b9035e07f2588c4530a2d2bce3c8803695cf26ec5fc4a83841648fa50cc2c906c9069e2b981a69413059c0af8782940f059c0af81fc940b1a5c7de4a0391b607f2500c11d006127fe25791f7291e126a4fdc5871ac527e62ba857b1f9d27de0f681f3025527d63b089f38b161c2a4f8c6df137927be290929a93db0bfc05d47eb8fd652e24f4c0a503f927960c584dc93c709cc2f449dd83361bc45674137807a4c943cc813693b715fca7649d9833215ecad749d7a9fe57c24e9c57b0afe41224e8c4b7094d273601f956893971d0439986bc939302940508730888b5434222879293831a4416749bd8bc60fea26bc4d705bd26e6378854487bb175c1ee49b78dbe137a4abc5770dd6255c22449b38baa0df42bb862d25124a9a4d5c093074104d601e81352ad126a62099264934b0c2c3b686bc934706244d0c1850061267e91a80809317013c0ad81610f06262c06a81a900c5267605283f893331ca4083499786be05340fe499386121a043b08d470d7a17142e5801d0a52183c4914991ab1e59224c6c4f90e31) (q (ReplayFast.packedGroup 6 0x384c6f196a305062b5437381c11c36175c6968c9d1eda3f1a28cc16f055e006c4e7932b0b86172431286270552245c30c83fd078a51a470989ad2d4601042bc930f10164a542f9929f0ba22b541b2827b0ca6238a00dd03702de4cac2e185c90c4a0aa4928801b29ea0f14037946902e2082ca7a89170c32378c3738e670a31006e312816f2656170c2e685c90c4e0aa448b86191e1a0eec08a80791312065455a92110aca4d4c82c85e917da09ec00d9376a0b3170c2e489170fe61b7c28b498982de014c1dd90370b8617342e486250c4e0aa448b82451f26261605d898913093e4e0a78e6f249e396c0398d85023e09d40184f0d878a1024a348f0d0dce378a4abc46d12ad0c5e9b488e30b8e548c3488ef480f33d348a391271f26450c03c91f91f5a03e475a910f04f642bc2bd85d7062d01e68a19147081644bc140827d0826443c85786f100f254527c9c40307fa3eb47c9912e9c3b15ec94f47198816361406087189af310ac5fb4477ad46382c56a8e131bc6175c70e86e708ee11f4696914e907b034413e80c1080235e441e5057a23a3d348a38e1b215d412ea14911c9c2f0ab4140827d01a6100470b8aab2852442270bc91706ba0e8c39a8da70d220ca26f1d6a31c26385c2a24ad5a096093c79b461395aa184a696cd2d1bc53c3613e84012d4634b47058e132d4e387423e8de31e193de60108f789ca744cc34a9136967b152c7294833829e35146a1873d10662cf282ac0530e7d414e02987eca09f161ca6d504d829e4aacb908248a08b087c77f503983ce07d40b8503783ca4f22511ca23146540861da8072a03b1b7c387500da77a05ba4c2c98501753feeb4c8467049e41a27edd3631d293f3ea7e911c9e673ccc7fa848122453f1eb518e1d1c252fb65f6840a8e371c6c1b24e0b9c1659f27cfc58527013e7630a80f105453e56a2b83649f2703e421a4f8386fe16843464f79803e063c4c04f3bac1a4d222b9c5730af24542799c47d08fe4012796d46907953ca648685e10bca0f52783d2ab1e0d3c9e73282d29e4751a41e24f018a663c021d9c3b326c13c66ad384aa9e2311e489d4e8b9d164e72690cd211f693c36b4c8f549e172604a114f09a84600845404f07a43a569cb744eff8d621aac77f4a9b89de2a6a782d26d243a129425385a72b4d3c067a7824f20d93bfe294863512213bf60ca824328d209140ab97209def3d3c3758f529db739941684c7b8efa107a63ad66306da31d46864b13927e13c45894c3b97760cd460a4adf9b3e0ca2309cadf18760cdc63d423d8c262f1a015d1ff047a11ec01546e58d6618d4372446ba03e40cc235903c9c6f0d3c77a85169a0352a476d4c359a021e824dec46f2341133e2078409099e26f2568ce3715a230d46374ef58dc609ec46544179966105c5cc4ea580523a926d4cda9081126ae8b989ab1f753bce8b690bf22ee36ec8404e37a9ce2b42112c2510449334666891e108d2411a668c467090240da626c46709023f6a553ca5f085a31324a9ca6312a631a2543caa7150e2a8c2168cd0950f10a42178a8697e738dc5f94ef197a610fc60a4eef8a2e4f8a776c6b90e92243238bc55d26ba1c5a775c8131a993b9e128918a97172e2c3144ee597862afc19c8be28dcb1b946384ee383d6078c0f9825503893b8623e846722b52b7e56a8ade9dbf1854b194e978b8e108a738ce010811320e0bc84c297230ebc1f18364837707ac74b40db94ee2e4406d8c82836306ec0d881fc9a7f062c2704185830a34fa687c6df09b9335639e8d78954f2a9c687842b19a939960908e7096f31dac5bc46c3a606159436144d789ae399276ed6310c76377e09281211bbe0b321fccca507f13b6e93e834e8bbf177c2f1852b05713b6600e85169c8f1d9c7234ed7ac2218d2652c5df19493b565818a17085e2c024a0c3471281320664083fa94f32884598842f165d250e53c89429da7114c5b84871ac4621c2768c6d90ccd3b3e4de92690e853b361fe922a990b2fdc21f8bc696a3132422d4a79a5be29e42158c8494872d245a8842d145128c65189727148610a45254ec98aea516a763cbe517ee10a45fc4ec58dfe3aaa761c6fd1d553b063a18d589d7f108420f943903ca07ccb294ebd8bca17846384eb997be29042178bdc9a874fdc6a14eaf808e3aba6b0c35f1ac121c6438837e9d6f3f1c0cb903c8a1314240e643218642552c16946898d1250aa75ac6f1033a5bba759c6890d16339c1f183b89d6346ac81f848923d93abe01f80431f05250e4a18a769d5b06045774eab8e6a1cac35c4ea39d465482754c5c711965482753c73d0e6e191c3be4ea59a2a103a751c8cb2b9927f64fe840e886f157c21b4b5d88d6476a5adcc8f14e610bc6484af7a9fa4572568cad1160e0cd456d4a2b83ce071250ecaf7143a10ac58a48e794562d7451588e716b53a863be84249d3b2d44514842f169d3a6e57585b315d9246e936964912353a668c4900f090e460a74bc1e30389264e1af899287a715bc1e941d789d6075a3cec1e50f39156610085588223001c08847a584161e922a4c72d0a91342e2408d0a9b5b15ec6d64887916e221a74ac203262924963ab8924939f10044e74de98c8637a2042c6db0109303626483fd0aaa0fe4013855708bd152e116854a8a4b14946064d9383fe364a2acc5230ab1) (ReplayFast.packedGroup 6 0x423e10b816a9d233f7484b9329211d2ece5dc8e9117912e965d98bcb174a0dc45e4515ba07a47a423a91d49b1b565c0c18d8c9f2b3e549058072a277047c4e85073a0e60c3288bc1b50356018a88ac33d143143ae0f684251b8142fe4778424a17b0d741654d6b83162d7a535c03111de35aa530ca6114d542de31081c4901323bc40484209ef3245c69388089d7f3de49674e5da32e207c84444f989f2493a25bc0111576003472e84b69cf714cc73d491992320b32697c2c51a5d29a6a908ebe94c3298453450a7813e01ae03580f296c7367c195460d884a18345b1507fa0fe148405b4de39bc600c2851cac9141a10bc5654ab3956637b27cac0071f2a3a32770c459131d0e6677083989ad34be439f8d69027d427e0e5934315dd425605e9093819a00c2840c0bd019a41fe1058725122541de3ae8232a0e7339c61c4f058842107c077968e9b1b4d4cacb855f136d0bae4c082eb1b1934be6c4905c895307b40f281c4864b4ccc3a084a885bf0b9c174832505be07f255dc35b06ba24b225bcd2f096d23d678288f494c310a42178a60925b0a2c4968abaa0db090c9a4939e98c310b463048ef81d623ba50ac429142930e661c830ca0c3021416541b7836e06b40fe4de992e237a49364edb94c62a4c19c8a16896f2e8c00840a9815212da72ec47d1cb9190e321943a864b07f41928edaa0bb15ac17c4da58dae36924a3c74926a50ade4a382b69e1b53f48af4db59b6a0ac25aecbfd09ce2fd24a3c94716ba120c7864b5d928e2d748d7505b89ca13c4607505985460ac26f6cded16c9415e64a8c4f066a30f27b6c20b1ed93fee5c4926d061936f657392f71d8d12a60a784a91a8b1cb46a24c3b98762f3215bcdbd056e46c423291dc9fa3060c26d4b0f963213ac5874a59aa6a29627e3cf6b049e42226a2c7350e7a35127cac1cb02fe1c927c9c669059e05240b54de99bd259227b6c1cd26863b2a6f4d58f25f529661228d251bd2152a3e4c7c914b13c862178ae89e33287450d842d15e93c4639a873d0e8235126efcddf059d36d67ce921d1b693c3623691a093232644a6a4f01a79e48741e148a9837206bc4544ad995b217ca759c5530aba157c7658db29cdf2c8c5548333164935b66b688fc96bf1b7c2704a7594ea02ea558c4f715612d565a08b4f16aa2ab45a58339271d0bfe17f8b5e9ccf1a6434e8fd09b1714c46c58ca89c370fb467347579b964b1448746538eae1a7a28cc6530a32033a70bc58b0e19384e00981fd013e00c26f1c52100e5365667392c49adb033405e852126ad25ee4bd8ad492ab027c4aa40cf8ca63e5205fc0cf017e1482696c11d0fa9327610892e281932e9c5da8bd917b603245f145bf922e181430385be98ff1da448b865b0cba1bd43144c699196144a619c5d70f2d122679084891ee92fb60df9322946b289c5178d6d14692caeb208a3e9653289c505833914692b6694b838e95ab10ac56c4aa1814207f254cd43b2b1e5b52510cb29165e10ac5104a9583da01ca4c4c2a928d1006e00d83cc92af1e0c06a483d814203ca3f7c2a9259d006e9f8801a8fd333e4b8247978af64a1411546138e92116218bd217062e2a542588aa088e346248ae847122f1180e5688ad3096a184a28cc27306c901e69558f1880370ab42e6801b1cee0ab42e6801b0c0605bc154807900a6146203cc079055a173400d860302de17241548917078a51a4487814d27060bdc759811d2c3d1c6623b831680f3173400d8079055a39da03cc2ad0b9a006c03c8603a422243a03cc07902de0aa4029801b0b9a0ab428cc90f027e0534010811d28460bc223bc42b0fde12d42578cc0862f12d42578a9880f3006c2e685c90c4a0ab41548917078a10242029469107a243a00dc16f0b9a172415685ad003601e49de82af078a2d3c5a98b4114521d649dd87fd116a10ac5a483ad169a19c425986a680f30c5c00d903902de17342e486250c4e245c30c8477077601e43f4836888ef11dc18b801b207205bc99585cd0c4a189c15683c5081e4f8c068827d01a6030482583690b8617342e489170c320eb41da89f1006231fc196811f2912146223bc317003617341fe904b06d20c5c1fe801b20960f1481c9037265617343128627150641643508c7f0946522467c8b2a862f006c81b862524a20c5c1578e84862f006c81c903702de17342e486250c4e0aa448b86190e3211dc1dd8053062d11de2e185c90c4a189c48b8409050209f470b87f326ee18d46d3431780f20da477e8f92803705bc2e185cd0b92189431382a90c32006c4ab8603062e4ef41e2946908ed1466389851919f22b42301c957003640e481b816f2656170c2e685c90c4a189c15682a9122e18644c483bb26ce01e46ca87e915aa009c010811d023e27c4a1193a90f2e30cc385860295ab05bc0299039027e35bc908820b257a09144e093a30c051fa60a78e6f1cb61fa41f39360935b118c66d47ef99a610ac2598cae8c073c049c189ad19b631a46598b9919de30fc61487530c061fba4d6cffb1e223d524c4c3c5081e51a413e847692af0aa42e4801b0e3240341e294691c163c045ee4719922e17242e686250c32102c20280d104fa0eec38c898500f1146688a910d2222255c88b401b82de170c2e685c90c4a189c15482af0c32006c4e7851929ea0c5c1e2905728d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b238fc039295d1a2e4b989908c2f14440e642dda5b60b72030c06101e504ae0f6812a8bb70bb412245a5853a07f225bc5110e2510a63968d5087b3335417c42338466518c75b4233a01e3edc0cc91828427100c389420d841a176a083c70b26f62fca06bce1b19a9023604680b9018e035a07fc1ab0721039e21b948881cb309463440e383821ca40db40d78172035c09d813d0426245c4cc40d78172031c109942f020d02e604680d7042602e40fa81f9055e041c14092d701961ccc39d870d108640e4a9b85cb277a12da06bc08d017207e410981072072210c06b94c70196416a06bc0b92a6e40e205cc2a701ca035c1e08213017205c407282af01ae16141e082ab042602e40b5805324524be4a11813f005a0f6435b811f1ff6415407f80e701c6046c17d823316c60a0ca2c92b6846703942e295d101ae0f049a682130b0a02e40b58053027e00b482a80ff01ce48a49de812d055e4b5c155833104f606141a788b72de624542718dbd046610a46088bbb159241dc5e64429895e2f9c2148c0284672e94873843f0eba2eec1198ac887b30ae483940d7811a084c2d282ab042602e40b58b45042603941e283d9017205ac35b86af0b3a0abc9488ffb023e035cb2e967710f9035e109810701ae0f64ae8934d055e2e9c5ee8b2717be2dfc96e8bc287b3084c07283c5017205ac79183d91bae041a1ecc213017205ac97c830d055e0ae42ce92c905f616b40f680e301ce03fc4b0861725723fec3458e8f2c924a843a58e7d07b250644fe84e31dca252c05d8be31786389c4bf87fd0e3e56e273ec2af05f61dd4461834320f6097c389891d09c65a5c05d8bc303f62f722c9ce7d0b251a2617886892695039604680e4a567146ca0c4b4581fe375a072c21301ca169605c817081cb084c1e680b902d6014c95a83cb054e51a405c8213020e039497a83cd02d6014c0718a012572506c155813f061a047c2d28ffb168a58cc2a9855d0abe492c9658c710cce3b1437e92b2a5973aac715895b259502e60a4814b0172598296bc1710d6a25dc96447658db21d943864d478d7e351c33352d392221bf41ea52cbac560a0a95cc97129420ee295bc5c52cde14aa95ac0ff0e7d4ace141840b2b9a242e4859520a1cf2f3c608938f159541ee28293de82e716040b94499a222439c83d918f0932462a952c21d00e200c2951cb2526da2cba94dc713270e5a1294cc30f2b9525de2a989769aab0a646aa5297979e4db46084e21860a4e0c962872d0c7e38841bb49ed93da2eb2842c24d21094a462ce8b44927734046b944d5824e029426a893aa133452c80081991f610c6684c96ba81730c6405c469d8d3a5862947c57f0f09399639d870c814707f473280a2a3af475c8f69329207d4a1699294d8a133093484c528383d60d3c197821f250309c42905279829a05aa095c1f3025623ba54ac4e1152a34fa93bc3a31a593c8ea168f229bef37dc1e2526b8fe65b422b5c9170ad60bac17c516fa2de02ea85ec627194935e6045803098c74dacabe46878c0e1a1a472d2ab11c931861d68c7a94c32984631842f18c1270685e89c095f72f946bc8a44943f2bec58c842b143d499e5608ac908562832932c09701e52dde69c834e956750ac75994c095632acc5588b76a4c7022448952618d6a4eb2125c01d10b6092a92ec12b03c205b2718c027143209e2623c74d0de524e63648c46926b24d449c8ae893430c9c6c489a095770d7c55d890f1c61496e9978c1ca4a704ec297523197aa10ac5ee429d853a30aa8bcc9610789457678e825b2025338e587853319c53b9e773907aa0b74ed44564f79a31245e423a900e87a30f44a8c4f1996be145a4fbc2a313ee260a769c3af1d412c8e5918b35066a2c92585c4b509622c2a739d2830aea5472723c78f2a053766161915c99e3261457b4a99996e2a442168cf0951b2a3482d8c1509d6302252ed5051ef124d649a8a5c864317e454c42258aea0892051c0a306410616016818481df03bca4f4dc586b6391a67dc33f19f5054e0a98ed2940308845004d858e9a591a69ac6df1ce52f062ab8bc091bf0dec46f4d078e7a36124b3c04f12cd14961ab85249677308459d4b5d86b634d2589c2fb1a0d2c3e6ec8b13161d2a365ae8bf6923f371448f8a8c9b1b0ec45354a1d9b1a155c9a943b1876242fa054c1eb03e602a250aca1d1e3210bc50a522d8cd206740cd8f7e942b287450a8f18923f10bc48f52259e62239a7d1c8db039519a67f9911103323e8a321c11d0cd2190c1654d71908635c274bce971f39488eb228a5e9ae34cbc1e494b31ae14886b24845908be25c414b8674a42f0b3c166812526890dc65dd8c0918020dc45d5520f9d9619a40a6883ea40b157c342960ca3ff022408851f782b602248f0c7a5056114be11687470a5d47765f18bc3066a2ed28dac08b236302240184f118e5a3c421e8c04107a125b64b683cca357356c88451a9840e57e2729ce53225d469e8a791430d2a452a8d1c17b0561294e181830114a5468673282ca94bb58a46544a0facae283c52e8333143d464e236847922f13226656842d19112a9e5538c54a2d310b464350b9a2d245c485c8dbb20f518461d78611083d4606a1d9612a2ef50e44a1516f97ba12cc5ec4f05884651a4782516d8efa49428b2c469090246028aed2090061) (ReplayFast.packedGroup 6 0xa044ab90ed13423684496821321e504c69b89249112a0f4a005c3a3220a15d4a3490f514223d04a1594c10b4e185c7f88043045651a487a83a3220a28447a0821d2856154ca60855d1b6643fc0468305056218642d386171fe2010c8838167029a16342ba87bb0f861efc3de924910264c943cc880f252a48d42da82eb0012002c4258fa1050209f487690a50262175c4d383370be1212e425929f21da09ec85242eba8d243d4a6096ad00ca163410e8e2d07520eac20884b1276243cc026841321f243ac55082ea942315d43c0c25b2a49185e0b2934a8747167c122939907463e7c29ad4fd21e50e8ea168f410c4a189c30c821d0b3e508c02b87811f42441c2bd803905020ab413e90ed214a175c30b90f30b0a385c38f825721c6176c1d1853512591e06a168f41086b441c2bd8a11284610d402b90e304ae1e02508d107050a0a4499c90a4886b0234883857b142210d41b7827b0562429430c8f03253d10d6055828328d243d4a118021002a0234883821d14560ac430c891d1d4603e421a90f89457167c18282449423508c010801528d2167c122821d0126024487c90a504f63a8c48e83050561247631290be8c2f15e456c459d861a379c97d89708a131cb43b88c3889532604b8a4045808a01047c8420d85220ac20dbc6d52849038e00d82b081b7038c06d85870a69036e0db80e30b0e0d340038617039a12a40dd924b0506005c0268e7f0a1220fc1a6820d01b6073438182830b3a185c02a80070a1e18dc48289428c6f1c8cb16459d8c7618d461282952c5914262c3925108461df4b16863b184906de071858700aa0d3400393b500a6034c2888a1128da482c90981b7184a102c14185e7014e54841488509077a167483f95cc8b3b4ed4288921f0c6e593ca384509884a16acae6863726d106de31d920e81c70d3438992bd123a4ef42aa80530a120a0cb4a8055120a06dc0f981f92432309408e80e30b3906de1a68713257a24749de85530a120a0c73f969500aa49440db815b00df01bc1e541b78e2606dc9068e64923b0d34b4a8509257a0a0c25487131cfe01542879251120a1c6e04689428a130d3438981bf257a031c02a8ddd0a1e5a5495f85350aaa4b044a180af883e49441de942e810f04ec9ad4055869a015404381b3015e031c06685092a7a02f406980071316148496b4087869a01540668509017a001c04386b513dd021e1a680af010e015406385092a7a160c00382b92c0e4e0438d891d12d9183630692cc923b03341a68007123a072404488da923b031c0f2820f115309f482c4509869a02bc02a80c7019a1c4c0df8007017a14842cd80d3257e0ae496096950a1e21541df85088fe71cb47014509883e250a02ac08d00aa0d3428485830e260a0c2aa80af000e54f42ce81b70fe609b409e85208fe701541a685090b061c4c057953d0aaa0a0c2ce81b7056205741a5459d852622a202ac34d00aa082c04591fe80ab0d34284855503760a0c2a9808700aa30740c0800703c2236c5778291016e37da284c5090b3a0594057859d0a1202341a68007069647da2cec0af0fe6173c2ce8087078922a690c8cfb05611fce057808d2a7a0d340038ac9069a0a0c003865b1e5114261a685090b361ad46fd459b800e2b22284c34d037612a42848617010e02bc003850f0b9e4e04073859b0b3a015403988db1839166e1df808d0b9e10dc2cd88c316b5171e2178c8e81b707bc51540878b0a14d41e080db069602bc1a683bb0506021c158826f04da50e42e388fc8e371c0c37e86350e35171e2c28535069a001c9de80530a224af4205898d2b9a51c490f4087810e083428894f481b70d3400380db0ec21ad445b870c81b7161429a834d01b60a0a29ac0d3019a492a06dc0af07820d3413e80e7096e53d492d40af869a001c3b187f30e224ddc29a80af29be0f0492d40af869a001c3f993770b921734a4982ad0ec60d3400380af01b6358418645358ec60d3400388a90fe61c449bb85c90b9a596415693bd037e0a0c31282a90b8e247429a83bf083d2476727835f061a006a454c5111151230eaf18ee091530d3400387630fe61c4203dc1ef00f602ac60e4535878250b41568763055e0d340578d4f061a036c1af820b029a05949bc806103fa14d439a868529124dda16ec2eb1a49036e05782ad055e0d34003873d0e8a182c4b996950c121814303801d061a053410580db035e033405e88a90ad60084ada827d1185036e105814d069a182c3a287370e7a02bc14196530d4222b46bf40af855a0abc1a680070a1e37b43a28a110c1625ccb4a86090c0a181c271801d1c360a0c12f8e77123a02bc67b8e890eb207ec53b82dd01b5386e15781b9035e033405e801b00c233626f6c9050b9224141a685c31bda1d8c1a68007120a170c70b85cd292537b63b180071c2e00747278dbda9fa0042622c55d0aaa524c4f946d38c2631120ecd4cd26c21b4c38540f783b203dc0d24d51809605b2634d6c50a9d0c66b5d825906312fce9a782b685bf0b7c6ef4bdda50e52a49e34ba782ba06ea5bfc17927ad2d168bc83cc899f133c20492d106fd0bceb0582f30c760d92564c8b716dd2ac676c86ab0d6232924d3c5d704d126666a996069323269ca1049738e5e3902467cab11bd921f60b7821720a51ca61bf82e9119d048e9a793530246)) (q (ReplayFast.packedGroup 6 0x22c044815f0362241a076c91703e650bc07680e9010e35e2372c0e50416245c4fd8d71011602240af890703620a6c63884cb0dc9210e140807b811a082c05f891726f21ae468e883f29be034c066852100f62d844a18321811a0c2c190483f8416245c60e944d236a4cba403cbcd147e10bc5e746b98416245c0e481cd265e02640be804923610e1649c897e817f245c105816d02de022c2909379041605b40b781890d7e345c6d18917011614840f98347017a09ec1c287d11e0202fc9154189811a082c0c486b502da34742e28da32b4e1ae46fd834704f60ac43f6cf9d14611ae648b820b03121ad4191c16d02de022c05e85208313245c191885502964204191885502de17d4185808d0562170410581891b46039442191a10d5e2c242e5891724f63b8c39b87230c8e347440386778a0e250a2e0cf9d0c2a09f477143238312082c6d193cf0646245c4e5820b0112022c58e8d5316fa0e1604682b104da0a8a191c08d122e022c04488db0416057ca9e81fc831302346d8830b03120c8607882b08313082c0f681f9285e018c0468917011603946d18db10616062401881f3077e5ba435b85c50b9603cc14d852b0dbe1b4a0c4c0e905610396105891706ba06040728da306460c840b5883f02da018c2e685cb1b3e1714045852b070a05ec01888ef124258440c443858682286205fc917017e0ff493d432181ca0c82191c20b01ca0b240b683218416245c1a08d7f26f2033429042c98592023410580e50642057c41f85c103020d044b581c9240e232c9e285128593082c072832103020d74031891706460b241a08d7f26f2424a191c341041603940c081c506463aac1c2432384160604072833b064202346d182cf0392009c0af883f0b8225ac191958f1a3a144a191c35d064609ac6388061083a0f0a2e0c35d122e1d841a286d92826027c38693cb18e22034030432181ca21540a5820b122e42046bf40e5864203940ae813d011a245c09d8181107e05ec18583410b820cac48182b08c874a9c0498dee8b830c241858165041602347c992150c7e1ae43b482b0864303940ae883f027a04ec0bd830b06ba023448b86af0562170435040e5827a04ec0c0835d0416039413b83210e62025c1a0920a864309c49088341064d09c6105835d030204ec09e827104ef245c32b87ec81cb04f409d8181122e070419080e5064e190c19592151aa609dc6c6867684ef06fc0e0813d027606041ae820b122e05ec13b90b70fd919de0e08327027a082c48b89a1250219da4d0c08d206e027c030464386ba1cdc99b8e150dba4b4a193c1810c860c9a190c13d027606041ae820b011a245c2c89211132e26040bd88ef185650b499b943a81cb070409e813b0416245c07288ef0cee14846c481c106ba485416786431aa6157c2ab863f014e2682072c91703820d7419080e5242a0b3c3218d530abe155c31f89a18a522682072cd1d01c926869439215059e0c8c31f94a72a9125ae1a0937e929f09646f047d9852a166216fc2df05ce27a43ec42df8d220b7a425c18b08bd2076128951a8f13175c944929e8ef3187c88f46178492157c793402f86aa00ba2f8c00900ae099c14292ce8a971cd4396854b0bb514d639682e91381148e3b68307129d12963ac83032af910d61aa84ed005d0e8e0468a12805f1b44291802e866702342178a1285d72f0c55f8333176901fe99b8d171d8101666a284a4806f15ec6c8400b806e4414005905f04a2163c02c8f411b32441c3de9235251501668838059006e441401f8fa100863fc402390f3011a38b44c583ff21f249141de90f480b300dc882800b20be09442c7857512d600dc882861f220d00de01b82eb21e900de005905f086a3d0402c824f00720e8c8798585006e01fc3c4877910261ef42d890f923f2441caf88fa0806f0e8c8798585006e10d47a080f91f420454880800b20be093c01c91070af609f41408227214a43b43df85d70de24a542fb43a3886a185c7a042eb8016417c21a8f41049e0eeca1490f2806f3fc401b82eb1e820f04879847f21fd0bae005905f049e01642f885350016417c02c824f1fe20e8c87c881d2202100c1758fa0903b3fc401b847b21fd0e8e005905f049e0ffc1d14535806e3fc429a90f90c2e43cc2c2924b002e006487f847b08d2440436190fa8c2f002cb99905e8a6b002c82f8059049e14d42f8d0f30b02550a29ac00b20be01641278ff1077643d42d88af310390bae07c82ea87470ff47d09107220203e44ec4037806e0e8c7a08535077643ca29ac00b2956417a1d1c3bf006d0bae0218e9f139900de6ad90f305d643d41e08f410016417c02f8ff1006e1de43de83a30af6441a1d1d4ed1fe10bae005905f049e0f047a0400b8be20bac882800b05520a9c88385351e820e8c7d0828121da15ec45f90f30b0a3e7c1dd94390b3649cc88096e50de22a1a2f8d1070a6a3d0401c857b2a0114d61759105086b0f0429a43a385d610d488242eba20e0bac7a0800b052242941428d990f76492412d85750bae099c004871e85d7441c00582a500ca0a448528297050a087471682eb21c609641d181311f420a0487689a11cde02f410588db19b10e8e02493071f410bae00582a5054e01941488297050a0874716816502be059c0fe8ff1008642942eb85751c5a022c46d81311f42) (q (ReplayFast.packedGroup 6 0x18da4f4c4ed16fd0d761ae8d7487630854710402380460ec24c5c00d131514d639e8534810f052404349d980d2317a19fc33f18251a1e2e18686853b01a414e4209841202348d449d384163e524e6c9fd1d49272e9dd8c749383160c77f49a99e124d224afc35f244125060038d2e9013012440448f58b4e23d249cc21f1c2511de07a8476819f001c0674519800e146249ac35d193d135e0f084d69233361c6a149078ad22f0205cc0b912bd0ec600a83b08ac7158c7594903800e385a235c02b08d520be2c19044904f1b1c27384c09037333c56683e31e2217246e547c98f923532407c50701a625023dcc50b0e251ea61b283e71b4d1e06003820b1f451dfe02992268cd348b43348faf032e3ffa3a3c20b120d1d06360876d05611cee3b48b8a8a3f362c28f471f8e3e1d743a98cac8e3f31543a78c588d9b24d418c43d1855a2cda132c541056105560c183e1136e0ebc428413381ba456a063d3371a2e17a2007c03d071e20443d483d1001e04ca02bc74100ae031c3a38f25077640b402d89d30e3d015e06387471e4a0554063874700ad045e01c82270f161eec2168eea818f09947c89047022e3c942ba83bd011a40b482190490bb640c41ff81d304fa031c7f5469b87fe310ca40924a8d27250c62192e2818f15d42ed90310c3e031c94f8897102a10441408c9d1285176e30f84132552205444b4265a08e045c79290490c3e15d41de902d04ca410a08bc1172091173e07c94ac822f411c08b8f910a5b096c6cc82dd8f7a48d43bf4117822e1cec823428980ea05ba08bd04704fa41247f585d704b63892063c1172092031c79282af0c320a247f582dd1f2200d44e982270f861efc3cc929529c203e40c885450dce0ab413d8b29202d0b764818289a092175c08b80c71e4a18647124117818e3c9408b815584ae401208bc117208e031c02bcf2500ae093c7f14117818e096c79240c781121d1c82385750c32045c81680c72092410c0aa8f9104cb0b7440a882e82ab045c81680c7009a1d1c9f88dcb249e0ab4154958720865b448249047122e371c140827d202e4ddc7f585d72aba096412890051fc62824121803105ca0a240058c3b062202ec2598bb8822f0ef481394290e8e411c12889891fc5031e3a3852c80af015c154826480af41242cf824505ca002ca11801f0b9e405c08b80c700ae0554188855504f23faa08bc59f048a0b9400582d5284600842ed821d0e8e3c946e386250c4e1a8401c857b04561eec3e187e3101e045c987903b204e161480e45cf8e8e3c94140827b1f22209c7f542659b8e0a641488feb018e0c3c34d800b0622405c82482850e8e3c9414093391f21031e82482652846007c0aa80570aaa09e47f586cd018e3e4202bc15513a61d1c792942300ae51a4816859f048a173c18382b101ea1e143a38f250f023e4434989191fd65484818415593a61d1c792859f048a0b94a11805728d240b410e87b90e6e206c2e78155056203d43c28781283634e413d8b62903740b42c2874727fe3c923dcc7471e4a51a48168dc70f7216149ff47b98b3e08742e78d9f0a551b363a3933b1e4909961488feb050a1d1c79280392092274c2eb822b260a099234dc2e52b1651fc010881b0d6e189c9c046938e8e209c79245a5a17a177a16ec03f082640c4208837b073a371c2d6858d2aea187c40e83cb04b203ec7f1808d009a4014032882f246a059c0af85b50d361a4c2d294c3112a49243dc82dd1fd64dc46ed86cd16e90b76032816712425b2414885e721d60b722d2cdc70ba2175c6e085a51fd520be01f87bd045520562c68815246a20bc1d285b5096610c248cc5d512323c943a3904725da530a48cc03f01f226a23c0c9d3007209f47f5822b2092274c3c090470f861efc94a87990f7649341278fe31b8e097c9858f91253e186406385df2aca40c2319c58524e5031e0638f9f0e81031e2cf821d0b961adc319824505ca0c1c1588281018e405c70b8adf125918ce10e890d0d6e172c42d8feb1b8e0a6477686912076002c82489d30bae18cc14090168eff15d430f92550efd240e13e8fea8e8f0f043a0d4fd204d1cee30f90488c1f147428b83fd250e2464061906089eb163c7394449845a1d1ca82806900da2d821d4c07313450d860f681e5038d07a6926881300b6104c0f483a883f313d454d41b79b7e42ca01dc60f036d0036006801186c20d6c498400d9baa17346ea800d078240e4ab68938801b1ccc39d81f905021c34006861906be1d041ad801102e600ec35e8b81121e2aec05d87bf1c8606fc77d9295089100ee023950102ca4c3c01d4449a54e112494f8ebb2a4638620fcc08d12061d1c116874503f21ccc1ad86291151240e046836106b6240c35a82b10e825be2481c9cb077e361c4e082811205272e81c89c186be485449cc747045a1d041ad8c3892630234158490386b60d841589471000e1cec3a0804f120627040068939003e030404e96f927e234fc3a383690a2a24c41268e3e938300343a0811f26665be44b5d3f1130924e6003804b2361240e00380bd01121c92421c8e508b91b9648b9080831333448eb40ed811a111a03dc07b069a02fc1058da3175203b49ae956b10a903b605f830b011a0ac403d827b2a7a06241a681931752210c072820b1b4637e47ce86e501da37f4465c20b122e) (ReplayFast.packedGroup 6 0x1256006820b1405120e1ce849a882b2e448b6437d922e1f2a1afcbdf17aa10b452042c985860b24186435d88fa11fc02b42d98c5a551449442c191b60cea0fbc20b0221003e0cc800e82273db491440e181c2404ca7e900702260b0480581f70b3e16141e083bb201e40242098f0505b2100c808853306ba4f4cb72938086bb001c659932f0d7226dc57a84ed19890b66070901329fa401c08982c103ee405480583c11e3a3c141dd9009082615ec0468b4904fa095c7f38ff32a2a17d4847924d12862254a8742c181c2404ca7e9007022616148fc41f781c2404ca7e9007022640542bd8fd707823c7471783bb201209f47f385d7022e3892089c0e1202653f48038f8102260f0478e4113a02a4ee403a9015007e53f480380e1202616142bd87bb0f861f8c3cc80f929fe1f1c98581f7201600247f387851c5e0a242cf829126d24d24a90862b05aa0b9418782c11fd903860898f1d1b3216b4089915d202a187c2bd87bf0f7a4a5491a929f251a16e40704113a9fa401c80a82d906ba0ff4201900b1f024aa444a924d077a044ca7d435d86ba4044a7e9007201e14cc1de9009202a187c16c951b251a3e0444883ff106a25f4805435d801a4044a7e9007201e14cc1de90150c3e01342d6808d000e09641288ff31fae019482694190d720d7402b835f0df6338c0c58a07052e2764b5682b111e2370a1afc00d12e6241458a8ceb19fe13b42588d051a1a1b5c638435d8c921bac23c871319dd0b66a7e9007077a403c80a861f29fa401c026857b2012163416c85b50d2a0d66915805685b3405430f857b111e4a5416c929f1fcd0b66a7e9007009a0b641288fd70522383ca1542d9a02a546c13e8f80834f187c0d341a5801a393a0a3c48300ad04d62c2924a8227104c80440e19fae40242198fe6815b0a64a11405d8b0a4f8a01ed3f100230044152805c802302b402e8b472816507c0088b0516062b6c583874d085a081457894192de239142718afd15fe19c401e836d06062aba01ecb070d8e2b6c1a980830ff2220430d823d28950046056805d122e2d1c10b940b283e00446378cf319ea277c3ae842d197250649e296f12872391421180f10c2a138c1fe872b19c20e7467483cf0ce205e401e87fd10021ffc3fb88a3098e504439086cf0d963104135835d1f3a36341168b69011616cc4b686230b2e15b493f403d892a31ba008c147015a0174008803d085a03847228bf481c3042c658403d82163392008c7fb115620043fb87b10ff22d1c046808302f21b1c277941518960f3c2118a990e9a00446358cb506a60ce416c84150dee220433789b2802310e427781ff085a316c9e283391b1e1cb447f944901ee00f408793330ab200440a18cae815b502ca0f808d142e2a4c0858a8b0a82298c76d80ad011a2a4c0708a16821713fca0c40e1811a0d7a056c4ef0d8e05e410088010f621fdc6c781a5282a1314087813480bb502ca0f808d015a285c5498a8f11f228e41be85ff01c21504a0c8a631db6138c27f9421151620043fc855911fe1ec43eb8d8f051a0a3c01e810b00ba1112056cb472816507c041854128324f1427184ff0e96044c0568b0516062b6c55b8b0715fe10b410285ff0d8e2bc416d8afd0ce22abc44083031c9502b608993c50e962d1c04180ad18de33cc5cf8cf519d210b41ac8495847a4fba1acccb905b6338433881790bfe03640ff88010ff21fdc0ef87d711024c4436888cd19062da424a85b3094902b65fa81ff022605e40568c6b067223fca10944910021fdc2b0941482270d4c1ac8b8c815b10b436381ff278a1d2c5a38083015a2e745c98b8d05b60ce4a109449172a1fe430d8bd0815b08f406c817903fe044c65b8c6d05b64fbc47f94491b26156466f8801015a042c0a187f700225052089c17903fe044c3fc8147a8422f1a089c5ff01b21b1c3eb885d0f0e220498888c5282a131433886732a2a01740898823028d0df6a05808d14fe2a4c7228a8b0d8e0df416d8a8886fb02345478a390bfe0d64a058a93168e2a443a6941f142e020c33888810ff215041afd42114c50d6e1568b8c83cf0d0c3b240cb819624b419881e70505032e77280cb066224b40f38737065a07843979257146107d604680d483cf09ac139859880230df40498824801b0d6c0068dbd03ea079ca6e801086b736f43a2873306b60eec1de955686b72ee41af835b079655542e6830d20712ee66de83c10023375400846c387fa1b0a5dad50b1e152ec62cf8f3a9703087437a860b240a395a18dc31b1fa92dfe3b4942696fb23bc2104b758dd632b25b1c4b32d812ca6b4a890495e73d841fe8f5a90af215c945446f8a2e102a099c263131d037609980dd090e11bc8ed48538f42342c61a848523d120ee74c848108f6463a2edc56f0bb512e659684931076214c25c479b82ce495a3c8c0f9006a1e443cd807daa2201f256cd2490fc62b6256fc31107b92b663178bb088830dec2204ac987fa3aa255fc4130baa237a55dd46928460f1a171c2e30fb52a862ff828e95371a546554a778b161c42515c7372a56587493446c3981a492c00b80190d8528662bd822a9423001411549db8086276c6af8e470f8527f6046898a8173053c3c180b884d34924187826889af0a046ee41ef83de135a483c565120d259e00689668fb317843ec4637843e)))) (q (q (ReplayFast.packedGroup 6 0xa0a039cba701b6082c04686ad0ec24b1c003865b0cba143c39182a906fe14a437e86d50b7a482c0e581650f4a05fc120807327820edc206894285430a8461c4ab1821e07c23d2c15d0f49020e0418d849107020c44141df8106077a3d5c0830f5522260418888910b020c4424aaf8e0a1bfc1bf4a8f809a48aa53bc3d50349262e5b3849492bf280473c4909827a1252150c2a111f122369e78daa90a71e1c12447a1829a12520a3cc350f42214c0a3903c907705740b189668da70b9470446b98b0618d41b245e98f6204f44774597810e4be2089d5cb0c7648a4089834501ca198a2c4c0d502ba058c3a2453f82062972281d4fb2a5e20a2171c2e3118913be3648c3688c30d1c158437d931603341be445fa322440c86b4455a4c21c14277433b94ee198a165c0e122ca3de2164c83b01c109961658cc70599071666e845883635b4444640c984f609f475681c4810f310c04380c9029e09940d8941884cb099406489170aae0b242b283248593082c0f680c9029e1a0c2558013010e0d1c04693f1122e47840648455010e0d1c9f8808d1612022c8d142658192021c105826503824d84616853e84cb032416d8087068e082c0468b09193602247fd845f004e03cc1a38d1d12be0c32064c087068e02349f8820b01925b94132813b027a0b248d180fe8593507c2878087068e0324b728e7704ca252c3319597229e45248a0846317ad09961a389170436022404582810e8d086e9f288548313005400f92628193143c9f8808703822ac41a3808d283e245c06481b126de423c5eb827b05620a5c7ce80e905360fd40c48deb131e04cc22c86130bd2155c3b590728313143c1e083bd071634742ab894b08b2015c0c4821b239e3a448698dbb2381086e23491c9237a176c8f140c98a1e021c271941f06820d1c0a68b47121e0cec05d8bd909620322108c20b122e4de448941f180861182043d3f10416245c54780cd017a1484043813b037e259c0bd821b1261021e04693f104ca143c9f886b91562507c56d8a8f017a033448b820b12260df417d84e304220a9404383bf078234749e184370e5a1cac461943b0675021e5478917019a02f429086b91212143c14d820b1226022401881af0422021c3b580e50b2e07c43694087810e507c287858904222a3c48b80cd017a148435c890901e24b8c56d8297054a082c489808900620df417d84e3061a34cc1ec82c91bd60cee4a58aae810f0844547941f122e033405e85210d72242407892e30a1e2b6c14b82a50416244c0448031035e0df419d850324ea0ef422c8d1d010e0b248ee894b1de52b6e13e8a8f84162a3c9bc883e951f082c04693f1050604ec09e9419035a0994318c91702f609b454745038a06507c58486310e5a4f0a55bcc1d02fe20fa558c07b0cc52abe6468c95189e415c7024a99922e04f40ad8494951f14840fe41ef83de281a51cc14f041612546a892d486b70d6c5a38b99151e2e6c046842f14712a3e9f88b9906b6023451c88fb08562e4a40dc5cd03a2381a1adca9906b62a6440d93f11731206e5c78a8f011a4eec4008879163e28e41028a99173a08c42158b930c12206c5ca867109662d8c25284e30b5a18a44828be1173e139c5cb4a8f95322a3c1ad4a99953224c2547ca8f17392a662a08b9b011a28e42178b989523272446e4a8f86062c7a541ccd319d929de07387630349297e2bd9405044d16aea3685ab14ed037652f80dd206a015a52fc0dd22b6015c236903293cf18244f3431394be0c4a4a7cde1129e421253fc24d04b2427252fc24d04b23e6a346c68d06fd285e5098ae1085a2baa05ccf7d04a23e32006c00d0171281e0068a068c2f003430b4277801a09da465c00d1195169600685a485bf003416f4a09801a28224e4c00d1391280e006911692ab00344aa46d3801a1b4a4efc00d1561133e00684ce80b3003402c407f801a01fa254c00d09511ca6006872881ff003407f49c1801a41524d9c00d1bad26060068d5492fb00348d0496d801a49da2b5c00d0ad5028e00680a292af00344ab4947801a3afa49fc00d128d24e60068d68924300346964613801a184a484c00d16c123fe006893891f3003459e4833801a20ca46bc00d1f05228e00689c0912300346b7482f801a20ba1fcc00d07f106c600681b08bbf00342ef4881801a3af243fc00d1a5121c60068870906b00346524825801a3b5a3ffc00d16391c0600687008fab00346ac47cb801a31c23e3c00d1a491ec60068a828f0f00344c04013801a004a2d0c00d0b411e0e00689208ecb0034484474d801a235a3a5c00d10fd1c3e006870e8c4300343104749801a1f523a2c00d0f051cfe00687488c6b003431a4733801a2fba398c00d0e7d1bde006923e8da3003439846a1801a1a82348c00d0d2119d600686748caf003432b4063801a018a2bec00d0af914ae006852a8a53003429443d5801a0f521cfc00d073d0e4600683908233003408c437f801a0dfa0fec00d03f91b2e14c96ac8a870aa4a16429f801a0a7c2a146bd968e145a339c00d043e3ca2337c517080234fa242cb0f291624fc6508ce8828f12140a3462b801a255413c4623a42e4e1a2fac017248d166602592288b2f4e6418486810ed65c0c35e8b79058a24422acc00d14125932277c00d1b3a1bfc93044c783fe0804262c08d14bd) (q (ReplayFast.packedGroup 6 0xa0c0d581b503f91d465e18be31c0a2f6a3a6d27b26ad1ce63ac87531a251ca63278ef08e0b136493e81d2824f049cb00431f86fe0c7c3a447039d0a36e474e46d586ea1dd234accad085e32a22f7c0432a0d139e397925085bb0b74af843d79446294c1eb44978c9e47a2218d43914d1078e02b835d12e9071e3b486290c0e372cb6893472b0e0f341e5922b0b0e4ed44fd8015002e01444ea88710e7618ec5278b712a9207ac0f181c712b50f6e13782b087af28cc53682fd14ad0f4e54c81f686b3125c94f4009a9fa3fd4004807d878205ba004d00100fa3dfca7e8ff5001253f47fa90012006187c03e8f7f06b23c6c13e803918663f92004c3ff0806002203ec3d7200201f478d900329fa3fd41de8ff707a60d647fe83fd0bb63fe21ebc07d1e3653f41e08ff480fb400c07c803527721f0c3c7879900f90f4e8018fff07a63c6c2968f7f04fa0a047f28ff30072096c2eb86f114bd0f4e8018fff0b5a187c2b78359077a00241ca8ffd1fee0ffc299858d07ae1b2ca0c822907b610c41e986d48863225c91a85b50d1e1a5402b86650cc61c1431a43db9ffe400c7f986690de22c544828b1887af3dfc40e8fd480133ffc8018ff9080a102c2ea80091fee0ef41eb8f1b0072096c52f43d78de20a047f940098c3e17542b7841307ae205c458800907b63ff440a882087af17544188823252a10c41eb84e70bdd14c6b018db686b33ff4026853106b11b5613d8fe485770aec40b45318c92400435f8dcc876f0edc28e44a58d5a2abc32d865d0e450e8e35588350d710db615381d2866703e42bd95130f0a1f0c004955e85571d7c3a88e7481eb0aac19983a3155a03d45728671055e284c3a68ad70daa2ba41b6842b15c2182421f8207094a16b448285308dab4fc415543a3855603d4572833309661b52155c0f515ca0ccc39483330d1e2ab474d8aeb06da03d457286711b2e22ec40183a315ae1c0c575836d066603d457286710d1e2ab474d8d971176200c1d182ab15ad0e8e1b6877307451ca62588ae286db0db457587290e722b5a1b6c36d0e531ca4199436d855a2b5a07ac74d01e90cce1b6878d06662baa3c6c78d15c223ec576478d855e284c215836d95da2d1c57440f595ae0234509814f06da2ab407a8ae105b62ccc5748aed03f62b8a3a6c2ad15d61ce604687039426150479046f5842a0c2c7318d7686db2ab41b682fb06062bb418a870286db02345098205029e03d457082db16662b3437a8ae915da19ac1b687fd116a10bc2998aeb0d4e16b46e5472986062ab2381caeb168e02347908a128deb1d743af86d515d503d620880f5142e10ac36ad3f115d11966592843f165d140e0f089ea85b33cc4026870324560b645a186f485b30b64798804d0e0648ac18dc6bf01750b662bf8f31009a1c0c91583bd0daa1ca4b6382510636140c89588f706260dec2ca827d050242c46f985d70cb2438434582d922791b5634c96c48a073cc4026870324560ef49258c690d320c6c36a946f0e5244ac28186c32af644f2394d06f1e620134b63922b0daa0c6c35f8c928e073cc41de840307fa0c4c38188f70a0641bc832906725da4aa2381ca7f049a09642b0908a8a070944895878d22650c6e37a857f1e6203ec23e847908ce120435f894f06320c6c47b804d077a140c837913d2256047c361859500be2df48998abf0f1a104c32583130806321a281cf3108fa253c23c8319009a0ef447b84810636119c07d869504a241a4832811f0d86419c5be8413190e140c20183128deb5af48a942378dd611e411b46d584a2325a31bc27b1f39164e3a282828b1308540a68de48ae315c412d89da8a4f22f43e995148a1f137492f8ba90dbd13a69da80530c7648a428886ee889b15fc3168819097e229c45788390f8a284422644558a4e18e4af141b38366259a206c24513522ad21fcc91714d50de61bc837b23290f260278588876f4edc28b41f98e7207e454f84e915450c7669a959e85df24cc49542e7ac9223aa0a8c77d00c1048601382c304f1003e0a8863b06860b440908021004e0b341a4831d0e0a1bfc110800f0e7a5a3417b82e7079a52243a6845485cf02341738a06801f0a0431d834305a2009c16692fb0e1236bcae583490e0a1bfc1108743155e29dc3948c4505de4f04b48840d1cee164c5a583190626253c007831a82a30a04384863b0442161c1a182d1059a36bc00c80270cca48ac0a8840a8393102c925417d87d6102a0a8c7050dfe1d0c4068ece81c70d3431d80e3059a0b440a8817d0042009cae5820b132e072438186fd1cb2082c0b682e78e520a6c158860901e5038e0c09413076e161c31d822107f20474173834b0416483c04f82930cae038a173c3f9023a48540c09413076e161c2c1816302ca0b9c09e88ff07910fe60c0941304fa30721dbc03b27b5090648b86f4846348ac00c955280770d3401d4073850a08c4391403b81ca00ec03982411bf50df631b8282848301cc01d80070cba0a0c105813b027a090442d946d04ea06b413b42418076015432d865d1a8d01ce01d865b0cba01cc0df946d00aa351a039c03b00e602f60038d6c80e700ec08180d306f900ee35a86ad0ec24b1c003808d00e6033405e80d318fe09f429083f9088e00ec65f801d0dfa4c6c3d2898a80e7082c04686ad174e01cc223857d0c56) (ReplayFast.packedGroup 6 0x36923c7c58f1d5e47ec1e095e90b0e18e43c1c08d00e6111a2c7ceaf23f60f0448b87830f1e18142c795e9003a27ea2dbc5870c7609022c7d1fb1d5e0ef4184878326ba18641e0868f008600fc7be80b91f123e347c2858f0aea16dc4458813125258f23c7d1fb1d5e1da41e086288f07245c2a9855f13a91d4ea11968f0c511cce10284ac8ce752c4330c0a503f918ae04392b28b47182c30495ee895b1d4c25689b489d3507c92542f5a8d2168c21242b385ca0aca160c41f16fa047475341f783ca5c8a089c99f112d037e2748112814731ec21086390c7604aa002c005002300441de808d078201340038b4702ca059c04480a30582561c7558b6f01bd028e044804d000e02340518a090062059c0af8011168e0ef41e0895703a609f41ca840303ee37743b486292da22ce46648293890a42e20fbc16501c20ad40b38b47061202341588db503ee0a5c33041f7800e42e40fb88cf0ec225cc2d541f78c565aba051c011056a02240b3815f02ca2d1c1de808d0782013400381f701460ac433982f5050600c4148829307b60a54399899b0a2e3b647618b6e8147059c0af830907821da447d8b7f0112023400382830c525b443c18c2b01460cacb294783843e58e2339c089009a05940fb80e100220ad40b38b47077a023400382b105ea0a0ca1c80310526198633a86728c5711ec48f4617885a33fa17ac78314120a0a159c08902ce090c14b8a07043e185a008c01102ca0acc2c393db000e198c4bb858b2926073c026816701120b041de815f12c61aa491580e105ea0ef41e083ff080637744b9841f0ce50bd6003828312aa00c47498e31044a0a4461c42b3811205941de808d0782013405d82f50565115e156830c85eb2ca475c8a3115ce0e54164839b2d2a02ba159c0e105f6037c6e5924f056626148c3918921ca2294315810d0f860ab439492848567372c927884305962bec003934712b236e43048375217e0c3469b82c32a420a0c1ff8b4b130a5aba06fc0071d7228c4573839525620b2c1649273073600c40fb845718f50046044815f02ca0ef4046804d292a50649e293f10a82198c39682b1061a50e400882f905220a0c201835e8023021c00382b310863764165801115c632545538991187900161e08005292a2d1c3914005877a0f0406f8dcb2df215342c386650cc618ec4828b810009037e1de808d0782001c06f86610f1e250c1ca8799292625dc33281cf26ba265431d82f48f332fec542478f877a02341e0878e8cc319843c7d4390562271c391c66317f602ea06fc089077a02341e0804d0d7e0ad42c3922b056250e433086bf00fe0a4439687610506351c5d480c101be4d72330cdf311cd00166f985871b96493c1b480052cd237743304673811a28548bd891e8a9b2fec18d4005800641e48b39185230e4394339928d2aea0b5c2a6888b000a34c238ec3e318f519ce8b391852aba461a315c6eb090e2ff2222c07d0d7d08de0b780071bf601244f742138c76003c33341b584ae38d417d8e331c7606d42c282fb201906d610982fb088a06d439e82991761084e7b382371e2a0ffc20182131eb63c147b28f610dd62fc420983bb1eb108de7b2857f27721f043df88a1252a08dc7b083fd0bf315847ad4237846e3d7a2a7c1cd1e1e03d2222c59f0b06001c31d8365036a199c33285e11326485a1d0cb2d24762eda188c14d2a3d0a7e5068a51147a5c6c38e4225854a519a10fc0890116268a0a8c209124e2b72090c6632e36015a048c72d0e6a1cf4a1d8748802b245c39181508007000c0909142800700547a68fcf078245140488281221e09f485791470de236b444a889f113649243e288a1043e000c0219243134e0024142830f0622437c08e95cb22922064112913920d6191477e934e843f024413e90af228e36b444f87c5143104867e780910a9e49ca048c08d088a0e8430c8091228e15ec7d6803f0bf20e84154829f043e00547a6854f00ca50aca60855d0abe36cc090879f05a117e68a2906b2d8e3b242dc43a181220a7c7d6803f002a3d342a784450bf25b1c1d083bd209517e613d821f00ca0a44158942b2982157410a814d1b660ddc6ec862a888b00547a6804d1f9d0e868a291472aea449a14fc091228a42bc7d6803f228e07a630f8c32812300547a6809107824472048c3891f9d00567e78091228a01d400a4091a28e16b403a83cd0a9e14b46cc8fad0f7e4a5495481e8802b3d3401c8015050209f488790af228e02448a4926f0dda1efc94a8dac812300548a3857b04fa42bc140910f1e9a00e4a6f91430de200d66d694cb113d00567a680150776449c02d837b1f5a00d48a38f4d0072153c1998e0b27021aac04890af053e19cc31d8bb0812303e499c933b088a0a1418781092b6a2ec201acf4d1f5a03e400a83bb224e016c2a7899922924a3c705859f27023c1c4ec8425228e0e842b08091225e42bc2fc829104f657341fe890a802b00547d691470af60eec89386191e9a153c13e90af006a07a68fc912e806b4a9c04a81e9112900568a38015225e3d3401a861901f215ec6ff4015855e3d342a780f90b9a1e3c5148e0b12f2005409a478fa28e3d3407c80350c320ff48a18eb5221e15ec13d8e39215d1e362bd91208eeb0d3c49691aa8eb353f48549121260e3e920dac59f043a228c19d41b38366))) (q (ReplayFast.packedGroup 6 0x9c6046813b1b9e070410581ad027a0a0c31882b109c6024404392190c420e7c3d8801b01b60a741388e0b16464a8a14ec6630dde19ecb7c4271930a173435f4181921e000a048c08d122e04ec09e818101220e7c477834104e2494c14e828284e30394046832704e20ac41a28091061a04ec09e818102ba05941a08e55010e082c259852f122e1d044c287038cc6387c36eca75006d14be95588ff1bd10c9e048813d027606041568087011a245c1cf88ef146100de7ba91ef006e425a138c341030204ec09e820b02f6596c46a89970dba377a048c341027609c414183270a5e0242370d38925891b363c782f68d532f3c19a8bbc812304ec9c18091258902de09d813d122e23bc05b84948d3751bc58980028ab3182c4c144658dc2278a1d0c46507410fe630483f8817b0d3405e415782ae4082081c1030ab113362a984cc87a31a0c4834345868a0f42344c5870d5117de31287d88047008401145a3855e168a25bc4b7253515ae2b58e788bbb245c3d44221844225b22ecc1651565169e90989d28b13014434d41558a0e05522b3c3631395151e53f88f681ef07fc07b44d9829a1a22266c55f1da512ce342894081ff058c07f4259801209641268fde88c31364242445f843a157c12485650c7636ca1efc519043e4caa1e8cc25055e038c72442d9a7e201f41568e77000601f416c83bb077a2624157916f1e620eb474242d9855e099c2c283c1201909a681b936684cf0f2c1de891700fa099c5a98e9d169e3a143629367268e50f45a681e503e603ac3b88763096605b43928b5484cf0ef403e82671b96493c8b7807d1b96000c13486cb0c521dc473b4269800601f496283d084cf250c1de94390562013404482670d9650ac7828243084a169c050895f0b11099e1de804d122e01f413381f30f3a129c8b789c284cf50e415896cf042a245c21284210ffe1cbc1f7837708c20b6436640c787b6031a07ed3b502dd01f603e8267276a161c07e816e80fb099c9da807c84cf111402981350d7d08ce186821724f1071611980f481fb0ef41c54099809201d4081964d2a0a29742ac808f0136025c08783c1077a108404c804304d2099c07e8575038a44d485685d70c3e0a04002822b0f7e4a54b94922b226d07162ba8043077a117c859912d0bba16342098b4911ee413411587bb102649341d283df092612f40e2913e88bf175402182d38c3e1e5a12ec281000903f605590b1226644ac6dd841301ea2d242938a7104ba07fc06c80fc84cf040c52e964d0136025c08783c101320ef4047804904ce096422f87bb0f7e0b4c9249295219e4744140857b134e175c002947b01e9117e02184cd04550b4e0818a5d2c9a025c08783bd04ce09641e0809b011e1eec92682d321ae432c2ea956285a70264021810314ba1564b26809b012e043c1e082690f864c9471187bf252a1eec9269249077a099c12c824d011e541445e932d05a6477c53f8281209a117422f42d38af6545492c80f52e5a4f443f08c4a84d3010c1de81030006099c12c91eb21a246fc8e5857b0826159c115426788421c0c9f88a428133043c1de81032c9a0f0404b80990da2156452e800904ce4104817902b207e175412c955c84cf040cb26810f0092156404c80970da20f04004922b00ae1afc34c80ba821f53f40874239800611fc004410f8502040ca82964d011e025c04c86d10bee349c52e8559224246b404d90c9233a043c812804322c6151c878864504d21764169823904ce0a140ca9552847349243dd823923660efc95595528bb3563c68d426982e608ac16882690f75043e81280430bb24694711810f0f461fac924824d04b2099c84391b3050a508a2fbc10314ba1564b26879f01365a9c04b80990da2002402185f729fa1de43cb45f782061564b26809701321b443cf8009008615ec04d808f14ba0efc07a94fd0bee08aa3cfc1032c9a025c04c86d10136023c2ac8a5d2a0a349c48b80f50f3e0efc40483bf0af6040ca7e85f7125608ac12680431fb2167c4ca936f0a86250a2fbd23d0f761efc924924d252a17dc3e989a7066e0a043d247d3a182558c86147a5a16a4564ab291568f3f03d42bd81032c9a025c04c86d101362974a7e923d0f3e010c11587970f761efc92492950c3e431c8cd82812ae245823cfd4fd20460964593478fa7061a14765473993da2f3a1b5c36b27da1ce2100c201040a28322f0c5e10bca14aa125c7610dfe197412547418b86394231fc63f0d411ae65e58bd318962af233ecf330005199e6518ccd204a12048db46618c4a1ae220ec41d122e18d429486668b77245c5be458f808e00fc7df43ab87c6216c3a043a791de00c4330925083ab154c2af867d1a8d00060008454805b010c0044001805a010c004803f1d5e47ec000868f011a0ef41e089171f0a1afc7c6858d0b0e09642ba85bb1116204c1d592390922124c20884131f123e1c31c96d70d8607544ea88e6805b3abc8fd80010d1e0f0401683bd08aa010c01f8f891f1a3e147c789f90926187c2c683a707551156021963c805b47ec75783bd16d63abc8fd83c10f1e1154755802d06fe1dac2c7808d088f28c4a1c8446805b02348fd8eaf0f1e1cb4448802d0cf6116422a858f07821e7c3cd8eb88f3f3aac1ca8d7d07ce1c74aef879989fe28c222ac7cb0d5a27ec1de86d708aa) (q (ReplayFast.packedGroup 6 0x148446e816c80ff4f3c03f407b802601ea0f1c4d9298100460fe86751095002e13b915502ca47bc00883c1236e08ec0f190a112de002a008c27722aa059402b91ef011602240b3891723ea0a848db823b214200441598a09001600c4086820d08d211ec8f191f30cea49cc2a989d8854347d413b915502ca47bc48b81e3199a002c15082b3214109de17d8271078253f48db423b82be05940b3808900ae08ec8db8667054209dc8fa42a184a22e8a11dd1ef011a0ef41e091c523ea0914128823b0f7653b211dc8130fca353440f85b1125208ec208849123a6478c14284d5107a07f2008c16500ae09dc12291f5122e3f4c8f782a1077a4714159800b021a059402b803f045608340f887bb08f611a40cb924d002247cc8f1827b0d864364a8b91d2854347bc8db83c303c64b9c0054277878246dc0b286671ab509c634d831a848b15ecb444221872e0f44b2742118c4e1c1c3b3808d0fce0ac2106c5751ba5072e08e8013027d071e20a8ea08383216c36041bda68e03ca0ddc013120106ce0098d6c835b09041629652835709b42c941a988ca0d920c4d3331cb60eec6e5417f811a245c290808900c212520b8c01310a9055e009820b122e0c8a09ec087179904ee08e85350441049e20e83b881ff335482e40cd852e51a205bc0272275027e48b818881230d1c009820b26f220fc06982ad010e01be0468eb8806f004c105816b042203340dd401380de023448b813b027a00dc4778013055a021c069894280df023448b813b027a00dc4778013068e0ab4043920b0cee024401b8013068e0a0c90c85650416023448b813b03da027c70885e50aba04f40bd81f32ca623bc853936104ee245c182837513a21a3201bc013054a01bc0f581b3122e04f403788db030605fc0d68091002600dc1d8937d068e0ab4708808704fa58e457794590aca0ae4a499313016e05941ba85a702ae235a05bca8d063229d4590914f00160b5c84d406f802600dc70880870da20e7c3d8834b0cc6261470586dc806f004c1a38091027604f4105925305060a9401b8ead04e209e201bc55d048a0c14540872d06ed004e048820b122e07040099253006e01bc148827b0bb2484c0b8406f841604f409d8091002600dc03781b303d6056c0a6921d09520f2a037c1ed02f61c542b187c6806f00dc0ae8013027604f404691a3041a06ca01bc165002604ec09e820b006e07b40bd8bb51e5900de0ae81650122082c48b81fd121206cc0bf80710522152ca2c86a10795004e05b813b027a082c48b8037050606a484a80d313fa004c0378135078901be05b80370506034c4fe81a90416245c09d82a1212900de09381c1069a00dc03785cd01fe2e246ab831513f622b207fc5cd0ed204ec07f927d28e257a444840ff8e6e23c2037c1ab0122070409d803724e2049c043891700de03fc1b481bd038e072c93e87350bc61b6c61c87411e61072e9a786410aca155c31e90730d423cc20e3ca1d1fa106f609e89171406072c50e8df081ff06ac04881c1027600dc9388127027a082c48b89710dee4e34186903711c2072c66596cb281901be0d58091038204ec01b9271016e04f40938559041603fc0378971061a4b52037c0b7027a04ec0938559035602440e0803724e203fc037834d122e28749a784d30c7a1a8438140ff82ca13640c0406f8356070401b8127122e136c93e85e30db61d04b684037827a04ec093834d037a02340e08091010e245c03781c71b1a23c4207840b0cc6072c07f83bb064e0bec1a28037151a02ec3948afa864f04ec037812701fe189c38781c7038206f420783bb1cb6024449088f1010e4e0c14ec90f130a000a07fc1c1037a071c093840b03960d3403788f101fd072e0d581bd0276082c48b89c90ec903fe0d580870416245c1e5870300261c9405080ff0f623cc41b441c7816e04f409d8127069a06ac0de81c1010e064448b81cb038e23bc47d85e901fe1d2c79883690e05072e30c85cd026a198c4a58173126e43547e691f30b1e0d620e3c1c707e60fd42aa89c9277a0f320e3c13d016e245c0de87d100de04ec093834d06620244043820b0c52352c0e381650dc2072a0e3c171079a142458d924a80df02dc09e813b024e15641a681bd0662070404389170c4a181c302860900de1f44205829d038d0a8600983ca838f049c31287370e5e1cf409e813b069a06ac048820b038d0a76205873d02ca217cb7c81cb921e24dc4a58750838f245c1e68171038e492c58d82a080df245c1fd801f139202840378908824f0234158808d016e021c3f640b7838204ec09e80870416023448b81270c6209bc0f581a90306236c1548089016e35cc2058942824f09ec09341c986d2000a093c27d041607040489521027a021c046909f0396484c2aa856507b617940938e5f03260a740b280b70392103c15b8cf6853b082c0e081cb027a1e04044932a84e318c44aa814d0f8d07060e081ad0276373c09e820b122e0a0c31882710f0e1f1c392814d12a909c6046813b1b9e070410581ad027a0a0c31882b10122021c48b82710c0a09d42f287250cae004c14e83270f96524a193c2830bca023415884e326ee0c9c1a285e12b0d0d162ce8984864f0bec32c8c851c3e178405d8729006d0a7648b813b027a06b410581c11b9e0a0c13882750a4207f447786311341) (ReplayFast.packedGroup 6 0x51520fbc53903ee14ea17ec34f08e10bd6001800908d212048a0429b921e0c3433e42958d5e1c0420542938c8e01ca02cc665292618e402c426d84da260a109cc2705fa31920f3d019103e3f62073ca450426079a03fc07f01cd032e13d8b76815b000c88690db22120e84885407f8b9a01fc5a3806e80ff17342e2807f011a09e414d932b052a03044f082810562160c48b86ab05ea004c13e804f168e4be4451813f0326244439b80ad0c2a047c19296331456032c3378d6b05250a56046891700fe171435886ab04f20a6c81b932b168e1734009858325f2228c0568591242a0a5410a96cf054a270448893a710490a5639b891705620bd414a895b05050a6e5a386ab0d6217342e28013122e02241e0804b02c20c6c204840f0746277c4e4862105360f84267431b811a245c13c80c113c21ffc158829b114501fe48b82790b0605bc04483c101ce17142e686b10d5602fc1af831b00fe02b43a183a30a52101436f86bc863709e40b780e70b9a0d7c05f85c501160efc1e080890a0636c40468917063608543ff92b1064e0a9496889e108110c9e48b88a286371aac2e685c5122e160c158943905ea0c6c41782a28637160c39b85f700e618e431d8d81125a256c0708af71b921ed217ac65b00e614a2176c27712910b4668c8955072202941ec412b82564d9a153c57b1c190a662b283e318c109e635a80e78b06039c4bb8665292615a417a421d811a2a12109c95308560c9a0f3c31b18b503f60f380fd01a1079e0f383bb01a1079e7a9821d1e8a0e5c00182791e9e14cc1098f430de2079c00488c708f6066c580940b160d079e7a78f530af60a641ff81e71e910a667a9857b1e9e3d0c3788007000614cc2c18f1308160a0c0ce85e7014e4ab44c687c328e221b47a5846309f9084e10e8f45000609e47a785331e8e160c1098f3d053200242548f4b08c612e214cc12d02dd09e610e8f451e8e3d4c1fe94df1e923c4c20994fb10521f14a6f93b91e2508761c483c4842300fc4eb41e7850209f47a18f370bde1bc456f83dd0012041694c8f3c81a353f47a2406d8b021e3202ec06d00ba0d24046821080bb01b406883490b0a155c2aa821d121a172418682ed00ba0a64380853d011a0d7c1e28077020a0eb44a1405d853201b40688349043a155c2aa890d061a0bb4380805d00d904165f982b7023e051a068c06d06921724498806d01a209ec14082850b0a1d6206ac40f00ed03460368349292a08742ab8555121a172404680bb14f20c0c403406d81a201b408240d18aae079cb4a87f30b3e2764389805501a20b4497d802101aa508c94987b905520a9c141933308023a2c11fc425146103463f9805517620aa4153829105064d2cb8a921d2a0a50e43dc8a3080db0a4415382a90aae079cb4a87f300da08fc141858500aa03441af83c91d72172c11940d1843a03440608031254a01941e2423f85220a0c15382a90e26015406a84010f723c1451841058aae079c38985552846007c010827905a20a0c0828bb5096e023422441058fe6155c0f394230aaa007c13c82832d2a01b408282118b920ac2036c59f00aa0a946e294232692251c010806d06e6301206ac019004e0084a119293054e035414141e78aae0d0c2de8713042209f404683430db21c4c2de920919f6079c1c382b123020d0c36c832901a208fc31145bd8db20d0c38645a7922e21ec1ea459da5f630e2006c2170019164e6cf93368a4b17fcb84435b86b60244561435b856a2fe41ad8349152615042178cee86b72fe41a58b4706b630fc2178a5a86b70a941ad8bf9168e291406c81ff0d9205dc2ff874f0eda10bc37a8cdb12461494614458f842e521c03b456380262ada2acc8012db514be28880130a13034c2de44f5875a0f8442844db80264d5a26cc2b128465a3c48244d585620dbc14144d3828e01da259cfc909ea3e62150c4b1054112a6009877e88e324b4002441593460cb2090c6e702410c8e30d960885eb189c330426b968e247a12fc14f02e101de12f8077189e02341568b5a84bf01dc2a08c4e80ef023453989af06c6081420a8c93064634ec3fc87f100ee4fc4043821719220ac407a842d18fa18540789495283218ac21184cd192a13441f682f5255e097c135944f187901de20a808d06460d8c4d78c8f19ee01dc21f916f029e5acc254407780ee138c28f89370026082c0c189650e4d01de0468b5b08e2308c20a8c93011a29cc10283231a761fe43eb87fd116a2d2c4d7807718fa5c2c154835a80ef0d8c03b916f029e12a61d693f91cb60c343ce40778c12193403b4471882a023453983230b8e32440468cf70ec6323c6498a73040a34ec3fe88b5135e5acc8b78c8b087e360c271864924d61c2a232c08d19ed10565a38414883b004c7464415811a33dc47d8b5a87a7022404583d287eb186c374888887e7085ca5942f5852e265c4294069848601a417a43db8182102a0e0c76d03810ec648b8740873352541a7435f811a01bc2a082b1077e50e41af437780262eba107c3ff083d05d63b3820f02e908a6009822886970cf415a40bf802602fa0bac2a502e90c9e676830316c90c8e5a5830319250c6e5ab8303196d0c1633d864685af180492742b395f6142c5eb42a1811a0c5c23b8617197909de5858b17095e2c3211dc39908e108360458089122e))))) (q (q (q (ReplayFast.packedGroup 6 0x4360538d17122e27dc15881c107d6250a063c0bf00a6031c046810d0d7e4ed4092891700020ef42c396e5146250e41d54125a06e1cc2086c0bf078240dc4e040c7817e014c3989037077a0f0468b841f000202e6b72808f811a28c203cc0010815005618f808d1b4601e42c3863b011e58c476e8df91f26009c00a8ed10f95023e03c863b062205b203cc4451b460004185928701ba01e400096e5011a0c8448f407980025b940468bf717f21d6c9438b8917ba245c6ef897d0abe155c07289f50412121411e8ed5085e2a2c5498a6314aa2a24a2484ad28420d4c33c880307e90006047807900020c7c18480c7011a2d1c05c80e51bf204341fe95e9015e28c2086c0790612000405c80e504c902e60478001018e01e418480b903a20b341678125087a03b205ccb4700f20004184860e811f000406383288003031c0008d4b011d02d62bf8244811f2d1c000808d011e28c405783fd1d71023e5a3808d146201e4029801302c60c843984069a87201a2000c0c72bd2000439b80c700f20c2c48b8587011e0ff45a380b500f602e44fd8ba90a2e030c69f8b5f05fa032697c932e817307443c140b5872e023e2c394df00021cbc06393bd151e48ac03d932f002e023c9e2851c811f0744384935506f9000648b872f0e7a17f439b86050b0e20cc9f880790612395c30586070c12186406380010716599c9154001811a245c00e858700f227eca6f80c707fa0e5c08a8001021a02241de81671ad63b640c8817f0192023c51080b50aea094405c81331fc22ac484841338baa1e5a05ccf97211a0d6482840b5826602e405a813f238e422c11a90f6817327e405c8ab11f8904fe20980b50f26204c92685b129f64272099cfc3238646e42bd8642822b023400981631271043648b8dfd265e082c78c40fb804e005c13640c780f20eec2e686b7278a0234063839722ee0d0c03c40c78b0a0e6c06340dfa87203b2063c0790782031c04683bb285e10842e686b7278a28c2063c5c5077601e435b93c50b0a09e4357808d122e014c0098163277a04542549229027e4be41cd8731058235acaf785170b360a542c5829280f3245c03c85cd0b0a0eec2e283c1017e2d1c5b5816f2656014c1cd807f1aa6385406393991aba117478c40c780f20f0481b816f0b0a014c1cd932b011a17342e28b47017e245c25488a325f22d745af82490a2e112c2cd40798d7e01e42c394df01be4e6468b88f100a60e6c5a380c7011a40dc1e59251243a4892063cd1700f21afc2c388f100a60e6c5a3808d077a107c51840798d7e161c99b850302de0134547839b00f214144fd84e080f3345c35f858702de352c05f804d07362d1c04689172b8e145c15a81d103aa031c1b2407182ee077a02ec05d00e240a424091bc80e311a4233805680bb40ac8e08475237500ce02f803327660f144c480fb04b601e403886b727020dd4119805d0da901c612380711742487407d825b00f2263c0a3837f04c6132c1f98b090612145c02e938081f710c47b58f1f09023da202fc033028e263c271805f00f24ecc3658065174204342d49469243a55ac4ec8309017616cc4c481ef01f60dd45e78167140e022c0fd8675043e00c40bd8c11073206aa086c03300be0f0a03cceb106ba32ea02fc147011a017c1ae83bf2d4a4f3ca168079061201945d0810d06bd017e1df8e8100be01e60a380650b3e2e849e7942d00f204cc313898080bf02344c7814706be017c841806517424f3ca168309021b10dca1c87991185017e1af9089235e01942cf8ba1279e01e41848985086e13fc9754033845a093ca7e867d0cce03ec22480332d52015c021805f077e04344688a18821b465c4c78147045a39746a68491233e04cc086405f931e186431286270e7e1d042e8805700861e5c3334033845a093c22480fb0cce263c0b9825100be407c81181e700661894313873f0c321d042e8818519fa09ec6198fe8830b1bb415340338c4e03ec0198eaf077e28242e685c30b920ab43cd8089006209f409481850689079e80f8667028e05cc1af81e71d5e0efc20090192036104c15f922f2465079e333901f06be02344c7814714321eec3e087bf1026228494a82bf203613243fa85df1fde18bc1b782190dda195425883bf03cd0dbe1b7816702be0ac4339863707f50afe1af83cf0baa226467e828108110436264953916a2177c21b802701da14ac30a83fa80bf199c4c781470902010c758848908ba0efc8778379232a0434317805f08e21eec3f1877708820afc04785d10bae175418790c52332548426494b4891312241df91948913165402f849108e2553c3dd4471a77e199a224cf691eee3f1a218c35d091109361268f348193220406443b38a3a147c797417b82f6236c0fe40df80a6037a04bc11f07664d3a006c403022a06fc2a9851d011a06fc4e78bed2a0a025c9e2800d09ce0ee21d4c06500e20f2a1d1c6df13c90e4620d834108610c7e02981ca85a3004c4ae40ff922e0a0413c85850782014c1dd8551011a03fc08e853504f60c7cb03898309a903fe1b7815d0026058c0298c3920e61cd439e82d107224dec1cd827b01fd0e464ad834f03da0ea21b9d3491dfa48149a7431f8c4a189c18f43438b9a03b2172c2e506e60dd452c43299a9616dcac3432786560bf2192c2e529810c6e31787cf15b2) (q (ReplayFast.packedGroup 6 0x9f404b8f1480b73d947ab8039034e3cac08b827d00b63c5208bcf651e7200e42ba861f0bae17cc08b8895113e49243e283cb007215d4a3482852611045e01c85750bae17cc44b92352cfe16e479540978b5a001404b82dd0a5a59fc1e5946908660a140988f38812f15d40028f6504b6173a003c0530b0e00e400394df23f20f2c04b8575002648a497c94191be2045c0dc8f5b22e2096c6cc84850dce06ba0dcd2a9112a227c41c87c51b323d7c7b08f5d1e7e118c1c94117a31a461c8ba917f0a66045a0d7c61f0f7e1ef494a923510ad04de0708f150ac23d6c0878f6107fa1b0c03b807f0595043e78a8199026e121c08740e39ebe038c7b08533035e01fc7b3871328322542071c05301c506be02981af01c63d820d7cf5f08f2043e03f8f6681c71614319839b03bd02f603f8dca80cf245c935406380ce01fc031406780c60a045df406389ae1d8c9a382af00c6019c9f88e8480cf018c3b19347046a0abc2858a2080c70f343b19347055208d403185050182241414082ad0c0e1b2c11e8dcb0092245c1e1961500ce246c1e88e690062115c4879361021209644a782390719018e1e6810f046a06bc0dc8763055e02f406f80631412015415481bd140d02f63b18235038606bc0df81b9055e015415682a9017a08f411f86fd01c623e4122cdcb187108fe11a81c300aa2ca211ecc7f165108d61c1828100fe38f2109c2810e2104e63278671096204e20fdc439190507e67a994fd0c3e15847a28f511e920ff4a7a41ef890a145c79740818c3e02042b78c1683cf02349f5411788c6253204bc639012d016e1c480ab050610cc1e3403980720014a7e9160807346447b1821300b659fc0fc8b3103de41f42bd808d022e45ac01c83ff046a106c20c8e9d0a8222a201cc57b00b659fc7b18039044e1eec92681f9166207bc83e91730f1610b4a8a81fa80b7084c2bd81f91ec600e404681e7166208f413e90bb0bae089c3dd9249249a016c3c2842d2a2a45cc1ff81d30b123a7211ec3331f75079e10981f91ec600e40468e3303ce038411e8fbb01f208fc8c5824521761e5426a4245811a0a4415882e5159226aa11fc57b06a2236211ec2130af607e47b1803904fa42ec11587bb2492493411e808d2a2a08fc8b9423d811a104411a9173117a104c142946922d508d61ff869303a5084e2bd8f63080e458202dc05b0be216a48b541f99ec618648c8857b03f2458445f881110164a5494f90bb04fa084a0fcd1910af65b447b18039046a07e411e423f806e074a0fcc2a923221864046827d1f7603e46ff917311c62b24751964b1dea462c72f973703f108f68c886191ec600e461990ba846b4644b688f6305520ab411a8fbb04fa42ec2eb86191c4a38ccb3f8d370ed21b4a11ac2a9046a444c11e967f07522a7211ec0ab03dd08d605581b503dd07ee13e90ba83df46447dd81ef000a0ccc7b141efa85245820f3d67f1c66079c7b1919122c207bc8b58013232200e4987881103f6084e3c88fba83f7013c9009229230a047c87483a122f907bea348433050a0a5c85d933910763eea0f3cf63007259fc8c881e728d210cc14290bb26723eec0098a1906da1eec95d917283cf00141e541df8bf23c520e8c917009209f420a40df81be07440d582ad121d07461058013292d0706288850881bf4fc448b80df000626140d5c5cd0ab5063e0c78c148353319c537842b18f1063e5f8842b14a1061621f838481bf004c04480de82f70bfc0b9c21306020c0c60f416b98e629942158c5c827f1d8c48a4133805601da093c5cd16fd04963648986821b004c3a640df9b6228e2065d0371059031e5b28b57085628b205cc01502c2058c029820b042a07940f080012dca023448b80b90b0e4ed491484a91712143c063859306560cbc13e840b2b9a179c266801d12b5031e03f92f9276a161c48b8d17079607541dc9251038e074c32d8485069e24b47b0918d231614b47dc40b9802a058c00086bf07760234b7281e51aa608fa00ac0b9018e026c2548b8902ca004c02980012dca02341e580150b0e1ab4359873125f2049c1d78a30802b031c00a93990172026c0b283cb243a12a4009830b00025b9404689171d5657a4b79830501960b4468084851e5e3a744738395172218440d440cb94f259fc7978e7b1c3d02e600080b9018e0eec06f40a7873e04640c7409b818e0004b72808d01360ef4223409b813e031c185801527320004b72808d122e0434053805103a6244c1ed809b1b6a250a053c001013e52cca1780c7002a4e64b72808d122e032c2c382790d660f2c90e80a701da3b7c3e58635054617941b283af1285029e06380152732032c13c83cb243a52cca17932f013e000448b83970816244c0539401050603b4b198254819705ac0a48001265e031c18596e5011a04cc06582830562049475c40cb8b8a031c48b80010b0a1adc4f9809f021a4cbc1858015019504ce00080c706160054b72808d1d565bcc75c809f021a05ac48b83970816244c94180a7050504961cb8630821b1b9420e40c7821a031c0b7804d013e00041e089170d7e36c43ff83db24550436063816f009a027c00083c1266e023448b816d029e052435f95531b621ffc28180bf002a4e64b7281d3014e0cbc14180a7077a345c21286bf0b0e013448b810d29821c5c152824b05f9) (ReplayFast.packedGroup 6 0x35647d8041055a1824a1793670776086c4c48905075a05bc17d93f107660da46bd40ad9c3e12cc05683f4816f1b940e940ad81f23dc416e8f72814b262417b4041814a02b43b887630ede23ec3048013016e046c07f8609004602b43b787630236035402088fb0ee2029405b80130e56147c09a811d05d6139c0e5832a823b3ee404b80388237010447d80ad0ede1d8c3b880a5016e004c395872d0c12008c1fc83950236047c08e866308520cac0e382fd125a03c402d813b0afe00e404b825b14ea3ef209dc6630c1249cc107853528d20eec2428c390931010647d80ad0ede1d8c3b880a5016e004c3958609004601041fc811b023e04749d3832b09f224b44f384851e19010647d80ad0ede1d8c3b880a5016e004c30480d5008203fe3bd81f481ab004c28e4041815a1dbc3b18771014a004c06a8ee51f72457c8c68627008258ec2bc88ad0072204488887c510b10356009851e816f004c0278053274e147c28e866312963b948c740a5816e035413d80ad0ee21d8c3958609004603fc075882d0c12008c056872b0ec61dc413d80ff0ef602dc05289c928020b6400d40ff80262804018811b2c4903560258053003502de05687710ec61cac3048023002605740b1834f016e0e9c273811d12b502de0298627115902b647d8609004618a42e185c900fe02b405b804b00a60ab400d83c504f604ec1d68457278a004c0ae893f12f210dc1ec83e307da145415b8076815b1824314807f0b92170c47d8023177e0ab44bc80d5002609a41ef801b0096056c1df936709ae0c0c08e892d0d9a243c05640d58c1218a42e485c30276008c0b288fb12f20aa4156807f177e4f14009815d01fe013c0298283274e115c21b85e704e6179417586bb106e15949288d6301a903fe0b1815d00264f1430486290b92170c09d802302ca23ec4bc82ad00fe2efc1d385810236047c28c8457125a10dc61c85650e6a03541dd853b277903561e2823b0836113c1ec851704fa035205bc8fb0c1218a401185c912f2170c13d80b702ca05740b1813b01fe0f1422b858108360f6205bc6090c5202dc134c3c1077609a205bc013278a0ab447d86090c52008c2e489790036056c1df859906ee0bc405b829c8b0304641d3457f8b920ec429d83e3077610222b5c63d0d4115a6569839312f62aaa2adc763284e1d4a0dcc2050371143e4b9850e831f245c8da408d811a063a0d4c08d035105ae046816a818f023406343a3922e0e8a2a8c9171a1d016648b80588533245c14c412b922e04aa073c08d01cd01ae046806a86b702341ad426b811a09aa26cc08d09b102de48b80b68443245c1104011922e0042159c08d056514f648b8de28403023410040a3922e028a133c08d04cd14ee48b871c874f245c1d343df922e0f7a0a8c08d02a10a7e046829e843f245c10f4535811a1c12296c91715210f2604683c8894b245c252431d922e0c72295c08d24c914a648b9094881b245c2064521922e206a287c9170b55041e48b81068367245c0d9450b922e1e82284c08d1505125648b8494838f245c0e344f9922e19ba273c9171345138648b874682ab245c0aa44d7922e247226ac91710f90186046806087b3245c1ec44cf922e27ca06bc91701ad133648b8a94897f023451044b9811a287a25bc08d24cd12460468afa891302342b54487811a2982054c917015111f648b8d8c88eb245c69f4471922e2792225c9170bb111260469222888f02348514445811a2a9a220c08d12ad10f648b84f8886f245c8394431922e42fa212c9171ad51086046964c8833245c4774415811a24e2203c9171e210fd60468a3487af02341eb43f3811a1c621f5c9171b290f6e48b8b5e878f023459543ab922e37021d0c08d1d090e660468a4287270234507438d811a254a1c2c08d150d0e0e0468a7886fb245c6b04379811a28521bac9171a0d0dbe48b8d3486db245c48c4365922e39a21aec91719a90d6648b89f086ab245c4ce4351922e1ffa1a2c08d15cd0d0e48b89b68667245c665432f922e339a194c08d11cd0c8648b89ee863f245c4c94317811a249a188c91713a90c1604689ba8607245c3ce401d922e00720e9c08d03a50c0648b964e85ff245c36f418b922e062a172c917116d0b4648b8886859f245c42d42cd922e2032165c9170fa10b060469504857f245c3be42b1811a349a0e7c917039d0abe48b858a854f245c29040f3811a03ca152c08d11d10a560468a448527023451e426d811a2942132c08d147d098e0468a3a84b30234523424f811a292a018c917006109360468a0a849702345134249811a2892123c91706c908fe0468a36847b023418b4235811a29ea0efc08d1499070e0468a2e837f023452041bd811a28320dcc08d143506d60468a6c835f023453e41a7811a292209bc08d14cd04c602d825b0071045e899861f2269043e03f86c080e30d5403840e39e6201fcb4c824d1ea9016e02d80e31eae043c7a182791ece356c23e8f5e821f06d407194291ead038e7b2805b00fe3d9c071805b022e16149de807f1ece038445281370f85038e08b8f150af600fc02d80e301c222943e194ff021e2bca071c0e300b5045e7b2805100b6161403f8f67249615ec20183ff1ec23d6c3759259113a227c43687c5114a03842548f5f23263d7429984bf1009016e01c811700b6))) (q (ReplayFast.packedGroup 6 0x2fdc5d58c09004a3002015cc85174a10fc1b8401d801e166c3f98e2a801f01fc00e96e5001e08dc047400f859a003c015803b0f9605ba01dc02b0cba0abc1d783ca801f08dc00e803b0ec2003c0b1830900e625cc388804b0db21b5c07680fb010203c405340818076003c11b801d00e602e401587610e221b5c0ec8b8925f22d12039c30b046e1294498400f803a1d8499b8711069200ec97c93370ec20074388800f27321f540158237206e345c12a893080974be412187e7052e26ca015c02b00e600ac32d865d04821e0a015c01d0cba1d8403f804b0f960c2437f802b077a0134915940b0a1e019c034808e805701fc02587cb02ca007412982d11b4a00ac2358e2929fa26f2025c9050cba196c00e8d47266e39840ea81e1010251b400782cf0096013491580b902fa07ac0c7404b803a196c32e8d470102103c00e96e50e36197432d801d1a8e4cdc73081d503c20b3c340935d28da003c0cf818f011207ac0258e972c8624c20f5c14924b907861678d632aa65b5c00c823b07da48acb0a4081803a0a04a36401d8cb6197410d801c80e701fc68b401d8dfa1c243b081e100fe01cc38480e10ec2094c18f80010dfa1a3c37380390786168490e801d0ba2020423f894520e9020601c91872d5e02020f0c001056a01fc1e183cd115a058449e86211a5624c2039c709056a196c32e81e1048201ca0f0c709056a197437e87610e12096c5a386fd0ec20dfc33f803b17660f543a184e304a639b425781e1174a14145e141e184a600ec106842f120a589a0b6c1e103d607b40b686212655012e26e83a300964caa12dc74306fe24d413982ce84a7163c11b8344847719fc60d82ce846f196c32e821b8482169c482420f855a0d6a106c1bd27260a4a0bfc08b02fd06560ca83d2824b0cdc0924209802608da0fac01311f907c6009832081fb09e407e40e98aaa03a20f2c0130791002e0058f7a838f167c20641c5866e094a0dcc2ff0bb906560b288ca82e3155c22f4151a982526a0a3c695035d04ee236844c82670cbc17940e98aca14ea05bc01309c100ce20e80290026086c00083cc805300cc13c808700260c3405b808901160efc1e0850b02660ae4498835f01a650e407480288267008c09994b10552018209ac2fb00be12fa099c2fb08ca017c1d040b78026086c019c20b00260c242e6801501da027c4468033161205c42e08b4480671734105801504f20bec0438013077e02dca1c803304d504ae248802306890476009821a823703c44984111884624c2087c2a901e5042618b820903720542081cd211cce1a5a080d1a70d3a47c434c91e481ff0f6c28b4069a43a01a2075cc1912d22b2c7ed8bbc817f06ac05f40d78eda043a039c073126102f61da8365162200c205bd439065102a605481011b4d02b6343827d03a602b41d08099076502b6028839501820f446d3405580460e844e693328083037c00d40278b92009c020801b09520622020c089077e058472d924f087a0834296827506e9009e1548195055a172418a8db102de140c3d883c1077e493c21e8735017a009c472895a804f3954487829b0ee9008e02080b70b92170c0118027015a0ab49f888fb055e0154350807f26f61fcc06b801a808302dc01380ad003609e401182ad27e2010447d8077028e086c28e40b7804e02b41e64023804e02b41e68027008205bc2e488fb0c12008c4bc8027016e15942e482ad11f6182421b86270d2102de2e48041285e071a013c2ad008223ec304808b004e17242a183bf26ce36e42188db1016e0f8c1d8830d058e10da05bc041004e0efc9b38db104f217242e182ad27e223ec30480b7177e1d8c157834d099e0dfc06bc30d04f6035c28a40b7815a010401383bf26ce36c413c93f1016e147426940b78082009c1df93671b62022c30480eb1b72150c2e482ad27e223ec01180b70ac613841c8830d0f4e144c06b86a0816f0efc9b380eb0b920ab447d828116ce1e9c28983ed076218fc21b40279b962b343048905011602b415693f1008223ec0118027031e106423e819f105a0d541f78a070a26116c0998e770005009e3048dcb159a241404580ad055a4fc402088fb0046052405b802724a207940b680ff02060a043318409187237ac03b4103829207940b696d11b962d9c088937f04fa5524a1d859c81ff1824b688dcb120a03fc28e93a709f20a040e8859c81ff18244828619080a0422013c0b70292009c6e58acd0c12241404580ad055a4fc402088fb0046186407f841b092a0edc08193e30213147c8b78df482075b4430489050c32040c21081d107c212146fa83690c063b9a081d3a722de071207fc0ad078502de15480ad28d20f0a056c0410c1202bc056808b07820ef421889051b960aa49b38db1016e0f8407f89d9064a157c975812a81ff0ef49b3839513620ab447d830d18720b0c17e40d59f164104815903f103a3f7205bc041015a0ef49b38db105f60f04304808b086204243628905015e0ab49f888fb071648ac2a9856d0aaa276406a8103050218340c884e3016e07c402b40b780ee45bc05b40d5811648ac1de83c122de252c7e591c10016425c40e91ec816f3a0c21f8ca70c9e32a2056c6090046010405780b7055a4fc447d861902de50bc17d936723f60eb41dd89051312086c06a83fd07c2121479783690159) (q (ReplayFast.packedGroup 6 0x1645478587077a1a3c02680b9084618442dd841f01464ac407489310e6e03f488a822481a30ef434783c11b96493c4b540b985423b1a05bc3c102061584729402d801601f41e080d1077a044c0168117226644947d4857b05ba163405b85b51126223c3e29295253e151485686e7052250ac64c855f0dde44da016c02d0782372cac680ba805b044c1e08125005a0ff40008110805b000c1149419043a0de435f800f017209ac00a8649070a002401690990cd211ec10a861f0662121c3cb85d312fd04961de94391262085400a80ba8227013408983ff024714fc04e81f082270ef406883c1226615ec08b91250b1a16d4447929504fa387485640d180060f041de80d10ac23ec42ed8fa682230b646559169046903f69da811b081503460688095877a000c1e0827d01fa002408985db25520944855889520ca025492492410222269a089c27d077a0f0489590b1082636ec29388cd20de0446142830f089503f62ea804314321e5c3dd861f249a44acab290b081a3000c1e080d1020a3ec407e91530d7e044416c80770132079c2408d3d00110446201914b0a661bac23c8ced281633d207ec3c101a204147d8857b01fa4964a6f914b0de20972082c57b042103f62bd83c1112a227c92687c5044e48cc1de84132255034630f8113255102de83382512265002e03e83c1001644d41388089077a44b4001804d07823b348a6941901a214cc2a3904d24560ffc7d980b701f644fca38800916e6539207dc493135903460448003229a50642998b6516e6118c296913e801701f41e08003079e0ef4896841301a2151c032904d1e0a03ec004800b01fa44fc2498bea81fb01940b88503077a4134118845904c227ea005c00300fa0f0400586bf0d36120465b40fb877a0194826912d00060f0407d86bf0d36330424984a9227d03ee00983c122a20ef4896858d28e2166489f81e309260a441d282bb216503461de912d08260f048a883cf01f603f483881b701a209f4add40fd878209c41de912d000601948268f0528e22d64249913e81f70f041388587077a44b4209915100060f3c02680091b62028c02180d120e20194826817116b2124c89f887f16ae085c5b695da81a315d468f85b080fb01f413d80d080fb01f4789828101a101f67a98f370bae01f407d80fd1eaa3bdca0440fb807e3d4c79b85d705a63d42068c1051eaa03447a28f5301f63d2403e8f4f00b617bc004813b09523d2a082cf5301f63d2403e8f4f00b604142f78008820b03447a2807d01f604447a980fd1ea215bc7a48f4f00b61bc413e8f3715be04141ee411188164ed42a740fb80b601f47a780d11e8a3d4c07d800902220ffc78981231ea215bc30f89b910d2227a091c07d1e9e3c4c0ce8f530de203f40018f5508f214cc27e886f0f8a3262088c07d1e9e03447a28f5300b61bc416c93b51eaa1c4c0d78b75028e322430f8f51077607da07dc07d1e9e03447a28f5300b61bc407d8f5101fa1c4c08883ff17c5044602d8f5300fa1c4c7a7812d039a277207dc05b00fa3d3c0cd80d11e8a3d4c378861f01f60ffc7898443137103ee16c80f501b632b203ec111001203447a2807d1e920ff436180771e9611a4001407d81a23d1407d807c8237000498f411181a23d1403e858700a60e6c7a480fba9be3c4c2b08f5280fb03447a28f531eaa03ec20194d305b201f40018f510c3e2a6a07dcf13007e03447a2816f1ea63d542bb8561045607e47a487bf07fa4a5416c807d00ee15143278caa81a30e24068409f801e1afa00bc01727e203ec268809f29ea0e2c1e5855513921b4408d83f681f74f143958017042e027ca7a838b00a60f2c2ab808902ca048c23a409fa7e20f0c1af83c4802f4f14396872b0e5e1dac00b9419013e03ec66b925108ba07cc1818f0511e503ee03b82170a02134420d83ef09920e7c36884d50cc639dc3f4409f802e506403b93c50ed61dbc04380f5098e085c28081250222134420d83ef03fa0a9c045816f05f63b945f18bd9027202ea00cc3cd04f2263a00bd3c50ed61dbc397872d042e140403b80fb05f6005c04f8b45077205946e1805f0731005e9e2872b077a005c04f83b8802f154c2ae855f24964ef400b8019265e0fdcafa40fba73a085c962814b02fa0ef449880fb09a9052e1af896102964e820bec0771b36157c6e18b3702461fa2092c17d010e03d410b8b41034a31449f88c5503aa316438f81c918ae19c42d980771d0612c4315869f116622ac0928c31031a073c0ec8003061a046c4cb41d9839239da0e7c1cf02f90756a4a817c839f4fc422241c9968e05f20d2c17d27e20b6c222417d898a05f4629419f8142281a0bec8ed004611220b4c5cd2b0d052600e96f305ca3b1204fc2170b2e027a08cc26501c62f3c21680e3179e09942178bcd010e2f1c55e8bc501c62f3c132842f179a0b6c5e48119017619c43aa8bc31c8a2f2c25884ed08764f14a058cc317a61ae4363971b03ae1fdc3798ee90c36221208cc0e3179e09942178b471799038e9f880e281e3004c1148361032a1072071cbcd04ca10ac2178bc500462f3a053c013041605a40a581490a5102062fd828e80e7198c3b1807302c20ddc08c85a3034a2412039d3f1055a524c32480730036161c34481cf07d6243c0719333039101ce97c89770fdd012e1a6801c8077) (ReplayFast.packedGroup 6 0x12428384e305f6520c21f818518290106036804100530ab4014406d879a012400380410812008c1058089032a057c339810e80d704fc0244069800e186422a91cd18664332030c061140d014e029841480a3001c028406385520452028c2a91d460a0a027c989079501269f88023246206fa01bc27b1b4d00b608080ba8043067c0c740199ff62d12004c619005a002400c8d231a92455200cc2390059001e003804900c6008c00c8769024e17343148dcb0c0a02242fe96f90a56282437d8a0702ce057c24a818f043e061c1d5844105fa1af4202401985020ab40038089006e170c2e483c10032037c9f8802300c6189403f862704fa008428180cf023212fc4968e4d043246aa010c021000d00de1408019055a001c04480df00c65b440e8892d0e450086024816102b61d14154806106a1006600c828108ae5b44003806301120ab49f880e300420744154828b1d1e0bf46784021800e008c50482a902fd006600382790782008c0b286270f3604d42484007855a001a006c1a910ca12e2003d3f100d200dc003800d00a2170c2e4802300c60f14027932f0042006411180c700d610142a8809d24d2121431382810a322b44062406b880203fa010c05127e201a4006802300c601ac28b84cb00da2d14010856b269d01b6034806327e20034028806b0a2e132c03683c480d700dc02883c5000e00342e685c30b92008c202809d06b201ac036c4a30d4101ae04e8b45273a11740108c8107ce10da027c051078a01a4003800d0b9a170c0118457009e20ec900811525d2047c936406981a600de0038281001a0144011806300524fc401b82c10a3a0e8477282a915760312028c00d0b9a170c2e4800708ae00a40e980510502079413e82b105824cbc312862705520d743a980cf0e9230e2028c00d000e00a40e993f100a2170c2e48063080601a4242833301920d0a034c403000e003413c85cd27e20eec22b92ab0046018c09580bb011a261424b403789c6147c49b8183037500360069587006e001c156823300c60474035851d0a3e0a040068ee500d101ae01b8007055a08cc08e932f001a018cb6883cd072a47e4939827d09be1214140832d125a01a6070805b0072463c1648570806f001c156804f107607b40e58037061a079406081631b960aa40118488801b001c031800d0cc600de027876905524d1c08a400d80c6198c00382ad00c61da41848629268e5b445a38e57265e09f4140832d006e24b4b3f84be800f06ac031828104fa0ab4006806900364fc4b6881b303a6032c0b7932b065a15a4003854c80d3006c3138625001a0ab4154827d0502161448780a703a60d74962859f07be071a006c0630036003431386330a72000c0138984801b0f2c15494691e62006cb68816f00c6000c00693d306d2097c01180ac80cb02840794031801e0522008c1290c8a580c01882411a32004202ccc77154a06d2021d1e721fa0bbc8ea403f87ce592201ac0a100d500b603e800b002e00b401a861900863e94890807f224600fc9dc8c330f7e42a494a827b253a4422021c0350c3201b489083bf22320dec154942d20c601fc13e82810b2a448c85491090bae1e2418d862d21ba1a2c88d4035806a01fc1af840f0812000c021893101225b3c6a093a719f23b1a021c07f077e0224a1c8ec70cfa14b43f44035a24201b41af80c1009201fc13e8281224642a488485d70dda0c6c01a90dd008600240448a00805b005c005807d27e201fc891802d04fa0a0489090a922124c5c2eb889912620a143e6402da7e20d7c7d283bf224215044988285287236a498390a8802f01f4005801700d244847d2802d04f60164854402d802e00b40348065050501a60ab8098805b447c890861f0f6e418c4a785b905ba223c7d2929504fa38748544017a242005c4a7802d1f4a0164854806588660f0a02cc03f03d2447a016c065223e187c024827d215200b40b080c1078603341a8402d8012010c6194017a23e44843db82dd1f4a187c13e90a91c3a175c0a088972aba0a1491a91190b7251a4831400b80fa002c00b802c809b040c0828e52802f000c00b805907fe100c03480952832100c1ff83bd0782013405b80d3014502de06980b6812b0ef400183c1012a44c2051c68f017227142118f05014502de20183bd249e1cb439a821309090136347804d10a20e5405c814f2e4202241994069802e016420183ff077a000c1e093f12da2037c0318069012a121426f85350952140a04ad14b0bb644a2034c68f1ca644c4827846080b30b641e0801700b20ef41338541126250e41cc8095009a0f04729858709d2026202cc04d0245005e00b82d9077a1a3c02c83c1002e372c92780df2da24fc4001804d07fa022401189c505da01a42ad8663020604040cc8485001214b4238406981be4fc4176804d07820c4c18c819900120aa40b08414802f01641de80030782005c034814f094e1b0c1338229029e0ef425386c309561a0c39e92ab246e0f0404483010a5a0f8c1f385e71b620ca415180a280d30ef434783c10172271413383bd2872022402683c107fa0f841f183e5072a08a40518069285615244af8db115f1028e18c89312d9e121200bc3bd009a506416b83fd0d863b34a4a80872832150403b851b002e0bd202cc003016e016466193c480b303442c383bd0d1e)))) (q (q (ReplayFast.packedGroup 6 0x103c68a80091b964ccc204851709a20fa40028023079a0f0cb0a80890446154c2af873b0cbe0034013804900120f0c1ce800708120f3c014810900461fa4001838d0a1208f469d8477100220ac1548416801b00246e582fb258a00fa002c00502d201240038001081e10240048dcb0052008c68a8517018e00341f483cd131e022c04488ad12be0602006c049000e1024014840f0a2e0fa41f380091b9601541b440058092001c000840f0812002401480230a2e134433188f10c0e06ac1e6961502a60082000c0010cc6000401480190a2e00b401c958f000a01043018050800b01241cb839500320ff40148517007200dc016958f0002008c0638aab06d20034002805b01f209340e182492726092a020c009008500e601680390052012400c851707fa010425d4039805a013c00480510072025c021800d80a2001c0168fbd0002006427180090052008c06380bb140a003459f4051800200642718029004615a45698393087e2b52027c0490012000401480190a2e0ff402083690976180c021c0050261010601480490032145c1ca83970012372c9c68189249e114405e8275048d00b60148019005a38da01bc0092da2372c003938d01510036327800c80170a24005402d8052012400c851707fa0e5400496d10c1e0d3c13d80c3058a369c9c6845c8003000400cc049072a0024b688dcb0052008c003840b003200b43b488f1062220d42db863900a224ec4ad402d8cc60066154801900920e5c0e58009006e372c9a58037003205a40048029008205840a88f31119e00b2020c04900320e5c0148023082900fe0118c2107ae10ac0b940378032010c02440198012372c2fe80092da2372c014802300320bec0738037077a140c06e924f08ba256c193403780320bec0b74019800e01242058019007e00dc011800907964e74b688dcb0052053499782f908ba037426e81ef018d00fe1c480090052008c03a801701120bf4154821f00ca281a01bc019006e0ef49554037803205640048dcb0796029400c815926ea49b40048049000e102c1ca8dcb006e30e401f8d66806f002402740198712002400c807508ae005a013c2a900c1006622b816e801300a40208049001209e49f8800700320f04207851702ca008c09a82b280330024014804100924fc40138517000e102c00c932f00c61cd415685cd0046115c174895b00a1009e00480590092018c39a86270b92009c13c85c3099e2efc1fe803680b3018c0208027078a30bc00482790052010402493f1000e103c28b80190046263c15940198082009c00482ad0052008c9b0805925f20062031c041004e0ec4024800927e200a400385a50afa11ba02cc0490012010e1cb802300c5010601383b1001217342e185c90092001c17f83e70d4210241cb83bb078201040ae804311ea1332021c0270082012400383b107ce12a420440418092001c01383b107ce10241e083bb072e17242e182ff0d4219ac0dc800904f201ac01493f1055a042417d85cd0b5a50bc997804104de09d4021854b0a79010e22980bb0232261463140278aca00242e685c30b92009c17f86270c4a0df422b404185fe13741fe83da804f159400482ad0b9a1724011802707f6007c15494230c4e18943488436804f002402493f10b9a00a4003840b0a2e019c22b86850d410026014802300120f040b7807d00b2009c2b285f507f5009e2e482410092002403e805927e200a404c848507fa009c15685cd0b861724011862700820f7c2b4809d23050106024800900fa01649f88029090a0eec1e0816f011a0ff4156802700820b541cb83310396027402182571edd0276004807d00b24fc40148485079e0eec156802700824aac2e6802301ce04241e0816f025a09dc1f9920302f2068c3d6885d23fa505c68140998092002403e83fd0b8617243b1807f099d01f600483bb055a009c02092ab029a0aa41e0932b02de01241cb93f10b8617240148007081601f428b8067012a0ec46d3857d04f601fc3f940958396481203ec3db06de1594298402780120f04995816f077601242e185c9000e0254205807d011a141417f80270ad60c7203ec09500120f0403e800307764fc42e68023000e062411e847701f201fc7d38fb51f523eac2098467196502560248009078201f4001816f07764fc42e68023000e0ff402c808d031208f423b80f91f4e3eac07d8fae811b565cb97936080b3012400483fd05520f04995903702de0eec1cb85c30b9215441f483e7023e580c1b9853c80130aa4024801b011201fc1568007081e10249f885cd00463c8c032816d0da200249c1829b025500260038049003601fc9f882ad004610240448065081e05b43688eaf077e01d431286270b9a23946f5869101ce0ec42e8800880834fc42e6802316760f5c215817a8053012401480df00820e5c00381f509b604341fe827b059500a615680291b960104003805901e2000401983bd249e0124a41898480db094466840598082001c02c806d023603c2036c0070ac501660038563009200a46e585fd29060d3402c82ab26d6344409e40598092520c09580291b9617f400380f100920aa422b8341069a0cc417d948309c6141c48d805906ce10fc03688012e361fdc6848c4911a6340a02cc0492906008c09e81a900b205ac35184ef057a19c40eb813680db) (q (ReplayFast.packedGroup 6 0x1ebc01783cf007a37440d08331025a333c05782592d2a10ec324848a807b0f3c308892510ee211427284b5012601140cb803d091a1cbc21d841f075a0962022c92510ea1ebc439885d040605e42728411034604bc66780b104b21e4c21d924d152d00f61018331032e240c324848e807700b4001803b007a09b40698ab8807b00f401d8003052a1a3c0098120807b00f41e7803b0322000c01481a7049e0a5425a802d054a1d5434780511572198c13686c72e36014c30f861b0bda17ac0228e871f82220c33680b2808b04b4022828680a71b1c27291b7188e11cc46487f7104d014601d80d3005900f601d8381005900ee0018295049e00a40d384e5096a009c01a8925040621dc439884d0fae217401783cf084608fc2ff8ccf04b219c421d89ff093a0e740ee841f010236ec146402f82f2093c272802723fa130c12c843909f500a6001824f052a12d4013802d0eaa1a3c1f08029080a141c282803504da0a7c492887710ea22d44558ccf04b212ec19880508053009c01683e101de184412784b50d1e0e241cb8395031605541a1842504c200d4271843904da2494b8d8877108a122a001c7550d1e10bc01e802d004e000c1f0861101de2fdc0148389072e0e540c58343084a0984271843909523054b8d8ccf015e30044c282bf0916021442085bb1092120a014c02d004e2fdc1f08409080a02ac27185070a0a00d460a81ff2e3607145dd80c3199e12ec22e827f0dc5000e01e842f00061a3c5fb80272de22e0c01683ad256203a40a78acd1cb65acc110800520da1cf40468bab078608bc19d93b2800710b4217803d005a009c6048c0100060814347898517ee00a4017803509da47f446983cf119a108c5c193d51c9a2cba017cbf706c63024105801301a607046bf8c15151a30ecb8d84ac805310ec338868f10c2218c433884d0fba200c24e8025093600a40ee839d1c9a50e43e48aa11705000e08c842f007a3004604802d0eaa1a3c4c28bf7087600ec324971b182a1d9c0ba8cfb006a000c276802f0bf6186c30991d880770464048803d085e2fdc3478985023230043388c090eaa00d42768053182a00ec02a88d3005e218430e95be80ab10bc01e8c0118122fdc21d868f130a04645dd833f19f60b9c8ec403b807a10bc6048c010d1e26145fb803500a6305433887550c3e186c34f843511722eec42784270075014e27686710eaa1a3c37381d70cc6145cb888ef9064500f601e805500b100f602c808706a6016c7228057292a10b43478663007a506402e8c0f17fe2b1cb8d8671096250848f787fd0ff222d4029405da92a08143aa868f00ba2b3c6038671087612c40308d3b28a21ff4400864b0ca2213445a87f7093a126c35389e9028616bc36788de80c352547268b3480bb138c102868f2e361ccc19c8ac509621a94554405b80ae52542168bf117aa2f9ca0c850d09fe2b045f48be511820ce402cc5410231015ea4a842d05b62fc45ea85410232507c560805702162fa202bd4210ff622ac19c86c7130e2f9202acb470176021c3ae8363085a52545f18bd501ea3b9416d942117b21ff43fd88b51156014403b40538c3e186c04140518ce21be4b8d84b10c3e1a7a027c3090d02035c4d24001800203aa00ac00100290136000809a809300045fc404780022cc2021c0010d510106000836a807f000439c4039800201ea01bc001252d00d60008446805b000403740298002159a013c001011d008e0008aca804300045d6401f80022ef200dc0011709006600081de802f0004601401180023042006c0011831002e0008bde801300046054007800203b2002c0010705000e0008bbd052610bc5dd40018002148400280030002002402482ad0ec624143038dcb0afa001c2ad83cd048a0e54b01818917160f2a003c0010092002448280110ec6002c001801f001a0e5430384cf0d12001c2058e01265e1542008c001001201240018505079600040048763000a115ca13891b28d2000400480490006502c01189851c3e12fa006c0010ec600240248007081e1414738400b800a00040048763284e00a401188ad02c6014a002c0030012012400082ad0ec6241430394271b9615f42df801b072e0e541238005121e02540b74005801200044828003003616fc014800500e6002a002c00900020ab43b19427000a0ea426c4005801201240008003003606c41fe89050b7e001c79880bb009a1a6a001c009000a000c0008075002e15cc4828b390dce1864023838f1022202c3e292951aca15142a340058012000448280030b7e2ce4156875680070024000890516720ab40b3808b0112148412280030002002402487630a42115ca138023000e10241e1803505bd000e004804900020ab43b1890516721484122815f0112022c0b2816705f6181c6e5857d000e502cb68802900460e541de85b7020e0db4008838709c6000c02b80d506d20bb411e8477000a0e342848e6b187d00160368c4c800701241de80090002241459c8763055a148412285b7072a041c1fe845702ce509c0af81ad2da2181c04580890022372c2be836d02ca502c0148023000a000c25b40058002012400482ad0ec6241459c8521048a16dc1de8395020e008c15940038092000429080092816017409780b50456261403487bb2d163a42000c2ad27e200a402480070002) (ReplayFast.packedGroup 5 0x55fc0c384f52aa500160088003805e009c01d80ef0c22108c003800301760014183852316f6003c0c98583284604ca002c045005600bc21780270076108c5c180d9000602ec01e8c01000e00b45d581450096172c0028155258600d43ef81ff00e20d2c5dd404b800602ec015802f085e009c01d8423170617fc5d5803d180219e40a2804b008a00b499b8d1719ae0c0c90d404b85f60b8c1178004808b001c00180bb005e00b4022830b056a085405f809f002a3bba022c02b085e00bc00180bb004e00ec01e8c01000e108c1078c09008a013c5d581450cf22e0c06c85ff000a4b0c11787db05c6213417d84a1073a01fc6a9841e8077000c05d8007005e009c016802b085e0f8401d8867009600ac217802f004e00ec43187dd2de25acc5c180050a4a2eaa025c30b1802083c3d98c09056a013c05f8331175600d41ab814503fe05e427680f70f5500ee00180bb005610bc0178007004e00b41f08c09079e0d8c01d8a8d005e00ac2178027005a0f8460483cf000602ec00383630076305436384c1008a0c1201dc01d006224bc2719410800f00ec400804b0fee001a025c03b0ff21f5c017802b085e009c00180bb08462e0c2ff88c5045a16445d5822f165d001e0178007006a00ac2178bf7004e00b41e783e1181213b40228c82807700bc0038035005610bc08c8003017650849f78c1506620072003c02f000602ec013803b0846001a01dc003017600ec0034045887210ec27d8c00800f001c05f403b805e00ac2178027005a0f8460480030176012c60a86c7151a0f941e78bf702320814b788c010876130443388030ee64fb417d8331041100ae14a8003017600ac1369495001e1d84018802d004e093c48a85110eb6069c01a803b07e2096201dd495049e12bc78b8877109a009418f82628057000c05d8b470056069c00180bb005a009c1f0803b007b2ccc0f993fa807700b401581a7004e093c27883e104b212bc01d803d05260cf425d403d8056069c127802d004e0f842788259095e00ec3a786e7000602ec4078035066e05dc0ed80ab00f24e9a01dc11926da0cc419a84bb052500ae00180bb097a13ac0178027049e0fc412c84af0a6e00d405f80e505f60c2c184802a805f000c014cb470175000e00181bf000600a4a4a826d0d1e0a54b8d941f0a8206f41e3811909ee0804a0c84ff095a069a014c003049e00b43aa868f052a12d401481a709ca00ec1c48395005e09b4363971b007a0964338843b03ae122c62388470c3e22e4329403d804e00b41d68299080e493a017c02d072a0e2414a824f09ca12d401380db006a24940bc820310ee21cc43a884510ba))) (q (ReplayFast.packedGroup 4 0x840248013004613cc492800110e621ac66784fb10ba00241e781fa80270124003802100221a3c0028019040e0244009803f2ade0032000c017009212d40c8892510ee2134012849f00120e741f084bb10a2141400040138a5e00b2003c0490022009c01680052d66001c01180910026082c0698119038235fc00682e1003d001e0c880050022012425a800f004e00b400b801500120f8425d8001000e14145f04015802219c40248005124a21cc42e87d710ee213427984b5003210ac01389e911a647f421d8721079e233424e842303ba0a3400d4011801e02ec01a80bb005602ec007801d001a009c002804927ce200443c8019040e579c25783f1002d003e013800506620054008800f017600c402484e307e200dc2578016801f001400a81190ebe0cc400c855900220d34011800f0009004600a8331000a0064103800d005e02ec019880110f20042019c041023100be006801502320cc4013802d000a0fc49f38017100221e401780231d2a12bc024402f8026082c05f803901a6013417d80470066017c0244015804e00b4002833d06920d1c000802f017608544f08015274d00be0178004801f21e40074035856a0462017c4b5009100ae1b18331003a003419c804301ca008a008c9bf0091003e4928048800f0f845c389150a0a) (q (ReplayFast.packedGroup 1 0x40148005000e081400094950d1e000c006804900465c6c27b8339095a0024085800a800f000c00c4005810e00060018005005a009c0078011000e) (ReplayFast.packedGroup 0 0x100b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38779 : (runProg 6 (evenMask 217) (s38779,get4 s38779 0) p38779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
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
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h26 h38 h40 h76 h82 h84 h86 h88 h90 h100 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38779 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,Z7115,(R u1 Z3 1)⟩,⟨(R u15 Z761 15),Z4720,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1959,(R (R Z5573 u26 26) u90 90),Z1959,Z1959⟩,⟨(R u63 Z2824 63),Z6310,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3769,Z7352,(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4877,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2152,(R Z5791 u38 38),Z2152,Z2152⟩,⟨(R u127 Z3051 127),(R Z6562 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z390,Z4034,Z7629,Z390⟩,⟨Z1403,(R Z5174 u106 106),Z1403,Z1403⟩,⟨Z2377,Z5858,Z2377,Z2377⟩,⟨Z3213,(R Z6703 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z647 79),Z4458,Z7722,(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6091,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3324,Z6890,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,Z7133,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4770 u26 26) u84 84) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2025 u104 104),Z5604,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u40 Z2873 40),Z6412,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R Z7397 u118 118),(R u65 Z233 65)⟩,⟨Z1174,Z4899,Z1174,Z1174⟩,⟨Z2215,(R Z5808 u38 38),Z2215,Z2215⟩,⟨Z3093,(R Z6595 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R Z7650 u118 118),(R u65 Z446 65)⟩,⟨Z1490,(R (R (R Z5222 u26 26) u84 84) u90 90),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5956,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),(R Z6743 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,Z4534,(R Z7754 u108 108),Z693⟩,⟨Z1783,Z5499,Z1783,Z1783⟩,⟨(R u113 Z2632 113),Z6128,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,Z6970,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R (R Z7165 u108 108) u118 118),(R u1 Z42 1)⟩,⟨Z962,(R (R (R Z4817 u26 26) u38 38) u90 90),Z962,Z962⟩,⟨Z2093,(R Z5692 u106 106),Z2093,Z2093⟩,⟨(R u113 Z2955 113),Z6480,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3873,Z7444,(R u86 Z283 86)⟩,⟨(R Z1261 u17 17),(R (R Z5107 u26 26) u90 90),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2316,Z5826,Z2316,Z2316⟩,⟨(R Z3122 u108 108),(R Z6654 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z512,(R Z4242 u84 84),Z7677,Z512⟩,⟨(R u86 Z1534 86),(R (R Z5259 u38 38) u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6011 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3259 127),Z6817,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z716,Z4628,(R Z7790 u108 108),Z716⟩,⟨(R u100 Z1860 100),(R (R Z5531 u26 26) u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2678,(R Z6162 u118 118),Z2678,Z2678⟩,⟨Z3493,Z7000,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,Z7332,(R u65 Z115 65)⟩,⟨Z1037,Z4851,Z1037,Z1037⟩,⟨Z2135,Z5728,Z2135,Z2135⟩,⟨(R Z3013 u90 90),Z6536,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3939 u38 38),Z7575,(R u15 Z320 15)⟩,⟨Z1364,(R Z5157 u38 38),Z1364,Z1364⟩,⟨Z2347,(R Z5842 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z6680 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4404 u26 26) u90 90),Z7694,(R u76 Z602 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5292 u84 84) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z6040,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),Z6835,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4676,Z7841,(R u79 Z742 79)⟩,⟨Z1899,(R (R (R Z5557 u26 26) u38 38) u90 90),Z1899,Z1899⟩,⟨(R u113 Z2739 113),Z6264,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,(R Z7066 u118 118),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3633,Z7119,(R u1 Z8 1)⟩,⟨(R u15 Z768 15),Z4732,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5577 u26 26) u90 90),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2840 127),Z6328,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3787,Z7361,(R u100 (R u76 Z176 76) 100)⟩,⟨Z1142,(R Z4883 u106 106),Z1142,Z1142⟩,⟨Z2156,(R Z5795 u38 38),Z2156,Z2156⟩,⟨(R u127 Z3062 127),Z6566,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,Z4046,Z7633,Z406⟩,⟨(R u76 Z1430 76),Z5178,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2384,Z5865,Z2384,Z2384⟩,⟨Z3222,(R Z6710 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),Z4490,(R Z7726 u108 108),(R u79 Z658 79)⟩,⟨Z1712,(R (R Z5430 u26 26) u90 90),Z1712,Z1712⟩,⟨(R (R Z2593 u82 82) u118 118),Z6098,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3351,Z6895,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,Z7139,(R u65 Z29 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R Z4775 u38 38) u84 84),(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨(R u40 Z2038 40),(R Z5634 u106 106),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6436,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z244,Z3843,Z7424,Z244⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5059 u26 26) u84 84) u90 90),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2238 u108 108),(R Z5813 u38 38),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3097,Z6608,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z452 65),Z4178,Z7656,(R u65 Z452 65)⟩,⟨Z1495,(R (R (R Z5227 u26 26) u84 84) u90 90),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5968,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),Z6767,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,Z4546,(R Z7759 u108 108),Z702⟩,⟨(R Z1788 u36 36),(R (R (R Z5514 u26 26) u90 90) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2636 113),Z6136,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,Z6974,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R Z7172 u118 118),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R (R Z4821 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2105,Z5704,Z2105,Z2105⟩,⟨Z2965,Z6492,Z2965,Z2965⟩⟩,⟨⟨Z288,Z3878,(R Z7451 u118 118),Z288⟩,⟨Z1280,(R (R Z5111 u26 26) u90 90),Z1280,Z1280⟩,⟨Z2326,Z5830,Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z6663,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4370 u26 26) u90 90),(R Z7681 u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u86 Z1541 86),(R (R Z5277 u38 38) u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2514 49),Z6018,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z6821,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z720,Z4642,Z7807,Z720⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5536 u26 26) u90 90),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2685 100),Z6167,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3505,(R Z7028 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,Z7337,(R u65 Z126 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4855,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2140,(R Z5734 u106 106),Z2140,Z2140⟩,⟨(R (R Z3017 u90 90) u106 106),Z6546,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z3995 u26 26) u90 90),Z7585,(R u79 Z340 79)⟩,⟨Z1371,(R Z5161 u38 38),Z1371,Z1371⟩,⟨Z2352,(R Z5846 u106 106),Z2352,Z2352⟩,⟨Z3182,(R Z6685 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4411 u26 26) u90 90),Z7701,(R u76 Z612 76)⟩,⟨Z1629,(R (R Z5297 u84 84) u106 106),Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6063,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3295 127),(R Z6843 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4686,(R Z7845 u108 108),(R u79 Z746 79)⟩,⟨Z1906,(R (R Z5561 u26 26) u90 90),Z1906,Z1906⟩,⟨(R Z2750 u118 118),(R Z6276 u108 108),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3560,Z7072,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,Z7124,(R u1 Z16 1)⟩,⟨(R u79 Z788 79),Z4757,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1977,(R (R Z5581 u26 26) u90 90),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6339,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R Z7386 u118 118),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),(R Z4887 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2189,(R (R Z5799 u38 38) u106 106),Z2189,Z2189⟩,⟨Z3074,Z6572,Z3074,Z3074⟩⟩,⟨⟨(R u1 Z420 1),Z4138,Z7639,(R u1 Z420 1)⟩,⟨Z1452,Z5184,Z1452,Z1452⟩,⟨Z2394,Z5871,Z2394,Z2394⟩,⟨(R Z3227 u118 118),Z6715,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z671,Z4502,(R Z7730 u118 118),Z671⟩,⟨(R Z1736 u36 36),(R Z5477 u38 38),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2607 49),Z6108,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3359,Z6900,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3691,Z7151,(R u65 Z34 65)⟩,⟨Z923,(R Z4781 u84 84),Z923,Z923⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5654 u38 38),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u49 Z2927 49),Z6450,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3854,Z7431,(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5069 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2245,(R Z5818 u106 106),Z2245,Z2245⟩,⟨Z3108,Z6616,Z3108,Z3108⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R (R Z4198 u26 26) u84 84) u90 90),Z7663,(R (R Z480 u12 12) u26 26)⟩,⟨Z1500,(R (R (R Z5232 u26 26) u84 84) u90 90),Z1500,Z1500⟩,⟨Z2454,Z5990,Z2454,Z2454⟩,⟨(R u127 Z3251 127),Z6776,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z707,(R (R Z4596 u38 38) u106 106),Z7765,Z707⟩,⟨(R u100 Z1798 100),(R (R Z5520 u26 26) u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2654,Z6148,Z2654,Z2654⟩,⟨Z3456,Z6979,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,Z7299,(R u65 Z68 65)⟩,⟨(R u18 Z974 18),(R (R Z4825 u26 26) u90 90),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2121,(R Z5719 u38 38),Z2121,Z2121⟩,⟨Z2979,(R Z6514 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u86 Z292 86),Z3882,(R Z7480 u108 108),(R u86 Z292 86)⟩,⟨(R Z1286 u90 90),(R Z5131 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2330,Z5834,Z2330,Z2330⟩,⟨(R u63 Z3140 63),Z6670,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4378 u26 26) u90 90),(R Z7685 u118 118),(R u79 Z550 79)⟩,⟨Z1553,(R (R Z5282 u38 38) u84 84),Z1553,Z1553⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6023 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3267 63),Z6826,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4654 u106 106),(R Z7815 u118 118),(R u15 Z727 15)⟩,⟨Z1885,(R (R Z5540 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2700,Z6244,Z2700,Z2700⟩,⟨Z3522,Z7035,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R Z7341 u118 118),(R u65 Z130 65)⟩,⟨(R u86 Z1057 86),(R Z4868 u38 38),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2144,Z5738,Z2144,Z2144⟩,⟨(R u63 Z3024 63),(R Z6551 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4008,(R Z7595 u118 118),(R u79 Z346 79)⟩,⟨Z1388,(R Z5165 u106 106),Z1388,Z1388⟩,⟨Z2360,(R Z5850 u106 106),Z2360,Z2360⟩,⟨Z3197,Z6691,Z3197,Z3197⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4419 u26 26) u90 90),Z7708,(R (R u76 Z616 76) u108 108)⟩,⟨(R u88 Z1647 88),(R Z5303 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2543 49),Z6072,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),(R Z6875 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4696,Z7850,(R u79 Z750 79)⟩,⟨Z1913,(R (R Z5565 u26 26) u90 90),Z1913,Z1913⟩,⟨(R Z2775 u22 22),Z6283,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3589,Z7106,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,Z7128,(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z4763,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2015,(R (R Z5585 u26 26) u90 90),Z2015,Z2015⟩,⟨Z2859,Z6346,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z225 65),Z3813,Z7392,(R u65 Z225 65)⟩,⟨(R u88 Z1162 88),Z4892,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2198,(R Z5804 u38 38),Z2198,Z2198⟩,⟨Z3087,Z6587,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z434 65),Z4158,Z7643,(R u65 Z434 65)⟩,⟨Z1470,Z5189,Z1470,Z1470⟩,⟨Z2398,Z5938,Z2398,Z2398⟩,⟨(R u63 Z3233 63),Z6728,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z689,Z4522,(R Z7743 u108 108),Z689⟩,⟨(R u100 Z1754 100),(R Z5490 u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2621 113),Z6120,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,(R Z6927 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3697,(R Z7161 u118 118),(R u18 (R u1 Z38 1) 18)⟩,⟨Z935,(R Z4806 u106 106),Z935,Z935⟩,⟨Z2083,Z5659,Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z6472,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3863,Z7440,(R u86 Z276 86)⟩,⟨Z1254,(R (R Z5102 u26 26) u90 90),Z1254,Z1254⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5822 u106 106),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R Z3118 u108 108),(R Z6624 u118 118),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R (R Z4218 u38 38) u84 84),(R Z7673 u108 108),(R (R Z485 u12 12) u26 26)⟩,⟨Z1516,(R Z5239 u84 84),Z1516,Z1516⟩,⟨(R (R Z2501 u104 104) u108 108),Z6000,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3255 127),Z6782,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z712,(R Z4610 u38 38),Z7773,Z712⟩,⟨Z1817,(R (R Z5526 u26 26) u90 90),Z1817,Z1817⟩,⟨(R Z2670 u36 36),Z6155,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3467,Z6988,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3730,Z7324,(R u1 Z91 1)⟩,⟨(R u18 Z985 18),Z4838,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2130 u106 106),(R Z5724 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2990 u26 26),Z6524,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),Z3886,(R Z7488 u118 118),(R u15 Z308 15)⟩,⟨Z1355,Z5140,Z1355,Z1355⟩,⟨Z2342,(R Z5838 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R Z6675 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4390 u26 26) u90 90),Z7689,(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5286 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z6028,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),Z6830,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4664 u106 106),(R (R Z7835 u108 108) u118 118),(R u15 Z732 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z5553 u26 26) u38 38) u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2712 49),Z6252,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3538,Z7058,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z153,Z3762,(R Z7348 u108 108),Z153⟩,⟨Z1075,(R Z4873 u38 38),Z1075,Z1075⟩,⟨Z2148,Z5749,Z2148,Z2148⟩,⟨(R u63 Z3037 63),Z6556,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4023 u106 106),Z7611,(R u40 Z366 40)⟩,⟨Z1393,Z5170,Z1393,Z1393⟩,⟨(R Z2369 u38 38),Z5854,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3202,Z6697,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z622 15),(R Z4434 u38 38),(R Z7718 u108 108),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5418 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6082 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R Z6881 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),Z4712,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1922,(R (R (R Z5569 u26 26) u90 90) u106 106),Z1922,Z1922⟩,⟨(R (R Z2779 u22 22) u38 38),Z6290,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3614,Z7110,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R Z7116 u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),Z4722,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1968,(R (R Z5574 u26 26) u90 90),Z1968,Z1968⟩,⟨(R u63 Z2826 63),Z6311,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3771,(R Z7357 u108 108),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z4879,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2153,(R Z5792 u38 38),Z2153,Z2153⟩,⟨(R u127 Z3056 127),(R Z6563 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4036,(R Z7630 u118 118),(R u88 Z391 88)⟩,⟨Z1412,(R Z5175 u106 106),Z1412,Z1412⟩,⟨Z2378,Z5859,Z2378,Z2378⟩,⟨Z3215,(R Z6704 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z648 79),Z4470,(R Z7723 u108 108),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5427 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),Z6092,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3325,Z6891,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,Z7134,(R u65 Z26 65)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R Z4771 u84 84),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,⟨(R Z2027 u104 104),(R (R Z5618 u38 38) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u24 24),Z6416,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,Z7412,(R u65 Z237 65)⟩,⟨Z1181,Z4900,Z1181,Z1181⟩,⟨Z2229,(R Z5810 u38 38),Z2229,Z2229⟩,⟨Z3094,(R Z6596 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z447 65),Z4170,Z7651,(R u65 Z447 65)⟩,⟨Z1491,(R (R (R Z5223 u26 26) u84 84) u90 90),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5958,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),Z6744,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z694,Z4538,Z7755,Z694⟩,⟨Z1785,(R (R Z5509 u26 26) u90 90),Z1785,Z1785⟩,⟨(R u113 Z2633 113),Z6130,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3412,Z6971,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3708,(R Z7166 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z964 u84 84),(R (R Z4818 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2095,Z5693,Z2095,Z2095⟩,⟨(R u113 Z2956 113),(R Z6486 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3874,Z7445,(R u86 Z285 86)⟩,⟨Z1273,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1273,Z1273⟩,⟨Z2317,Z5827,Z2317,Z2317⟩,⟨(R Z3123 u108 108),(R Z6655 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4250 u84 84),(R Z7678 u108 108),(R u15 Z530 15)⟩,⟨(R u86 Z1535 86),(R Z5260 u84 84),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2509 49),(R Z6012 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),Z6818,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z717,Z4634,(R Z7794 u118 118),Z717⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R Z5533 u26 26) u38 38) u90 90),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u100 Z2679 100),(R Z6163 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3495,Z7006,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3738,Z7333,(R u65 Z116 65)⟩,⟨Z1038,(R Z4852 u106 106),Z1038,Z1038⟩,⟨Z2137,Z5729,Z2137,Z2137⟩,⟨(R (R Z3014 u90 90) u106 106),Z6538,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z328 79),Z3978,Z7577,(R u79 Z328 79)⟩,⟨Z1366,(R (R Z5158 u38 38) u106 106),Z1366,Z1366⟩,⟨Z2348,(R Z5843 u106 106),Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R (R Z6682 u108 108) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4406 u26 26) u90 90),(R Z7695 u118 118),(R u76 Z603 76)⟩,⟨Z1606,(R (R Z5293 u84 84) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2533 113),Z6042,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),Z6836,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4678,(R Z7842 u118 118),(R u79 Z743 79)⟩,⟨Z1900,(R (R (R Z5558 u26 26) u38 38) u90 90),Z1900,Z1900⟩,⟨(R u113 Z2743 113),Z6270,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,Z7067,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,Z7120,(R u1 Z9 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4751 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5578 u26 26) u90 90),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2841 127),(R Z6330 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3793,Z7374,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1145,(R Z4884 u106 106),Z1145,Z1145⟩,⟨Z2157,(R (R Z5796 u38 38) u106 106),Z2157,Z2157⟩,⟨(R u127 Z3063 127),Z6567,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4122 u84 84),Z7634,(R u1 Z408 1)⟩,⟨(R u76 Z1439 76),Z5179,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2388,Z5867,Z2388,Z2388⟩,⟨(R Z3224 u118 118),(R Z6711 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4494,Z7727,(R u79 Z659 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5453,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2594,Z6099,Z2594,Z2594⟩,⟨Z3352,(R Z6896 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R Z7140 u108 108),(R u65 Z30 65)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R Z4776 u84 84),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R u40 Z2039 40),Z5638,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2912,Z6440,Z2912,Z2912⟩⟩,⟨⟨Z247,Z3847,Z7425,Z247⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5062 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2240 u108 108),(R Z5814 u38 38),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3099,(R Z6610 u108 108),Z3099,Z3099⟩⟩,⟨⟨Z455,Z4182,Z7657,Z455⟩,⟨Z1496,(R (R (R (R Z5228 u26 26) u84 84) u90 90) u106 106),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5972,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z6768,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z703,Z4550,(R Z7760 u108 108),Z703⟩,⟨(R Z1789 u36 36),(R (R Z5517 u26 26) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2645,Z6140,Z2645,Z2645⟩,⟨Z3425,Z6976,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,Z7295,(R u65 Z63 65)⟩,⟨Z969,(R (R Z4822 u26 26) u90 90),Z969,Z969⟩,⟨Z2107,Z5707,Z2107,Z2107⟩,⟨Z2968,Z6494,Z2968,Z2968⟩⟩,⟨⟨(R u86 Z289 86),Z3879,Z7458,(R u86 Z289 86)⟩,⟨(R Z1282 u90 90),(R (R Z5112 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2327,Z5831,Z2327,Z2327⟩,⟨(R u63 Z3136 63),Z6664,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4371 u26 26) u90 90),Z7682,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1542,(R (R (R Z5278 u38 38) u84 84) u106 106),Z1542,Z1542⟩,⟨(R u49 Z2515 49),Z6019,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z6823,Z3264,Z3264⟩⟩,⟨⟨Z721,Z4646,(R Z7809 u108 108),Z721⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R Z5537 u26 26) u90 90),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u100 Z2687 100),Z6168,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3514,(R Z7030 u108 108),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,(R Z7338 u108 108),(R u65 Z127 65)⟩,⟨(R u86 Z1051 86),Z4856,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2141,(R Z5735 u106 106),Z2141,Z2141⟩,⟨Z3018,Z6547,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z341 79),Z3998,(R Z7586 u118 118),(R u79 Z341 79)⟩,⟨Z1375,(R Z5162 u38 38),Z1375,Z1375⟩,⟨Z2354,(R Z5847 u106 106),Z2354,Z2354⟩,⟨Z3194,(R Z6686 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z4414 u26 26) u90 90),Z7702,(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1630 u24 24),(R Z5298 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),Z6064,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3296 127),Z6847,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4688,(R (R Z7846 u108 108) u118 118),(R u79 Z747 79)⟩,⟨Z1907,(R (R Z5562 u26 26) u90 90),Z1907,Z1907⟩,⟨Z2755,Z6278,Z2755,Z2755⟩,⟨Z3561,Z7081,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3642,Z7125,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4759 u38 38),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 Z1978 40),(R (R Z5582 u26 26) u90 90),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2850 127),Z6340,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3800,(R Z7388 u108 108),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),(R Z4888 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2191,(R (R Z5800 u38 38) u106 106),Z2191,Z2191⟩,⟨Z3079,Z6580,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z421 1),Z4142,Z7640,(R u1 Z421 1)⟩,⟨Z1464,Z5186,Z1464,Z1464⟩,⟨(R Z2395 u106 106),Z5872,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R Z3228 u118 118),Z6719,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z676,Z4510,Z7731,Z676⟩,⟨(R Z1737 u38 38),(R Z5481 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2609 49),Z6110,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3372,Z6920,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3692,(R Z7158 u108 108),Z35⟩,⟨Z924,(R Z4782 u84 84),Z924,Z924⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5655,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u49 Z2932 49),Z6454,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3859,(R Z7432 u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨Z1235,(R Z5072 u84 84),Z1235,Z1235⟩,⟨Z2248,(R Z5819 u106 106),Z2248,Z2248⟩,⟨Z3110,Z6619,Z3110,Z3110⟩⟩,⟨⟨(R Z481 u12 12),(R (R (R Z4199 u26 26) u84 84) u90 90),Z7664,(R Z481 u12 12)⟩,⟨Z1503,(R (R (R Z5233 u26 26) u84 84) u90 90),Z1503,Z1503⟩,⟨(R u40 Z2465 40),Z5991,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3252 127),(R Z6777 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z708,(R Z4600 u38 38),(R Z7766 u118 118),Z708⟩,⟨(R u100 Z1799 100),(R (R Z5521 u26 26) u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2665,(R Z6150 u108 108),Z2665,Z2665⟩,⟨Z3458,(R Z6980 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3726,Z7304,(R u65 Z70 65)⟩,⟨Z979,Z4827,Z979,Z979⟩,⟨Z2122,(R Z5721 u38 38),Z2122,Z2122⟩,⟨Z2986,Z6518,Z2986,Z2986⟩⟩,⟨⟨(R u86 Z293 86),Z3883,(R Z7482 u108 108),(R u86 Z293 86)⟩,⟨Z1287,Z5134,Z1287,Z1287⟩,⟨Z2338,Z5835,Z2338,Z2338⟩,⟨(R u127 Z3151 127),Z6671,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4380 u26 26) u90 90),Z7686,(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5283 u38 38) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),(R Z6024 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R Z6827 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4658 u106 106),(R Z7817 u118 118),(R u15 Z728 15)⟩,⟨Z1886,(R (R Z5541 u26 26) u90 90),Z1886,Z1886⟩,⟨(R u49 Z2705 49),Z6246,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3524,(R Z7036 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3758,Z7342,Z139⟩,⟨(R u86 Z1058 86),(R (R Z4869 u38 38) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2145,Z5739,Z2145,Z2145⟩,⟨(R u63 Z3025 63),(R Z6552 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z349,(R Z4014 u38 38),Z7596,Z349⟩,⟨Z1389,Z5167,Z1389,Z1389⟩,⟨Z2361,(R Z5851 u106 106),Z2361,Z2361⟩,⟨Z3198,Z6692,Z3198,Z3198⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z4420 u26 26) u90 90),Z7709,(R (R u76 Z617 76) u108 108)⟩,⟨(R u88 Z1649 88),(R Z5307 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2544 49),Z6078,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3300 127),(R (R Z6876 u108 108) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4704,(R Z7851 u118 118),(R u79 Z751 79)⟩,⟨Z1918,(R (R (R Z5566 u26 26) u90 90) u106 106),Z1918,Z1918⟩,⟨(R (R Z2776 u22 22) u38 38),Z6284,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3591,Z7107,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,Z7129,(R u65 Z22 65)⟩,⟨(R u79 Z794 79),Z4764,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2016,(R (R Z5586 u26 26) u90 90),Z2016,Z2016⟩,⟨(R u40 Z2862 40),Z6347,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3814,Z7394,(R u65 Z226 65)⟩,⟨(R u88 Z1165 88),Z4894,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2210,(R Z5805 u38 38),Z2210,Z2210⟩,⟨Z3088,Z6588,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z437 65),(R Z4162 u106 106),Z7646,(R u65 Z437 65)⟩,⟨Z1471,Z5192,Z1471,Z1471⟩,⟨(R Z2399 u106 106),(R Z5947 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3234 63),Z6736,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z690,Z4524,Z7745,Z690⟩,⟨(R Z1763 u106 106),(R Z5491 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2622 113),Z6122,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,Z6929,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,Z7162,(R u1 Z39 1)⟩,⟨(R Z940 u17 17),(R (R Z4813 u26 26) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2084,Z5661,Z2084,Z2084⟩,⟨(R u113 Z2947 113),(R Z6474 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z277,Z3864,Z7441,Z277⟩,⟨(R (R Z1257 u17 17) u26 26),(R (R Z5103 u26 26) u90 90),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5823,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3119,Z6626,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z486 76),(R Z4234 u84 84),Z7674,(R u76 Z486 76)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5243 u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6006,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3256 127),Z6790,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z713,(R Z4616 u38 38),(R Z7782 u108 108),Z713⟩,⟨(R u100 Z1847 100),(R (R Z5528 u26 26) u90 90),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2671 u36 36),Z6156,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3488,Z6989,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3732,Z7328,(R u1 Z92 1)⟩,⟨(R u18 Z986 18),(R Z4842 u106 106),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2131 u106 106),(R Z5725 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2992,(R Z6526 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z309 15),Z3895,Z7567,(R u15 Z309 15)⟩,⟨Z1356,(R Z5141 u106 106),Z1356,Z1356⟩,⟨Z2343,(R Z5839 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R Z6676 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4396 u26 26) u90 90) u106 106),Z7691,(R u76 Z593 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5288 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z6030,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),Z6831,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4666 u106 106),(R Z7836 u108 108),(R u15 Z734 15)⟩,⟨(R Z1894 u38 38),(R (R (R Z5554 u26 26) u38 38) u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2717 49),Z6254,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3539,Z7062,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3763,Z7349,(R Z162 u12 12)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4874 u38 38),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2149,Z5752,Z2149,Z2149⟩,⟨(R u127 Z3045 127),Z6558,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4024 u106 106),Z7622,(R u40 Z368 40)⟩,⟨Z1394,Z5171,Z1394,Z1394⟩,⟨(R Z2372 u38 38),Z5855,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3203,Z6698,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z634 15),Z4450,Z7719,(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5419 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6083 u108 108),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3320,(R Z6883 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),Z4714,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,(R (R (R Z5570 u26 26) u90 90) u106 106),Z1923,Z1923⟩,⟨Z2806,Z6291,Z2806,Z2806⟩,⟨Z3615,Z7112,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7117,(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4726,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5575 u26 26) u90 90),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2834 127),Z6312,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3773,Z7359,(R (R Z167 u12 12) u36 36)⟩,⟨Z1129,Z4881,Z1129,Z1129⟩,⟨Z2154,(R Z5793 u38 38),Z2154,Z2154⟩,⟨(R u127 Z3057 127),(R Z6564 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4038,Z7631,(R u88 Z393 88)⟩,⟨(R u76 Z1426 76),(R Z5176 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2382,Z5863,Z2382,Z2382⟩,⟨Z3216,Z6707,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z656 79),(R Z4478 u38 38),(R Z7724 u108 108),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5428 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),(R Z6095 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3326,Z6892,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3666,(R Z7135 u118 118),(R u65 Z27 65)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R Z4772 u84 84),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,⟨(R Z2028 u104 104),(R Z5623 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2892 88),Z6428,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,Z7422,(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4901,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2236 u108 108),(R Z5811 u38 38),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3095,Z6599,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z449 65),Z4174,Z7652,(R u65 Z449 65)⟩,⟨Z1492,(R (R (R Z5224 u26 26) u84 84) u90 90),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5960,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z6747,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z695,Z4542,(R Z7757 u118 118),Z695⟩,⟨(R Z1786 u36 36),(R (R Z5510 u26 26) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),Z6131,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,Z6972,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,Z7169,(R u1 Z44 1)⟩,⟨(R Z965 u84 84),(R (R (R Z4819 u26 26) u90 90) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2096,Z5694,Z2096,Z2096⟩,⟨(R u113 Z2958 113),(R Z6488 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z286,Z3875,(R Z7448 u108 108),Z286⟩,⟨Z1274,(R (R Z5109 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2318,Z5828,Z2318,Z2318⟩,⟨Z3124,(R Z6656 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4314 u26 26) u90 90),(R Z7679 u108 108),(R u15 Z531 15)⟩,⟨Z1536,(R Z5264 u84 84),Z1536,Z1536⟩,⟨(R u49 Z2510 49),Z6014,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),Z6819,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z718,Z4636,(R Z7796 u118 118),Z718⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z5534 u26 26) u90 90),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u100 Z2681 100),(R Z6164 u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3496,Z7024,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z7334,(R u65 Z117 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z4853,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2138,Z5730,Z2138,Z2138⟩,⟨(R (R Z3015 u90 90) u106 106),Z6539,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3982 u84 84),(R Z7583 u108 108),(R u79 Z331 79)⟩,⟨Z1369,(R Z5159 u38 38),Z1369,Z1369⟩,⟨Z2349,(R Z5844 u106 106),Z2349,Z2349⟩,⟨Z3175,(R (R Z6683 u108 108) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4408 u26 26) u90 90),Z7696,(R u76 Z605 76)⟩,⟨(R Z1627 u24 24),(R (R Z5294 u84 84) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2534 113),Z6050,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),(R Z6837 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4680,(R Z7843 u108 108),(R u79 Z744 79)⟩,⟨Z1901,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1901,Z1901⟩,⟨(R u113 Z2744 113),Z6272,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3557,Z7070,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3637,Z7122,(R u1 Z11 1)⟩,⟨(R u79 Z786 79),(R (R Z4754 u26 26) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1975 u118 118),(R (R Z5579 u26 26) u90 90),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z2846 127),(R Z6332 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3794,(R Z7375 u118 118),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1153 u24 24),(R Z4885 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2158,(R (R Z5797 u38 38) u106 106),Z2158,Z2158⟩,⟨Z3068,Z6568,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4134 u26 26) u90 90),Z7637,(R u1 Z414 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5181,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2389,Z5869,Z2389,Z2389⟩,⟨(R Z3225 u118 118),(R Z6712 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z660 79),Z4498,(R Z7728 u118 118),(R u79 Z660 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5457 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2597 49),Z6100,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,Z6898,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,Z7144,(R u65 Z31 65)⟩,⟨Z917,(R (R Z4777 u84 84) u106 106),Z917,Z917⟩,⟨(R u40 Z2040 40),Z5643,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u49 Z2920 49),Z6446,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z258,Z3848,Z7426,Z258⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5064 u38 38) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2241,(R Z5815 u38 38),Z2241,Z2241⟩,⟨Z3101,(R Z6612 u108 108),Z3101,Z3101⟩⟩,⟨⟨Z459,Z4184,(R Z7658 u118 118),Z459⟩,⟨Z1497,(R (R (R Z5229 u26 26) u84 84) u90 90),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5982,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6774 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z704,(R Z4590 u38 38),(R (R Z7761 u108 108) u118 118),Z704⟩,⟨(R u100 Z1796 100),(R (R Z5518 u26 26) u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2647,Z6146,Z2647,Z2647⟩,⟨Z3451,(R Z6977 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,Z7296,(R u65 Z65 65)⟩,⟨(R u18 Z972 18),(R (R Z4823 u26 26) u90 90),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2108,(R Z5717 u38 38),Z2108,Z2108⟩,⟨Z2976,Z6495,Z2976,Z2976⟩⟩,⟨⟨(R u86 Z290 86),Z3880,(R Z7463 u108 108),(R u86 Z290 86)⟩,⟨(R Z1283 u90 90),(R (R Z5113 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2328,Z5832,Z2328,Z2328⟩,⟨(R u63 Z3137 63),(R Z6667 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4374 u26 26) u90 90),(R Z7683 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u86 Z1546 86),(R (R Z5279 u38 38) u84 84),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2518 49),Z6020,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z6824 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z722,(R Z4650 u106 106),(R (R Z7810 u108 108) u118 118),Z722⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R Z5538 u26 26) u90 90),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u100 Z2690 100),Z6234,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3517,Z7033,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3747,Z7339,(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),Z4857,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2142,(R Z5736 u106 106),Z2142,Z2142⟩,⟨(R u63 Z3019 63),Z6548,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4002,Z7587,(R u79 Z343 79)⟩,⟨Z1376,(R Z5163 u38 38),Z1376,Z1376⟩,⟨Z2355,(R Z5848 u106 106),Z2355,Z2355⟩,⟨Z3195,(R Z6687 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4416 u26 26) u90 90),Z7704,(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1631 u24 24),(R Z5299 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2541,Z6067,Z2541,Z2541⟩,⟨(R u127 Z3297 127),Z6873,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4692,(R Z7847 u108 108),(R u79 Z748 79)⟩,⟨Z1911,(R (R Z5563 u26 26) u90 90),Z1911,Z1911⟩,⟨Z2764,Z6280,Z2764,Z2764⟩,⟨Z3575,Z7096,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7126 u118 118),(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4760,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u40 Z1980 40),(R (R Z5583 u26 26) u90 90),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u127 Z2852 127),(R Z6343 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R Z7389 u108 108),(R u1 Z213 1)⟩,⟨(R u88 Z1159 88),Z4890,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2193,(R (R Z5801 u38 38) u106 106),Z2193,Z2193⟩,⟨Z3085,(R Z6583 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z423 1),Z4146,(R Z7641 u118 118),(R u1 Z423 1)⟩,⟨Z1465,Z5187,Z1465,Z1465⟩,⟨(R Z2396 u106 106),Z5915,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R Z3229 u118 118),Z6720,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z682,Z4511,(R Z7736 u108 108),Z682⟩,⟨(R u100 Z1750 100),(R Z5488 u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2610 49),Z6112,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,Z6922,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,Z7159,(R u1 Z36 1)⟩,⟨Z925,(R Z4783 u84 84),Z925,Z925⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5656 u106 106),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u113 Z2940 113),Z6456,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3860,Z7434,(R (R Z272 u22 22) u38 38)⟩,⟨Z1247,(R (R Z5088 u26 26) u90 90),Z1247,Z1247⟩,⟨Z2254,(R Z5820 u106 106),Z2254,Z2254⟩,⟨Z3112,Z6620,Z3112,Z3112⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4206 u84 84),(R Z7665 u118 118),(R (R Z483 u12 12) u26 26)⟩,⟨Z1504,(R (R (R Z5234 u26 26) u84 84) u90 90),Z1504,Z1504⟩,⟨(R u40 Z2471 40),Z5992,(R u40 Z2471 40),(R u40 Z2471 40)⟩,⟨(R u127 Z3253 127),Z6778,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z709,(R Z4604 u38 38),Z7767,Z709⟩,⟨(R u100 Z1800 100),(R (R (R Z5523 u26 26) u38 38) u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2668 u36 36),(R Z6151 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3460,Z6981,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3727,Z7321,(R Z87 u82 82)⟩,⟨Z980,(R Z4831 u106 106),Z980,Z980⟩,⟨Z2125,(R Z5722 u38 38),Z2125,Z2125⟩,⟨(R Z2987 u26 26),Z6520,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z295,Z3884,Z7485,Z295⟩,⟨Z1341,Z5136,Z1341,Z1341⟩,⟨Z2339,Z5836,Z2339,Z2339⟩,⟨(R u127 Z3152 127),Z6672,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4386 u26 26) u38 38) u90 90),(R Z7687 u118 118),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5284 u38 38) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6026,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),Z6828,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4660 u106 106),(R Z7833 u108 108),(R u15 Z730 15)⟩,⟨Z1887,(R (R (R Z5551 u26 26) u38 38) u90 90),Z1887,Z1887⟩,⟨(R u49 Z2706 49),Z6248,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,Z7056,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z7343,Z141⟩,⟨(R u86 Z1059 86),(R Z4870 u38 38),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2146,Z5747,Z2146,Z2146⟩,⟨(R u63 Z3031 63),Z6554,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z353,Z4018,Z7604,Z353⟩,⟨Z1390,Z5168,Z1390,Z1390⟩,⟨Z2364,(R Z5852 u106 106),Z2364,Z2364⟩,⟨Z3200,(R Z6695 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z618,Z4422,(R Z7710 u118 118),Z618⟩,⟨(R u88 Z1650 88),(R Z5308 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6079,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3316,(R Z6877 u108 108),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z752 79),Z4706,(R Z7852 u118 118),(R u79 Z752 79)⟩,⟨Z1919,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1919,Z1919⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6286 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3602,Z7108,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,Z7131,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4765,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2022,(R Z5599 u38 38),Z2022,Z2022⟩,⟨(R u40 Z2865 40),Z6348,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,(R Z7395 u118 118),(R u65 Z227 65)⟩,⟨Z1167,Z4895,Z1167,Z1167⟩,⟨Z2212,(R Z5806 u38 38),Z2212,Z2212⟩,⟨Z3091,Z6591,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),(R Z4164 u106 106),(R Z7647 u108 108),(R u65 Z440 65)⟩,⟨Z1479,(R (R Z5213 u38 38) u84 84),Z1479,Z1479⟩,⟨(R Z2400 u106 106),Z5951,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3235 63),Z6737,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z691,(R Z4526 u106 106),(R Z7746 u118 118),Z691⟩,⟨Z1765,(R Z5492 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2623 113),Z6124,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,(R Z6930 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R Z7163 u108 108),(R u1 Z40 1)⟩,⟨(R Z941 u17 17),(R (R Z4814 u26 26) u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2086,(R (R Z5673 u38 38) u106 106),Z2086,Z2086⟩,⟨(R u113 Z2952 113),(R Z6476 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3866,(R Z7442 u118 118),(R u86 Z281 86)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5104 u26 26) u90 90),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2295,Z5824,Z2295,Z2295⟩,⟨(R Z3120 u108 108),Z6627,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4238 u84 84),Z7675,(R u76 Z496 76)⟩,⟨(R u86 Z1528 86),(R Z5247 u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2503 u108 108),Z6007,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3257 127),Z6806,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z714,(R Z4618 u38 38),Z7786,Z714⟩,⟨(R u100 Z1848 100),(R (R Z5529 u26 26) u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2672 u36 36),Z6159,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3489,Z6991,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R Z7330 u118 118),(R u1 Z102 1)⟩,⟨(R Z995 u24 24),Z4848,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2133 u106 106),Z5726,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3002,Z6530,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z314 15),Z3903,Z7568,(R u15 Z314 15)⟩,⟨Z1357,Z5144,Z1357,Z1357⟩,⟨Z2344,(R Z5840 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R Z6678 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4398 u26 26) u90 90),(R Z7692 u108 108),(R u76 Z594 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5289 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6032,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z6833,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4668 u106 106),Z7839,(R u15 Z735 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z5555 u26 26) u38 38) u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2719 49),Z6256,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R Z7063 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3765,Z7350,(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4875 u38 38),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2150,(R (R Z5789 u38 38) u106 106),Z2150,Z2150⟩,⟨(R u127 Z3049 127),Z6559,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4026,(R Z7623 u108 108),(R Z374 u24 24)⟩,⟨Z1399,(R Z5172 u106 106),Z1399,Z1399⟩,⟨(R Z2374 u38 38),Z5856,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3209,Z6699,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z645 79),Z4454,Z7720,(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5420 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6084 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3321,Z6885,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),Z4716,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1955,(R (R (R Z5571 u26 26) u90 90) u106 106),Z1955,Z1955⟩,⟨(R u63 Z2814 63),Z6292,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3616,(R Z7113 u108 108),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z7118,(R u1 Z7 1)⟩,⟨(R u15 Z767 15),Z4730,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1972 u104 104),(R (R Z5576 u26 26) u90 90),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2837 127),Z6316,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u100 Z174 100),Z3774,(R Z7360 u118 118),(R u100 Z174 100)⟩,⟨Z1141,Z4882,Z1141,Z1141⟩,⟨Z2155,(R Z5794 u38 38),Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z6565,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4042,(R Z7632 u118 118),(R Z401 u104 104)⟩,⟨Z1427,(R Z5177 u106 106),Z1427,Z1427⟩,⟨Z2383,Z5864,Z2383,Z2383⟩,⟨Z3219,Z6708,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z657 79),Z4482,(R (R Z7725 u108 108) u118 118),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5429 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6096 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3327,Z6893,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,Z7136,(R u65 Z28 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z4773 u84 84),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2029,Z5630,Z2029,Z2029⟩,⟨(R u88 Z2903 88),(R Z6430 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,Z7423,(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4902,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2237 u108 108),(R Z5812 u38 38),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3096,Z6600,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z450 65),Z4176,(R Z7655 u108 108),(R u65 Z450 65)⟩,⟨Z1494,(R (R (R (R Z5226 u26 26) u38 38) u84 84) u90 90),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5966,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),Z6764,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z697,Z4544,Z7758,Z697⟩,⟨(R Z1787 u36 36),(R (R (R Z5512 u26 26) u38 38) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2635 113),Z6132,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,Z6973,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3713,Z7171,(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z966 u84 84),(R (R Z4820 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2104,Z5698,Z2104,Z2104⟩,⟨Z2961,Z6491,Z2961,Z2961⟩⟩,⟨⟨(R u86 Z287 86),Z3876,Z7450,(R u86 Z287 86)⟩,⟨Z1277,(R (R Z5110 u26 26) u90 90),Z1277,Z1277⟩,⟨Z2319,Z5829,Z2319,Z2319⟩,⟨(R u63 Z3127 63),Z6660,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z536 u12 12),Z4356,(R (R Z7680 u108 108) u118 118),(R Z536 u12 12)⟩,⟨(R u86 Z1540 86),(R Z5267 u84 84),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2511 49),Z6016,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3262 127),Z6820,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z719,Z4638,Z7805,Z719⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R (R Z5535 u26 26) u90 90) u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2684,Z6166,Z2684,Z2684⟩,⟨Z3498,(R Z7027 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3741,Z7335,(R u65 Z118 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4854,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2139,Z5731,Z2139,Z2139⟩,⟨(R (R Z3016 u90 90) u106 106),Z6540,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z3994 u26 26) u90 90),Z7584,(R u79 Z335 79)⟩,⟨Z1370,(R Z5160 u38 38),Z1370,Z1370⟩,⟨Z2351,(R Z5845 u106 106),Z2351,Z2351⟩,⟨Z3177,(R (R Z6684 u108 108) u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4410 u26 26) u90 90),(R Z7700 u108 108),(R u76 Z608 76)⟩,⟨(R Z1628 u24 24),(R (R Z5296 u84 84) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2537 113),Z6062,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),Z6838,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4684,(R (R Z7844 u108 108) u118 118),(R u79 Z745 79)⟩,⟨Z1905,(R (R Z5560 u26 26) u90 90),Z1905,Z1905⟩,⟨(R u113 Z2745 113),(R Z6274 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3559,Z7071,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R Z7123 u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z787 79),Z4756,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5580 u26 26) u90 90),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),Z6336,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z194,Z3795,(R Z7383 u108 108),Z194⟩,⟨(R Z1154 u24 24),(R Z4886 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2162,(R (R Z5798 u38 38) u106 106),Z2162,Z2162⟩,⟨Z3071,Z6571,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4136 u26 26) u90 90),(R Z7638 u108 108),(R u1 Z415 1)⟩,⟨Z1447,Z5183,Z1447,Z1447⟩,⟨Z2390,Z5870,Z2390,Z2390⟩,⟨Z3226,Z6713,Z3226,Z3226⟩⟩,⟨⟨Z669,Z4500,Z7729,Z669⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5474 u38 38) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),Z6106,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,(R Z6899 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R Z7147 u108 108),(R u65 Z32 65)⟩,⟨Z922,(R Z4780 u84 84),Z922,Z922⟩,⟨(R u40 Z2050 40),Z5648,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u49 Z2921 49),Z6448,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3849,(R Z7429 u108 108),(R Z269 u38 38)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5066 u84 84) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2243,(R Z5817 u106 106),Z2243,Z2243⟩,⟨Z3106,Z6615,Z3106,Z3106⟩⟩,⟨⟨Z477,Z4186,(R Z7662 u108 108),Z477⟩,⟨Z1499,(R (R (R Z5231 u26 26) u84 84) u90 90),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5986,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z6775,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z706,(R (R Z4594 u38 38) u106 106),(R Z7762 u108 108),Z706⟩,⟨(R u100 Z1797 100),(R (R Z5519 u26 26) u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2652,Z6147,Z2652,Z2652⟩,⟨Z3452,Z6978,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,Z7297,(R u65 Z66 65)⟩,⟨(R u18 Z973 18),(R (R Z4824 u26 26) u90 90),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2109,(R (R Z5718 u38 38) u106 106),Z2109,Z2109⟩,⟨Z2977,Z6500,Z2977,Z2977⟩⟩,⟨⟨Z291,Z3881,Z7465,Z291⟩,⟨(R Z1285 u90 90),(R (R Z5114 u26 26) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2329,Z5833,Z2329,Z2329⟩,⟨(R u63 Z3138 63),(R Z6668 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4376 u26 26) u90 90),Z7684,(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1549 u90 90),(R (R Z5281 u38 38) u84 84),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2521 49),(R Z6022 u118 118),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3266 63),Z6825,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z723,(R Z4652 u106 106),(R Z7811 u108 108),Z723⟩,⟨Z1871,(R (R Z5539 u26 26) u90 90),Z1871,Z1871⟩,⟨(R Z2695 u84 84),Z6242,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3521,(R Z7034 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3749,Z7340,(R u65 Z129 65)⟩,⟨(R u86 Z1053 86),Z4858,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2143,(R Z5737 u106 106),Z2143,Z2143⟩,⟨(R u63 Z3023 63),(R Z6550 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4006,(R Z7592 u108 108),(R u79 Z344 79)⟩,⟨Z1382,(R Z5164 u38 38),Z1382,Z1382⟩,⟨Z2358,(R Z5849 u106 106),Z2358,Z2358⟩,⟨Z3196,(R Z6688 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4418 u26 26) u90 90),(R Z7707 u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u88 Z1643 88),(R Z5301 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2542 49),Z6068,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3298 127),(R Z6874 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4694,(R (R Z7848 u108 108) u118 118),(R u79 Z749 79)⟩,⟨Z1912,(R (R Z5564 u26 26) u90 90),Z1912,Z1912⟩,⟨(R Z2774 u38 38),Z6282,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3579,Z7097,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,Z7127,(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4761 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2003,(R (R Z5584 u26 26) u90 90),Z2003,Z2003⟩,⟨Z2855,(R Z6344 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z221 65),Z3811,(R Z7391 u108 108),(R u65 Z221 65)⟩,⟨(R u88 Z1161 88),Z4891,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2197,(R Z5803 u38 38),Z2197,Z2197⟩,⟨Z3086,(R Z6584 u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z426 1),(R Z4154 u38 38),Z7642,(R u1 Z426 1)⟩,⟨Z1467,Z5188,Z1467,Z1467⟩,⟨(R Z2397 u106 106),(R Z5935 u108 108),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3232 63),Z6727,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z688,(R Z4518 u38 38),Z7740,Z688⟩,⟨(R u100 Z1751 100),(R Z5489 u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2619,Z6118,Z2619,Z2619⟩,⟨Z3376,Z6924,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,Z7160,(R u1 Z37 1)⟩,⟨Z934,(R (R Z4799 u26 26) u90 90),Z934,Z934⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z5658,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u113 Z2943 113),Z6460,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3861,(R Z7439 u108 108),(R (R Z273 u22 22) u38 38)⟩,⟨Z1248,(R Z5095 u106 106),Z1248,Z1248⟩,⟨(R Z2263 u36 36),(R Z5821 u106 106),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3115,(R Z6623 u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z484 u26 26),(R Z4210 u84 84),Z7666,(R Z484 u26 26)⟩,⟨Z1510,(R (R Z5238 u38 38) u84 84),Z1510,Z1510⟩,⟨Z2477,Z5996,Z2477,Z2477⟩,⟨(R u127 Z3254 127),Z6781,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z710,(R Z4606 u38 38),(R Z7768 u118 118),Z710⟩,⟨Z1810,(R (R (R Z5525 u26 26) u90 90) u106 106),Z1810,Z1810⟩,⟨Z2669,(R Z6152 u108 108),Z2669,Z2669⟩,⟨Z3465,(R Z6987 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z7322,Z88⟩,⟨(R u18 Z984 18),Z4836,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2128,(R Z5723 u38 38),Z2128,Z2128⟩,⟨(R Z2989 u26 26),Z6523,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z300,Z3885,(R Z7486 u118 118),Z300⟩,⟨Z1343,(R Z5139 u38 38),Z1343,Z1343⟩,⟨Z2340,Z5837,Z2340,Z2340⟩,⟨(R u127 Z3153 127),(R Z6674 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4388 u26 26) u38 38) u90 90),Z7688,(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5285 u84 84) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6027,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),Z6829,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4662 u106 106),(R Z7834 u108 108),(R u15 Z731 15)⟩,⟨(R Z1892 u38 38),(R (R (R (R Z5552 u26 26) u38 38) u90 90) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2707 49),Z6250,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,Z7057,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z147,Z3760,Z7345,Z147⟩,⟨Z1063,(R Z4872 u38 38),Z1063,Z1063⟩,⟨Z2147,Z5748,Z2147,Z2147⟩,⟨(R u63 Z3036 63),Z6555,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4022 u106 106),Z7609,(R u40 Z357 40)⟩,⟨Z1392,Z5169,Z1392,Z1392⟩,⟨Z2367,Z5853,Z2367,Z2367⟩,⟨Z3201,(R Z6696 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),Z4426,Z7711,(R u15 Z621 15)⟩,⟨Z1655,(R Z5309 u84 84),Z1655,Z1655⟩,⟨(R u49 Z2546 49),Z6080,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,Z6878,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),Z4710,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1920,(R (R (R Z5568 u26 26) u90 90) u106 106),Z1920,Z1920⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6288 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3613,Z7109,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7132 u108 108),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4767,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2024 u104 104),Z5600,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u40 Z2871 40),Z6410,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,Z7396,(R u65 Z232 65)⟩,⟨Z1168,Z4897,Z1168,Z1168⟩,⟨Z2214,(R Z5807 u38 38),Z2214,Z2214⟩,⟨Z3092,Z6592,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z441 65),Z4166,Z7649,(R u65 Z441 65)⟩,⟨Z1480,(R (R Z5215 u84 84) u106 106),Z1480,Z1480⟩,⟨Z2401,Z5955,Z2401,Z2401⟩,⟨(R u63 Z3237 63),Z6738,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,Z4530,Z7747,Z692⟩,⟨Z1782,(R Z5493 u106 106),Z1782,Z1782⟩,⟨(R u113 Z2624 113),Z6126,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3393,Z6935,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3703,(R Z7164 u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨Z960,(R (R Z4815 u26 26) u90 90),Z960,Z960⟩,⟨Z2089,(R Z5689 u106 106),Z2089,Z2089⟩,⟨(R u113 Z2953 113),Z6478,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z282,Z3868,Z7443,Z282⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R (R Z5106 u26 26) u38 38) u90 90),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2300,Z5825,Z2300,Z2300⟩,⟨(R Z3121 u108 108),Z6628,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4240 u84 84),(R Z7676 u118 118),(R (R Z510 u90 90) u106 106)⟩,⟨Z1530,(R Z5254 u84 84),Z1530,Z1530⟩,⟨(R Z2504 u104 104),Z6008,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3258 127),Z6807,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,(R Z4622 u106 106),(R Z7788 u108 108),Z715⟩,⟨(R u100 Z1854 100),(R (R Z5530 u26 26) u90 90),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2673 u36 36),Z6160,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3491,Z6997,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,Z7331,(R u1 Z104 1)⟩,⟨Z1023,(R Z4850 u38 38),Z1023,Z1023⟩,⟨(R Z2134 u106 106),Z5727,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3012 u106 106),Z6535,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3907 u84 84),(R Z7573 u108 108),(R u15 Z317 15)⟩,⟨Z1363,Z5146,Z1363,Z1363⟩,⟨Z2345,(R Z5841 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R Z6679 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4400 u26 26) u90 90),Z7693,(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5290 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6038,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),(R Z6834 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4671 u106 106),(R Z7840 u118 118),(R u15 Z741 15)⟩,⟨Z1897,(R (R (R Z5556 u26 26) u38 38) u90 90),Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6260,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,Z7065,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3767,(R Z7351 u118 118),(R Z164 u36 36)⟩,⟨(R u86 Z1110 86),(R Z4876 u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2151,(R Z5790 u38 38),Z2151,Z2151⟩,⟨(R u127 Z3050 127),Z6560,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4028,(R Z7626 u108 108),(R u88 Z382 88)⟩,⟨Z1401,(R Z5173 u106 106),Z1401,Z1401⟩,⟨Z2376,Z5857,Z2376,Z2376⟩,⟨Z3210,Z6700,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z646 79),Z4456,(R Z7721 u118 118),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5422 u26 26) u38 38) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6088,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3322,Z6889,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z760 15),Z4718,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1957,(R (R Z5572 u26 26) u90 90),Z1957,Z1957⟩,⟨(R u63 Z2815 63),Z6304,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3617,Z7114,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38779 ok38779)
