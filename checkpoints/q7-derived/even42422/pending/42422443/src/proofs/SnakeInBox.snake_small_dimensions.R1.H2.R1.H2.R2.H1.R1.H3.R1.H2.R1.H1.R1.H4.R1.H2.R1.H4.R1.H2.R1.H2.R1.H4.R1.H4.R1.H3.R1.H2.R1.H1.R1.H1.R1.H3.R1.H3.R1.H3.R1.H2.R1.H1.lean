import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s33200 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 846753701665669132) (lf 57349)) (node (lf 3825541157) (lf 11677368366) (lf 882803389405626418) (lf 3825541157)) (node (lf 50032947060747) (lf 8855337980866691924032) (lf 50032947060747) (lf 50032947060747)) (node (lf 66528037642341) (lf 122608163815484) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3277139) (lf 8117369114535909539860) (lf 9597722763)) (node (lf 1089971177395601554) (lf 16107044940) (lf 882808886963765308) (lf 1089971177395601554)) (node (lf 62127843434569) (lf 9298167932724164952142) (lf 62127843434569) (lf 62127843434569)) (node (lf 17181843664) (lf 114356189388880) (lf 17181843664) (lf 17181843664))) (node (node (lf 1499287) (lf 3539321) (lf 945849385739436068) (lf 1499287)) (node (lf 1116998273120780456) (lf 1116978477548535836) (lf 9002947965552190685254) (lf 1116998273120780456)) (node (lf 9076798001593970114710) (lf 1004418175020449804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140754200477880) (lf 990873288056143880) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 778263) (lf 1116999922186387510) (lf 120953527566372) (lf 778263)) (node (lf 1630403) (lf 9150666016837537234984) (lf 1630403) (lf 1630403)) (node (lf 70925010313305) (lf 120959097602084) (lf 70925010313305) (lf 70925010313305)) (node (lf 8658067577) (lf 909834881834975240) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1138823) (lf 3359035) (lf 909804096448970764) (lf 1138823)) (node (lf 10994736881380318601250) (lf 622644) (lf 7748569357542543196210) (lf 10994736881380318601250)) (node (lf 44535388921925) (lf 9150666030031676768320) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 1004423676336767044) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3178845) (lf 846758101054357524) (lf 1171471)) (node (lf 31339638464533) (lf 138553095848026) (lf 936852083834486844) (lf 31339638464533)) (node (lf 131956429430990) (lf 81370235961352) (lf 131956429430990) (lf 131956429430990)) (node (lf 9224480056519836713138) (lf 120952655151192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378251) (lf 10940022812) (lf 1098976173398310948) (lf 1946378251)) (node (lf 9224227824150620029098) (lf 8264925063722461151272) (lf 9002947967751213940810) (lf 9224227824150620029098)) (node (lf 104576584825608357357895706) (lf 801722103908155412) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 7248052232) (lf 16846119099) (lf 16846119099))) (node (node (lf 1318945) (lf 1135017070347386952) (lf 8117459196424061763622) (lf 1318945)) (node (lf 56630687899719) (lf 1080966172666970164) (lf 56630687899719) (lf 56630687899719)) (node (lf 876647) (lf 1004406082137194534) (lf 876647) (lf 876647)) (node (lf 17249018049) (lf 111056580591624) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 990868890815528972) (lf 2483134469)) (node (lf 1433647) (lf 136351656640566) (lf 1098976173398753330) (lf 1433647)) (node (lf 59929625468997) (lf 9298122893429356281928) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788193594314358860) (lf 990900776048754758) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5570256915) (lf 3260771) (lf 909808495569223700) (lf 5570256915)) (node (lf 101717107957927) (lf 9297915703657241051164) (lf 891820485338775620) (lf 101717107957927)) (node (lf 133605092909203) (lf 122608834625544) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147495) (lf 7248609375) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286173) (lf 13423370312) (lf 1098981670956531748) (lf 1286173)) (node (lf 106115557187741) (lf 837761894768394280) (lf 114356189331536) (lf 106115557187741)) (node (lf 68725718605901) (lf 105013293416468) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719037) (lf 93465736462344) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1466531) (lf 1117015865977405536) (lf 801734199408476202) (lf 1466531)) (node (lf 8486430125394151096454) (lf 1008926169741606964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 882798991828877354) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 134148203937800) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 1098959680723779604) (lf 11208417415)) (node (lf 167133283991592) (lf 123158187999296) (lf 7748569360841078079544) (lf 167133283991592)) (node (lf 131405666967751) (lf 1008926169741606988) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 122609103208522) (lf 1974385) (lf 1974385))) (node (node (lf 1243022085866012676) (lf 3457393) (lf 1098959680724336660) (lf 1243022085866012676)) (node (lf 66524816023607) (lf 864776895462899740) (lf 107759388000324) (lf 66524816023607)) (node (lf 134154513055892) (lf 14966128648) (lf 134154513055892) (lf 134154513055892)) (node (lf 66528306077785) (lf 990868890009567240) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121508719763613) (lf 864776894858919964) (lf 990902974870536228) (lf 121508719763613)) (node (lf 1564855) (lf 9298059825442386935848) (lf 7248609368) (lf 1564855)) (node (lf 16980386013) (lf 107764957872164) (lf 16980386013) (lf 16980386013)) (node (lf 115457138689183988937637950) (lf 101160975794184) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 100616656707719) (lf 136349911810076) (lf 93465736970282) (lf 100616656707719)) (node (lf 44535120437257) (lf 864793388137316410) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 122607492726834) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 9002677717688710758412) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548869) (lf 3244337) (lf 7453367388276404027404) (lf 548869)) (node (lf 57728185999397) (lf 109962840309806) (lf 7748524321546269409330) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 981890277923455040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500509225) (lf 1004411581708681284) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 11476787339) (lf 3424599) (lf 6936804515414115024916) (lf 11476787339)) (node (lf 31339638579237) (lf 119860592590926) (lf 9002893916859104002108) (lf 31339638579237)) (node (lf 62128917192781) (lf 9150593984532266614870) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986896947) (lf 115455096979538) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159239) (lf 3391869) (lf 1098971775351734308) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 8855364982673246896156) (lf 108858631192646) (lf 94902964506261946789871642)) (node (lf 66526963769417) (lf 1004423672578670604) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389615723) (lf 91262015537160) (lf 8389615723) (lf 8389615723))) (node (node (lf 1319055) (lf 900825483422752832) (lf 134148204101668) (lf 1319055)) (node (lf 11953940561512800755778) (lf 837765193303277614) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 106390194929471084095471648) (lf 6980100132) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034801) (lf 107759119400968) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1204363) (lf 3522875) (lf 936825694213242892) (lf 1204363)) (node (lf 11745452171) (lf 15033172020) (lf 9002947954557074407474) (lf 11745452171)) (node (lf 51132458688581) (lf 963880277192048712) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250155) (lf 107764958199876) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 3342685) (lf 7674728321559367811092) (lf 5301985295)) (node (lf 64325524299813) (lf 136355548954736) (lf 103361073053756) (lf 64325524299813)) (node (lf 50033618214931) (lf 14965571592) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724918087124272316468) (lf 14966128728) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3959644171) (lf 11678277678) (lf 101162049536036) (lf 3959644171)) (node (lf 1548349) (lf 900812289283096616) (lf 111057654448202) (lf 1548349)) (node (lf 121510733373595) (lf 1004410478975811604) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 882796790993436680) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319069) (lf 123158389325900) (lf 936839988938145830) (lf 1319069)) (node (lf 98530627489893313900199942) (lf 1008911876090232884) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876611) (lf 1004411579695415334) (lf 876611) (lf 876611)) (node (lf 9482761497348356702400) (lf 1098989367538040840) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630814725) (lf 3211591) (lf 747678904554389524) (lf 4630814725)) (node (lf 131403384971431) (lf 12482871354) (lf 7305793459875714990136) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 9298167929425630068808) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927727) (lf 122608834904134) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 3211625) (lf 8117504222524730900500) (lf 12013707411)) (node (lf 135802102669479) (lf 900805692213329948) (lf 909834882774548548) (lf 135802102669479)) (node (lf 16443482323) (lf 114355585286152) (lf 16443482323) (lf 16443482323)) (node (lf 7986798647) (lf 134155384815720) (lf 7986798647) (lf 7986798647))) (node (node (lf 51131384569877) (lf 14362632278) (lf 990899676335603748) (lf 51131384569877)) (node (lf 12953559197) (lf 7379562412976084877352) (lf 990906274479308880) (lf 12953559197)) (node (lf 53332555702301) (lf 122605479493652) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606975676) (lf 909824986230177800) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 88255274414891845003001860) (lf 95667980976156) (lf 882798992432857130) (lf 88255274414891845003001860)) (node (lf 44535120453701) (lf 864791189114060854) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315726437) (lf 1004423674591936554) (lf 7315726437) (lf 7315726437)) (node (lf 3244301) (lf 7248609288) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188972292462395396) (lf 3457359) (lf 7305676346494193844244) (lf 1188972292462395396)) (node (lf 63225610018867) (lf 13422395464) (lf 9002947957855609290808) (lf 63225610018867)) (node (lf 131405532717199) (lf 1080987063388209228) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 111057654505546) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220755) (lf 3539315) (lf 882796790993436708) (lf 1220755)) (node (lf 66524279119913) (lf 900805692481929244) (lf 107759388131396) (lf 66524279119913)) (node (lf 48934106587207) (lf 134148203995144) (lf 48934106587207) (lf 48934106587207)) (node (lf 66527500640313) (lf 81366276538376) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121508719730829) (lf 1116999920441557020) (lf 945870276460675108) (lf 121508719730829)) (node (lf 106115557171361) (lf 1134999473396219944) (lf 1098999263142936668) (lf 106115557171361)) (node (lf 1135030266232520860) (lf 108858027065380) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 1098979471933243400) (lf 2105567) (lf 2105567))) (node (node (lf 6715398561535624495238) (lf 100066832859176) (lf 828760194950823986) (lf 6715398561535624495238)) (node (lf 57730333810761) (lf 8265042167208377647162) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927719) (lf 1099000916571226162) (lf 7449927719) (lf 7449927719)) (node (lf 3522847) (lf 76971719819276) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3391797) (lf 8117450174931155845132) (lf 155659)) (node (lf 7046766601) (lf 123156980039726) (lf 9002902918560800620594) (lf 7046766601)) (node (lf 120410416439435) (lf 1135012667535753280) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751456828358694338600) (lf 936856487451033668) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624500363) (lf 3211609) (lf 7231970434992514236436) (lf 13624500363)) (node (lf 33538661834773) (lf 138552290541646) (lf 909830484728037436) (lf 33538661834773)) (node (lf 12396716473473078771784) (lf 9150666044325327929434) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16846332147) (lf 115461539561554) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416458901) (lf 3506557) (lf 891810587452260388) (lf 12416458901)) (node (lf 103916399648939) (lf 8265105201110486532124) (lf 9003002008747719229510) (lf 103916399648939)) (node (lf 1549304248486510664) (lf 122604942622732) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16980599027) (lf 103358119837704) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269903) (lf 109964249628744) (lf 7674692302657953431590) (lf 1269903)) (node (lf 11953940561512599404548) (lf 9298167915131978907694) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214564942032) (lf 14966161444) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8657969217) (lf 936857579513495560) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3440961) (lf 9002947933666353479692) (lf 1597587)) (node (lf 102816082649227) (lf 102266795671606) (lf 9002956961756329164850) (lf 102816082649227)) (node (lf 51132458688525) (lf 1117002666804346952) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792478797) (lf 1098986069003329604) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13892706439) (lf 3440993) (lf 882786898073387028) (lf 13892706439)) (node (lf 93091568025198314593337380) (lf 6715371533333206204444) (lf 9003002003250161090620) (lf 93091568025198314593337380)) (node (lf 12470512453668770955282) (lf 105015306240008) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712114419) (lf 134148203995224) (lf 16712114419) (lf 16712114419))) (node (node (lf 12550643867) (lf 548916) (lf 891816085010481188) (lf 12550643867)) (node (lf 33539064504349) (lf 1134999473396023336) (lf 990902975944425546) (lf 33539064504349)) (node (lf 8191345281055680184474) (lf 936830092729516052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 91266713174024) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1843361) (lf 1008923975214694486) (lf 91266713583654) (lf 1843361)) (node (lf 118211393167559) (lf 1008916274136809524) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990885) (lf 1004423674323501094) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 114356457701384) (lf 3219847) (lf 3219847)))) (node (node (node (lf 107762072780933) (lf 3162443) (lf 846758097832935444) (lf 107762072780933)) (node (lf 1071961176664260750) (lf 131953878499386) (lf 8117450199120411656248) (lf 1071961176664260750)) (node (lf 61028197556295) (lf 981897974504865868) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194319) (lf 1098987173548294214) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 3342697) (lf 990873288056700948) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1134992876326256668) (lf 936856480538820676) (lf 9076653869361651925142)) (node (lf 16443400341) (lf 12818513928) (lf 16443400341) (lf 16443400341)) (node (lf 16712130775) (lf 666609712007053320) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736230924) (lf 15033720928) (lf 909835981346619428) (lf 85837127663781805736230924)) (node (lf 1135012671898730652) (lf 8855301938875533361192) (lf 1098992666073202768) (lf 1135012671898730652)) (node (lf 12839366271999406604316) (lf 122606686879780) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1056891) (lf 990889780730806280) (lf 1056891) (lf 1056891))) (node (node (lf 56627600613383) (lf 105563585773596) (lf 9002947950159027896362) (lf 56627600613383)) (node (lf 48933703852103) (lf 9150485880549023481910) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852630117) (lf 882803389875388466) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 6567707499954620760076) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1188989886728839174) (lf 3211601) (lf 765693307761541140) (lf 1188989886728839174)) (node (lf 63225878437907) (lf 123158724870216) (lf 990893080339775544) (lf 63225878437907)) (node (lf 8781650092566125297806) (lf 1135043453861691468) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8657969257) (lf 122609103372362) (lf 8657969257) (lf 8657969257))) (node (node (lf 1220741) (lf 3309941) (lf 990883183660941348) (lf 1220741)) (node (lf 136902151184567) (lf 8265042150715703230492) (lf 909835982286176326) (lf 136902151184567)) (node (lf 103367511432038939215151126) (lf 882810539720867852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 828743699054886920) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 270363) (lf 1116999921649516590) (lf 114356457701412) (lf 270363)) (node (lf 9445602264933595545760) (lf 8265105207707556298792) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 778327) (lf 122609103093796) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 936852081955274760) (lf 2056415) (lf 2056415))) (node (node (lf 8486322024707295297670) (lf 11274911784) (lf 7674692309255023198258) (lf 8486322024707295297670)) (node (lf 114912455614661) (lf 981886979388571706) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 882810542942093372) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 1098955282677268492) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 891789699013197836) (lf 1138821)) (node (lf 12349415590) (lf 12214255668) (lf 8117477217419641045042) (lf 12349415590)) (node (lf 981897982089117834) (lf 8265123235300205346880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7449976939) (lf 107758515585092) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887797112474035109892) (lf 3342681) (lf 7748479269057321205780) (lf 9887797112474035109892)) (node (lf 64324987412501) (lf 136353804124246) (lf 9002920938456868274236) (lf 64324987412501)) (node (lf 132506252353737) (lf 12818677855) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577880243) (lf 122609640243282) (lf 16577880243) (lf 16577880243))) (node (node (lf 12349259924) (lf 3408255) (lf 97862440861732) (lf 12349259924)) (node (lf 138001394393259) (lf 8855446047466539712540) (lf 936859779073704010) (lf 138001394393259)) (node (lf 67626206978123) (lf 81370236092436) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 114354578292744) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564823) (lf 1008916278633300040) (lf 882796792335859750) (lf 1564823)) (node (lf 1026930679425286276) (lf 1135007169977434164) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564843680) (lf 860285396503117862) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 17249050849) (lf 108858631045128) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 990868890010189836) (lf 1409359877)) (node (lf 1392780) (lf 113261912113206) (lf 990889781536456754) (lf 1392780)) (node (lf 44535388872717) (lf 9150512912042392404040) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788193594314408036) (lf 945864779774967878) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1543675923) (lf 3539297) (lf 891794097059708948) (lf 1543675923)) (node (lf 65424633258023) (lf 756690504405811228) (lf 7453376426261984362564) (lf 65424633258023)) (node (lf 14430134419) (lf 107758515421192) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 120953527591004) (lf 16712114405) (lf 16712114405))) (node (node (lf 12550627467) (lf 12483584058) (lf 103359999082532) (lf 12550627467)) (node (lf 68723839311925) (lf 8264961092519480180776) (lf 945870276863344720) (lf 68723839311925)) (node (lf 1810525) (lf 122605479329812) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 891806189405683720) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 352291) (lf 1008926176385433690) (lf 91266713714726) (lf 352291)) (node (lf 118210990497927) (lf 119852807847988) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 122606687453222) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 1098993765584617480) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 936830091722522644) (lf 4765048839)) (node (lf 7583686697) (lf 12885524544) (lf 891813887195267128) (lf 7583686697)) (node (lf 100949364644900102929432590) (lf 1008923970718318668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 1004417079669555274) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 3260781) (lf 990873288862040084) (lf 1220629)) (node (lf 35737953558581) (lf 837755297698627612) (lf 945863680867319876) (lf 35737953558581)) (node (lf 16443285653) (lf 120952655151112) (lf 16443285653) (lf 16443285653)) (node (lf 16577650871) (lf 846753699786227720) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223348365) (lf 16644595832) (lf 108858899480612) (lf 88521223348365)) (node (lf 516151) (lf 7896107275837910876200) (lf 1098993765584797778) (lf 516151)) (node (lf 123709890977949) (lf 105015306240036) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 846777889042399240) (lf 1007727) (lf 1007727))) (node (node (lf 88859811084653856798556166) (lf 117658213859356) (lf 93465736839210) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 9150548930943806783542) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 936846585403932722) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 7453151215494289850380) (lf 3293461) (lf 3293461)))) (node (node (node (lf 5033271307) (lf 3342673) (lf 7453286327881157722132) (lf 5033271307)) (node (lf 102816619585683) (lf 13825065036) (lf 7305793462074738245692) (lf 102816619585683)) (node (lf 44535523156041) (lf 8265123242996786741326) (lf 44535523156041) (lf 44535523156041)) (node (lf 17181843694) (lf 114355585351760) (lf 17181843694) (lf 17181843694))) (node (node (lf 5838659591) (lf 3424633) (lf 801734195516096548) (lf 5838659591)) (node (lf 12953526441) (lf 963856087936237596) (lf 7748569368537659473990) (lf 12953526441)) (node (lf 1108007568553951430) (lf 1004411577950584844) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283577) (lf 909808493555515400) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 221207) (lf 138551552344116) (lf 6980042788) (lf 221207)) (node (lf 581699) (lf 9298140890235679752232) (lf 581699) (lf 581699)) (node (lf 1827031) (lf 122609640030244) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 103361072824328) (lf 1958111) (lf 1958111))) (node (node (lf 57727112241189) (lf 123156577386536) (lf 9002857882564526833714) (lf 57727112241189)) (node (lf 13960290502) (lf 9150548933142830039098) (lf 13960290502) (lf 13960290502)) (node (lf 15503777959) (lf 936852082962071612) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 801717706465624076) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 846753702739410956) (lf 90117)) (node (lf 2751766537) (lf 100067235512366) (lf 882803390479368242) (lf 2751766537)) (node (lf 58829979639883) (lf 9150485886046581620800) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 1099000917242314812) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403029131) (lf 3293523) (lf 801722104512135188) (lf 10403029131)) (node (lf 1089973376418857106) (lf 16643981388) (lf 8117450201319434911804) (lf 1089973376418857106)) (node (lf 62128917192783) (lf 8265123247394833252438) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 114356457824336) (lf 1990771) (lf 1990771))) (node (node (lf 1761431) (lf 3187075) (lf 93464394285092) (lf 1761431)) (node (lf 1531963) (lf 1134992876326453276) (lf 945864779305205830) (lf 1531963)) (node (lf 53332287348809) (lf 76972190007308) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754200461496) (lf 81370839941128) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 86441664369572614215221262) (lf 1135014320695902262) (lf 1098999263142838308) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 864786790262145070) (lf 1663171) (lf 1663171)) (node (lf 53332555800609) (lf 120952655151140) (lf 53332555800609) (lf 53332555800609)) (node (lf 8658067569) (lf 936856480001851400) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1204359) (lf 3391803) (lf 8117477196528920117260) (lf 1204359)) (node (lf 10994736874783047434250) (lf 13825065012) (lf 936846584934170674) (lf 10994736874783047434250)) (node (lf 51132727140427) (lf 9298239982621621616704) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943819) (lf 107764958167108) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 3244381) (lf 9002857866071852417044) (lf 3154239499)) (node (lf 64325255864357) (lf 131956428636256) (lf 9002947960054632546364) (lf 64325255864357)) (node (lf 1080987069898670280) (lf 122605478772744) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007157) (lf 122610311200856) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 13087506460) (lf 846777889042399268) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 819747494782468136) (lf 945866979402203210) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 1004400583371014164) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 134148203511816) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 4362346525) (lf 113262784528460) (lf 909818390100131878) (lf 4362346525)) (node (lf 56630151012359) (lf 1135009369000722484) (lf 56630151012359) (lf 56630151012359)) (node (lf 942183) (lf 882810541465698342) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 990902974870536200) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3293509) (lf 990868891083964428) (lf 4630618117)) (node (lf 3154468903) (lf 138550679928886) (lf 1098976173398786098) (lf 3154468903)) (node (lf 51132458639373) (lf 8265123239698251857992) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 1004423676470984774) (lf 1957999) (lf 1957999))) (node (node (lf 5570453523) (lf 3309923) (lf 909808495837659156) (lf 5570453523)) (node (lf 101717107957911) (lf 783712100559470620) (lf 891820485607211076) (lf 101717107957911)) (node (lf 133605361344659) (lf 111063492804616) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147479) (lf 14966161512) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888187405) (lf 1597516) (lf 909834881834975268) (lf 18143888187405)) (node (lf 139101174472891) (lf 7896044225443127574568) (lf 114356457766992) (lf 139101174472891)) (node (lf 51133398229021) (lf 81370840555540) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224522429) (lf 1098971775351734280) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10773132748219717271556) (lf 1135030264486920288) (lf 7674692304856976687146) (lf 10773132748219717271556)) (node (lf 8486466154191170060422) (lf 1135030259721961524) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990819) (lf 891817740988891178) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 120953259130888) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 747678907909849108) (lf 13355901063)) (node (lf 1466419) (lf 131954281152576) (lf 936849883469054008) (lf 1466419)) (node (lf 114912858267791) (lf 1080983764853276748) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856946281) (lf 990902975072010314) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182836931262867980292) (lf 3482023) (lf 1098959680724369428) (lf 10182836931262867980292)) (node (lf 66524279136297) (lf 8265006121918684200988) (lf 1098986069003272260) (lf 66524279136297)) (node (lf 1098999269451923604) (lf 12818677768) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 66528306077753) (lf 76972793364488) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914386137229) (lf 900827138327379996) (lf 111057654333476) (lf 103914386137229)) (node (lf 1564847) (lf 927833887450169384) (lf 134148204068952) (lf 1564847)) (node (lf 15101304989) (lf 107758515421220) (lf 15101304989) (lf 15101304989)) (node (lf 2105595) (lf 990893079265738760) (lf 2105595) (lf 2105595))) (node (node (lf 100617059360903) (lf 138548935098396) (lf 1098971775352274986) (lf 100617059360903)) (node (lf 57730333745221) (lf 8855301948771138011194) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449944167) (lf 122607492759602) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 801717702841630732) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3162419) (lf 7674728317161321299980) (lf 90119)) (node (lf 57727112224777) (lf 11677564974) (lf 891810588660383794) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 1008911876090331200) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807751488355205487820872) (lf 909834889686761540) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 13624270987) (lf 3490135) (lf 828743702276407316) (lf 13624270987)) (node (lf 31339638579221) (lf 123159127523406) (lf 891816086218522684) (lf 31339638579221)) (node (lf 62128917192777) (lf 8855446081551400173658) (lf 62128917192777) (lf 62128917192777)) (node (lf 7718199347) (lf 122609640079442) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429642887) (lf 3416479) (lf 828760191729549348) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 9150512887853136592924) (lf 108858899628102) (lf 94905178124558541550665770)) (node (lf 12691900407449987498056) (lf 76972794044428) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8389615707) (lf 93461307228168) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564833) (lf 900827140743299136) (lf 7231925408891845099558) (lf 1564833)) (node (lf 11953832472922519257092) (lf 8264979110216524578862) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 106390194929471083827036192) (lf 14966128676) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658034785) (lf 107759387836424) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335435) (lf 3350935) (lf 8117504218126684389388) (lf 1335435)) (node (lf 15772016811) (lf 16107044916) (lf 945853784188928050) (lf 15772016811)) (node (lf 59928551710789) (lf 981894675969966152) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 107759388057668) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222795) (lf 3318163) (lf 882786896731209748) (lf 11745222795)) (node (lf 64325524299797) (lf 138554572243056) (lf 1098981670956761148) (lf 64325524299797)) (node (lf 12470512453668972421186) (lf 105014500835336) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936101522781798452) (lf 7248535640) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6107389979) (lf 13087653934) (lf 101162317971492) (lf 6107389979)) (node (lf 35738222026805) (lf 92364077432872) (lf 111057922883658) (lf 35738222026805)) (node (lf 138003407855819) (lf 891794096455729172) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329235005) (lf 945847186716147720) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12953329821) (lf 1008919577168183374) (lf 936839989206581286) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 1080969471201902644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 105014501244966) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 114355115524104) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 765693303332306964) (lf 10000375941)) (node (lf 131403384971407) (lf 113262180548666) (lf 7453367412465659838520) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 9150666034429723279432) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449731119) (lf 108864469827654) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161191059) (lf 3228009) (lf 936830093333495828) (lf 14161191059)) (node (lf 100617327796375) (lf 85767007666204) (lf 8117477227315245695044) (lf 100617327796375)) (node (lf 14832787605) (lf 115461539381256) (lf 14832787605) (lf 14832787605)) (node (lf 7986667575) (lf 134153237332076) (lf 7986667575) (lf 7986667575))) (node (node (lf 85835946946058649289785356) (lf 14362894422) (lf 107759119400996) (lf 85835946946058649289785356)) (node (lf 16980123837) (lf 7896071247040891846696) (lf 9003002014245277368400) (lf 16980123837)) (node (lf 68725987057693) (lf 1098959680724262932) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606779068) (lf 936846584397053960) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10773348927598900822020) (lf 10469408796) (lf 909820590197129258) (lf 10773348927598900822020)) (node (lf 48933166964805) (lf 8855301946572114755638) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852597349) (lf 122606955855914) (lf 7852597349) (lf 7852597349)) (node (lf 3260685) (lf 134148204068872) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188989884648439812) (lf 3490127) (lf 7453250299084138692628) (lf 1188989884648439812)) (node (lf 63225878454323) (lf 113263120072776) (lf 101162049798200) (lf 63225878454323)) (node (lf 131405532684431) (lf 1117015860944044108) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194665) (lf 122609103339594) (lf 7584194665) (lf 7584194665))) (node (node (lf 10537312403) (lf 3178869) (lf 909818389160312868) (lf 10537312403)) (node (lf 66524816023593) (lf 7600959364060951412764) (lf 1098986069003403332) (lf 66524816023593)) (node (lf 48934106587159) (lf 134155384815624) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950943320) (lf 747678904554258440) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6936696433977169445004) (lf 900827139132686376) (lf 114355115524132) (lf 6936696433977169445004)) (node (lf 141300197728441) (lf 8043708250025619996712) (lf 1098999263142969436) (lf 141300197728441)) (node (lf 1826911) (lf 122608834625572) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 882808885621522440) (lf 2105535) (lf 2105535))) (node (node (lf 8486322024707362447522) (lf 102265856147496) (lf 828760195219259442) (lf 8486322024707362447522)) (node (lf 48933703852041) (lf 9150485882748046737466) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798663) (lf 882806688410271800) (lf 7986798663) (lf 7986798663)) (node (lf 3178789) (lf 990868890009763852) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3424565) (lf 882782499758440460) (lf 286739)) (node (lf 57728185999369) (lf 131953073193006) (lf 7674755359649806499890) (lf 57728185999369)) (node (lf 129206509461643) (lf 8265069192104676802624) (lf 129206509461643) (lf 129206509461643)) (node (lf 108807751488355205487591464) (lf 936856481008582724) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1155085) (lf 3227993) (lf 7305757411287486660628) (lf 1155085)) (node (lf 64325524299827) (lf 119861129461846) (lf 8117477222917199183932) (lf 64325524299827)) (node (lf 123709085573321) (lf 9298276025712291807322) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662547) (lf 115455701016658) (lf 16443662547) (lf 16443662547))) (node (node (lf 101165808402580) (lf 3539325) (lf 909824986230177828) (lf 101165808402580)) (node (lf 103916399648923) (lf 9150548916650155622428) (lf 108858899759174) (lf 103916399648923)) (node (lf 12691900407449987498056) (lf 1098955282677751820) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980599019) (lf 107756703219720) (lf 16980599019) (lf 16980599019))) (node (node (lf 1564827) (lf 927851487487967304) (lf 846767995316830246) (lf 1564827)) (node (lf 15369576645) (lf 864791188308672564) (lf 15369576645) (lf 15369576645)) (node (lf 1013431976714698912) (lf 134153237332004) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8657838145) (lf 945864778902454280) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 945832893468000268) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 105565330604086) (lf 990889780731117618) (lf 8633913991695749628042)) (node (lf 59928551710733) (lf 7896134315027861192776) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930661) (lf 1099000917779185732) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13892968591) (lf 3473761) (lf 9002893894868871446548) (lf 13892968591)) (node (lf 93091568025198314593337364) (lf 6862945485923151052828) (lf 103361341620284) (lf 93091568025198314593337364)) (node (lf 102158438020456222074355730) (lf 122607492284424) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549875) (lf 134155384815704) (lf 16980549875) (lf 16980549875))) (node (node (lf 14698127515) (lf 1597492) (lf 909830483788398628) (lf 14698127515)) (node (lf 68723570860085) (lf 7084369471799921393704) (lf 111057923014730) (lf 68723570860085)) (node (lf 9224371956933029675162) (lf 945837291984273428) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 1098969576328445960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15101075617) (lf 1008923977362178134) (lf 990883184466690086) (lf 15101075617)) (node (lf 127007486189767) (lf 1080973869248479284) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876163) (lf 105014501376038) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 1098992666072973320) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3195211) (lf 882786895388770324) (lf 1105927)) (node (lf 1071961176664227982) (lf 136351925076026) (lf 882806689014251576) (lf 1071961176664227982)) (node (lf 43435743043599) (lf 1008919572671742028) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194287) (lf 1098987168514957382) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161240211) (lf 3178861) (lf 81370840498196) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 819740899189112860) (lf 8117504248913009967172) (lf 9076653869361651826838)) (node (lf 16443482309) (lf 6376062984) (lf 16443482309) (lf 16443482309)) (node (lf 16712130743) (lf 76968229961736) (lf 16712130743) (lf 16712130743))) (node (node (lf 86322065875085) (lf 15033983072) (lf 936857579513495588) (lf 86322065875085)) (node (lf 1564735) (lf 9150449844055423057960) (lf 115455700959314) (lf 1564735)) (node (lf 12839492374438441861148) (lf 105014769303588) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056887) (lf 97863514603528) (lf 1056887) (lf 1056887))) (node (node (lf 56628003266567) (lf 109961632350236) (lf 945849387216158762) (lf 56628003266567)) (node (lf 57729796874311) (lf 981884780365316150) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693637) (lf 1004410480989077554) (lf 7315693637) (lf 7315693637)) (node (lf 3195157) (lf 6936642381429482881036) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188989886728839172) (lf 3244369) (lf 6936777493816350752788) (lf 1188989886728839172)) (node (lf 92487031301390908245950482) (lf 131954818023496) (lf 101162318364728) (lf 92487031301390908245950482)) (node (lf 8781650092566125265038) (lf 8043744299713359953998) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584161873) (lf 1098989367538212938) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237015) (lf 3252619) (lf 91266444738596) (lf 1237015)) (node (lf 12416639145) (lf 9150485866255372320796) (lf 909835983359918150) (lf 12416639145)) (node (lf 103367511432038939215052822) (lf 882782499154460684) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 846758097832804360) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270359) (lf 109964249595956) (lf 1098992666072973348) (lf 270359)) (node (lf 1153027620231151776) (lf 9150548923247225389096) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 778319) (lf 114355585286180) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 945859281344233480) (lf 2023663) (lf 2023663))) (node (node (lf 1384489) (lf 113260972589096) (lf 846774592386596914) (lf 1384489)) (node (lf 114362699792580) (lf 1008908577555447866) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040911015) (lf 882808887433527356) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 7231925394598193938444) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 891789699281633292) (lf 1204357)) (node (lf 1507497) (lf 12482723892) (lf 909824988243640370) (lf 1507497)) (node (lf 1053955576127045770) (lf 8855446067257749012544) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255283307) (lf 122608700555332) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246859) (lf 3391835) (lf 846758099712180244) (lf 10537246859)) (node (lf 33538930286629) (lf 138552827412566) (lf 936852082492309564) (lf 33538930286629)) (node (lf 1080987069898670280) (lf 105012755791880) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16846315731) (lf 1098993770618060882) (lf 16846315731) (lf 16846315731))) (node (node (lf 12349341846) (lf 3473791) (lf 990889780730806308) (lf 12349341846)) (node (lf 102816351084699) (lf 9150593952646429409308) (lf 8117504252211544850506) (lf 102816351084699)) (node (lf 51133398212635) (lf 122605478903828) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315707) (lf 5905874952) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826967) (lf 1008916280780783688) (lf 8117450189224807006246) (lf 1826967)) (node (lf 1630279) (lf 864793387331960884) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 1004400584578973734) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 108858899480584) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 76972793987084) (lf 2483101701)) (node (lf 12617859212) (lf 117659958689846) (lf 990889781804892210) (lf 12617859212)) (node (lf 59929625501773) (lf 8043744296414825070664) (lf 59929625501773) (lf 59929625501773)) (node (lf 13429734148749317144652) (lf 108864469663814) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1812111379) (lf 3162467) (lf 891794097328144404) (lf 1812111379)) (node (lf 93696104730989123407855654) (lf 8043537106642709839900) (lf 7674737355146901635140) (lf 93696104730989123407855654)) (node (lf 16309248211) (lf 122608700391432) (lf 16309248211) (lf 16309248211)) (node (lf 16980549861) (lf 122610311331932) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 13087752250) (lf 990895278289027108) (lf 14698111115)) (node (lf 68723839311901) (lf 9150404808059149271080) (lf 8117513262709334491216) (lf 68723839311901)) (node (lf 53332555817037) (lf 990896931314827284) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067245757) (lf 909820588183601160) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 417827) (lf 1117012567442522202) (lf 1098969576328986662) (lf 417827)) (node (lf 127008023109831) (lf 123151745384500) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 1098983323579875366) (lf 1892547) (lf 1892547)) (node (lf 3408135) (lf 120952453791752) (lf 3408135) (lf 3408135)))) (node (node (node (lf 79187223900077411688054791) (lf 3342667) (lf 81369766330388) (lf 79187223900077411688054791)) (node (lf 7583834159) (lf 113262583201856) (lf 891813888269008952) (lf 7583834159)) (node (lf 114912858300615) (lf 1080981565829988428) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 945866978798223434) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465157) (lf 3342701) (lf 990873289130475540) (lf 29139004465157)) (node (lf 31339772813353) (lf 8855274910680699322396) (lf 945863681135755332) (lf 31339772813353)) (node (lf 134155184259268) (lf 122610311200776) (lf 134155184259268) (lf 134155184259268)) (node (lf 9150697582724241866934) (lf 882782497342062600) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914654638229) (lf 16912449571) (lf 1098987168514752548) (lf 103914654638229)) (node (lf 516143) (lf 8265042157312772997160) (lf 120953259130968) (lf 516143)) (node (lf 16980353243) (lf 122607492284452) (lf 16980353243) (lf 16980353243)) (node (lf 1007711) (lf 882806686598234120) (lf 1007711) (lf 1007711))) (node (node (lf 100617059377319) (lf 119857237147676) (lf 990885383489945642) (lf 100617059377319)) (node (lf 57729259986953) (lf 9150666024534118629430) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 105015306551346) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 8117234002149041668108) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2885804043) (lf 3162451) (lf 7674647256766074994708) (lf 2885804043)) (node (lf 133603213631667) (lf 14362001484) (lf 7453367414664683094076) (lf 133603213631667)) (node (lf 53331750412365) (lf 8855419053356566134862) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175186128) (lf 122609505861712) (lf 16175186128) (lf 16175186128))) (node (node (lf 5838921751) (lf 3449251) (lf 891806189405683748) (lf 5838921751)) (node (lf 136902151184553) (lf 981870486714155036) (lf 936857580050448454) (lf 136902151184553)) (node (lf 999917328870719638) (lf 909804096918732812) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200477940) (lf 936830091722391560) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 221199) (lf 900827140072210486) (lf 7248478244) (lf 221199)) (node (lf 614467) (lf 8855446054063609479208) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 12818513956) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 103361341259784) (lf 1958079) (lf 1958079))) (node (node (lf 2751782921) (lf 131952670539816) (lf 7305793456577180106802) (lf 2751782921)) (node (lf 13960290500) (lf 9150666026733141884986) (lf 13960290500) (lf 13960290500)) (node (lf 1108016365720617126) (lf 103360469073980) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162411) (lf 7231952416195958210572) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155653) (lf 3522863) (lf 9002857861673805905932) (lf 155653)) (node (lf 7046766629) (lf 102266258800686) (lf 882803390747803698) (lf 7046766629)) (node (lf 99740291233317385855918146) (lf 9298059838636526469184) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642281) (lf 891820491177246788) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3342675) (lf 801722104780570644) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 16912449612) (lf 882808888037507132) (lf 8929061901273685835922)) (node (lf 53331750395977) (lf 9150566962934502342742) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679251) (lf 122609506025552) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159251) (lf 3219847) (lf 990885382684229668) (lf 12282159251)) (node (lf 32439015923739) (lf 8043708243428550230044) (lf 945864780378947654) (lf 32439015923739)) (node (lf 66526963769431) (lf 122604942458892) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 81371108376584) (lf 2056315) (lf 2056315))) (node (node (lf 1319067) (lf 963877535123947578) (lf 7248609316) (lf 1319067)) (node (lf 1728707) (lf 1008901980485484590) (lf 1728707) (lf 1728707)) (node (lf 106390194929471084095537232) (lf 122610311200804) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067553) (lf 107758045659144) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335431) (lf 3440955) (lf 909804097522712588) (lf 1335431)) (node (lf 10994736881380117200906) (lf 14362001460) (lf 8117504239017405317170) (lf 10994736881380117200906)) (node (lf 59928820162635) (lf 9298276011418640646208) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943787) (lf 107759119622212) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154239495) (lf 3277149) (lf 7305793440084505690132) (lf 3154239495)) (node (lf 64325255864341) (lf 136354475212896) (lf 945859282820808764) (lf 64325255864341)) (node (lf 131956429430984) (lf 12818087944) (lf 131956429430984) (lf 131956429430984)) (node (lf 68727597867061) (lf 12818645080) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6107144219) (lf 11275624488) (lf 936849882931986468) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 837761893560385576) (lf 945866979670638666) (lf 9224227824150619963546)) (node (lf 138003542139091) (lf 1004406080929234964) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 828753594659684360) (lf 2072701) (lf 2072701))) (node (node (lf 6509830173) (lf 117653516156963) (lf 909818391173873702) (lf 6509830173)) (node (lf 56630687883271) (lf 900825483422728244) (lf 56630687883271) (lf 56630687883271)) (node (lf 843843) (lf 882796792805621798) (lf 843843) (lf 843843)) (node (lf 17248952513) (lf 111057654333448) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3342661) (lf 76973062553612) (lf 2483200005)) (node (lf 91277957943849737030778894) (lf 105565599039546) (lf 846777891995222072) (lf 91277957943849737030778894)) (node (lf 59928551661581) (lf 9150566955237920948296) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 108864469794886) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 3342691) (lf 9002920916466635718676) (lf 10134659219)) (node (lf 135802102669491) (lf 837755296490618908) (lf 7674755369545411149892) (lf 135802102669491)) (node (lf 8929206034056095482002) (lf 111057050353672) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 134153237332072) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537050976269) (lf 13825761358) (lf 936856480001851428) (lf 33537050976269)) (node (lf 12685107357) (lf 8264979106917989695528) (lf 1098992666073038928) (lf 12685107357)) (node (lf 68725718605853) (lf 122605479460884) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 882803388063301640) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10773348927599102173218) (lf 1117024657037197347) (lf 882798991359115306) (lf 10773348927599102173218)) (node (lf 8486466157489704943750) (lf 837769591349788726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8929278100447367282850) (lf 936842187357421610) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 120953527566344) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 747678909252026388) (lf 13356032135)) (node (lf 32439284441139) (lf 136352327729216) (lf 8117504242315940200504) (lf 32439284441139)) (node (lf 131405532717255) (lf 1117012562409111628) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211053) (lf 1004423676739420234) (lf 7584211053) (lf 7584211053))) (node (node (lf 1243022086335799300) (lf 3506545) (lf 801731996492808228) (lf 1243022086335799300)) (node (lf 35737953542185) (lf 8855301932278463594524) (lf 990899677141106756) (lf 35737953542185)) (node (lf 134155184144532) (lf 7248535560) (lf 134155184144532) (lf 134155184144532)) (node (lf 66528305946681) (lf 76973061799944) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506572181645) (lf 963877533110681628) (lf 111057922768932) (lf 121506572181645)) (node (lf 1581121) (lf 1008898681950797864) (lf 134148204101720) (lf 1581121)) (node (lf 139103322218653) (lf 122608700391460) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105591) (lf 101162049536008) (lf 2105591) (lf 2105591))) (node (node (lf 127005875364007) (lf 95668786282536) (lf 6936804531906789441586) (lf 127005875364007)) (node (lf 48933166948361) (lf 9298023806540972556346) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 1098983324385181746) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 882782497342259212) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3326259) (lf 7748515293456293724172) (lf 155655)) (node (lf 3825541129) (lf 117659421818926) (lf 8117459203021131530290) (lf 3825541129)) (node (lf 99740291233317385788735498) (lf 1080969471202000960) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205487820840) (lf 909834883244310596) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476885643) (lf 3539287) (lf 828743702544842772) (lf 11476885643)) (node (lf 64325255864371) (lf 131955220676686) (lf 891816087292264508) (lf 64325255864371)) (node (lf 101553901350691461298487368) (lf 9150593986731289870426) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 111830139851395719213236274) (lf 990907373118521426) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14429905047) (lf 3441021) (lf 846774590507466788) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 9298086840443081441308) (lf 1098987168514900038) (lf 94905178124558541550665754)) (node (lf 1549291054346977352) (lf 122604942589964) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8389615675) (lf 97859890610184) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826977) (lf 1008911876090257472) (lf 828753597881057318) (lf 1826977)) (node (lf 97926681079912863791333380) (lf 864786791067549742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474257) (lf 12818677796) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658034753) (lf 1098986069003108360) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597579) (lf 3375425) (lf 936825695286984716) (lf 1597579)) (node (lf 12550758539) (lf 16643981364) (lf 8117513246216660074546) (lf 12550758539)) (node (lf 42336231399437) (lf 1008916274136842312) (lf 42336231399437) (lf 42336231399437)) (node (lf 1126030764498567338) (lf 122608700719172) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892706443) (lf 3375457) (lf 8117450179329202356244) (lf 13892706443)) (node (lf 64324987297813) (lf 138555109113976) (lf 990895279094595644) (lf 64324987297813)) (node (lf 12470404365078690807826) (lf 122606686879752) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13724936103172250566708) (lf 14966161496) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537361555) (lf 426019) (lf 1098979471933243428) (lf 10537361555)) (node (lf 35738222026781) (lf 963862685005807656) (lf 1098989367538155594) (lf 35738222026781)) (node (lf 120410684874907) (lf 909808494965243924) (lf 120410684874907) (lf 120410684874907)) (node (lf 68726792364093) (lf 990883183660941320) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15100813469) (lf 1008919579315667022) (lf 990883183661350950) (lf 15100813469)) (node (lf 98531217821732469624815622) (lf 1135012667535654964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 122606687289382) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 990906273405468680) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 801722100888141844) (lf 13221601413)) (node (lf 855780147877691534) (lf 117660227125306) (lf 7674728341350577111096) (lf 855780147877691534)) (node (lf 1695823) (lf 9298276015816687157320) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 108858899685446) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 3260777) (lf 9002947938064399990804) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1008892084880834588) (lf 909834883848290372) (lf 7010591510958326464662)) (node (lf 16443400389) (lf 115455096930312) (lf 16443400389) (lf 16443400389)) (node (lf 16712130803) (lf 134148204101727) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736280084) (lf 14631067738) (lf 107759387836452) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 8043645199630836695080) (lf 114356457898064) (lf 139101174472861)) (node (lf 68725718491165) (lf 1099000914557960212) (lf 68725718491165) (lf 68725718491165)) (node (lf 1139548161054572732) (lf 945853783786012680) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1368103) (lf 100066027552796) (lf 9002920928561263624234) (lf 1368103)) (node (lf 57729259987013) (lf 9150449851752004452406) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1098983323848310826) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 134148204101640) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740205152082650513412) (lf 3539279) (lf 7674611227969055965204) (lf 9740205152082650513412)) (node (lf 63225878470707) (lf 117661166649416) (lf 101162318233656) (lf 63225878470707)) (node (lf 8781650092566125297862) (lf 1135030259721961548) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8657969261) (lf 111063493083210) (lf 8657969261) (lf 8657969261))) (node (node (lf 10537312389) (lf 3195253) (lf 936839987327189028) (lf 10537312389)) (node (lf 106115288719529) (lf 7896107269240841109532) (lf 1098986069003436100) (lf 106115288719529)) (node (lf 65426915254343) (lf 666609717040283660) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643749955258445950943288) (lf 765693303332175880) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8117288054694580748428) (lf 1008913530189774888) (lf 990906273405468708) (lf 8117288054694580748428)) (node (lf 869299194305118368) (lf 8265069178910537269288) (lf 134148204101736) (lf 869299194305118368)) (node (lf 794719) (lf 111063492804644) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 891816085010481160) (lf 2056439) (lf 2056439))) (node (node (lf 8486285992611741450374) (lf 105564391079976) (lf 9002839868166017318962) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 9298059835337991585850) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798631) (lf 101161445818424) (lf 7986798631) (lf 7986798631)) (node (lf 3195173) (lf 76972793561100) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 882782500026875916) (lf 77978150488493595035746308)) (node (lf 12349415590) (lf 136351119769646) (lf 7748542335944778924082) (lf 12349415590)) (node (lf 129207314768011) (lf 8265105220901695832128) (lf 129207314768011) (lf 129207314768011)) (node (lf 108807751488355205353373736) (lf 945863680263340100) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42333143932939) (lf 3277145) (lf 7453331363877431509012) (lf 42333143932939)) (node (lf 29140480991253) (lf 123159664394326) (lf 909830485801779260) (lf 29140480991253)) (node (lf 132505178595529) (lf 122608700391487) (lf 132505178595529) (lf 132505178595529)) (node (lf 16443662515) (lf 122609640210514) (lf 16443662515) (lf 16443662515))) (node (node (lf 10738647188) (lf 3359103) (lf 936846584397053988) (lf 10738647188)) (node (lf 138001394393267) (lf 9150566931048665137180) (lf 1098987168515031110) (lf 138001394393267)) (node (lf 1794139) (lf 1099000914021089292) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 108856349065224) (lf 16980599003) (lf 16980599003))) (node (node (lf 1826971) (lf 963880284506996808) (lf 8117414160427787976742) (lf 1826971)) (node (lf 13490495621) (lf 900819985864507444) (lf 13490495621) (lf 13490495621)) (node (lf 1153045214564941984) (lf 134148203995172) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050873) (lf 108857557303304) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3506497) (lf 945832894541742092) (lf 1089541)) (node (lf 12684976269) (lf 109963377180726) (lf 97863514914866) (lf 12684976269)) (node (lf 51132727140421) (lf 8043708267617806041160) (lf 51132727140421) (lf 51132727140421)) (node (lf 68727060930637) (lf 1004413780866187334) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927837190347636870) (lf 3490145) (lf 891794095985967124) (lf 927837190347636870)) (node (lf 1499191) (lf 7084306414808068325404) (lf 1098981670956892220) (lf 1499191)) (node (lf 14698602707) (lf 122608163454984) (lf 14698602707) (lf 14698602707)) (node (lf 139104933028069) (lf 120953259155548) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627475) (lf 12215148598) (lf 936852081955274788) (lf 12550627475)) (node (lf 68723570860061) (lf 7379517376979811090472) (lf 1098989367538286666) (lf 68723570860061)) (node (lf 9224371956933029609626) (lf 1004418175557320724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852565098911132447113276) (lf 801734195516096520) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 303139) (lf 1117010368419266646) (lf 990883184735125542) (lf 303139)) (node (lf 113812943986823) (lf 1135017065582231604) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876131) (lf 122606687420454) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 115454627168264) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 891794094777729044) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 138550948364346) (lf 882806689282687032) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 1080977167783411788) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943823) (lf 1099000917913403462) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 3195245) (lf 81371108933652) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 7084387479601361141788) (lf 936856481612562500) (lf 9076653868811560468630)) (node (lf 14832672917) (lf 14965997576) (lf 14832672917) (lf 14832672917)) (node (lf 16577880279) (lf 801717702841434120) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386186389) (lf 16107462768) (lf 108857557303332) (lf 103914386186389)) (node (lf 532543) (lf 9298023796645367906344) (lf 990907373722501202) (lf 532543)) (node (lf 15101305051) (lf 93464864047140) (lf 15101305051) (lf 15101305051)) (node (lf 1056863) (lf 97863783038984) (lf 1056863) (lf 1056863))) (node (node (lf 88858040197222780681601030) (lf 10469605404) (lf 990885382684606506) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 1008906378532192310) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693605) (lf 891817741525762098) (lf 7315693605) (lf 7315693605)) (node (lf 3227925) (lf 7231790286609372577804) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1138699) (lf 3260753) (lf 7231925398996240449556) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 136352864600136) (lf 1098979471933636664) (lf 92487031319405306755432466)) (node (lf 8781650092016033906830) (lf 8265105228598277226574) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184976) (lf 1099000918181838922) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 3691175955) (lf 3375481) (lf 91266713174052) (lf 3691175955)) (node (lf 136901614297257) (lf 9298059818845317169180) (lf 909835983628353606) (lf 136901614297257)) (node (lf 135804116164807) (lf 1004410478438940684) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955257345633878072) (lf 882786895388639240) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270351) (lf 117660831105076) (lf 115455700910116) (lf 270351)) (node (lf 1153027620231119008) (lf 9298122875837170237480) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843423) (lf 115461539381284) (lf 1843423) (lf 1843423)) (node (lf 2023647) (lf 103359999082504) (lf 2023647) (lf 2023647))) (node (node (lf 2751782949) (lf 117659019165736) (lf 846774593460338738) (lf 2751782949)) (node (lf 114362699792580) (lf 1116994970222952506) (lf 114362699792580) (lf 114362699792580)) (node (lf 16577781959) (lf 1004410481660166204) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 801717705391882252) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 9002902897670079692812) (lf 1335429)) (node (lf 1400875) (lf 12885426228) (lf 909824988512075826) (lf 1400875)) (node (lf 1053962173196812426) (lf 9150593972437638709312) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 990899682979577924) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537246853) (lf 3490139) (lf 8117414150532183326740) (lf 10537246853)) (node (lf 33538930286613) (lf 123159932829786) (lf 8117504244514963456060) (lf 33538930286613)) (node (lf 123159329751240) (lf 76972189384712) (lf 123159329751240) (lf 123159329751240)) (node (lf 16846315699) (lf 1098993765584724050) (lf 16846315699) (lf 16846315699))) (node (node (lf 12349341844) (lf 3506559) (lf 97863514603556) (lf 12349341844)) (node (lf 138001260109995) (lf 9298167905236374257692) (lf 936859780147445834) (lf 138001260109995)) (node (lf 104575551798932480008470554) (lf 860278798225293332) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846250203) (lf 120952453365768) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564815) (lf 1117002666804314147) (lf 882796793409601574) (lf 1564815)) (node (lf 47834058006599) (lf 900822184887795764) (lf 47834058006599) (lf 47834058006599)) (node (lf 876645) (lf 860288695038050342) (lf 876645) (lf 876645)) (node (lf 17249018097) (lf 1098987168514752520) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 76973062422540) (lf 4630585349)) (node (lf 12617859212) (lf 123157516910646) (lf 9003001997752602951730) (lf 12617859212)) (node (lf 51132727140365) (lf 8265105225299742343240) (lf 51132727140365) (lf 51132727140365)) (node (lf 13429788193594314408012) (lf 108858027212870) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 3422724115) (lf 3195235) (lf 9002902902068126203924) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 8264898035527627112476) (lf 891820484265033796) (lf 93696104730989123407855638)) (node (lf 14698569875) (lf 108864469516296) (lf 14698569875) (lf 14698569875)) (node (lf 1135043461982863588) (lf 1098999263142862940) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14698373275) (lf 12886237248) (lf 103361072824356) (lf 14698373275)) (node (lf 68723570810909) (lf 7084387486198430908456) (lf 945870277937086544) (lf 68723570810909)) (node (lf 68725987057755) (lf 990873288258060308) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067049149) (lf 945849385739436040) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1368227) (lf 1135026965952036954) (lf 1098969576329019430) (lf 1368227)) (node (lf 8486466157489772093634) (lf 138546787221556) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892515) (lf 1099000915765919782) (lf 1892515) (lf 1892515)) (node (lf 3457287) (lf 6980042760) (lf 3457287) (lf 3457287)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 81370840072212) (lf 11208351879)) (node (lf 7583834153) (lf 117660629778496) (lf 909828286778523704) (lf 7583834153)) (node (lf 131405666967755) (lf 1117010363385823308) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040714415) (lf 1004418179181199434) (lf 16040714415) (lf 16040714415))) (node (node (lf 1243008891726479364) (lf 3285391) (lf 9003001981259928535060) (lf 1243008891726479364)) (node (lf 66524279136309) (lf 9297996768450533867548) (lf 990899676335767620) (lf 66524279136309)) (node (lf 120960373522580) (lf 12818645000) (lf 120960373522580) (lf 120960373522580)) (node (lf 2039929) (lf 909804095508938760) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638221) (lf 16912769148) (lf 936859778536783908) (lf 103914654638221)) (node (lf 1581247) (lf 8855337967672552390696) (lf 120953527566424) (lf 1581247)) (node (lf 14832853149) (lf 105015708942372) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 909828284765110280) (lf 974959) (lf 974959))) (node (node (lf 96218610196615) (lf 123155772080156) (lf 990885383758381098) (lf 96218610196615)) (node (lf 48933703852101) (lf 9298276005921082507318) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547845) (lf 1004423675128807474) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 666609717644263436) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2885902347) (lf 3195219) (lf 7748434233061047418900) (lf 2885902347)) (node (lf 837769598262853778) (lf 14630469708) (lf 7674728343549600366652) (lf 837769598262853778)) (node (lf 62127843434573) (lf 9298140911126400680014) (lf 62127843434573) (lf 62127843434573)) (node (lf 140753663541456) (lf 990906273606893648) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1237139) (lf 3473785) (lf 909820588183601188) (lf 1237139)) (node (lf 16711688377) (lf 1008892084881031196) (lf 8117504250012521594950) (lf 16711688377)) (node (lf 1108007568553951382) (lf 936825694683004940) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284664) (lf 945837291111350280) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 778267) (lf 963877534855512118) (lf 134148203937828) (lf 778267)) (node (lf 680003) (lf 9150593959243499175976) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 6376063012) (lf 1843297) (lf 1843297)) (node (lf 9445859000902036996286) (lf 1098981670956531720) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7046766631) (lf 136350717116456) (lf 7453367409167124955186) (lf 7046766631)) (node (lf 1663051) (lf 7896107289032050409536) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 122608163684412) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195179) (lf 7453313345080875483148) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 7305793435686459179020) (lf 286725)) (node (lf 31338833158153) (lf 105564793733166) (lf 9002893911361545863218) (lf 31338833158153)) (node (lf 99739700883462732043010058) (lf 963875879145537600) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129453998121) (lf 891820484734795844) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624254603) (lf 3359063) (lf 9002812830075578630164) (lf 13624254603)) (node (lf 33538930286643) (lf 117661569302606) (lf 882808888305942588) (lf 33538930286643)) (node (lf 62127843418185) (lf 9298140915524447191126) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852679219) (lf 1098992666073096272) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642899) (lf 3375485) (lf 93465736462372) (lf 14429642899)) (node (lf 67623924949035) (lf 8265069172313467502620) (lf 990900775847395398) (lf 67623924949035)) (node (lf 66526426882121) (lf 990868890211549196) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389615731) (lf 1098959680723648520) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319063) (lf 1135014320964337722) (lf 134148204068900) (lf 1319063)) (node (lf 1613893) (lf 8264961095818015064110) (lf 1613893) (lf 1613893)) (node (lf 106390194929471084095537184) (lf 12818645028) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067521) (lf 990899676335603720) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597575) (lf 3506491) (lf 909804097791148044) (lf 1597575)) (node (lf 12550791339) (lf 14630469684) (lf 936846586007912498) (lf 12550791339)) (node (lf 44535388921869) (lf 927851479636213832) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250187) (lf 122608700686404) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723143) (lf 3293533) (lf 7453367392674450538516) (lf 5301723143)) (node (lf 33538661720085) (lf 138553498501216) (lf 990895278289256508) (lf 33538661720085)) (node (lf 1728595) (lf 6375637000) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 6980100184) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3959644179) (lf 13087604776) (lf 101160975794212) (lf 3959644179)) (node (lf 9224227823600260169882) (lf 864783491727261736) (lf 990902974870650954) (lf 9224227823600260169882)) (node (lf 138003542139083) (lf 882786897200971796) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 846767993437601800) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6510092321) (lf 119859854393420) (lf 936839987864404006) (lf 6510092321)) (node (lf 98531217821735768226848834) (lf 105558217064500) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942187) (lf 1004410480183771174) (lf 942187) (lf 942187)) (node (lf 17248821441) (lf 111057922768904) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3162439) (lf 1098955282677825548) (lf 4630683653)) (node (lf 96218744414351) (lf 109963645616186) (lf 9002857885863061717048) (lf 96218744414351)) (node (lf 59929625468941) (lf 9150593976835685220424) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584210991) (lf 108858631249990) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 3178857) (lf 936830092259754004) (lf 10403094675)) (node (lf 101717107859607) (lf 864776894657495068) (lf 7748542345840383574084) (lf 101717107859607)) (node (lf 14832787653) (lf 122609103093768) (lf 14832787653) (lf 14832787653)) (node (lf 7986798679) (lf 134148204068959) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129237020685) (lf 13826023502) (lf 107758045659172) (lf 51129237020685)) (node (lf 16980091067) (lf 9297996775047603634216) (lf 990906274210873424) (lf 16980091067)) (node (lf 68725987057741) (lf 81371108990996) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153060609606975708) (lf 891810587452260360) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10773348921001831055364) (lf 92369446043676) (lf 8117450191423830261802) (lf 10773348921001831055364)) (node (lf 1646665) (lf 7379562420672666271798) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 105014769680426) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 1098999263142838280) (lf 3178765) (lf 3178765)))) (node (node (node (lf 891803995751956615) (lf 3440975) (lf 9002758786880050085908) (lf 891803995751956615)) (node (lf 30240126951443) (lf 138551351017536) (lf 936849884542795832) (lf 30240126951443)) (node (lf 113813078204559) (lf 1135026961187029068) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211025) (lf 111063493050442) (lf 7584211025) (lf 7584211025))) (node (node (lf 10537312403) (lf 3424627) (lf 846767993437601828) (lf 10537312403)) (node (lf 66524816023605) (lf 9298023790048298139676) (lf 990899677409542212) (lf 66524816023605)) (node (lf 1761367) (lf 134153237331976) (lf 1761367) (lf 1761367)) (node (lf 70926621024345) (lf 1098955282677071880) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 121508719730837) (lf 1008892084880957468) (lf 1098989367538040868) (lf 121508719730837)) (node (lf 96718788228421268288241696) (lf 1080956277062467624) (lf 120953527664732) (lf 96718788228421268288241696)) (node (lf 16980353181) (lf 108864469516324) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 101162317971464) (lf 2105583) (lf 2105583))) (node (node (lf 127005338427527) (lf 11274715176) (lf 7674674294856513683506) (lf 127005338427527)) (node (lf 57729259970569) (lf 900822185156345914) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 1098976173398679602) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 909804095509135372) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286727) (lf 3375413) (lf 882782498684698636) (lf 286727)) (node (lf 7046897705) (lf 119858445107246) (lf 891810589734125618) (lf 7046897705)) (node (lf 129207314800843) (lf 1116998268757835840) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807456308923179341512744) (lf 1004413780731969604) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624369291) (lf 3178841) (lf 9002839851673342902292) (lf 13624369291)) (node (lf 33538661834789) (lf 136353267253326) (lf 9002902924058358759484) (lf 33538661834789)) (node (lf 12396644407632502292552) (lf 9298167939321234718810) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577896691) (lf 1004423677276291154) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416376981) (lf 3473789) (lf 882803388063301668) (lf 12416376981)) (node (lf 94905178124558541550600218) (lf 8043744272225569259548) (lf 990900776652734534) (lf 94905178124558541550600218)) (node (lf 1549304248956297302) (lf 76973062479884) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8255135803) (lf 101158828146696) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269911) (lf 1080969471201927232) (lf 7231970444888118886438) (lf 1269911)) (node (lf 11953940559313576148996) (lf 9150593962542034059310) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 123709890896033) (lf 7248535588) (lf 123709890896033) (lf 123709890896033)) (node (lf 8657969249) (lf 909835981346619400) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3408193) (lf 936825695555420172) (lf 1335443)) (node (lf 15772115115) (lf 16912449588) (lf 945853785262669874) (lf 15772115115)) (node (lf 59929625469003) (lf 1080973869248512072) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930667) (lf 1098986074036666436) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222791) (lf 3408225) (lf 882786897804951572) (lf 11745222791)) (node (lf 93089501971846011145191444) (lf 756690502795198492) (lf 990895279363031100) (lf 93089501971846011145191444)) (node (lf 12470512451469747699730) (lf 105014769303560) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104933028083) (lf 134153237332056) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361547) (lf 1335348) (lf 882808885621522468) (lf 10537361547)) (node (lf 68723839311931) (lf 1008898681950601256) (lf 990902975675990090) (lf 68723839311931)) (node (lf 9224371956933029675210) (lf 1004413777510744084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 91266444738568) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1581217) (lf 981902379597906006) (lf 91266445148198) (lf 1581217)) (node (lf 98531217821735768159698950) (lf 963880277192015924) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925349) (lf 990896932522786854) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 114356189265928) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 828743699055018004) (lf 13221666949)) (node (lf 1071961176664260774) (lf 123157785346106) (lf 882806687940509752) (lf 1071961176664260774)) (node (lf 44535523139655) (lf 963883575726948428) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 122608834936902) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 3309929) (lf 945837292588253204) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1080949679992504348) (lf 909834884116725828) (lf 9076653869361651925158)) (node (lf 14161584277) (lf 122609640030216) (lf 14161584277) (lf 14161584277)) (node (lf 16712130791) (lf 134155384815724) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280076) (lf 14631329882) (lf 1098986069003108388) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 8265006128515753967656) (lf 1098992666073170000) (lf 16980091037)) (node (lf 12839492374438441861196) (lf 105014500835364) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1153060609204125884) (lf 97862440861704) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 30239724216359) (lf 102265050841116) (lf 936842187961401386) (lf 30239724216359)) (node (lf 40136939708425) (lf 9298023804341949300790) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 882810542271004722) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 666609713080860684) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740205152082650513412) (lf 3178833) (lf 765693306419363860) (lf 9740205152082650513412)) (node (lf 63225610002451) (lf 119860189937736) (lf 990893080071340088) (lf 63225610002451)) (node (lf 8191291231262545068174) (lf 1135039055815114828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194641) (lf 111057922941002) (lf 7584194641) (lf 7584194641))) (node (node (lf 1286293) (lf 3277173) (lf 91265370996772) (lf 1286293)) (node (lf 12953526455) (lf 8043681221830785957916) (lf 7674755370644922777670) (lf 12953526455)) (node (lf 48934106488855) (lf 76972189581324) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950812216) (lf 801722100888010760) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615939732) (lf 1116999921246863400) (lf 114356189265956) (lf 8117414157133615939732)) (node (lf 1153027620231151800) (lf 8855364989270316662824) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778331) (lf 111057050353700) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 909830483788398600) (lf 2056431) (lf 2056431))) (node (node (lf 8486322021408760414342) (lf 109962437656616) (lf 7231970451485188653106) (lf 8486322021408760414342)) (node (lf 57730333745161) (lf 963872580610654266) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 101162049855544) (lf 6912794663) (lf 6912794663)) (node (lf 3227941) (lf 76973061996556) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 7453376395475658784780) (lf 1106053)) (node (lf 1384614) (lf 138550143057966) (lf 909824987169898546) (lf 1384614)) (node (lf 1053962173398212802) (lf 9150548936441364922432) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925227) (lf 1004418178778546244) (lf 1925227) (lf 1925227))) (node (node (lf 1207006482449645572) (lf 3293529) (lf 7674692292762348781588) (lf 1207006482449645572)) (node (lf 64324987412517) (lf 131955757547606) (lf 909830486070214716) (lf 64324987412517)) (node (lf 132506252353743) (lf 107764958093380) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577880275) (lf 115455969452114) (lf 16577880275) (lf 16577880275))) (node (node (lf 101165808402580) (lf 3383707) (lf 945853783786012708) (lf 101165808402580)) (node (lf 103916399583387) (lf 9298140883638609985564) (lf 1098987168515063878) (lf 103916399583387)) (node (lf 51133398278219) (lf 105013292859412) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598971) (lf 111055640756232) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237135) (lf 981894683016511560) (lf 846767996390572070) (lf 1237135)) (node (lf 15369543813) (lf 1080963973643681844) (lf 15369543813) (lf 15369543813)) (node (lf 9445746397716005126304) (lf 134155384815652) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050865) (lf 990900775847247880) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3522881) (lf 945832894810177548) (lf 872488965)) (node (lf 1540266) (lf 12214435894) (lf 1098976173398622258) (lf 1540266)) (node (lf 59928820162629) (lf 8265069196502723313736) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630988) (lf 945864786217418822) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1204243) (lf 3514795) (lf 8117459186528457113620) (lf 1204243)) (node (lf 30239992635415) (lf 7379454319987958022172) (lf 1098981670956924988) (lf 30239992635415)) (node (lf 16309215443) (lf 107764957872136) (lf 16309215443) (lf 16309215443)) (node (lf 16980582645) (lf 122610311299164) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698111123) (lf 13087719478) (lf 945859281344233508) (lf 14698111123)) (node (lf 35738221977629) (lf 7896026211044618059816) (lf 1098989367538319434) (lf 35738221977629)) (node (lf 9224371956382669815962) (lf 81370236518420) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 882798990016725000) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 319523) (lf 1135024766928781398) (lf 9003001991155533185062) (lf 319523)) (node (lf 127008023060679) (lf 117653516156980) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925351) (lf 105014501408806) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 115455700910088) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3260747) (lf 909808493555646484) (lf 4764803079)) (node (lf 4362461225) (lf 109964048269376) (lf 7674737348549831868472) (lf 4362461225)) (node (lf 100949364644900102929465358) (lf 981902372551442508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 936859779543466058) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 1098959680724205588) (lf 7748434236364146507923)) (node (lf 1515577) (lf 7379535384781250838556) (lf 936856481880997956) (lf 1515577)) (node (lf 16443482261) (lf 120959097602056) (lf 16443482261) (lf 16443482261)) (node (lf 16577781975) (lf 828739301008310280) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506572230797) (lf 16107724912) (lf 108858631045156) (lf 121506572230797)) (node (lf 516155) (lf 900812289551695912) (lf 115455969525842) (lf 516155)) (node (lf 139103322218715) (lf 122606955348004) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007735) (lf 1098976173398310920) (lf 1007735) (lf 1007735))) (node (node (lf 88859811120685952419553314) (lf 113260167282716) (lf 93465468403754) (lf 88859811120685952419553314)) (node (lf 57730333745223) (lf 1135007169977614390) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 1004411580500721714) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 7305577262904345001996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2885787659) (lf 3293521) (lf 7305712375291212873748) (lf 2885787659)) (node (lf 92487031319406406267060242) (lf 138551887888456) (lf 1098979471933669432) (lf 92487031319406406267060242)) (node (lf 1712209) (lf 9150548944137946316878) (lf 1712209) (lf 1712209)) (node (lf 140753663541456) (lf 945870277333106768) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3691175943) (lf 3408249) (lf 1098969576328445988) (lf 3691175943)) (node (lf 16711622839) (lf 927827290380402716) (lf 9002920943954426413126) (lf 16711622839)) (node (lf 118211661586583) (lf 891789698409218060) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554745) (lf 891794094777597960) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 778273) (lf 123158389325876) (lf 120952453791780) (lf 778273)) (node (lf 565315) (lf 8265123222106065813544) (lf 565315) (lf 565315)) (node (lf 1827035) (lf 115455096930340) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 990895278289027080) (lf 2023615) (lf 2023615))) (node (node (lf 22542605918217) (lf 119858042454056) (lf 846774593728774194) (lf 22542605918217)) (node (lf 13490503876) (lf 1135009369000869946) (lf 13490503876) (lf 13490503876)) (node (lf 16577781927) (lf 1004411581171810364) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 8117369110137863028748) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 7748542315054057996300) (lf 1597573)) (node (lf 10994520702000933650442) (lf 13422362676) (lf 9002920932959310135346) (lf 10994520702000933650442)) (node (lf 8634058124478159274122) (lf 9298167925027583557696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 990899676537126980) (lf 7315742763) (lf 7315742763))) (node (node (lf 85771370446980) (lf 3539291) (lf 846758100785922068) (lf 85771370446980)) (node (lf 64325524332597) (lf 131956025983066) (lf 936852083566051388) (lf 64325524332597)) (node (lf 131955422773448) (lf 81368088477704) (lf 131955422773448) (lf 131955422773448)) (node (lf 16309182643) (lf 1099000918718709842) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269787) (lf 3539327) (lf 97863783039012) (lf 1269787)) (node (lf 7010609527555859234970) (lf 7600842277067709333544) (lf 936859780415881290) (lf 7010609527555859234970)) (node (lf 104576584825608357357961242) (lf 765693306889125908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 6979616776) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140627507527822) (lf 1117002671837872200) (lf 9002893904764476096550) (lf 8191210140627507527822)) (node (lf 56630151028807) (lf 102259682132020) (lf 56630151028807) (lf 56630151028807)) (node (lf 942181) (lf 860290894061338662) (lf 942181) (lf 942181)) (node (lf 17249018081) (lf 945866977925742600) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1098955282677694476) (lf 1409392645)) (node (lf 1540236) (lf 131953610063926) (lf 97863783481394) (lf 1540236)) (node (lf 59928820162573) (lf 9150548940839411433544) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845590604) (lf 122608834773062) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5570207763) (lf 3228003) (lf 8117477200926966628372) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 9150341751067296202780) (lf 8117459212916736180292) (lf 93696104730989123407757334)) (node (lf 120410953375891) (lf 108858027065352) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 1099000919389798492) (lf 2023543) (lf 2023543))) (node (node (lf 8043618171440365453450) (lf 13087801408) (lf 103361341259812) (lf 8043618171440365453450)) (node (lf 12953559227) (lf 7379535391378320605224) (lf 990906273405534288) (lf 12953559227)) (node (lf 53332555816989) (lf 1004423673115541524) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 93464394285064) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1400995) (lf 1080987068958376032) (lf 7231925411090868355114) (lf 1400995)) (node (lf 7896134315035445444742) (lf 1008923970718318644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990891) (lf 882810541734133802) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 7248478216) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 81371108507668) (lf 13355835527)) (node (lf 1369155863667130408) (lf 119859653066816) (lf 909828287046959160) (lf 1369155863667130408)) (node (lf 114912858300559) (lf 1135024762163740748) (lf 114912858300559) (lf 114912858300559)) (node (lf 8855513644349823500462) (lf 111057050468426) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1243022086335799314) (lf 3408241) (lf 81371109064724) (lf 1243022086335799314)) (node (lf 35737953558569) (lf 7379562406379015110684) (lf 107759119564868) (lf 35737953558569)) (node (lf 134155184259220) (lf 6980100104) (lf 134155184259220) (lf 134155184259220)) (node (lf 66528440295513) (lf 76971719622664) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 121506840682637) (lf 16913031292) (lf 111056580591652) (lf 121506840682637)) (node (lf 1564859) (lf 9150485872852442087464) (lf 1098999263142838360) (lf 1564859)) (node (lf 139103053766813) (lf 122608163455012) (lf 139103053766813) (lf 139103053766813)) (node (lf 974943) (lf 936849882931986440) (lf 974943) (lf 974943))) (node (node (lf 127005338443943) (lf 131951865233436) (lf 9003001993354556440618) (lf 127005338443943)) (node (lf 57729796874309) (lf 7379562422871689527354) (lf 57729796874309) (lf 57729796874309)) (node (lf 16376438980) (lf 105015306682418) (lf 16376438980) (lf 16376438980)) (node (lf 3391773) (lf 666609717912698892) (lf 3391773) (lf 3391773)))) (node (node (node (lf 5033517067) (lf 3227987) (lf 801722103438393364) (lf 5033517067)) (node (lf 1089973376620322978) (lf 15033172044) (lf 7748515319844572790844) (lf 1089973376620322978)) (node (lf 53331750412361) (lf 9150593980134220103758) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753663541456) (lf 1004423677142073424) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1237127) (lf 3506553) (lf 936842186350477348) (lf 1237127)) (node (lf 16711622825) (lf 1080949679992700956) (lf 936857581124190278) (lf 16711622825)) (node (lf 1108007568553853078) (lf 945832893937762316) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905708437688) (lf 81369766199304) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 188431) (lf 1008913531129298998) (lf 120953259130916) (lf 188431)) (node (lf 1614019) (lf 9298167911833444024360) (lf 1614019) (lf 1614019)) (node (lf 53332555800657) (lf 14965997604) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105473) (lf 891820483057057800) (lf 2105473) (lf 2105473))) (node (node (lf 57727112241161) (lf 138549740404776) (lf 7674728338052042227762) (lf 57727112241161)) (node (lf 50033081294923) (lf 8265042170506912530496) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500755017) (lf 103361073111100) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244331) (lf 828739304498331660) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p33200 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7b2a5bc3610da6040416854b58ada1e4c2c354b38ac21652a17c489285d5276081949ca963068c19694af82460532a56c1a5117205343f2c8390fc9162e2b6858aa957193c32685c4a9530d8408082cca94f22c447cc8fb11f152963b2876d0e8d517e1bb804701c2517c1c754a3870a0dfc27054a1825e026c0b5549f8f2e1d22a4ec5790dae0edc27f549b8362045aa4cc3f707f6116c1e25497870618ac2e254958aea06c43cc859486470d7c191549383621652401c82b100552460d4818f02dd523e2fb85f30ef90c86113832084e706ec139548d8e2e0c8aa09c79728250dc63cd8370a917179402b94898c22521e0379485919e1f0e45587c2a9070404169432586be0c92a40c35f0e2e0c92a3fc7810d4a1cc2129c36304a551f61ae81ab06d951ee12794798cb6195c2e2451189d21442a3bc1b900ee08922ccc4990f46166295ec3fb07ee11841e25027a04e4b7c1ed92bca04f0f9c1e7930886eb1e9c1ba5009a012409c808842b2085409e804902708524052a3ac3e70b9a0e3a813c42f2013409c8118441201151ce3b687630e0151c608184fca8df10c421692e6a8db010ca33546b830a063c08a5469837201fc11254678ba60e42421c8ab108551960c2818f0235518e05f8045055a1ecc9e2546191561f62a2fc8450fb720ac3ed545d8882110c77247238b6e16e439153918bf24e42a2dc79b0e9551663d381b306e5237e484890b11bd0d361a6879b06e5515e3c38366a8ab026c3a7805d0065514e1bb84370ba60e32a28c5d100764f8aa27c5d50c3e06e403b93e7044651363fd87eaa8970e042bd85790789510e3d39442a89301fc1115447845208ac20e480b9206202aa22c25904ba281aa21c57503661662976d4430bb217549765443a29a17448a7411d840607ec87441198232061c08e544181aa131215ec359057950fe01e838d00d650f63e0883ca87700f41c654398702017c05983c4a86f0b049c85435810e1062a19c133025e1062a18c579272a00cc096819ea85f120c53c542d915e50ae48587dea853040c08d47118e261c442e241ed837a07b2a13c08708354e460de939085e30d743d082f106e950961ae837488e315ec0598470a847021c20e54218e3212ec299541f8c4e1712817d41f25ae110c817541f8882111c805502ba0564d2422292d2a83b20d445ac8b71169506e1a58748a833012c0628032a82f04040d782ef02355056387812b0619504e326877ca82315d42b18594a81f013c1cc540d8d3e0354140540b8b9e0722a04c5ef00b20eb2a03c1f7280b071ca01c06d28031fb43e0c9050f814ffe025809ea7fb008404f53fb817e0ab40704703894e136a37fc7030eca1bfa9fcc7970e8d4fde46b87eea7eb07fc03753f380964fc60b2809ea7df082c0e353ed8e4e111c31f53eb8f5a20ea9f4c7270d554f9e0da804103954f9630e863aa7c706d49f0c2a903954f7e0d78116a7bb06a408b53db8c7e4f6641f88d791e6235a9ebc2a927ab1ca435553d3840a071a9e8d24f24d60f9c7b053cf8db2043416853cd838e181c31d485190a2240c41d53cb8cc2127a9e4c85112061faa9e3c69d0e420a0a071c0bf01c54f162ec82ad03954f0e36c810d09f94f061be8685017e12c29dfc0e3277b1fc43ebc8dd0fad1ece3f887b30fae03829ddc04d07314ee6328867ca76f06240c382530ee60b4a9dac65304a54ece38a8532a75f15d42cc4009884a0022320c383275d18f6320859d0c791a06088810f033d19ee33d87670d014ec630e842f0c7d4ebe31580910835031e2d0860e818b031c062819ea757202c48188ea8fef4eac3fb44718cba11c29cfc37f07e2116c1cc85af083509461b18250a6f315ec32e84748e9f054c0ac809b033e03149bc474d8e9a1d8c3a75379837a027c019815302b24de29c4c1c1271141a61f8906880130024001939ea75b15ec238484d91562132423c90310a11eb63d68846a757240c463485f91c6217a9d4c61f0c3a43f23fdc9030ff54e9e4248852800f001c001861f04454e96081819e91031ecc44053a380120004464c5e507551ec63d888c8a74318442d186a690931ec4424539f8c3a10229cec85511e621fa42cc7b710011fe648287f8849b0d8c12647b78f6e21629cdc7f9120a1ff29ccc9030fed1ffe47987fea72f179c3085395820e042c019410582120414019539381fe03f4019437386ba0dca9c8c06503dd4e3e1a081ab06e54e364108917120d4e2e064828096771dac3b3822904a12cce59982e705b20b9459d4b3396662f3416d8b5296670b741748b32a713032434a8280a70f06a492fc101023547b68f6925f088a492a8f6c433085a49528f2c3cd07ce0f8c7ca41c7836a071a885c1bd0b7209ec0f84287850e47948f69141051247e2143d10b053e0a1c14d9120a70b1dac3b18131064547b614682a3221924ae49f892b12ad47968f2910ba3da0a4c154910aa3db44b414791eca707096c50251e5a246479414b9246a70319bc33992b2a6fb4e049be8a69091612046295381950229cc9bfc48508f22a2a9bec487091211f461b492b84b624aa9bdc05d26f301840cf537784b628529bac2f3020204621c5c37707154dce9b99375006e00ec7e75375a6e63ba40208ed0a6e700e401f80451da54dc69b8903d08864d729b8c445088240e29b7c1a706cd) (ReplayFast.packedGroup 6 0xc3e386830ea74b15e49d255238e665486474882eaa3f03b4073803291132224279551d8f4e53eaa8dc0ef023154660779517a8d6539aa8ac4b528e1544e0e68216aa231fd4422550f8e1e0ffc290550d820a0b4a089c2d70225542e0548458aa131e94a7d55078e4214daa7dc1af29f5541625a8536aa0706240cb8112a9fb53f4280550182020b42364c6c904e553fe1138250a9fb503419354eb8c6a1e0c2a681250e160ffc39994eb0a4153ee17c94248fcb1f9448954f9846608e2a7bc21d047153d60c481970229519ea338588a9e704cc29a54f18c8a115aa77c5f9078553b63858520a9d720ac48854e9a7ee18faa73c1a901de05b2a72c13d0e4214d2a71c3b108dd53862b2948aa9bf50b40a754dd82020c02a59d41d0b1152660808116a91706b42ca54838ca60942a3dc65d04a151d60498238a8df2204420546d81de0452a33c73328c723a4457437586ba0dd2a2bc8430f79515640187e6a893060c4615447876213faa1fc0ab049950ee329824ea82720a445c540b81aa1a7c141540791d21cda9f6c04b28a94fa61c19498a743172c9d053e386c2520a9ebc36328f54f4e1ed948aa78b0ddca1f53b78076501a9b7c03901c140be2e893e8a05717649eb491f8ba24fb248ed02f2055246e2ba94b2923310cca374917888a51b248ac03d28e91c4e389941286430d8c190490b86aa515a484c1b528c524161bb946692070ddca1d48fb8c425122479c383288d23be0c593b691930de446448e3808a4f1245bc5d927c522ae0da940a913b173c9e941c3836a070a110c1b9044108960dc8224844706e4111440d86f610322c4c56d0b110e9e1bc83a6875b0de41d642bf86b20afa0ebc1b703ad07660db81d883ab06dc0ea440986f6102215dc35905750c2e1ab830a848b0d6c12241c9836a07220e2c1b50389087e0dc821e839706d40e54277837609da13ac1bb04e920e61aa936e86cf0d541b3438d86ee0e321c4c37707110e461bb8390895f0df425743a986f20ea21d5c37907550ebe1bc83ae89570df425544b386fa12ca256c37d095914762b7851c8a4315bc29044578ae6115a3ddc8390f7520de41c8836905320e4414481f9072207a402c8391009060e45b81828fc722dc3f14861916e2182435c8b710d520ae45b889c802b20ac00a47f590561fd23e7c82b0f9d1f1641587c4901b20ac40647b591561ed2453c8ab114d225e455889690ef22ac43b47cd91561f32441c8ab11051ee647187b891c3238c470486991c621a245fc8fb117d204e47d8812911323ec44448e99216242244dc90b11352176485885c9047242c411481192162042460c9171181221e48b888690c7245c4314821922e208240ac9171029237646e88ee914b2374452489591ba2252451c8f3114521ce479887290ab23cc42a480991e620223e4c8f30f912246482889090e324144384807920a201a3f4c9030fd11eae48187aa90f7240c43d476192361d82473c91f0ec1231648c8760918724743b048c1922a1d82346c8e90d1922fe473868c8b5723042d548bd917e16aa45dc8bd0b551fa645d85aa8fcf23142d547bd918616aa0c1c7e703051eee3f4818280b71eec02d47b98f7a016a00ac7b900291ed63da80148f5f1ebc00a47ab8f5600523efc1a50ada1624457890b0fbe048c0a689090e1a1cc4456891710420a6418653e1836a17449f0430986ae0c22186c35706190c3e1ab830e8a3f15bc28f44f18ae213c2279c57109e511562b9845488b315cc22c440786f6101a205c37b081510161bd840489630df425845878ada161a2c2c56d0b0952d60d394b4a76715dc9d945998aea16621b8c35d06e10dd60d98374a92715d4a4954718af251c2a4bc1bf292d52361af948ca86f17e4a1b54698c4251a2a19c383286550d61c19434a8831a7ca2054238706508a9f3c5d527cd50460d69410a78f07049e3541586ae5052a13c383284d50261bc9408a81f0dfca0753bb86fe4eeaa10c57728414ed61b193b4849f0d8c127425586c6095223ac57b08e90e661bf83988a5f15dc297441f8706107a20cc3830831105e1c18416a71707049c5446f8af611ba236c57b08d911ce2bd8472859f0d8416742d386c20b4a16ac36105a90c9e1af8326863f0d7c18f41ef837a07ba0f5c1bd03d507c60de81f084fb070413e428183820a02262c385098907a60de81e887870e041e145018af2140227fc57909fd13f62bc84fc859b0d8416642d186c20b4259dc0ab16754e3e1af938e850b0704142427f838209fa141c1c1050508ce0df8232878b0e041e243c187020f021dec38107790efe1c083be88370e0c20d441d8706107227cc57909f113ee2bc84fa86df0d741b7436d86ba0db22cac5750b2914de2bb85368a6715dc29945318aee14c229ac5770a69164e2ba85928b2315d42c845978aea165aa5dc381297552de17b94b6869b06ac1a653c38af24f0aa06c1c128194f3e1b093cea9b74e441fb54d9808e0e3a3ecc8ab0fb20382a6bc5b90d7953560818114a9a72074445c8b71115206647d8818a7574eac13954d18ca619e2a67c10106020462a66c1a90229532e098816aa9931aa41c7884311e1531e05e945ea98b06ac1b954c3835e0dcaa60d46111e152fe0d8811aa97b01941fb54bb80ca17e41e254b9815e02ac019438f86ee0e3a2ddc5bb004e)) (q (ReplayFast.packedGroup 6 0x1ddc37d8ce7197a337437083d718612f665ec8caaac8b005c1cc564394b2282c12d8a80ac8316dc20d563f8b720a125ecc199031604545ec940eac7b02f414c963329824dbab1cc35f06c2353ab19c5cb053258caa9ec3ad0b4612ba74dc4af19a322044254bf98b9e54f44554bd98eee58bc0cc84ff06be1dac0c5836106ba046c08a84d9099e1becac8830103e659045ec8cdd2c7e33425ecc76b0eee1bec1e3805717b23a947578ddb1af60a5c01d963c97b30d7c1b08e9b0076361c6c98d751ab21b842748a2d17f209945ec4e9b80ae01bc3e087ed1d363b146c38ddf0bb20a5c0e44e9b80ae01bc3df87ad0bca58e41d684e91d3559063b587770df6590471d563f99ce32c4b1f8ca4ac8339146b38dd51ca258fe3708297145958f6a0188aaac7750040e356398b961b849e956378ae602a40c1561f817a0a54b0f5635889a4f2ab19c6871b7558c644187f2ab4f569c9bf8a70ac5f0d841b1962d8bf201940f8562b8fe61f3404b562980f21fcc3e68098ac4f116c32056258bca0e9ab11c5232845585603f8621081536ee37086a89b6f0d7c1b08daf81aa1a7c1424dab91ae18e26d1c5c91b3f19ac31d4d4f8d2a09fa5d1c32d174532ae6558d4e9b3b05946ccc087013d347630f94768f931f243f74cab9b3a07cc655803b1a3a1fcc0e385d51b6d3476655803b1b56210c68e8da30bb62b1a68ed6151b32367c14a8d1d052e13646dd4d9fac46368cb0a8d9903320d7c0c5835d022a58943f888dd09b213540778dbb1b5e176434386ab0e4a1cac1a88d9eac4b3674655803b03e6070ab11cd9d195600ec0f985db03921fcc4218dab158f0f941c74ac5958e2b141978ad0ac431b84516561d8fda1ec43f788d70b9e19acb0e561f81c24ef4455561d8c761684306561b87b61794b0cc0570759584e0229612ac2f1a2c06184aeac2b36740f9835f06c209fc13e95910d2a02dc68e8dbb055a01142ec96138f660722b08d60f0395582e46e87f09b67582c1804d9d995636746d9560f8fe223743544d9d9a9e00ec6d58d9d07de082c45587f30f8601cab06c19903160452b05c76b0eee1bea6ced60b1b320d7c1b0835d1a9e0a2414a8297051e367468e8dbb1b3e0c0407786b706a1582e1af836104fe564434a8d1d1b760ab46a75555892e5552b04c3391215581e1ab870d11815816b028ba5065e2e72b02c33306722f7ab01c32f01f61b2c13282d9057a242cb00c815105957fe02483892bfb54440e355fb837e06f412755f989821402afbc79d0cf1550634e9540abeb1b1413282dd057557ce3868732aaeb00cca5c9574abe301140e155ef8bba4eeaaf6c25104a608ac0ef85c4abd71d9427f55e9831e14daaa1c0a92a85579e44085aaabcb12841fd55e3a8e257863b287730cf1577e1b1819eab1714f43858785034a54ac19e958a86db06bc1b655dd80de576ea0081c8abb3015401e806f287a0e2aaebc13d0e4214caac6c7852b1957562b195d38f3e522a090c0950242053aae8c1230e1a0c32a40c347290155fe0d9957eab9f0d241b942bf8d9603ec15f55cd90462312ae5c7f50fcd57267e482032309571e2ed838ea8c7518c39b55c58a7a3192ae1d5c30422080c89455c39eca081478755c1a72a13faa0cc085037e5062a6fc1a5024a14fca6f8586a4e7570493986e526d9570637086e924ed56fe0868500ab7b1c2ca3355bb8d861bba965d00912324b2c2229330819f034c067819eab734cac81e842d25c12c5e2a385490a762c5aadbc4b509f14dc69b892dcab6b06b42b18592ab672a9423d8a8eab630d7c098819eab5f04c419255ad8cba02cc239558181f65602ad5d591050d56a6411882eab4f11ec2428a6aab4b2a9455484891505290616c8a40aa9f04c4aa748f38cba51ec059825311e607740ef83c308e9568e07d86cb0306207415e55a1815e078c129559f81d203c4019559d896a13f2ac1c65d2b05566e126819705a956663d38594ab2f03bc0b755778e161cca459d577029921a643488b281d704b4075816cab2b0994a0a559384ca0c32ac4c0fb2b115646064827cab1f043427f558d8b0e562ea318730ab1315c41ab86cb04ca0af440f88e6a8cf1e14a335587a972094aac2c385070614c2ac1c0b304a5560636582bc9113046c08c80f12725219e4448866aaff1e9c2cb557d83224eb2abdc2ed284a55b63b287672ad955e63f2814eaaef1f8c41347df8a961f7aabac22904a155ce0819446aae3064429a556f8f6222eaab5c1db049e09343b9956aaadb076c129956b832e0b4aab4c4b52785554e19f9552aacf089ca3dc0b328f555963d8883caac71e8c33e5561835a1662275c82b024a1c2c0c184eb0a3d557e9c883f8aabb4e4c08d4279845a09e2aadc3b107e555663f18834aaaf54441c755558f464ebaaa9d527044e0dcc0c281892a4955463b794fe84f309e401954e18f325382aa7c22729010c3e091830e9137040c27f430f866a0c3a432c89b10c955360778116aa971f3c46d55498f2e19e2aa3c6d50ef955161ff95438c96115aaa0c6990ef954fe3d28372aa7b1844a9dc7b10fd954e641a88b50b1554de3148232aa6b12d429995338eda13f2a98c7150aae1d2aa97c7a329a1530e3d294c2aa5b1e5ca68552b8a961e142c455298f36530aa93c2270ec61d9c192819129fd5496a7f876f0649) (ReplayFast.packedGroup 6 0x23c0488324a7ab1b64adf53a78b5e16b422d83c12747008420d4e6d8092072a728c04100763b6a725c5db0092071a722c7930b1138de3c683671c5f37543774e23817a1eca6efc0c31bbd37963a283509bbf1a2c2584dd5906e24025c6c7db01c12e261af836306ba2e341978b889b8f4e640ec4d8d9ace36326e1c1f5038d36de00d8029013d36ce1c88d93a7b218ea6c6cdb72c7213826bac02904f935b634293d49acf0d7c1b095909abb16fc13f4d598c3e247a6a9c5170815338e0e28cdda7ee18ea66bc3db2ca1330e2f286691985026604c85452761330e1e9860e997b01b4a42860e996319cc3074009889e00249d393a29937326c01e803719e1326e65b8043193532be2f2860e99570724a88838c933b16fc11948ab80ee01e46df8e6d1c15213601e8ce7071d1f9e310945528d109b604a87aa84d309b413487e70b9e17346b047e79c46176c6c3426984da09a465547bd8f621832138c045040e5772137c5bf0d7909a613882692c9e09bc3de8d87052e377a3ded64f0d4658bc1b0835d0f7a359c6c68d590d0e0a346ae8ca5133a07cc6d947bdac9e58bc14b8cb11ba909be6b082971b9d09a6b1782691c0a388c6b08e290bca32dc1ed820b007637940e4426984e258bc455868719ba09bc6b38e4b04d2082cb264269ac5e392c13487e71986187c7368dc284df33741378d8d19c601246e3426f99ba0f342f2868703760ddc1af836106c632bc6528057007a26740f981e903d600842db82331aa6187c13787bd1ada213466b841a933b17940dd83772ade35b47368d530c3e26743de4caf8d0e0d7c1b083631c5e07cc10581e903d61f9c01085b70c3e08cc65748ab84e258bc4558e451b0e377c024963f03e607243f98843197a0e3a455c3772c5e22ac6b38dd51c9606d40248db72c7e38dc0f9868503921fac3f987f11086237448a89050d56364c68bc6310fd122ae1e68e512c7e07cc4558d8d00923732455d63f03e636dc1e685e506ee0d7c1b083631c5e35d434288ab03e216dc2dc8285005203241198d171aa6011c0dc861f28ae0e3a455c3cd06ee0d7c1b0836300a600840118285194a16fc48a82331076354c0dc88aaac7f0d7c1b0836303d207ac011963e9c5f01241e68dcdaaae0722138c2711c5e3732b28c05700dd3946b178dcf2ca23752717d62f1ca238bcb2796519ab232c60248cb11b8f082c6e3564f86be0d841b1964784fe09f42dc9405804607c2728c35f06c23942717c35f06c238bc6a78dce9ca337546a78e509b9b0d7c1b08ec51a9e377a138c2711c4633766e68cdc9d4b02141194dcdac5e39141e780571b0e012410194049b0305a411b4cd7889a0eaa665c077012d32f61e58ea484e309c46c08cb719c609a46618e6d197a187c6574cbd84d2330c3f3868b009258bc1b083632c8e07cc0f481eb1b9a00842db8cbd19961eb420e83cd1076148c1c6844119ad591e024962f197a0f349e6d557038d1f9e134804906ee364c0dd88bb0fce21243fa8dcd03e6071a6e6d62f06c20d8c0f481eb00a600842db8cbd1986106c1e6826b889a2322134c04906ee364c0dd842b0c3a09ac13487bd0fce22f442187f511ae4f341c64d93ac5e179465e426b8c3a10ac02481cb0fde235c6cf426986be0d841358269178936066528271837658bc1af836106c637340f9820b03d207ac6b08d671b26363402980210b6e17841bb803d07ce08cc6a9861f04de35b420d844d11921eb4424883b1176240c3458d811ae909be30f837703760d7c1b0842b00fe0e3441d87e90f5609c41378bc49b9b58bc6e696471c0a359c725964d87ce01240e387f30fda1f0c3d8866b06c20d8c30785e103e2592e029806eac8f2f646b08d8d2ade591c6b6556f807a0f6c02b842b2add591e01e85e507b6015c1bc81bb1cda354c30f899d0f7a1a2c6ba8d812adf339c1c64d81888213246c054038b6e07c24cec03d07b6015c4ce502f80ae2faa765c3db1d5f015ca014bd980760f6c5ec4e6d86be0d8c71dc62b012208ca6f2c7ed0f62376e335860e9b9b38bc7288d930092371e1f38bd899cf21143e2806e97b3015ca02426d97b20e4c13648ab8bca0de46f2426d995658bc5ec85c70bba0d8c1b085ad03d607cc0f8835f0b5e008411985b100460a14673805304da3a9471d835f06c608cc4558dc69af7582c81748ab9af60f6c01d8eaf037217941bc8dcd1bb60a5c45587eb1bcb1eb43f488c90c42187c226841b1cd937363438dda99cf339c6718cbd19ba32946578cb10c3e0de42f281b50d0e0a5c3f487eb038909b61af8363046607ccb17826d19ce338c65e8cdd194a32bc658861f06f217941eb86e1036a1a1c618d56f0c2109b6b178c310eee066427f81f32c8e0f641368dcd0bca1b846c98ecb007619ac44e953b0c1d37366c38beb807650124cec7c300dd09b61ec876b0eee1bec1af819903160d8461f899d17d62f44274826d1d2234ee267811484db0f641bc835f06c608cc2f28611118e1eb4464844d083634ec6f28ecb1b9a09b430f87e89a770f642f28611119a2374b248d751ada36346ac84cf098e10bcb198d3aac9300ec9e956479c8a359c6ea8e5100761a1c14b86e10d52582c4554c318ed61ddc37d819909fe591cb248e451ca20fbc3708c30ac931dac0c583d9185230c4b06850509aa165461656478ed6))) (q (q (ReplayFast.packedGroup 6 0xb14161836906d6067c234877c812b013c7748183054a3c3c1558f112c6202fc3428395006a006c00b837d00f20254442887f1102203442a8f210ba2187420480c1036e06e47848f0b058209d413e40c1889a00540a185aa812b013c774818305563c44b1880bf0d0a006c1be80c1012a3c242dc85e1036e0a0c18183111e3e3c2c2e587e68307013c77480bf0d0a0e5400c80171e42060c44187b7096212bc28a84e7083a3c5c78d840909d21134b3e41838d0a23c478d80f91e3d050e2f083a32cf503e62e58dba8183013c77480bf095e025427485f91e29029e3eb8909014d016602c81d8814f1f5c2ec8685009e00d4053963101f1029e3eb85d90d0a013c01a80a71de20a8c0e587f111ba030435440a7809e050c3eb85d90d0a0e5401a801b002e060c0e387eb0fe21fec43d88dd095e139c77f84e91dee0f0c2dc80a71e09060e0f981d12c7e060a0e8c5b905020b040c1c1f51dd5050e0278035017e050c3f5889d1e05050e00c804f00b602fc0618eef00221f5c2ec81b50d0a0e5400d801706fa129c3fd884710f6050c1548ef31e0a594c2dc86990306107477c861d0866102420587e9089a12a41e08ef709f20e7c61441838d0a0e5402780170a2a12ac27383c32ce1050e05f804f0d0a176401a80f983961fc446e86a901f23bfa060c6e51dfd029e81596531de5016e3eb8685009e00d400d86170b7e016c06180bf1dde3ba42ec80a70fd61fc43fd88dd1dfe030435480f98dc23c0a060c2a905063bcc181831128ee3bb2053c5d90b7e072c15182811de20b046e18eea80b71f5c06085bf0c2e1a141ca804f006a006c00b837d00b63ba477c81b50bb201e405387eb039658c415482a305060a047798ef106060c441608eed1dd651dc0e387e7100207443da40a78b6e185c1be887b0fd21eac25784e7074a59e202dc7d70b6e1a1401a805b0532029c5c68094814f24243eb405b9212016c79040a580f210c46a94095872a005c25796691e35016e06085bf0b6e0e5401a801b002e129c2e8964f00b602540da8f171e163c34788843306220a1478d93c32cd2269204ac5d10c2e1a141be80a5012a1fa2052c05b006a1744b2785bf00361fac4718f0b1e1a5954788409580b600d42e8964f018216dc3428395002e0df443d84b1095e139c1e180a5012a1eac1d28f15055a1eca04ac0791e2e3d247b78f3b1f1e0ab49df8311074202545f340a58ade211c1ab94150e1e04ac413882b014a1eac03c8f170a420ab40a393be814b03e41d28f151f1e0ab49df84090286029c0c1405b806a1744b2786170d0a0df40dc80a500b61fa2052c077037200d42e885bf0c2e1a141ca801b002e1fac47180a51e19016e03b81b90ff651dc02d8222818316fc30b8685072a013c01a801b002e18ac13980c11dd23c8478580bf0ba206e403b80a58ffe5a0a02dc37d10f61eac25884af01f202940e983a5282a208c02d40c184e6098c00b801b006a013c1ca8d1d0c56185c342837d036a176436381cb017e03043f587f11942327c7828eed0ff61fa446e902b289e51dc35586a90c921c343c086c1118a1d86411830c84e7013c13986c7018602fc77746c78bb2005c00d8035009e0e5468e86850c56072c3f888dd0d521aac3c081b50c2e0df43f587e910f616dc25884af0ade139c38583c32d021b1c79c84e91e7d1b1e36381b500ee513c3d5835b0c9203e405281d3074a1ee43b056819e823e6c03b83a50f5509ce00b801b006a013c1ca8d1d0c5616dc30b868506fa3ba47908f0b1e1a02fc2e881b900ee1ffc11182411e3659a425788851102203400a85ab04e6074c15a81f11e1159a627384e92cd11ffe2db861706fa20043ff88830f6a22f425784e7074a59a268ecd1d2c6358c414b82991dd158c677782ad1e19347631585bf0b6e1a141be828305020c0cb188ee91e423c2c05f82a5037201dc68e8f0f10020b0444187b51e1212bc02c84e72cd30f0c78a56318c56185c0da82ad0bb20a8c7828eed1de2347416087ff1dd622f42f38f028faf013c01a801b002e3c1c79187d70fd658c23ebc035009e3c1c05f8f231f9a1754b348f7d2d023ea400d80190ff621ecb4282951eae5a1c20e851509621a0c3eb56878b7e18ac1418f4306063472b42c035009e3c1c05f8f230f663f32b41d47706060a0ab40cfcd009e3c1c79180350036005cb18962b886658aab18d6311f9558ae03c962a8faf0a0c18183111a3a3d0a3e5c7d70f954efe9df93e6acff21ec3e8567d877e3c52b3dc3c11e2909d618183111e1a0a6413a567987863bdab3bc311058209f2b3ac7730ced59ce66884aaace33bdc2748efeacdf1b84285566d8e2a14bab18c5cf0396071c14a82a103e607e47ab8f691e660b04b18966b8b7207bab34c2a7028a4efc0e556678d4e599631a860aacc706d447156618c561072661c5c91986597ea9d81c6acbb0d3c11f565b80f210cc04b5659826614dab2bc7eb038d43561f790d4acab0c44141440980f21874204565385060c0c1888d1d1dd954460da9510875717941ed80570755593e1558d6d028a23c4a3080e2ac9b0f6c985563f858207bab1cc3ed0cd2183ab18c2a105020b047b455bfab7e0e9ab17c8c92b7f3344256440988661022ab7c2c105012e365c688848f671ecc9f35511ac62238aa42c10309f5515e222838ca8ab) (ReplayFast.packedGroup 6 0x15dc6228c470a7e03bc57944ef8aea15e42bb83f11c6a13a46428c890a763172276ce610aea396421e857f18d5114e2bc857b0bce1794228cda729763822052c7030132029470781491c66386c3708c950eea1da437d85750af215ac2bb857b197600dc1f786491b4e52ec70483f71872311c6228c3f08a611442c185810a36146427784ed2891192670d83ef1c661b842e585e71ba502963ba80990ed21bec38181490b9a010c6e1883b0f5a192405286e11b5a33540ff80550d8e21326d6c1490af215ec6d694bb07ee36e47308cd50756113c73d8c778aea15ec24e40a598ee02926dcc5790af636b4a5d8e3e8c93052475983e3008617346e188450f8a136c32485b91b72365c675820b2ca136e60a484031caa512c02993f519d531de2e685a30bce179420180430af215ec6e1884111ba1a9c3938b0b9b7252ec72744038af215ec6de94bb1ca9029622180430b9a0ddc2bc857718ee39d46e1883b108e029426d8385288237a40dd87e918ca15d42bd840318fe14fc0778b0a8c9315e42bb8648814b15e42bb85a70d0602943248e9e98ef010c2e68dc31082237426d85cd0af215dc1c294410196131434186a70d521c9c6c882971bc51c0e04c81490af215dc7328ebf0b96372c63b8e210e063a3c1c294411bba3a8c34383e30dc2532414b8d848e07399404c8dcb0e0631de0a48ebf0b961da43ba84cf1d1e1bec75186e118ee0fbc66d4c779b1615e42bd8c7709d2390ca5d8db119b6374e02a81ff291131de2bc85770af6321463b83ff18b9372e01b8cda9b1715e42bd85e70bca35266d894bb1c8502666c58d3f1a5e02646a44dbb8a2e377a694c7b10c15026603c84310292172430e8dbb1a6a13346948043072220ec422883f108e1f3c46b80989b7718742188149014a211c469861d1b4509ce33582729b6b1a5406482829b17134426c87690aea15e43ba85771b1636d470d8e171c1e388428b89190c3a315c63080a50a0a215c63288810e020bdc6ef93891ba536d60a485c906ee111448b883f11ae36d4732861d1b3d36d61bb8917107e235c42287cf1076211c2228043029217246da8e6107c635c410295fe9b6b01e430e8099881601e404c4d8b82921da42ba85790eea15dc7388ebb1d5a3a64716842d0a2e17340218c5718c20e44282883b18ca21ec38082f71bbe4e246f14d458bb639b2686c5770af650d2670c7ad10f612bc25685a307fe0e9a649c6851b76038a5f3d4a70de512a60a08f0a8293513c7358ec30c3a324c713842b09523adc5f38e950a2e000c0a48ec90d0a12c400880050816214448241498292362a001c42b0c3a21fc44088551082102c0018904829305246a28c931c4e12a475b8be71d2a513c73585171d86174c215861d0092241441d883f108e21ec46b840b1bbe01fc6f08dcb0d2a032414183111c021cb431f41499926389c2548eb717ce3a54a278e6b0a2e3b0c215861d008e02fc482883b108a211c3ed80a508160374686807f0292372c11a8e0097cf3b0ca278e6b1926389c21585790aee0e14a208de117ce351402380bd120a21143ed80e1052a362a5f3c4a91d6e3b0c6498e270ba6513c735842b0c3a13447648ea90e4e3bc49ed83888953513c73584a900f2343403a8f3b1a8a220e07793fe8953066c0c68115289e39ac761861d1926389c2158be71076211c205888309963a5475484a91b6a00f46704be79d86324c71385d3289e39ac2158be70711324e69d8e952b9a3b24761944f1cd6220c3b887690aea1dd42bb8ea90df6269426a8eb70e8e145c3938c930a0a323ab1dc61d085e145c2024d3b8336063469d55cd8336063426c8114aacb2eec565853f1771392621683909b6b15ec2bc888309d23924a5d8db5036e513c735837b0f56015467054ef8af215dc2bd8419082e00a42df84c4a89f15dc2bd944f286a3432a60c7250d79513e6c58f3b1a8a3b0ca278447088a3adc26a8e26a89f010476185d528ee372c03b861f289e1f1c3e787cd0ff6236c3f982230c7609640e354778aee15ec048862b083d513e0208cca9f1f1a541414f3b81b2269279cc5750aee3c2e39285689de30f946704eeb8af215dc2044ddb809257f41c84dc388860e426ddd4c10d5536ce2bc857718ae14f462f4d538862051c57c4d1d8336063408d4ca58a1a327e448883c97cf33841f28ea8934b066c0c68114910715ec2ba819b0af206342bb8a9514f62a1c54983ff0a7639ac75b94351a1a3b0c2228e27101b135408a47ff869e1d2a3f3c70f2b9a56523ebc1a70f261c2c29e83392c12548439847b7806e1ed6b1d80728d8f066c2ba8579031a15dc36085070a122dc464181150236036407782d705f22c445df8c15024a068c19b878d06ce20d43f1814d0a863162360c3c70af215ec7548cd507ce0f6c70d8e3f077e0ef400b85ad0731192606584c488130e14a2043a3855a07221d0c7850e6d0e7e390813d064909d62cd838e84e718742e98db2843f06bc17e942483a70194a7741d1a94e1bba0c1c79d0e01030617982d2814f559430740958422376a02dc0a71e36029c0278ee90fae016c0c182a51e1e0aac7889631017e329465486850036006400b84a709be025478b841b083a1454294855d0a4e156c25888851006030418183111e1601dc10f947b04863c240a1c2c122160a02060c27d06a2)) (q (ReplayFast.packedGroup 6 0x20e2b40c5610e8d59f632e84a0acf71b8c9b256798ece1dcc37d56718a1259a65f3858aaca7076c060445d88ba1902b27c6c50de54526b279149085e450ab27c42b08824582b25d4a70b15591647086749fcf3f9c8a184331fc93f9e222842b1fcd58e60668280a98f0a64a6340a7814e0e32673c05519cd04b609680d6a7db06f49f64ce38baa338a9dfc041277d1ece02087b2aaeb57ecaba55eda8f257b2ad1c5712b45537e36a94de909b174442647b784061edab1bc5c92c7135b61558d6c812b172404a561d840a5872adec53d2b79587e022961e84e30a8413847df86661f7a736c1a51cd9375e29f8dd69b27173c6c956218082071a6d3c0451b4d372e2e68dca99830a64660554586b658daa87c0a92a8904ae095950eabfb176cafe4f0b8f4a5092084c1091e15192601d8648818304040604e5180923942afcc6d52bf1574619a95d0aa9f0d1caa7552b834a54aab05c1b1285124563cc891a86ef0ddc48a48fb837223ea41cc793107157f6024838cabcf473c12191a8ab87007400f94aa841f570c100820f1e3d573e03b861f044556662eb8ac6ab1f148c20e54df8b8617049ca8033077213faa64c6d92b1d52260d595cea89f1574a2754818d8a0af2a36c08501020942434c58910d21162a27c4b527e95106014801b02be027a9fac1330a654fbe0d68592a7b706a4a3653b780c60efa9d5c18f030e05b29bfc5f107814a4e02f819ea4f74dfc53f847f14f13cee79d848b090a2a0279dcaa3090e29fa785c1e105a53a8e10695c29d2b3a5483f828f20b53a56153829122310f2678583c91d460f6c74a43c99e160f247c183d31f113c2e79d8ea31e163a5279dc3c91efd3c2e75183ed25753bc68b783d522ad3a5674a92d49d470f847514ec98bce0762761cec3052a0ab49144ec3a19a0a5c83d4eb79d6e0a5c14a90bc9d6f41dc15692109d533aa492082ad21053aa614b829521c13a8e1f383cf25fd3a561f683d525810f261e48faf079a3e421e4c3df07923e6273ad541050539b629f85869ba714146e94e6b914621fa72ece5d088210ac9494e5da50610bc93d4e5584ca0aca724c6550b8938d63b793ac9c4f06ccacc4e0f811e14a420e4e098ece1dbc3a34e018f2a1bea6f1c12306621e2c0d2853f0b0e22c445688af11f22084a1586f5282a0a640a6421f8f42087a6ebc1251bad37860d2814c9baf06940a74dd38f1656ea6e6c4c71d45324e02282ad1925356e15682991ab5372e1e694d8962315e42bb85490a7e315a587c5750af215dc57c8b0f0a762c4220fc6170c3a107c7304dc389d2585a6dec693098936b634a956e9b531a5435e4887910e23d26d3c2a10391367e3c594de9b3700041c74d8babce12ba660c0bd0d0e4eacb1948e3836a238ca2688fa9963089ca404c8988fa2db2585c4832b15227644e851b8af215ec28d489d992a22741f78db8913b3254229889d0b4b00ec2e780950b4a234244ec5790af62c2a2d2c7f50c911606a26946888a315e42bd84508a334ef469f44538bce179464a845304161602229c5e70bca1694660889d07de32242cd8581052e2694201851909ae362c26c8453088257fa2d2c19b031a046c2f285e70b3626942c0803b0b4a100c9c482c11b5232c43f981c6996317843e18cb08b4b160401d8519134a22742cd85a30b4a1b846cd891508a6071c3f888dd109a13546c54d9b8b3657f2660c5790af63302644c5e50bce32246dc4d9384160722694d60b039132262f385e51a5232242014d29ab9a34a269fc04501c134a622985e50bce166c2c08d2904163252697c8d70c6d34a602483e31b9933066eb94bb1b3532c62bc857b077a512c1e3964a992b15e42bd8cc1297632b2644c6a30bca179c3b487750df658846dc4c5d8fda071a2c0c5790af616020ebc24103ad30e61028148938b0b0413f49178b9e0814658441f8aee15ec043841e8c5f18bc305489d8bce17946dc484d8e4e1a9a28cc5790af6179c2f28b0a84e701549db4099813251dca3a4099829202644d28273036a173c02085a90fe6210c26a85191c1e38b430e84cb09aa135c42645a98082227228cc38f07c61462139c273006e32a2139cd91134a02640a485a909aa135c73a82731c6516a60a48099134a13544e285c90b4216a430e8e0f1cc219ac48b86e107c634a441e49c58132269426a81490b92132c4e28e5d1c1e0df433584451b26245a4e2c7750d461da404c89a50df613543bc86790292132c1bd843304e6172470b84531c361a143708d9f0cd6234c4e287e884e710cc139484d86f61fac3f988431c92385c71984530d0a1fa2381c5e700aa07fc0ec46c78aea15ec25046498b9e4fba2c1c5cf038d00261e980088b03179c2f2851b9aa252ec6b545199c36392473040a58af215ecb2283be8133024c0c681950132029469f8d2f02da10c46a681490ed215d43ba8d390df61b8428c84ef960214fc63544ed95e614fc62340a581321c0c05284ed09de10c43b487750df615d428c8c6b01de14fc58045198aee3192277c703013202942768431099e052427786e11d16145c28c85770ee21da40778afb0a961d1c63345198aea15dc63044ef8aea15dc7598e9f0a2e31842bc85770a0a315a276c1491cea13bc27686e11cc113be3b487750df513b60a48e61099e397427684ef0a320fbc66345198aea) (q (ReplayFast.packedGroup 6 0xf9c7ba57538c4a08ca968cfab25a20f9c9a054f9803253e2ba8c02905055d3e2f883bc9847308c572833517c505d63628174ab835c5cae04add86560cdc19c8adcaaf71a54abd4c1d837e08e24cfc99f132b3074ba785051329267e4cf89c0ae9f142460e574d85ce2f42625c78d0f22312a95ed2bd0be20fda589c5031625267e4da8503133d30764d9850713352ff6284850517f9264660e8503182d11fe23f847b13215d2e4d489ad08f2266aba4c54d0a8a318256dc6bb1c11052e0d183372e5e55640a54acf95b62b3c1968ba095b70cdc1958adaae8b1dec3b787790ece5d12ba0c77b0ede1de43b39740ae8f188c20d57458436085c17997409317262c4b1833712e55d0e0418081033d5c6e4f9847b13e15a16068831304f9576e02f83c089e71b0c1ce95db09e52dce1329580911b2df42818b7290cf141c0bac8672e3605d4b42888cae1b1d9c3b9889b0b2a17c4b865741a91e07c2b9fc5052db95cf614182d4ae771424b7e57398c46509ab9bc38506fe136aabdd57b09c14e369c695f2ae6b152452c572b8e161514092972a9773151c29e8bb8ae67155452f94eb14b1566e0df81bd0382566ab7ac1cf057d1d4e3a982112de95cc60d885990c9e19443b3877311365c342ca572f83460cdc1b34ecb85ce3b2aa87c4792a1d197e2dc85bf0cbd5cb6474947eae5705343f2c7e528fd5ca62ad9420ae4f06141b956fd8f025bf2375c4c728e10e862c3958d116222bc3ab88f911d21bac33583a091fb1e24352863511fa1bb2b92c18f27655c8e13288b1115a206441095f504860c22b7ec1a52df95c863598746859f06f40e082ceadfb0cf4b7e571fa8164f0ab7ec54b0d4a5bf42c3571dac0e1c3419a89070e6122ceae88335024622ca724c6591c915c6e07d9682ade7180cb79571989fa13e408583c0ae2f0e141c084f8ae2b043416a93c32af707041c2869f0b8923be176957b03b623ba8add15b2c615bce170964ea35f0aac8be50e5853244623a9d6f32de91bd6872820503ea46ba25bc4b728e11bc637a87530de15c4e25b84f8ae23171425b93c2841f3a8c107570f83621662b86c773077a51c426594d4ae170bcc0f8570985fe060ab83c50710cd52ce0d387930a8e52cc1729608adff1e14b7f5705834a2742b81c547067252cc485570182064f6ab6ac1a7066e5b52b38c6c52c9e0994b3888f502e62054a4056ff8a8e1612b7ec8b1115e23e447486ef0eae51fa432c447201d04ae09588652a1d5bee29b818f0a01219e07d8866adf31c2c09287312def1f940a64867873a1b2c43356f59e3608147de4f2f840a07d479756f18dc64d02876d0ed2de15bce1019178ade345bc0fa91a8a1db08140fe90ecaddf08440fd820321e55a0635d9680a9e7152c29e89d1289e297a2afc55f29e55bb6b6986eeab6756cc54156eb821a0b52b74c4331f7d5b9e101905cadcb4d3c1029172a8c71e2c352854b2a560cf4a3147e786b21f9aa56d4ad0b112e063c58b80a2b70844101915aad473aa48add15b2dc6461a761cec322e6416414c9114ac6358c4b5156e385320ab488e56e19e3e0a5c7a956df830a14ca433c86708b15b762a5833b28395b6e2849340adb3452c1018f888f835b6410882051e311ebe03687c10f5d5b668b782031f5d5b562a496d4adaf1e4cb6ad4b310715b4e47488f6a2b73aa482e4eb79d6e456ab4ec5570a69576e0bf8458a04f409cb4e54879e3245141f3916ea80f576c03451ed80ae521c6574fff81a2067a7fed407105d3fee8f68fff1ff610ac7fe54b59f923e942198ee28f6b00ec3da4ecb866e50726e3c42b120936ae01d8ecb0c910b4e08682d291b7371c3f548d39b561fba003c8d311b61fec3fa8007038d17bea5a87ea80b317bc02c56d182620a0419152ff87b24bfab63c5052d8d5b3e9999045085a4ba2b66d0d3052a48d2b65c0d12d3531764038c5cad93068c19d890aad8f4d8481d844525bd5b1678282951ea95b0e91f829521bd3e6eb608fbf1f360f2c7c556c1ad824b0c1ec92e0ad830f3c1f2930aac6358c478382951ead5ae6b5c8f02a7934f2420556bf808a071ab5ec477275d5aee352952b294e1bb2b5cc2951ea55ade1cd84fe82a3152ca95942d02a11f7e3c287dead6b52eca1c824cad670f04057824ca6ff5aa4032865d26fd2dbe51982dd14392d9e5b78b6716f5463603081ee9e4b46347b281fd1e49463610881fb2319456e8ad905505324442b58c5551c4d5abea0582d49fdf45347f7842d22c95ab63c59670ad5704f41935149a29245948a6842923012d9e23d8b66ad5301940f64f099e1207f478f569180c25a42b53c4d129a95a968bc866b22f51fde10885e70e061fdc30756a3ac623c8ab50ca8d154611ec540569f86ce375437956818ede1d9cb4041d18d4a07442c5569d9f7a47947c2569b86260a0ab4cc70d2b115a5e33592d6ad2b4d043359342a1ef1d9c3b98700a1df1e0435286eea1cb45e40fe90ee851b45cc1469114a09343dc824829921c95a4e43588fea73710ac48141d9a7360762b48c2c703dd5a26b48866f2d115a468c2867322e15a3e0258114aa73069ca9c568d90320afab45c1b1275d5a26335916ead0f00e47895685906e0d9ab41c39d09e50d0e1a18282ac8b069c2849538a96b1fec47d48fdac8a23f2a0ed4b5283a20e2a9cc7932a72) (ReplayFast.packedGroup 6 0x9c48d900926ee5e3cbc586432f120d44386823b0c4a040c080977d14825624bc640c181d6009c585938301812c2e0d8892b85e6497a060c76729f64ddcbc59789004e307449580c1259e5a4cbc780eb14825e343628b0b2eee5cbc0d887670c864ebc2ca964308ee5ccc47e8a5b0c065e62585d3772f1a1b14520978b2f121a9496796932f1e06c43b38831105e23e447486ed0b2a14e439887370e1619ac2aa8a9e8c4b1dec3bc862504665db4044819e93270d5c36282dd04ca239c40f88290fcf52041d0c179061903063b787790ee606a409883452b5e05ac191822d01da039ca8f9393018256c213cd501021308e4188823e81d71d9ca7d974b004e2c2c07597892cba1d9ca7d90092f164ddc01392cf07425cd40138c1d0ece53ec9bb978b20124b3c1d089930662048cb8286430ee61f9ca80810904f208e256dc55b0e8d09e6a0582630ece53ec804978b0662048c3c5892b183a1dbc3b9821d0c4a38ecbb6830929f214dc413827914be22d425b8e6d0a0a5df23f3ca63140e5e2c9bb878b0ada2904bc686c52e461f9c2c48a5f0cde156c93849938ece53ec5039009259e0cc4091970506ae1e2c2b6892b0c860b5c179978d0d8a09943f38a5f0ab6264c56d8e4914b602a4ad1977d02065dfa1d0c76729f60cc4091878b0ee60b9cb978831105a206441083a12f1a0bcca80826329ee0c22bbdc0d902310e8636282652b2a57d415e9581061203ccbbe82432b3a283a075c76729f64024bc5974b26ee009c3b983a106661c34075977b120e51fc29c853d14be5e9e09994e6aef71d9ca7d978b20125dec3c5856d0c861dccb0386c30d8a5df4bc6971f2a015dee38683330f1615b43b394fb0ede190c16b82f32f1a1b14ac496072efa241ca79947e81d706a43b394fb20121c34bc583330d4a1e2c2b686430ee60b9c0d39609106220b441788f92c0e23a46e986c528fe5df4bc68539096e0bcca8080eb05052c2e3b394fb2f1624ac0138c1d0ef61dbc3bc87732f2e5e241d081a902620d14ad7816b064608b407680e72726547c0cf80c180ba02c4060865f05010e869bb86a52e961e2cb8292cf0a960cf4bd38a6307424ddcba597a714c61a94282977b2efa040cab9959d14b62c2c52f57a78a961a9417387d71d961414bbe81032b3a5e9c54f5797804e4e0e1a3823ea59f5e5c4ef52cb8a96151c4ea5009a706294248cd009259624642238443259d5ebe2ac948aaf5b0ccc5f055b3954a56cc51657ab8d4a1f5a4c9c55b13253ff6013823e9bab15347fe46f19baa1bc2383c39d0a0e1c1cadd56bb9baa43bab49d7910e13299c19e8a1c8e0f5a4ca85400f86f2152c19e952b115e23a4a3f87090e0e1d5ca3186a5116223e43c296fd1ba65aec28485e50b9232bc46387ad0fd2003c1d657a9a8164f525f1c33917c55e9e52f825b141d5e5ebcb89d0a7074e0c522579faf3e274419a8a448ec31d8440b55f38c6a57ca9c6d38d061d5e9610e8236af47021411b4ae786620ccc57348678f1a290c5488a9b14ee1b1443357a18fb62342b95c33d2e555d56bab9754858f086c1638216ad031584b40899329555e7e197833b139d5e7615390ccaf33124cbbc56f18a9a29fa933d2670dc249a2931d2632de24d125e7cbad05ba2f3a2c5c1a70b151d3e23b867a804f5e640d4809d0ef61de4ba28217004e03fc02e874f02295e6e2529266af135e24533577f8c861dcc4e88a452b3a0cc43f38a5e97c70ccc5f15703aefe298aad9c57d14ca2ab454195b3034e1e4cb815799a7fa5d12b6ac7932da959a63c586c30a0a59a2bcbc25b13915e561d894c8af2729d45478479150552fe08094be96df155c3a34a4194822dbc5324a4194820b9c1708a189483290451655a7ab4e49ec534578d94665e3451f545b8696516aa87ca6d141a2a1c53d950f15255e46bc883390676272abc8c9e3066e28ba2cbc1850b2d5e3e3c6878914c55e3612d8a02af172804515825b1439506e3b7876728355e2650b825b15555e1e1e7930caf0b090c471578389265a2abc0c89b08c24ebabb9c1a32ee55de652b977914e55df6bbe8a0caeff122452c574bae962a8abbeca5d04b62a5abbdd3772ef62a8c2848a72aef75d2c2848a572ef3096c5045377a6ee2aa2bbbca6314565cbc4ef5705834e5c12bbac6c314755dce19b969eae97284412d8a60a6ef4ddc53257218196136a015c01d0056027ab7dc4a107e94ff600b93fc934736dc14149938ede1d9cb90447fae9611fc4c9848513455a6e3b787732df5496692c926b079a493a7ffc77b0ef21dcc16a819f1ffe5a6abb8c33117bd3ffe3bd8779019a3ffa3ffd0d922fe0a5491c45658ede1d9c2b287feaedf1e441b3576d811a5d4abb5c78d06cd5da629f8c08aecf48a41479172a52344d48f88297254540068009291085a4a02bb2c5f107895d8e950866b253d5d8621690b0aebf18d4a335751a0be0a6488f427984f25d44ba94fb1aebe19cc3358fb0aebf3ebc3378fc895cb1a541404acf959e2eac5f1833115c95d7614b9084ad3f1e34b4f575b95c218d457357598ede08d41919752a4db49b4335926aa5f7179404a4c23959e308a7cad2fb2eb20fb41e98f94aeb33ef41ea9308a5f73eac97d83db26815a56b4a86730cde4d82b66d6cd22f15d5ebab83e307de3daababd28507ca3de2baad2a92502))))) (q (q (q (ReplayFast.packedGroup 6 0x436c858842921855d16320974508351a6e34d86970ef95d3e3d294d0ae8b02ac1284c5dabfa5cfc246425f98ba097ab9fc873107d5cd6348868f0ef95ccead4830aae471b3c36685c4ae33194cafb55af8db256bab89c5610b215c1e36886faadef1b44a23c3b1288e065c239426784ce0af2b77c4972ac71944ab156d38d6e3802aefc57b0166577ab5ec7950e8d5ade7e782991fc55abe3578e0089871b4427f4073898614da038c073000201c2b4ed69d13f55aa62fa877c97db58145f652e3a5c65e1c7e0569d93da096c4f2569983a6094c32e974e825f1e7c2ca40ed81da039c1b194b9033e04bca8f5693837a09526dec4e51b7a13725f6cc0506562fb2b41d6d30e5d592e30186f28ec316e4aed4565838203f4080856482e7189c20b417182e605c43b043a1906220b440c882107420af2afcc5670e9957761a59528ab671dbc3b18678ab635c7c9e755af821a53249e192bd2d5d56663b1876d0df5562608082d4aaaf06c43cf93ae81cb439c03440df81ca001406f551384064dfa472c0570cd6172410885e507b632f2290c3ff0c8a1e0c31a85410e1619d4472882b10d614840bd8456aa1f4d8c1ed930caa172ad45aa8335167953e65bf854515792b1e01c8ac6992717646494d6d8ba235b25acc5db16b153ce38a969ca9a71b54b89491b8362246aa2fc64b2a15504e01e95989b2700ec6c9537f8baa58822afc7150abd12de36a84b685a71b6416952bd8bf25aa25e8c1072bf11f6605f87d8966b0c9495e42df966a0b7c17182eb178d17ce2f9937e93af22344eb42df97a20b7c60145878f16161a5aed3d9071113be2778c6496af2d745ad848916ad50063b787730a024e0e0c785329957228c41f4c89811e14b409f4b678bb601246554b6396ce2d8c2448c889e5f21c446a863c9e5b3cb4797820b03ee46ca965c5f303d546e693582111ec12cd65a48b5f05c22cd28cbc5cf0f69459e21695fe96c72d942418b629e6310fc21290209e4f3c9c8dc918503ee3f22793cf271e4207e47984f2784163c9a796cf2d1e3a07e47e14f2fa2fe07fc8784f09adde3cbc7845109a2ce23ec88450e7a802070a7fecd450bb60124aab4f27a1ea07fc8c24e2f817e517a6eac03b00d650040e54b718b9e4db25acc5d30b9a4612585c5cf0baa176c9744a8f8be607b2525d1710856457251dc6850d0e3d32443c1f7110d1aae34386aa94731a143554a1994323de478881f91e4d286650c913d03fe439a50cc1f70416465a4ebcb5f16b614145ac488d911a141c2848b70925742bc1f08f02910f015401d95dc90cf011477a47078ba64bb2312c7730be25c64ba744f1824a14fc6f044eb8bb657fa22cc6c505750c961c0837f07ed09e61138131068a0c920bac227068e08da07dd6f70e6503aea959413061d0306ace8568815306c43b387732f01009e19c8dd52e5d003e00781b112560304013800f2e1e5cc43b394fb08b2194452080a9148a287452d8a3314ba295c13286c501f6141cac094d32d0502a60d88767123606c43b396bd0c8619443c680eb03621d9ca0880a881d7288c5488a4b150e5a6451c4027804e1dcc13c84592f2e003c060876729f6009c520970f2e6219443b394fb01d6299c50e8a5b1466297452b86c501f6141cb41888721dd03ae0d887672d7a5c3cb9881b10ca2190c50c84f101d602a6321865114321e343b3979110ce1a940ba859501522764b97883510d61554a8740a98a7215cc3c683550a0e274c504855503465cbc0548a6f09d620d20bac78d02ea189451d89d90d8a38bcb9746258f1a1c1cadd89d30c4a24020bac78d140628340ba8a0889e31e341aa8a91150e28e453586a50ae21b0c07d85072b7623fc47a89011116230441b84f10e165cbc2538a8913ae1564aeb4a19944628645008a25143e02a4b834459801e06c43b3891b018219443b394fb151e2854054800f2e622a64532970f14ea29045168aad0f0e5e4c1ce87670c86116443688372e5e50444f0400f801e0304013864d047208cc0109744801f5e5c0074625906e5cba0e8c78b03a103ae1a2823e801f003c01380eb0ece53ec11f835103521892007c0270ee6003c13cc2f304f1003e9c180c10ece53ec0138a4116163ff45308a070e9e1d9ca7d865114b602a450e8a670f021dbca79866103e6190c11f83452e0a274400788689ffb2c2c3b394fb14824e0c07580c1004e3ff4508874f14521944545878d0c861dcc11f834513ba5cbc41a886b2d6e542a7fecb0b0ece53ec520938301d603047fe8329068a1d3c41c883510d622d40d3878d0ca2190c3b9858909fe0e6c9658a172a162a42585c76729f629049c180c11616299c5308a1d14ba1a942828dd311fe22d43a796ff14b12c2e3b394fb14824e0c075878d161653e454a8a3d1ffa0d144ee972f10622064a8982bea9f31d9ca7d93831482009c0d394f9047e0ca41a2976b2a7220d428288b5153654ac4ec54f98e9e0302585ca4127b62c2a9c1c0c10ca2009c3b394fb0ee656cc16b8279148149c6352925f8f161414b258dd2961728a451789cb143a5cfc5124565850217049c940eb81fe5d12060c0eb03621d9ca7d80270c865e2c060900916161594bc483330e1a497c08086258c4a08e292fd3772f1e5e2c520978d04ca264c0c0817d0ec31d84a404b0b8ece53ec06080eb0362) (ReplayFast.packedGroup 6 0x21c4475848d1ada10fc6fd8d0302d21aa60268d988c17232c37083890cd2172c62a888f112a224443d88cd11da558c30585a309aa1aa469982ad1aed18de75083e91925124646583890cd218dc1f485730ada12442468875112a3152248c3890c6e0fa446588570876124470f84cb1a4e21e46b14491871210ec46586370dc20fa433485cb0922235231bc8cb0712215c70c86370876131c750463799a6232c1c485cb07da18dc6be48578b960f7c21b97cf2bfa21c441e890319a51546203814710ae22942a853fb816200ca6d3c18f09f9352e3cf859099273a847468c55122f5f24ab148d599a6336462a84c7111e5f4c66643899d56339446588530ae215b4370850b0712223c43d95631d2e22643fa84cf1a8e5cfc6c7438990a638ac46583892ac621f44488c551d550e262e583891d2e172c75c84cb1a8e011cbe68eaa919f010c2038851071918862b9856f00fe188420648a18ae615bc2b8856d19060ec463c48798b9601141568c55111e226444887ad0fea23b4b128da7039258cc7038deb03e607e46a5448f891e214c43bcea707d6337a437c4051142153a429c3e907da334a31bc20b0cd215cc2b6848d10f221c443b87f511aa233c6c986150c1e1a942d086368f9f15cc2b68425080a12344388852891f1f3c465848f0b8e16bc4378917192531a63d696251c79245e334804d27f60814634945310f221c443b87f511aa233c0e28615122e1a942d08638a8a715cc2b6848d0876109475094531cbd31a61028c68a7f719a402685730ada35f437093fb091a10ec2128d831ade514e04394230aba027a9fdc5710ada3cbe43a8873912a144a248c5730ada084424888730c29324e2e38d8f0ce608147558c698dc2315430a8895119931562b8856d2cdd21be2b9856d10de363c6778669087e123443a88950ae215b4b378d7c90df21bc687856f0ae20e4c62a887b2ac633fc2638d07087630a425a8c2a98ab15c42b6888f2cde340a617c4672bb5123e3e788cb1d8230bc685843f18aa123c75a8e6b1d26133c1c98d43028e2ba2247cd89091e598c62dc4d51a85123e760843f0ae615b43f98877091d3156760843f18b530be6c48ec10b5e232c6178c5518b73b042b7856d08ee19ec3378c6318d215649f74c55828210ec2128eb51cd2588c0b281691d26350c6ff8729192530be3e7804d1d8211dc33d866f013e15cc2b88477010e02047348425185e316ca718c548f9f16bc46594531e5e1f3c715843f084a33cc70696231c2a558c442887b0fb623ac9fd8d62a7c351446f9486f8ae615b433997bb0b511f3e79794531196344c2b9856d1c561f3c9f0886f0cde12329fdc5af010e588c70a97b927f6027a9f0c5af108e21ec2028e0d2c46558c70a47cfa8a633cca298e2b1196344c2d885730ada123c43c87cf0fea358c02093e72cc6332c9f082971a4e37046f98dd101925952797d4531196344c7158e1f08761c9c2b9856d0cde3cbc24657d1887638aa1c4c4352bfa5f441c457d390f6558abe8c83d10e23aacbe7c5730ada10dc334848caf9b15c42b686e1193f327c1c7573f855a364aafec5710ada1b841c48c9f993e142a203c5730ade101aa29c8cb1a26514c422973f0fea57f46728ca7086e01244828ccd0996598c65055fd907a21c42e385730ada00f4a3795fd086e123aa29c5c72f9e00f4481946f28a65f32be7cce5194e0124a29573f90822294b9f8ce519b210dc2a7573f8b8e5f3c21b973eaf9f171c01e946f2bfb363cafe97cd886a10e421097cca8df0e3ca379562af9b16bc75c8d0f1cde588c74b573f8ae615b4247973f07115ee60b281691a4e35b46f953fb806a012c9fd8d26aac71a142b78571095539ae2b785710d0a153c73584aa8a9f15bc2b6854e9a973744a1b8da49a27344c70c83eb1971344e1f083dd19a524162b785710d0a344c482454f8e4e153a689d46f0955232eab18d1311965ee47184c278a1a015c44787ad0751232e6138d4b11963a7475897cb8ae215b428697bd2f9321ec44748cb9a26131c46557c799a25ef2be2c89510955f0e04080872759344ebe18d12880b15cc2b7861d0809344e6898ec6af873b1c67488790fea19246ca56258ae615c4b124da78412369a203c079080d5f060a38550af7b15bc2b880bf09595ede20388a1908e2282ab1d7b719d1344e2b9856d1d620fa4339848c984f5ef471884d51d9a19bcbde8e31099e309caeb8d130ade15b423b8c6118c61e8c2c84de78da251c2613ceb11d9a344c2b9856d08ee379c763866907d230bc61395631859379ebde8e31099e3b34be0887d1bcd5f061e38d130ae615b4438848d0cd23b1abdfc0570751379e74e856f0ae212b42558ddf016e1a0c1418de69a275efc6898e72af7f10947664d1391965efc68980872f7a38c402793f0af7f10fc76648cb9d7a10ec766487390e6232a6cec04b1b395ef66ca8ce92f6e5ee4afec5730ada57f4b9f848eaf77124443987ee98bb15cc2b68c5caf7310dc76657b787d63ac2bdac79b06dd102e30e840aaf671fd432457b18f3e524abccc78f0b115b5e0d396d6af2f0d84369877cacc30244b30578f80ca5e3abc9c1b10b254dee9bd81f0aeef5ddc156829720e95e3e2fc83c0af0f0bf41ba57818dae13fabbfc385097252e2bbbd0530532443abb6d54104fd58462ec9610a163)) (q (ReplayFast.packedGroup 6 0xecc2b9856d032626b44d5857118ea15bc63c856b27760134a278415076e1c722b5c18b08ce13642b9856d032615bc63c8501826606a40b644678ae615b40c989b118a50ece1d98467078e062c2ee85af032615cc2b694270a02314c0c585dd277114066878d0b19de33cc33488ca8767064c2b9856d0766314a247d5790e61119e0c585dd032615cc2b68d13186d064e0c98765091e5454233448f8f9e119c2aa84772f2511a619d819c88cf064c3b2847708ce0b5c234848f18a911a62b6856f0326119c2b88c8305ae1d940c5947109a20462233c1930ade15c42b6847708d2320c23384bb1885119e233856b08d2064c2b781770ada18dc3cb87a5191e140460c456b83161a8c3af87550dde0fa43764501920220dcb048bc088d3315423b81930976240a233c19308ee11a4280846688d3064c23487670ade15b423b8c8d0f3a5bdc33e450185ae11a43b2848f820606c4bc98117099651c2233c19308ce11a62b785710ada320c3cf8c8488cf119c0c98767031615bc2b68477191a5bdc37c8c431bde0fa46f64467832615bc23b879f0f46324425d869b1889067639895212ed506663b294708327062c23b8c5d288e064c349868f033a066471a84fc8333062c349856b19a206620cec18b03261a4ca23856b08ee06642328d988327511c62e818b0ada11dc0ce85dd08d2064c1d9955b1859064e23b819d08d2119c0c9944718ba15b42918d99076229c20cec477288e119c247819318ba062c2b5856d033a12d42698d990762514a247c38507060e04438419d9c92123c9d7871d0b8a103c9d6819d0a021df2233cc5d11a9064ea238c5d0ade15b423b819308ce0ec42c88c4288d3062c2ee8d1288cf11dc2b78c5d0ada064ca23818b1b3213344d88c608327511c23b8193096a21e20c9d44718ba064c0c8846908ce1db425a85328327103ca238c5d031615b423b865903261db43b7869108e60ec44a88383031615b42e285dd18b6525a0c9c477288e064c1d88473096a50020c9c56b0316511c0c984770cb2103c1c1860b0b8a1774a71460b803a16d41cc94e283271a4c299818f0326182cb9a54e3a88e31742b68477096a14cc0c7860b08e60ec44d894979a2630b2a29cd131331511e62e87cea7f71c742e2840f0a69388eaf880451c454fbea4b947aa77310fc21c8e2a9e5f1a4434993f4993304f4390832298cb0bf41b74c5d88ee5a2a295c4391a1d14063b684f51e5d119e0ce81970ad611dc3be850107020eec23383b10ada11dc4a8871d076619dc79d8c2c8a031404295846c936326c462e4c5b8ad626c462d877d0a4e317670f84371d71316e64b8437193126c621a97d0919710dc62e46598cb20eec239469b890e31922c8cc61090e4ee46454199ae6a1a4c347819909f90ece0c585dd07131a6c73784211c55062e1c484772d1611dc0c5838907661d942c8469b884a10dc70645918aaa56740c3859289771d9c3b29446891f16e42de83bb275d0ece1c4818b0ae211dc2aa8a890b224fbc3d18a7b0ae22a6c54b89d90c6a153475c4389a8a6316c34d818b091e15c42b6847706fe0e241d983b1076a26c425e84bb072a00cc7248411015a4eb21d9c37f0ae215b425a89b1097a12ec1ca84c71c92232c239841127f50e2662d869b03160e2424784770765534e448850c87670dfc1e385710ada3a9c1fc8e932f960ec41da83b31a8626c438e84d5009e21e4299841128dd316e2b9856d091e0e240c5869b0ae231d44d589ad28a6534c1e384b5072a10541db871d1d4e3a4c29797cb18b5534ea2985730ada26b44d5857118ea1a6c1e3818b0712123c25a8395082a0ee41db871d1d4e3a4cbe58d4309aa14cc047946f826e00caa29c69b08ee0feaa0fc4b70b89105625a94d32b6e13ec3b686d7031e4e542e284150a6d21de43b83d107d632fa43bce3d07aa334a34dc56d0ae61a6c61b838910ed1a6e0c5869b096a1f3a9d7ce4908da11cc20781972f02171234dc69b0f9d38d60c781971c6a14da34dc18b08ee366434d87730ede1194af484fc8d37040c23b8d9907760e040c5848f0ada13f43b686d51e5e4eb420785c5003a0e6434d89989e5f06442338536831715bc2b6818b1539366627d84f9032e1dcc2394cd18ade15b42b88c830ee651c20c5c18b18ab15bc2b88a928317062c62a94709927548c1b34c5588ee1d94b454a9faab20d9a0c5c571031615bc5494a898f325c4a0c5c18b08ee235454f857307622a2254fc1b10b26131c1fa418b91aa15bc0c587a3153d1a6e1c48cd0831723546498477091e15bc9d78a9f0316315432893ad08e615ac34d83850ade15c44a68a9309ea0eeca0f877c98ab15cc544c56f15112a7e5378c55153d334675383dd1c49324e23b8189275e240e3d1856f120629bc2b78c55890e29f2481c56f153d23562b6856f1539232e236846f0ede55c243cc52f0a621dbcabe4875827a541a2cbc7990aae165ca794871ad3611b238ec7190e3a171242bccd10751214e2eb946e8f9f15c42b68a948cfb310c31bcc61090e322a305c77308ca1402248c6351c5512363cb867c8713232c1c488570cd215cc2b8856d09221f3c3058637087639ac74483e90dc23cbc24647cf8ae215b470c8e1507d21b8448b850a8c17124442983890cd2232c2b9856d0f9e182c7448e5f09aa34dcab1887d10f6) (ReplayFast.packedGroup 6 0x486c4c9d21f0d0a1b841569610931f008c05b80d9083a106c28a8179089a041c1e18467131e48c491b924124220f5c2f284e92b7d119e88e91192222445c23383d70bca13a443cc87910f9263e15696630fd61fc43f6887b11ba1ec4185922f2456482437083d70bca1ab24c6c4c7097a107490c4989855a1eca4b3d21f2b1e48f24b0d11b2b1e444a485c43f222a22ac9134907807e22ac888911700ae13a4b0d8903909e23d63e2806a91b70fc490648cba44a484cac79220917f11341d548ab8b92082c3da487990920e9a356d6650d5921de14b82a9055a41ca438c871052a0a9c8fc4871a1460a3c84348258d86141cb25436d85f20db240dc123066a053a407c7a118c91f9ebd493ce8fab5d5c81347d3841636aa3ddc7bb13fd1f2e9ad866b26b91eee12e8a668f732b1456e8ae715a91c0e12187028ebf090cae7437386960dca3adc5792a8d1d561a5953e8ddf048c1844637835618da363c137097a14c235cc5090f1e122cb38466d8eae0c321b7c7a506dd17b61a597b48bd31e0caf9459d8666049a21ec6d30e0110e621e843b202907162e781c4886b10dc21a4427aeee481c14a90b286a70d4c7989319086640a21a9d343207a109c995425b8b5a0f0a110c1bf2d250756a6492bd05a501f61b187a30ca61df203dc2e706721a94159406d8f3a0bd43804059a95619e2003c269196e07ec02a80591b1a373c6788e2904b636fc30f8439192e0d7c1a9836306ba3584b0682370baa001c01d81630b3a071c094835100fa01ec3f585ed0bd21c943fd93990c7208840ea866d060e0adc13288e715862e0c0d187ba80b309a435c825b1b7e38a421c95cf0ffa201c3fc88010f86024c13480591c0a1b1c70586ef087e384422d8cb7193601540368261078e4f2a377c25b1b7e38a421c95cf10021f3445580931936025a363c25b1b7e38a421c95cf10021f340498c9b2cb5096e12d82690d7307ec65b463f8baa33749bf425b84b633c41b1835f1c76382c7148d6126fe0104b15425b9c520d8c1af8e3b1c16187411a80851be23584b06804b0d8e1ae413481f51b1a373c1478e290baa07143f788d706be0d74671863f04b61c943968e1d02ca5d6c19a8be08d8f09a46b081f5046a37c46c68dcf051e38a42ea81c50fde235c1b1835f1c76382c30e86c7171218fa363ce292c1a012c042836306be38ec70586b9885e4fc470e46b18bce183a34dc45b083516766df8269087207d40b8443984d2090c6df4435870e247421c8435208500260048d848b231f2c07040098012029473f40098292002466d889d0b9e0fb413940098292173c61c8009078e164405286731cfd029629586c6801330e40a4852b014a343473285750af63aec004849b1cfd00260048cc28b23114c30788d10fea192466d40a599b634240528ebf0bb216742c88e65040601040e387eb036a15dc2bd841729de185c747837d0fd2114c0a44591814a3afc2ec8d09040601e41bd869b008206d40e387eb0f56164404c40a59a12080c0528e431b560522052c2030d3601042bc857b297636c40528e6528ee3724121817a814b080c0528e210bb6198c8b340a580f201042ee80a5012e1f343f995131d75029621380a507e239fa34dc5790af6015402b8d488d1b13a4b0d466387ce05222f1c5d91a5228e22c8c0bf017a16422cec6870d0a16466ee8eeb1d1d14ae3bc87690cf112c6244979888cf413489093c1222d0c2e34284b083b35d3c24f4181809a027a0bec5db07ca57fa0bdc07702e105e609b80d682e305c42ce859b03b2088a0b8c1c702521fac2d087fb044505be2e7820b2c9104a646d81c6824f0b7413286c50e1a1e0435283a108ce05c440788f5120e242c72a82b121de1bb4398872f01b201140da85c90a72060441295d1061a0c2c0bd817902fa047c09381290c3e52044c9881b103e198c2f1852b0c12082c0fc80dd0fa21f543e988d7112218ec2a3850d02de1fa43d5868d09d21ee20b7c59112ce26340d5834902dd16467138961131255844c7452b808a071c3f9946101b90606352870d0f02099416e8467120e1cbc39885390d8a23d437685c9101e395487782b1008a03641d0817112160ad436e881905765204ac081f90bce03cc0c080f51326190c33186190b2214ac33e869b05f24f7a34dc1b5008a306c4c68c150cf21d94a38959d094e306445f85450fd21f4406e467d83620452295c52b1c4e0c04a4d45918a96142406e97a10c1d14ae5bd8b4f08d31e9433c417185ba09940b84467902a20843f34415a57a02ccbc743b38a960694ac643898da213e20c9c6b90d6217120c5ced51dce0a5c76941778326062c269817683270ecc0c985730ade31441c494350a5505de23b979302ed0ece23b8177036215542c941778326062c2b985710ada31d41d98467160e105433e83b9076e15cc2b7856d18f226b44d5871d0ae231d43ad81770eaa12d44d689ab0d46040ca3886d118fe1644299853909ae156c08a8119190206bc16b84691825164609d959f28d514ae2c8852b1c551a4609d946e8cfb15b40c9857324f630da20ac5730ada064c20a8877186d10562b681930ae60ecc4d689ab0ae231d42b78c790cb20e5420a465988ee0fd231bc3492a7d119e2b9856d032615bc63c855d08cd182e045841a8b2310fc21b8cf28ad7040ca66446788ce))) (q (q (ReplayFast.packedGroup 6 0x2b42094ac596162d648a685c922952b0e35786b50b8926c61a4947c935b01249e649ab935619ccb4b49aba5aa19bc97446e3a2f21b8c8be4993acf64d824c7c76509f9259e4b389fc931b06a4076811692cf2aa412e8a6492c30cf45f2490ba7025d8a483c2430c3e3b240058222920710dc21292cc91eb148c27048e5a0ba0a4488e48db91b643a40fe914a91b708140fa919c9197232c10281f52349232e8b181fd21d50ede1c083b72e211306a2284c1142523261c083b7283d22ee12b8a0a9157302c2828c068983095c531410787020edc08384fd0982171243cc4e7095d215e89486e122591fe6329800e8f6f5e8c11f40b9817234fa209c41327591ece32897648ebf1b4427e46b9834a14fc2c4452188fa1482171c2e317251ab60c997068d371b64b754427884e453a317c1af293118ae30186b8837308bc38f8326802b0054222910f0baa00542228f4503720f1c3db45b5ace6586a293c2f32c59119e22d93b6837300542228467231606e421f91ff086647f47a2805504da149c8fd9627237d149e0fe875f04861ff43fc8ec888cf06e42198445002a47f421f91ff04d647ec7a2826d806e2392135c45b2f1d06e62228015240505ce2938172802b111c1368467088e005413685b50372413483f83d9040609aa2daceef08cf135491c426d83720054223846704da13541eb923288cf172484084d3098e421c83f907d07ae004a136c5c909b21354267923d2466004c916426b80823abc9bf401389d217941bc86e10d0a09ac009800d075a212c3d6884911ba231c45d862f0d4d06e600a843f0866111c0dc846707e209b2233c43f088e005423341b9837209b402d8467a44a135483d426da0ee135490641b9a432135483c405ba74e116c1cc8017003259041e04015887e10cc00a801900b606e41368399241e489c9d3921a84db489c1f8920e8373111c219843f002a006402d826d094e06e41e3846707e23d1c483920a88cf06e41e3843f12163d2a0dcc447086610fc00a801900b609b401f80d9073217742da81b9274e48a491191151d86119a0dcc1b92416444475b84668b6b00fc90b89932225119e37086852c2109b6136839908ce131c9049221274e4852233c98f244909b613684c711b64892136d20907e2488202dc05b04d909ae34285e50ba213a437084af10fa21ec3d888eb2ccd016e233805b098e06d4156966304d61fac3f888dd0b6a242491745b586f217941eb85b5245509b602d84c7222e446403b8f0c84d7119c02d84c706f206d415696630fd61fc43f6887b11ba1ec4135922f017e1a1413685b5074a12ba135c5d106f217942da826b245516d62e886851a2e28e2233c05b098e134c91b923100ee3d5a02dc015003210fc223922500b648f42ee84cd07323d44919862b2459016e223805b1ea109ae37086ac80b7111c02b911b24660f642334015887e10cc223826b0b6e016c00a84c7099a4864912923d24661a6c906805707b2446c233c5d108cd005613585b7086616d400a92150f66482434dc3f10d364e7a3d9c05b0b6a0054223922d2456134c91885d107b21edc88b401580b600543d98057088e48cc88c84d304da48da3d9c015241609ac2238433002a215c48487b290af16bc2db81b907e20e6400b83c108b6485a00ac05b04d616bc2db8433088e00543158399002e01dc0dc83c108b64864269921e80ef00fc02b83d900ed18ae01f83c707e206e402b807789d201dc2d18903075906e690684d32421005602d80bf04d600fc219868513121ecc00a4077817e00fc02b84e9095e23d44424015a226444431590f9037201dc00a47b38b5e16dc1f8839922261a6e00b845b078116d621f8447244a488426980bf2452262488a401586fa015c2748015110a12ba02dc43f1e96111c1358f51098e134c30b84331e9a3d247ab8f4f06fa02fc02d862b0ba21a149cf8f351e8e06e47a984e90bca362a135c44704d616d47a884c71e9916d613585b5098e48ac2238433087e232c90a841b08b648241ec84d3246217443db89608b6b111c219843f04d6232c90c922d083613344b3845b0ba248cc90683d900ae446c233c2ad1ba909ae21f8433088e02fc1359219244a107420d8515089a116c7a8920d24660e5e02b83d909d20e5a135c0bf087e10cc269826b078e119c7a583f11eae3d3c7a48f531e8e1a1420d85e509d2113443c84ae88cf134c34d843f0866119c2da91148d3709ac1e384d311562424920426b89a602fc06c843f04d6445476187b284d7134c135839900b6119c21985b51212487c34d92108b6b444c34d911088cf02fc21980570b6a09b48898467223116d602b921f246e119e20e841b09d20f6428a844d072f215c256426b86fe10fc21984470b6a17741cb8393131a00cc029826b243e48a49208967083a106c9d392310a2a11349089237017e0f5c274962e84d70dfc1cb85b5131a00cc0298393087e10cc223846711962584b3187eb0f5a23242639219247248cc4c7841b07ae09aa464c393242a48bc20d93a7089a482491583d71191263e90c93a7241925864b0911688cf0dfc1cb85b5131a00cc02983930bba036421f8433094e09b48899115083a106c9d38515089a119a136c0bf06fa00fc0da82ad2cc64efc13687ea931b0e4c2ee85c70b5a00fc2198447131a263c90b92152226) (ReplayFast.packedGroup 6 0x338c00f802d00625ec44a9403180da0c944cf402d88fe00b400f85c10b660dfc1c2857d0a0a05444cf896909b6137406c8a2d0d7a36144dd8dcf024a0dfc1c084f100621e4c32c8be480631f8440c893f0f3653ec49f81af024e25c42e0803112de16ec16d898102020bbc166834306e10b6e16d96f482a311fc281802d02a20c944b1415182a20ca44ab880f127e0cdc1a6897882a3054400f838506fe136c35184dd01b20e0c1a6895e870714fc0d287852df10d3600f8d1282a30d340a88793128d0d3600f973682a31adc23f8503003e0dfc1c284dd01b205441c1854b064a26820a8c1a508fe140c4cb89bd069a05440498d8d134d0e0e06c86a307060e1443a95850a5e36d408f8705296e37843ee87e3104224443988979130e564c4c1447f805a007c1bf8383070a259426d84dd0d4603644ba806d1366069423f86b7136e152c3c2833d2df226bc43a89851b6a22cca5b826512f911fe016896500da26cc0d28385003e0dfc26e897501b2136c2e085b3136a1af44cf878b1b0a26bc092853f069a373ca5643738f360dca1a6c37f07021962036c385003e0dfc26d85c10b6606c409789150d7900b600f837f070a2b7200fcce31a920c944ca899f1296250c1c0801f133625dc10f893f126605a40b28ddb0ace1574a51897f138627044dc86a3121a34246cc83cb052a44c200fc01f1a92338c192899f1296140c10f893f00da00b423b834d08fd01b64b9897b05ca01b44b5402d8a7224fc3c981a70b1222e441b89732dae58244c585671341007e67183251296007c2818940803f35246718325133e26fc4b68d49064a26fc2528d4919c60c944cf82ff133625dc4a58943005a007c4d484871bba027c6ed821f1baa24fa4b6c96d043e36aa6eec381070a495c2749260926724cc4a14ddb82ca057c64b4d499a92250a4bdc97305b225ea6eac2d912fd373e19b95dd127d36ae12e893e99e30bfc08c495786520cec4ab494399e2250c6c6c37f07020e146d58dcf1b1a10cc6ed900c9b570e041c28dd51b5610b481b84e92035376e27490069b1b0dfc1c08383070a36326e7c4450856373a6eac37f07020e1496d84e92585373e1c08383070a405c274901e9b930ffca784dbf885a4a626d8c8750ad127064e089c312ee0ce44ab4dab87020e0c1c2932509d24bd2486c2d9121936661c08385212613a484c4d8da58e13a495c4d0986fe0e041c2927f09d249e266ec4e908a9244e1019650829b068c092814c921b14e43eb8cdb121a244c40c88372b025b244d9856312c9336e38587870e6112ce2b8856f09652f9e0da85d50c3a572c0e54ba38bb6376a56ec0ef09b9256615482a721ad255e407893e929f2e8c56e4923ab72248c9648433201d251e10f893e92774f1c29749238856248a0bdc04102f524de01d85d519ba071a499c02d003e027a493c37f0702409c19289409247111481045818b02071a369c4e10e8a1372036c6d300d923be2e9939a90ef3e147d0842b1f7d21c617c951a8f434fac1c745858eda1d22240c329047d0d5e0b384e0869b0e041c18cda824f24fc0938480868321dc43841ab859207ba093c12712a65164194974f12ae1e9c684894729120d2c491895f0aaa250ca75894e824f049cba78956824f049c10f8958824f1e3c29c81271246069468489470906162445a86450ae60e041c2955312760d5c0d588c30d8a1b0c49b93d5129506ae1c183850e0a1c34387895f129e1e6c1a597270a6d049e68489470ae614e42e08031035624dc1ac82f112b21e2c362812712ae19142418585115a2304382834d12760d04b6845858f1616142828cf0869b0e0c1c287050e1e59644a741278f4a0d349c794c5024e257a178c7a1291106ae0d588ef05e22562477c93307020e149ea894b0d8614143c588ef124e34244a382e918fe255c241860517ce1612240c93f2e9e1202093c329126e24ec093893289031204684837f0702389cb7d4cf199c6252a240cd0919e2256471389571282180c4a3848112a6128cb6d4cf192ae34244a3894109020e041c1838519e2252c1ce8d8d12463664abf92fd25de4be44a985170a96253cb36895e9b33389c2514d8d9a120dfc1c095d509460f226c5c42b26352c2e19a8b0a9b0b0e0c1c2966c9ac30d2c11f4d49805a007c2b1809e9a531e8ca08491b8f32246a689c6b72e6d342632e8381070602cc23a4cf18da25c5a671c381070a521266dc65108d933460d3832f2b79330e0599378996f16b42dc80589937048c0d2878b0a0a39b445888ad115e23e4410942b282a053414582992b75325e17b949899234e44ac141138206044a640cfe71fdd105620a825097470cec3dc4add8f722b745d14c7f835e1e94177942498cb2b7c60280eb17bd3176ad496c898b71c34b994c398cde03aa5abcf3b16ad30b6850913f055a4ada60dcc1b055221c260dcc1b20c20a4c8264c1b85220aac8904c19885a4a5260ac32f2dad304e12c8a08917722ec52c4c07868a532a558cab3158216745584be5834a14fca5646298a960694a3343198c520c641194427aeee109a5c9d6dd138d26b62ed89ac971311f44f94b838db25c525a7cb4f14552d6686b905b052e41fa5a7ca1d04ba279a585c7850a964e32210cb0b229a10848b24b0b886e10948a14b0784ba2a02137c5af04dd2b5606a93c28827)) (q (ReplayFast.packedGroup 6 0x1dc43b480a50e96029468480990a7206340ca85772b2e2bea052cd09013215dc0528423068a0d241a78c871b662c440d3867718ce2fc4b018bd30336063407782f7022d19de211819b031a19dc16b954c8cef342429e8423069e026419485770692321c6d98b11034e1e4c1a28bf70e1e19dc5eb80a506ce20b4410941504c652da33bc6cb05b209941d083668847029429c87710ed2340457e40a58652342404c85750aee331c57e834b19fa13bc6848aff103a029404c87790ed215dc28282e72a7211dc33b8422998f342404c857706920d3c6438db31622331c0d385050d8626a45424d098aea026453f4d018d6e1d1a67ed76915c133e66fe8d7f05523aca67aca850a7a29f2663d5c518e1321e604853d18212bf604c85750aee2bec6368c610a8a2bf257dcc63160614f457d4c638a7e152c6334b11813215d42bb8bb917792bfe04c85750aee5592295ce9f055a35e224dc49b1a9a346c14b8d228937356c6f482951b2d108e2418aff0a7e318a052c0990aea15dc2bd8c5118a614fc57b409981320294214842f0a5614e43b887690aea15ec2118e2d09360fc47568e4f2b9a1d1c5888d3b1d3102662bb857b0132105a052c52b0aea15ec052849b08450296052852b198e39640a485750af215ec1fc839b297622740ff821716c5320e71f83f11c35307602b8c1c962315d42bc85770a2e13a4643854719052c3e2e585cf1b2d108e211843b085e3962211ce7108463a1204cc5af0b6e15dc2bd94ef286a1064587801900420e64a2583c7162202642238cf91a2a34042e881490026341204cc5391a22026406c84de96235734587cb0f1c5a111c67a4b0f8882110c688481d96222c3a16dc2db28be21ac40e4ce38ee657da66dc32f28393326ba882ad2eb9009e17386a50c6a009a65bc5472dad326e95e94c8983b13a405f850d111e1eb443d953c983702b4058897c9783503443a4bb997722eec2a08bc08443306c11049258d86141cb4f467f8ca2125433f42218442249260dc1bd042d18ae16e862a960f12d427d4ae7854628b256ec96f02292b6e03192928963151c2584ac3a2820a648864a3b816200ca4e1c4892da92706170976a937f157415b49bd896a56742ad9724937710dc27549b9807658aca8940018002003407049b7a84e21d24dac7830c6a55da4d9c5550b2a061cace46158ce601c43e288d10c2718542cd8612935f00e403745f18be25aa24d4c2e72d7658224c6c2e52da9007e00f898c934f007c56149a1803e32da4cfc01f2b0d1ab600f86ac8327007c0c9499b803e4fea38ec01f0e39016600f80588d23007c3484997803e5c8a076c01f01d9265600f950c9317007caae4987803e5a024c2c01f1c91260e00f95749303007caf6497f803e547a4bec01f2b3d25ee00f941892f3007ca3c4889803e22224bbc01f295525d600f93d692e7007c9f64971803e50c2388c01f0e21041600f810492df007c9c9496d803e4e52019c01f0065171600f85c48977124c25d97828cdb20c44168819104219b24b5d6b71fe125a6393863c92cb092411c49639de23c7a4afd3b306a125762e993c4925f16c449749278676249a4a7c365129d255e1948c1a886b11dc21a48258f122092467c42d119d099e38a8ada81eb03d413340a9836202a245bc0852eb1162e3c9858a8c5f010445b413785de18ba03ec57500f901ce09b80728cab1b34b5744138caa104a02dc3f100b505de0bb8d3092ab05dc709495382ee33224a8c1771d0125360bb8e7c929705dc6ec494982ee37124a3c1771ae525160bb8cfc928705dc741494182ee395a49fc1771ced24f60bb8e86927305dc73c4935803e090401594b8804f1e1c0134933834a52b2497c5b92af513ce28384f2815302a4b86492985ce5dca490c78d2de5130e1958ae688ff51ecb5a4359a40a00547f943078f3254c2182c1771bf10ae6099855d29cd0ade09981a92b2d0a2e08184c2844306f478440a1a0be0a2c88f402b814224a4110802b12861282050c929014224cc4a18954814324fc4a08929038206f40df95fb2876093449287730c861d9c3b78955014206440cb959b064e53ec3c7893d034e24e449a856d05720adc183895d125e11fc16c96d70a7a0c12183c1a706b20d3c497892105b2099409196d72b4614fc4a48305ab3a253215bc359038206f40df91f123860adc8c842b9837e0ca411b42b7860a0c1c15b82b92891250e0de81bf2875250649481bd037e50ec4a0893312a925060de90ec927f00ac4a84933805624a4110895109062512110c0b30cba0882015c9292bf600ac3b3948b183a06fc6c0402b80563072493c54519b51cde0df82368cdb19b415e44c1827a130239ac7370ea21cd248ac78b2c9d243632e9746916727f44fa850513f11f8604393fe8fbb3124578854518851e162f385cf03f218423aad3ff29a9196619c8b028b835a3c04f45bb94763d5c3458fb887a30f441ec83eb25f90f467d683d11f2d16ce19a8bac89bb06940d18a60898307040df8721064d11fe49a893d125e257449c960312910e16260969c8707296458389f08703175c1c7437f8f3a1bea1b8c717068e527a1a6ce5d252e4a1c21492ae868706bc3aa43258ca219e2166c7f90cf10546198853f1935049e0d382e724bd01b619c82e7107100c617596dc805b0cd4a57401f924e) (q (ReplayFast.packedGroup 6 0x133427d49bb85c228b228cc5192be11a46348853293531c7429749a58eca59d24bdc0fd01ad1cb609f819a8e571cb4395935092e7284412b8a60862f08e418b823e8747176402283a292d34fdc4b449138baa176487148f7abae38ea45ec96d09f52276be2850a80d701ac51648878c3a4f2240ed16b268a0a5c9114811843e0e12406ca0914ae095c4f745ab855a425a28bc2ad2555108e21182808617174430e837b0a2e1a1445e85ab10aa22041854591807e1644b2d406b80d614242838bbe8f932d641568295246d04d609c813500651df61f0820313751dd63d886128ed30d84080819a827700a409d93c70a6d0bd617a956a8e270d045619050846308c409c95248d97080c1028fca8d830c44a05469f88b652ea346c06100ba066a06ac0d50d3e55ba340c5cb272d198e2eb94d88be3084467344158be6105495e45eb811a066a1d9c70d066a0eca2d2c2ad1ff915ee20d84190c4e14ca2bccb33164628b41708b268013002456d4577801217c22bac0092ed9007e004801e8a57002473a40ed801203b2288c0092e8512a6004973488a700249bd444f80125e5a211c0092a81107e004897a819f0024067440b80121c4a204c009291d0ace004897283eb002434040c5801203120cfc0090ef9066e004819e8293068c1968a9f2961045e12b8a5c81c72c5c57d409986765b5a035cbb10a0a2eba004c0e3022e066c1598e1b1cf61b0466a8d7f007601ac2bb857b0812052468280091cc210647568075012e1f249f34009881201ac04c80090af6134c53c8eb3089e17640fa4149822e066c1598e1b19aa35fc01d81b500d602640048d0d09a637347308eb31d160dec2ec86851d5a107c2058db903ee07240a487eb08a61fa2205c19b1a1a398473d84090af6113c53c4409881234146868e61084a3ab2204c43f1d590ace3608cd51afe01ac1c385db07ea0e6c0fac8871b71066e08b86c119aa35fc0cd806b1d5a080c2758b671a0a10ac6868e60833701ac2ba857b19060524250820b1b26173c330818d8fda1ec4657411798ee15d42bd95a71cf5038e2058ca900d6026400484230bb206340718cbb0092571c42088dd022e132c6678a3903364f6c0fa41178d4606340718cbb1946138425384090565038e65485d900d6026400484d5098e328c66780450d0a02fc07184af09d232540a484530dc2045c5fc40e380d6026400485750aee221443d87db11d6038c2548a38831b0264004819b031a14444068cba8a230e1c29544238132002467584d709a6328c65d852b1952176c04c800919d61324667806b1c5d102e205842300d60264004819b031a045426b84d51b2e3ff47194451824a2f92211c06b0846227451644238ed21dd44d286fa88170fbc0a444098bae531a201c1fd15750ace2bc85771966102466741f581323ce4004406b8cc6102c4d280990012066c0c6811509aa07d436582b31b2e35e46b28ca90bae00f41c7883b108a1eb43e281fb00d50ace0cd818d022a026400484d50d960acc65d8e170076108c28884031131108e4d2889d1c650ace0cd818d022a026400484d50d9603644d285a50652108c40e80490bb60e3c41d88410f5a22542288e9f056633ac274868d0a22204402b850d0f1623dc1d685eb0dd911462ed80490336063408a809900121354365838f108222542288ccf0a222276370814888a3176c024838f108a100e3e2891283eb066c0c681150132002426a8663134a07d429584511c6633ac4d484028a5714ac0a444518bb2066c0c681150132002426a889d197609cc228489d8bb201241c7883d0f622bf44d4889d02912bf664a81490dc21e1228dc20300dd07d60cd818d022a026400484d50cc626942bc857b1b2e35946b58ca90a3600f4a5d941307ca015442287c503e9198e6bf8afd1a72335404c800909aa386c5878db90cc626a601d89a92b8d2c3e04c800909aa386c66a803b0d96571c42287c52ca2082c0a44afd934a3acc1568d7e8a570f8c29549a9a87a1dc2275c44509d52346bd988d08b4b066c0c681151352026400485a51b2e380c1538d4d1d6633ac57e8aff09aa38ca57fc3e513592bf62d282031b2d16962d28dfd0b4a357c1568d250132002457e84d51be92bf62d28cb507ca504c42287c51abe00ec2bc857b0ee23684a5d89131bed1dc601d805503ee01ba2d2c2a90ee2359467c8ca9282621143e283e5007a1694035c51b00ae01aa3b8c2a905561dc468d440b8132002425384c90996102a55dc3e719ce0dda4d2c0990012135c4d24423884626923b8c09909aa00222d2c1cd00aa07d60fa806e8847026400484d704c6108c14b8eb30132002426b814908a63b3c3b883ef0b49276ea9d80948847026400484cb037635e43458d7f0132002426b8d9702922c3c6548211013200242658d7906fa114c37083ef0c22231c3f484231b2126a604c84d70011207616b8d1c8f2700ec10385e2845f08fc11c822f06a11de610189368d971b2c66a83cf1c351dc6675829719651b2e1ec83cb197514ae70d83ef1975126e29e8aba83f713a4a0441f583f632a40fa8cac83f707ec1018d50881715dc2bc849b081214ac69a430b8816004418546ab8bb20a5c35546778a12141462044238c3a187c6b894771aad06564f189db0a7a277208bc20503fe32a2052c1a70a0a1b0c4d440998a72) (ReplayFast.packedGroup 6 0x3f7414a8ff8959747c414a9096923b0aa4bce45ab8b5644d221cd40b0e2510d648e8435087111ee530847b14b510e621c92e7087e4042241caab154e120c54846598cb22e9c565833b1779255e161831303351c4e4ab87128cb31964608833d15c1196619b86589c9f376c89e4e49a23a585c8ba4e438cba5d9271fd66108e11476092851c82d7063c0b54d45854e351271ac5ad29ad339e0668ce69c6749d414b91e8887b1e7c21e4b53ad4608140fe904896a32d4c5a84cb3a11644a414a91e8995b32b46598433088a429a4ecca4d13b22a6c3ef8a949c2708e4709823e882f188c20b4e2f82120d42716d4e528152cce572869501a303440668b3304fd38a62b48dbc8e5b0d741b4833f0e5938869fa835099070a5c91348f591ea1392311c6231905197e1ae842304fa197c1404e1d94fe50bc5404e1b945611f45114e1793f212244fd429385260aa488a47858f0a173cb2f4e13844e0d42708c9e71456382e12c8a008cbf554c32f4e0582120a0a701c43f084a408a6fed2591bfa494c1e5925a9bfb0f5c1f1924896a718245a98c2096a32d4c5a84df9831211d26fbc79f0941324664895ac933b0c6c4ce82849beb598464c8e3a9be309745304de99bd227f26f6caab04b2285a6f4caa904b228526f0c97904a53776ad0898296a7181c3018b52898b13942708555098937163028a829b774af42fc847e96bb36ec6e28ddd0c3a2d726eed36103fa46c26edcddb054e0a3c8414ddba3ea0a5484f4dd9a21e414c148912e9bab33843e84dcfa59a458c7fe8dcda2c6486c14a90c090b323ec42c96149b8b46640fe92de9b77468c0fe932882d7061c0b5477587c61dd23c9c2a30f25357e080973c8c2b084430a401387ae004a072c20301c9318e2a48c62936b15044da499fabf6267a497c5bf125d2606110898092eb08844ba469d8d3a357a118c0ab04611c6602495c680e71c640394db984421712204c1cd0811004e2e5801281cb00ec07248bb917627c26d9c2a70552423a455c8ab181d317627084e50aba131260fcc5d16c92b8e60f8ae306720cec56642d1961e3c44108913c859f253c6d9410585a20b3c0824db3ac0a301229ac537098e14d26d5c239021208ca6d0cf5f040644925d4d125135a4932571cba9067a2b8a60fcb1d183e0cdc5e1419d8f0206724cac2cf1329366621993269b2f0d1ca0586d297e32fc416c974c9b230b9c16e8bc89a6b08b41934ce781a2066a5adcd3516b65b5c5a44c93981e1a946084c5d99ce2da2624d65b2a964f9255bcab716c20cec5a44bff9eb611147b34be9abc21c0259ccb3916fe2cbc5be859d16892e3e3c38c92861f31245788bff18ba0c3a5c5ce95213644e414a91f2970f3fa4219915e861f2bc41878be8970b2e445c38b8f170a16745c54b9b8f021a943764961aea60084ba045b38b662e6a261c4c312c13636576850515e53616b16821698e325b427e49a1a6b645dc98387d31f751f763cb89a10cf219343ee4bf5960231c43ef8bf49aff35fc76e842b1dc935fe222842d1f4d35e65648ba506762ed26b9c94f2a1535c6101917e8daf1b5c0cf4d6b8f3a2682378c6a50a121bc40364d658ca64b2a6afc31504fd356e04784189aaf1a340f64d5185ca0bac516474b8ede1d2a6a6cf7525520fb494d4d49a48a448c1058f589a773de41eb8f6c96bb174c5ae863a881309a42044be786f62f9a64dcc9b0d3534e61ed8f189a6b2d845ad854b156d34c689d8f7704164ab255ec5471579349601083c4957b153455e435786ae15a2599c35f03350b8e59982e29a4700eca034d1d80c6040c1e240cf818a033c2704d1b811a4e921eac3ed1e290f4e1e983d51e3d15e61dc8032842745e41098f1a85c715e451682eb05c5269e17f821a8fbb269cb3c40e381c61f725e8c1af1e151c7e0558888820f537c0838bd08de71e2437947078bae176c38391888e370c9c38d871e9a2b021c23a46fd8ee61d9c37e4ad595aa4f3a689c71b064d34461f283eb2499265e4cb86fa8e431c84b554d0d80120f12684d5b12975341634681e89a0350141404cb58e7a32d267ec363049e094402e8cd499f325f408a4ceb969254e45ad4c77a25631dc846444f8f2a113a673cab901d62d0266ac40903dd1d6e0d289f88daf1d6c36b85c496b3152c56541d18d8a0b740e847c996b21f24872917c999f0fdc1fd84952975331e0cb818902351c7e38f85c499770ec41fb4993a4e6264a076c0ed022932d63a1819e99675d848614cad9faa3f7c2158fd8995315dc1e04ca3994642bc78183cf2171328e65183e7079a3bda651cef507b6429264ad42f2d41321e120802b0cb6195c0c996789907189c0cf4c77852a47aa633c6f70df2067a620d40d29092fe678d917907ce451a213c4272c620f9cb5140a78422029a5f8cbc705ba300a5f2c08901691dae3b5877b0cf12f4e79f91d707ce47120d5c5f703552efea5d83f697631e543a44bafa90e2ebc78983ed22952ebe1ef83e11e3d2d2e5a985051695057e0af815703352d9ea3d84a096470f6c8f64b1783524e92588d247055a422241ec3fb2f1d1dd6a0986e10eea20f22d5c5ab25452c3e10282031ef12bf623a84a092bb01544ae4afba73a36ea053c5cd014d2b6e160962c95870a948a04abb881207c254fc0c90065123e092870b091d28e64b793dc9413)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x424415692889fbf0d7c13e4fd984523cfa76bced712193f56857829524053efe1b587a89f7b1d84b1643cd879a3d1a7c2cded13fd3dfe9bb978b0d4a5e227afc9e913d616744ff4761a8f61d82059d699015e02cc1df4f5989865d527a4d0a921960f9c77d47618ec25e3c2d696b295c7088456e457f8afe2b8a527cc6d0a86323a4ecc9d9149e14147a44f519e922a925e0cbc104fd2b2eb9084e480cf019c0194abf95960a9c147907a95632ac455f4f4993c22ab43ef8a52947b2a9451e8a289e7f24d41264f398492260a79ac211040a3c726f3cde714e612245384d8585da3612527caa5147b2a9c51e859d149d3cc65ea8c6b17e616746364f25813a2b726c8c199292533e60d88cf8983340046c886e1200630649424f0ba872094a778d4f504993bae10882051e2536466c892889dcf1e7c4cb45b38b660fea76bc641287d3b3e4f78a7304ba295a764d47b2cc2330a75fc03d008e3ba275dc09b013a00ca70ec09b013a387272ec2c12c8d2e762fc8065173938760d4897f15b92e766dd847f2e152b265ce8ba5065a2b225b3cb6707092ace0e993c32c59149e2938216951f0cac55940b188de11b40588a8e9847308cbcf87ba8ec351ecbc789750ec2093264ace1d192a3972759c1db042d3ab60e682689d3f321c1274e99849a0e1274ac6cb1e4608448c34777990e1b5e49a825087bb51c43bb86d68427084c1ee8e9507c60fbc7c14e9587ba4b541f28fae929f253c74a4333867a0cca74ac2a91f9607dc8dd494f8552082c0fc8f328f7344f489c86e1228116ce2498bbe85230a4482c44c38b661ee44a784c28b67253c2d987b886670ccc55943b7a7220edca5d4e8f947611d272eca8b08fa5a8251dc0ad14752b5e1958ad69bcf3cec5344dbfab120c0258fc6470c8a2c7a22fce0f08bd01ce039827c9b2336fc802429385264a421eec3eb07ba0fa47c44d79854e0aa48594d73890e27ea6abc5e7025134be011963e9a4b34c489d89ad250534566f393c306011b5e08184fd0eca1db43b986d699134e2c14080fd0229034e0698c889a134174155918699d71b847f64cbd89c25034389429385265d9a612c76d0ee61ddc36b40d181a20a0248ecc25144116ae48e85aa984b3974515491d923a45cc155905897ff10b42229332803f040400f435786ae18ea5f8d45d1f16111c76d4b25964a2abc1968b26864b0c9433d4bcf979e3092192c32509392d6e02a85e719792ade55b8b5a972b06c43d18594842b00240cd80890065019e4b7806680d708540354b6997e22da25c9cc0f1b222e9a2f5c0890bd52da65168b9505c22e925b2cd2f0fdd2cfe064852a877b0ef41df85b72745104e2098d24814f0f9c053445f88be066a58bcd7306992bd62228f869323020468a47f784861fda3d9c9ed2a7227e2384c9ed13f22e4c4ff44bdaf221c244e8449b95ea35e2242cbff1dad0e3624289f886af4f641c641b9897a4fd20c1c0090f6501f62a5849a80d706e40e682692bc256cca32807d17a2331c08c806b2bc2060c33d847706ae06e459f94d129061e5c1148b171a12074c8138990967f4af4813880c962f46e49358f61249e0f9c67583292a4e2cfa035d5b32bc206e40e6826928ca01f45e88cc702322c5caf0818306ae06e403594830452342410789d6962f56ccaf081b9039a09a4a328b1700fb1e8c0d8807d1aad2c5e5e88cc702322da4af0818306ae06e45b294d10ca6520ca7f8797045234244eb80ef06a22c5a684c221113601944be4b6596d2203258bcbb51a910d5e0dc83fb07ee125495e93910ca6331ca7f8d08837357840c18bd127c60b8c0dc8cc7276a2f444068b6927a106e6af093e317a2060c1718f250cf6126466393b517a20464a3295e10ed656cc0dc80ef11760fdc1e38e8f0fc24ffc9fe8b650f6e2cd426584d7196a14dc1ab41b987ee331caf093e3023251943b59471162e5034af0947107722f44ad9822112fa132c26893f90f6e177c1a881b911913a3e7fd962704713a2e35986bb0b8935464f696d713f12da65b4925307de3d6a5b4c3e307ca3d925b2d149135a4954928842f24952d06288809e816b022c05a4b2f8ca63772595cb2f16622abc0758b2495732cac5a08ab916d21f7c5b2447b90622064afa420d88f62962100c201041a3c625afc7210ad12ca6329899e932335445a48b2905ce2d7a035c2e303aa01ac4eb82e905ca26446a849698baa25a40e34e87a68640a4223933e9d0b5c6c4fc48d391a6071a741c6ff1d03136408c4417896a13d420b4e7f89a6389a6abc4091aad399673291e69cfb0fbc7bf498b809e262a73dc1af131539e697e84e92675385e70b89f09cdb0ee40334b2d965a28b42828b2e9aa3354460182e91749095632e825484274b441098fbd07be3e12109c3ed07c24b7a104d1b9042608247364e77a6c259347df4e759e360f6c8aa425581660952738c19f0aee1b6a18dc31b027d21ce42086e110e539b61038fbc9ccb49a414b91249cc3074c2fbd3c3272213e427d85f7231907ae0ea81e9257a07ac085978096232c448914e5d891228a272cd7ad18212fde195833917ed2bd657a8c05067a2b7a710ce212155395e14a91ee9c43451c14a92009803575c7104b61980618146004b3f96c22d241978b3e97db489c14a916e95eb0ce419b8af4976b58145f68bb49cab) (ReplayFast.packedGroup 6 0x483a3d2c3d707de11843bdcf47052e3e723bad3630e130a5c91a46a7a2fe4da414b923889db111c218932a89b704246ae8daa88d72d445b044619cea0fbc1eb8f14882f1b84353435f8336339c4ce4343831e0d4419381bf045a25ba148cabf222a0a4489a42db9a760fbc1ec928c84f70b6c284850504f50b6e16d84ed0a7e2c4a16dcc450a06321213dcaed0a7e30ea0c1d18121b60a5491d41678afa2c5427740d38d8a5dd2067c9f113f618d44ff40b581a602d43cb8267019e0dfcad987490e8e132c08880e905b6359c0b382f32bc219e41fb968528e2060a0b3cd670222059c68a8301058a32d416083f7166a11ac010800904f604fa16dc0b50f2e0dfc16680cf016a1e5c069810f06fe1c2418040d3868602d606780f105b603bc6b380d3016a0d44088810f1682042216dc67b016a0dfc06980cf0442126424a82db09b62b2c077810f022203c41a8835f1682105c2ef83f70a4e08e411588c888330d7c09e82150e41105e0788111021e118418042db8996059c5af86411b6102d633d82f9019e043c069836906ba03c40778b4105de03a424a84770b321e941bf866107ee56cc23494d1272215dc05a84db05b612d420b819512320cfc7968ab885b70fdc1b4835d078a0084004805f2e8e246439683f7073604f416d40b586ba033c1fb87a52b6615dc1cd94d12bc2043c069836901e203bc5a082ef092a11dc2cc837f0cc2132c2b4877b016a21d420c82db95721dd45db8af9170a2f5462c82db18a51dd61fb9391078e2d7220cc92313b23d42069c0d307f502d6110852903ea002460d80b481a7033c077810f022203c40698d671579034e0678bf707ee0bfc0f994c31832136c07480f10222043c0778495093211dc33082210ed656cc5a080d3096a0ee40ca803308321964261945512311066953928325623ddc3ba92ac81a756cc3b583f703e60f1c5df8b2901a6326419181950272106448c8659232a4a0c7bb84032559034e06984c3123238fc5db8af914fd034e0698e5897ef530c06780f10222043c0778bf688c30d841fb84610e12326c1dc87672efe1b5c68d80329833033c07480f10222043c0778495093211dc2b48c992986317417f83f703e615a429c82d7078e1dacaf08b4101822efc5948c190a5239660fa8009016930662618c1898bb043c08894c317ef0dfc1808361157b2d0411f470988c2534464d40cf819e19ea230d5e1199e0b52067c0cf08c20dfc270837128161e5caf094d10cf21fe41808dbf2b5e333a067c4950ed6033c1bf846109c2139424c8569096a1c2455e8499199e3c244594709957a126416b8ccf0dea1c22067c1a90ad653d456180cf0b723172230c4610a4b506c234446189ca138431b84990ad214943d2835d035e11842344bb7976e28b229ecbf71cb114b652f8a610a7a299a1bfd5e106fd106629684189f031904a724eeb9dd65b6276dc441085642fa638cf8b1f0210cc76d44b9805212e46384c41a99231027e0c1db2b0533ae6758ff088473f7c211477b9a3a4f6c060457b8af614c2235c77b05865b2c7ff800908d65d92230c3f7022a15dc2308d1c96bf2d7c1a848c987ee232455e4da19f823d3c14b8f1a98eb15b42b8857318e908061008da0a0ef1dcc1284f519ea228b26b8ca7f0a0a29ea5fad4f529052fbe6b88fc295f32fd42828bef15f21f7c62f50738a961524542504f93ba27542a389e2a00310240f84b7f8bf20fda55ecccf042d293e55e8b7f1581065652781949ad7045c5064cf599ea2a748008a7e99eb35ac67a50018a822a9a42fc44b0e66217c4874f5194521414512446f88de2882701c5470a9a2b322fdc19f0bf61c7260cce031c7e306445596d714fd30662618c191ea138fe7ba928123264004aec4e03945a30646f0cba72dae2eea5bfc54916fd36ce4f38a1d04ae28026b5c5470a762a82686c20504223ba25f2c24717c93236779909f04164142631c7c3001a01ba185c42f0615100e01e8402920f07f44834c25ab560a6a527cc63149d2676046899c973f10ec7014a9f8442378230ac3ed0c2906e62ae81b88b7b16f46b5499383822a7a083c5b1020d123e2a2848e8de30b9c378447385ae264a053c03d014d0ed61da84729587583456142559c7e0952588c2f92f692b0ea3583f729aa34324cac2f3293105ae0b594cc856725e412841e3ab42078c3b98994853f073413482b2853b2ef45d3832f173d0a6e588829b053a2b0c828429d853e0a748304b11962236cc89682ab209d2d1e3b28c2496372c6c2a18c8c86670ccc5a383311581413693192670dca1ba49a74b158a9214ec58a429b85420a6c15190a2a0930fdc1fd84930789410e26a811892b3339c13e45178a2e25648d7905a949f5d245274d4d813e020c04081f487d335341f483eb1ef1145e84d851722712ede5dd8505176d36c66d88350a06f077c10b4afd95fa1292811c2530709407e9a586e1268d11be4e58549145111b617984710a4e11b2058c471257a02c2236c46d08de0174ba04f3bad463b0c1f696309bcf3cec6f3501b8362535280bc7bb15554056a7a8250a0230fc4a644e8f84420fc474784a0a01f543c7e04f3983ba3ce2806c1dd13054016bc7847115652bf61f88afc9ff7260c0f84ff386260d427f7d56f0b7258fa76bd5831dad0c561628315033d11ce51d84729fcf)) (q (ReplayFast.packedGroup 6 0x7fe1f6863e814f4384871866b03fe029c4ed8a7283ff438487185c904220f1c3da9060814f198478390e303fe3f8401b90e10cf6172413690bd014e42cc02d90c508663122053c445014d1bae02b83d91b5507fe0ff906084d310ac05341ff83fe3d4486241ff9e9642cc0268f070406244c01d81c70fde235c871866127ca109421790cd21ba4384af0818d03fe42f413483f10dd6096a7a8cf4b21663c1c33090e10cf6063402d90bc9e973c1c7a583e521ad3d2e783820313593c9602f815f27f93b6e1208ab29783082c817463f8b9e19a421f80c70c7d07fe83390e303fe276e1f790d683ff07fc2f3803b13b6160a43ac289195501cea068bc110ea01ca6a6d3031f6a0f6c9a94bad8f460b321c4c3bb071109a60e6826927fa0174030815e8ed70d740258d4c89df04445a04363ae965df4282937686bb0d7427783630ed60e125ccd40304650b865168b9905c22eb270ec2211c3939d60d48c9719e239d476d94f51e4a3cd664382529e4b33c408c8f1585fa0e1276dd3912a2e3ab626983f69ceb06a472cc22101363c9272bc1a904425284792816a9c9f03bc71fd4cd1c0703fc0d482211c3a301a675c0b32b59108e6758fe8858b1d9416284229be337c45514ddbaaa20c826d8ca7514da14145384dab84062faa6c5c5a90dc258720e4c5d900760a8c10381c89af30f5c65745db8bb60f9c1394cab9eae49046559121248208148cb4d51840617545f54d45846a3ef20c6c5cf041619241ed818c9a5f173c0c696be97b3082c5ec40a7807a029a3e2c7c500e132ae1f7923686af148cb3040a787ce19ac2e480a70b420d5a632cd4518af4ef406f47bda6fe18fc3f685a10f792f4630f861d23992e06b1a83aa964f149c10d4aaf955e0cf419d8b26955f2abc19c8ab48c531c3419a86288fcf379cbcd42d385a64af43f3473787ee116c1fd412d825a59722bcd5c1097215e2096c34f0e6e026c04e896f27b5039e073812c8b0b1d942c24b7d869e159cafc84d916f752449ed49879af2356a399d40f0e65234e2ea88d2918742c476d90ad085e429a432c5710ade315a431ccab0721215e02096292c411ba642b86e90dca461a277cead042d059e0b384ee861f16c42d68d2f2add0b3e167830f2dae31923a5d71f0d35164e2c985950f46127a399d3bb2a2d1bee37d878f17011bee5bd878916f91ab630f82248c9b08e43db822d06a10ff61fe93708b7b1e1c399458ba5ae4b1421792d28abf11046c544518ece1d2a1fecdab10ca4b821cec39d0abe27f21cec3fd13f21e2c1ce89f50cf611dcaf081032b3a27dc2c589e70b7a530c0d7832929aa4f6c06c8451138d16f64fc847713da4f6c4e383370a7e35422c5c2d717a2376c4f6455f873a27d4110879d0b7a19e432686ac87fb1e8c33c970f073a02a44fa439d8442190c1fe87a30cf2261c1ce43fd8c8627f4273867b08ee27e445986fb13fe1e5caee867929a227b432889e50b1627cc45688632a8627c41fe83ff13ee157c4e385491d96279a37dc64313fa27e4392839d08d227b405289e68c871e7433c864d0b7a578411081930df50e7632989e506b61d9c32189ff0cf6380c46189c71b620e72701c9fd0ca227cc32184e708ee22d4445886b09e627bc24c89f911665bfc4f848c393fa1b0c3c0857111861c3438589eb13ee4e3c4f689e7014a5ebc4fc439d93fa27b432989e50ca227cc1ce8ddb85ce279a6d8d4c3043e31fc4f389fd067e3d7a1cec67b08ee5b2441a88b510d654aca2f89f9073a5c3c4f7498b823206c44c54dab8886110481e4d7fa78613f483b962c9367155425a89b30b2a1db4b6f4d67833e0b142ba4cc9a3ca0f941e58f9896db38ec23a4b459ace0f5c1f78f9c964311846648f1e82572d145b68b2102562dda6b3d31507b23f2a6aec349047d2aee0cf82c915750f861f08f4b244e0f9c8ff4c99a91a32642b4425b84b60e626adcfe7225d34062d685b11a0134ee80f933e9a371dbc29a4d1585820342673d35700ee437a664c3d922ad3216335826096375a8c3358ba282cf059c58d4c718da238023d7c66b1f851b6e95692a707de3dda1bcc37900ae1eba34bced5002a3d5227ac4f50bea1a5c36d4c5d92fe53d2622c31112b130663ab86ec97ff177c4cb4bf78baa53a49bf4adf8aee0f0a56bc3e507c63c7a564cac915be0cdc56b4a4b949645125f7cd7f18e12afe2ea8abe97871d0c7df4bbfa5ca19ac9734bb18e2e2ec25dec1830cd61ffa5d1ccc92486462414a90e28e0f1c1c9764b8d971a4f025cbc1bd00ca00ca2fdcabd27a514de29b876f0bf52d860598ec895bf5dc456f4b5d854e584a5acce57225d23265ac8e0311912d665de8b5917752ca62208ba2962b0b641738bda87c30f847a983df1e890f861f683e1240526ee4dd8b9696273ecc78c82971e9523966ed88e51c9d14a62948d5a95f32ffc21992cc92bf3c4c1f7914a86c30d848099045088241021b0c36125d2110c9b34361888e1114972408d86c21da4673808c8f4b575c4af47098f4a1c22568c1d30431105e2e5841695973cd45f74abf957a46142e89186957b173c2e585c923112326568854917851dee3bd8f148f4b1e944ce83d911911c268078abd0e1245e255ec461052e3d3c1ed920a86374db414b923e811b023418d49d98b620e624ced6e11f9523268ab9315052e) (ReplayFast.packedGroup 6 0x14e072842500d2134c029934f03f6135426390cb12124cf2031c0450746584c63187f280a701a40fd85d501ca014c03184d309aa029c263935909a63f2c05f80e124ea02dc9dd83c707e24c54274805719c21efc36589ae81c30a841039612816f16c405f84a701b2134c762804d016e584c5ae8ea9256a05a46db809f05020a0c040813b12ae0d1c2c78568816f134c365406380a603840fd806900c602dc2ea82a5074a0f641d6c4c726090e9615696630fe651840008daa854b131c7db42858f6e027a05bc90903f5018e07081fb009a01a41f893bb0b5a131c05b83c30042017c03189091d220a9205bc06907e2131c9dd85b101c201340fd80e5278624247db82ad2cc61fac3f987fb28c24dbc06f80b7017a0504917809f050a0214181946923a503860fd85d500d2135407083f1277616c426390cf1e060e9427393c301ba1a143f5887b2c2e12bc84180b705010e961f893bb0b5a350402683c30042017c03182a582be027a070c06909aa3c0c0fd85d500d2014c26a90b901ca015c1ec84c7219e1a1427482a50fd6037601d8203038d014e034805309aa434a029c06909a64d8c02984c726a5014e0fd80e513b6100434280bf055a01140da837b2cc62f9c3f585e110f61eac257805309ce0e9498483f1078501a6072842f26b603942178fc301ca10bc21592e500d207ec2129347086641042ea851b01c24c3c26780dd26a9038613991b309b24da41f885f9099e4d5407086850759146e01d84d926d201342ea83c707b24eec98785ad0b62133c0709355038e1a143f587f10ff621ec46e902b255a058c11a8db7013e4ff48ed807507861ab427393c30606585c1429238875b00ec0e38beb0fd60034029887b10f20f0a070c1f31cc23cb206ec0e5085e10ac972806909b24da434281fb0076015c1ec84e9054a1efc28d406983f6039421790d9008a10cc820842b25ca10949a3806926d257bc26683c707e24d547e1930f017e13a429d805719c21ffc15087bf0fa21a5493789af01ba3cb40a08db72add01a6072842f21b207ec156804501ca10bcb3187f328c203840068fc32cc61fcc3e18045040601a20fdc0e5085e07ec8bf42a58f5a21ec1d483ff095507ee072842b22960394212916f1e3e1354072905d08663fb426983ad0b62461c6c381fb22ae131c8ba80bf0f265b8c9b787d1054a21ec2738e488f27134c8c384c722ea1a1405f8d8700720a9427393c3095e22143ed80dd028236dc14042a587e2013412d80631e4907ee26983ad03f6131c8ba41fba2f20f648c38039017e1a1429d96a3054a44a41cd9179164213a467084af0f7e21f4b28884903e607ec18790f2875b00e42198fed09a64eec26383c707e245e48ba918722ae13a429d80bf0d0a015c67084af2d460aac15287bf10fa44f48949651109205a40f981fb075a4ff487985e12c7d14ee05f803909d2375407040e58a764094223932f15f2135429d902515f2111c9978fa52182458c2699335055a262400680e48a7714ec9668441265e4b343c990c12652458c4068db727fa232c1f28fa49197458c86092cd1ffa26b46e782a103e649747f788ca901b05040b49295054e31923ecc0011a451e4e9f98fa52652458c04180811cce2bfc0fa820724b914ee733853b2182136426a84cf266a4cbc991872722c603bc9ff8fa5010602043c981f524b914ee8b187d9263a2034481932f028201144b093352bde133499483f126463e9429d92f292c30ab462b96629207134c2638169266a4c8c4b09294901b240c8b1453b817e203427480dd0a7659fc256490392063e9228ccd23001a1462481c7d9263a240caf79335055a013404f8075010a598c48491cb0fd61fcc991861f0ff65184112936f060602f4a05921a920717541e383f125e6015c6d547d9920610ec99784d50fb243024edd51127811f6621287d922c5258605f82ab1ada23c4a30936f1f491f660228425120610ec99784d3266a0ab42e881cb0c7e131c991463f8fe6011415687d8820f16fc083455f8baa18fa25cc4370abd0ed600d84b8804b00941da480d87b2307220fc35d083d1cb61b282cc891b1e6424642c58ee60b12073c0fd01cd170e1248960827304e469a42b380ba2f920f4c1ef0b7206f42d682b303d114f61a4872c876f361410d4215837a0eda0dfc1bf0429041e2e18106876b005c1da429d8a7a0a723eec555025d123638a8b6e859b0884bbc8a57059a1f742468a76859b295c40682cd14e12036bbc8bad10191236bbc880d091a258c53a49a58f461502246d779059a29c43d1848d14de15062aa9492891b287c352833905ce5de41668a7114d21e8c3858541033a068ca0889d2859b287c406977913b61fe453a82e7091a29dc19c86a5014a1f5c5368a6f096a0b34b6b8477134a51c2166c54b13a6513c3b182cc891b0b9cbbc848d025a11dc4e996d514d1276e406977912c7338cb84491385b228d2166d779059a2032192c797064901663598058910f2ce42828b3716ea16745a1479188d231fca848d651e120e723aac1030a221d521eac64104710f4e4b1879107a60f523c8cd3922a517d65578b5516620cdc56043c189fa13ec2fa83c087bf3c0c1ef8ef48f0f221c3c8878718dd221e60687831821215ea10899a814f029c783463f886601e49bf88870c3a10cc42b854517ed))) (q (q (ReplayFast.packedGroup 6 0x1d64387886b1042560c53e830914f2087442c84572876093c23b8c951dae165a1b3c2650fa2205c40a8823105a0c343a8836714b1203610482ff003d1ffe00f82f304111f665698b0115b2167458147d1803e0be410447bf960e3b223d5c39500a106e61108cc7037208a4a4146cb97c22b8460580eb182119a65e28ad317aa03ac5eb438380523f62104c21b003d06e60d8888881db40344cf4031844225f200fc2ed003e00c407683831362554c2f681b91c2e2ae20dcc031041d04366368bd517e616745dd40ed8062007c1ba83828063007c1c1866905da0bbcaa995dd146e2884542859d1491007e3c8878513e21e5c365866914fe03b41758a85003e00c46b8956914fa5eac510401f8cd2007c36e830081db19a436e801f06021d943cb8c110d9629fc33486dd01da14244558a692ad20434ab98c09174e08349ed8c932b162b82076c797182206e43658a7f0cd203b457096fd174d03b617686532b42088408081a901d906e616b801e806329fc3cb876305da0bac542803113aa09e45248cdb0a7233d40dc8133165e0274a73401f84121b2c33482ed003e1eac6b8401f85da194c10495a10cd2296417586cb14fe08843c28797150a5b7400f420984121b2c33482ed1ae21e146638765276a4e4444d47ab95aa1e4e59780f10231007e00f89d48133152c04c4785a9a20bb2374c22119f11b8e3d186788d9754bc1764669950619a4356d71905d919a610f838285db19a43c88a8105da282a17dc33f06d90bb6334825913e21ab44ea86cb06520cfc1a58a4914422a1437182fb05da2a0c2ce8a368dc71e0c091870d06ea29fc0d287df0a9619bcbbd80fa8d9709644f8836d0cd11ab64388669ac8622ec334800f2a922a1451086ad14b20b9c35286cb13aa34a453f80a50fae29f4af0951514f51b2e35686a514b20b9c3c6972f106a20bc45a88e9124e29f44d28a7f0e9e54aa356ca830cd3590c4b188ba877b116c1de4639adce3c0a2fbc31f098516f61138de48b2319ec64a4581ad1632522a2cdb30f22384229dcc1314e5146e3c88300897358b49e194ba885312e498f8429269113be84f90510a3642448508ef3191a14ec84e8581212e16447e9937f0abe1fac2a290950f5a016c2778b81212516462c090970a7642748288ef30076323485085d50a3642442c187eb0fde15143d688d7277657bc2d780a70e4e4ec484a805b284e22fc8494581a0a23bcc3248c8d21423bcc828853b213a10ec33487ed0f6258dc2d0893683ff07fca9d937e8a774284335853a8a8b1fcc3e190511de600ec646851b21220fc466b90928a77323477990510a364244269909b014e0fbc37088d10c2513be77990510a36424402d84ee8a37146c779451f8ff64e64483451ba0a2080c57f909a89df0634849414f8a8a1c2c09281a3106a20bc3f1882b11d205340a794ed0a3e16f4a3f80bf0b210c7e113831f0322376a262c6e90dc6449a257c0012309106e1ae804d1681100600b802115b907de01d81f707de1e121efc2ad00c50dee34280bf09d20dea1d6c06b07090e961988a4486f73a6cb0c42cfa2e64d447d9934f260219ac0c642cb8ff211a2163cfc526ce0fbc9ae42af8bee36ea152c39d13f509c610880708433116ca1341fb8a0a161a0e5c43327c9068624e80b50941038e07182ce82d302fc5c6413b9b8613a4a69887c823b2a046e289f081cb3d244958f4907da0f7a06fc2d904ca0aba05dc751183102e62f283d70c2102de0038447016e02e4269930e8173014c003843f016e111c02d84d3268d02de003843f088e014c05d80b9016e037c02d80e189aa4d1a06fc053088e10fc05d80b9016e135498740b98172111c02980df00b60eb498740df887e111c9a384c7267902ee9a7805b262902e605f8989087e014c05c805b22ad02e605f898922dd02de865805b2171001e7f680b9205a10ec8208007017240b421d9041016e02ec4848fdc817702e4816843b09aa4102045c08b1476106a05cd03b00a6016c80c8ee307b2015c6a8405381ca10ac2198001202601a40fd805309aa3f72029c053016f134c8234053acc618fc003c4c720690006000803503f61754072842b00d2014c00d804b215e001c0e587f328c23e2477587d8800f175415682a7052a0a8497592852406494c7c78311016d0006072842b00a601a40fd85d500024bac00384d7215e0114153829505424a149019253046a02de8e4869502d236dc7c7956f0606236c2c0400781ca10ac029800125d601a400384d7215d001e0fd80e50856014c00092eb00d217547c4803b03961fcca308d3f017e132496c400181ca10ac029806903f602dc85782ad1f1200040a08169250a315ca28400181ca10ac02980b703f601a421292d5215e3e24b3187eb0ff6027c03a808523921ab418188e30102020c3f788d70fe6518442382ad0d46001c2ea861d09c202e49b780df000202ec05e9203125e36bc070811d0336068409d840d0a2a15a46cb823682771134aa284a1104e1984ae88638823b4b7c7c490af05860b2c08692530dfe047410c888d04e103862708db70b1e13145a084f7299102de072842b00a601a40fd861d0baa001c0b284cb25b21a140da837b1f1200ec77581c70fd61fc43fd87e911ba17848159285046a472403f82230482090c8ce93fd03e207b416384ef0435) (ReplayFast.packedGroup 6 0x18441f78ec08c2301e400885730ade15c42b6883f0b8e3b046c786e10416142c4478895108e233420685a10c2120fe2b8856d107e3a5c2678d470a1a224c451892b098e3ae241fd7cb281e351a289c01100863aac4398ec0870312d461a416f8a2605bc715804312e239341e38011070220ec3d689ae82df00441f88e4d1d823aac67286e102de363a289c3c7002215c42b6851307e2233c48b883f0dc2142c44788930f5a228cb128959119520fe2b985711c8e337c02b83a9109e212c3fa88a5107e2566223854e922f15cc2b889611096245c4ac8e46922f15c42b686e12c4a142c48b8e3892c315c42b68881112a558c28586e11d25233e71e89d51d4d232e2638e40907f131c75a86491b051f162b8856d0a19144e00885d1078e15cc2b785710ada144c712804312c225c422288cb119e391c41d883f1cd21eb446b83a70b42247c75a85231312124c6304513878e0044289804312e2232c4398c691075144e65c8011078e08442b8856d1c321b8428987c5113128de1f88e2493e3360c2638d7693ab09b466949af919233924c4c5730ade15c462784b518a125c64b083c70022175c46780430ae615bc1c0898910823b0473488a5088a153c22d89711d69262600885d7119e010c2b9856f070221cc4208eab1cbe2294222854f08b63a844b8c52318a125861e380110086214c74988731d1125661d4805719bd255e6e086211c1924f670c893787b232e2497cd9b075121ce2b8856d10e524ae2b7856d08625f022a8c56f0ada331466c84310aa1018e2e58d771d12082c15683ef00c524661f78e18921b4facb12487387c621cc1c049038fea22a2008c0111d99236e215801e91a32204bde401180223652465c5d328ad23262b9857100ae0f3c1d44011802238c4674820315fe3ac245fc42b08090046674803b0baa3b1c1059657127a3b1c2b9856f0ae21eb4423887b0756394c02d8e730c3a1014206842f00223af425684c71d390d7ea9695e10181078603081e106bd22ae39386aa8b2b014c9a6419983321652446c30102024f6a43cc3490fb121c67e391830fa64c4242cc1a90442528456e482b81de395a413d4dd0cf9206e5bf9048902b360411c409b8352088470e809b013a00240a98adc8ac7158c07794cd2a2e03fc70e480da04e1ffe66487ff07b20f5c7c447ff9cfa4b023ecd4cf29991f46bc18ac2874b27441d28a1c8f5f1ebc7e247879232007a2cbc445003d15d62ba85968f0b0a547114755a1aa437a3a8d04507de40f23a7c29519550c36091830c8e37364c01d8eae8d3b0b0434e435d86ba1d522f5c35d0bd51c3e1ae8d668d970d7456f46ad86ba2aea29bc35d0a6d1a361ae8c448cd30d744ac431586ba0c521afc35d06bd19661ae8b4088bf0d7422f462386ba2cfa0afc35d02bd06fe1ae81be8c1b0d74738460186ba188a2fec35d196917061ae8ca88b2f0d7466a458186ba319a2bbc35d1a0915d61ae868c80130d74004452b86ba15da288c35d0ae912fe1ae852a89530d74288446b86ba12a2229c35d08a5115e1ae93a488170d744b841f586ba07d2062c35d0189067e1ae819e83370d740cd438387de4bfa1b3d59d096a4e0a176c35d04424fe42058e8a857b152c0d2952b285a206a14ec2890542420a127c35d0bd608ca104cdb502310436b2f860c815f11ac5a88b48803f20343e8801f0ffe2f24127812d1822303c176848f17c216745d3407b803200a4076401f849e04b43ff820905da093c03d801f04420ac49da80af18b9007e176807b29a22034176829d05ae01ec12787630f4609e400f810d0e9e54e2086c10d18d5007e1768221049e203400f81dd053a2cec4bf876304f201ec3d182d70ad638745db95170a7219ec23b96d71e610a76176807b049e1f4414e95b304f10ac600c83828253173c6ab407b901a0bb400f82091442165c54284570b0212fc41888f91032204c3ff82d703e609045418a81146e1b141b38b9b057a0aec03d82b10bfa180407b80450251165e096824e8b030bb4127832b06722a14aa78a48897f093c10482d7107212fca708a7e897f093c3ff82ed101a2a0c5428a21146e1674524848f868a0e86113823686cf093c176826304ca2924184c345063d05e625f8178849f27541848725049e2882184c36714421ffc542820913aa007c51b82ff150616741848a4886cf0bb432987ff0f0a1d943b187a306ce089ca7f947b287606440c48197064e503433d849d047251c420d8cce86cf1e143e8879706a25e9435682090ffe1e143e887970cb21e8c16b867b08ee2a0c365866906ce23246f0436786ce1f642ce809917e50d9e1278b0286130bb4127872506ce196c3b3822728f60c241d084a10442123c10983fb14d1123e26c85dd28d636a438d43a1836251ecb45849f0b2a135c2698ac286131f44127845705da1c94113947b06ce165c3b38787067a090411c80930612123c1d085810b810e86176824f08ae51ec1d084a08b83474442c93208b2f195c48694270c990e863e8876728ea0e8222bc6a515050e863928787067a0c24247854114f90d9e176822729fe06240cb80ab0b8208e2127c2ed150a05d45248a85049e1ffc51b424f8fa20ad44068309049e0b645c9430983462962127c7d104ca0cc409182ed04820d9c52c8a830d8a5204bb595f5074205fc41a882d039a)) (q (ReplayFast.packedGroup 6 0x3a32308c00309a617742b9856f0ae215b45758af115da2bbc46583bb00b626a22ebc4b312aa24e40bb80030b4b5f2c266893e89670c1400184d91c3e12cc00845238c92358a259ce2b092f111c00f440589b2381a1c8c4d900050e2eb12854f19bd0046001801119da0e2c26c8cf28717340c2b8856d0716143444a88410e3233ba1c5c4971a050c1626b800282d31a2c06184b2802300446818841112a15c42b683050a19004668180111a0e05a46798047060a0e2c2208d0e860b05a424b8cf282df0f8c2e6838e82d3000c2b984d3099a341c67f97bd10fe21540b48cfb2c76343a0b4cd0302d2251207cc5cd07c602fe652838e8023004464e4063921a372a008c01119e615c42b68d0307ca143444a8841158e174c687401189a6000e0b780631a1e02fc001801101f233fc2638d031a0e169467d816980b633dc2898c9c81f305bc03180f919da00442b789db19dd03e60b780631a1e02fc008839119fe1a1426a95631a06341c43d872711d6105c6854063817e004403184c701f205a47558ea10b4a397c6698003017e016c71e85e51d5615cc1d583db0f5a231c04a4169817e018c26380f9080a000c008861102d20c1469e8d471a56169402d8d2c860b00442eb88990fea223c42380bf00065cfc291805b1ade363c1828d828a4700442eb88990fea5cfc3088d6882d3004405f8063098e03e43088cbf017e018c26380030022016c66c8cc50b4a339207cc003017e00447608ea71d6a1694734805b1c8e144c66f4063880a00442b780f900c6350c749803902d20ab46c44063880a00440318d371d12558c44287f52e7e35f2031c4050022175c447887b2ac6018c69940f9999a0044ab1887b11d60044342840519be334c65080f9055a329a202c0bf009a004420285230c423b046c49563110a1fd40e494511bde37fc0b1809f021e04442544621880a148c00886850ade15c4310862f0b6a38f2317c4a707de245a310c0bf0006004402d84d52ac621f444885d71cbe3a842d28eaa8baf15c42b6889c8a47004434280bf19be334c67286e12ac621ec47584d5109a3362202c0bf080a1eb426785228a9f15cc2b897be8a47000c05f80110ae2333474b8e932c3638e402d84d51cb616947464405802215c42b6888f07223a24666889d1d250e4626780be860b10bc20240bf817e148c2a7803d00220c1400883911d41148e0b78cf3002238ac05f8e1f0b4a3834393856f0ada148c2a981410fc2175a291c0111c5602fc70f85a51c1a05bc679854f11521fd42eb87e102c6148a2ebc0bf09c9153e2a78cb88b4b10bc437454f817e153c66c439187223aaa2a7cce500220e440248ca68a474f846b143918bae0e42265c441003d0e4622088630a9d02fe1c88d6300220e4470c80bf1a4e15c42b696630fe6225c65c850d07de38921abc087010a255a05fc4cb00220e447158e150d0a558c43d88eb017e37cc8158d62817f0d5c1c880bf1a4e004470a956310fe215411a8dc10c42367470640bf80220e4470a9563110a1f6c05f852326de32e2291c39100220ab46b1439186ae000c008862f19a600f41c88d370b4a224c42986631d1220ec29187ad286a232422d8e3c91270f9c753439199a600f475583911b3a397a439c03d008e328241fc3e519bd18be008830519ca236c00885d70c5e0c1465f8357000633146ce845b11ea50d2317c5730ae215b41e5850d111e22543d68841125d16967558d371cbe011c1c8435782de0d5c67943058ae215b4182449787ca32721c8c8bf10a2371a1abc16f1a0605bc00885710ada3274182d41307ca3292001c3050022000c4aa8357107e24fa1abc3050006131c4aa4003860a00444a1816f128a251c001893f099605dc2d2835712a5000e2b795630006276c4a08d9d02ed0d5e1f28938860b25344a180110e4e25444a3893912a61b842b8856d07de082c28588951122233447693a082df05bc0088943072225344a38357127e256445488a5114e1fd446c88f10c5e3564455830512921b044a5439182de00444a189390ba2125c4aa8043088a0e4442088950ae215b428683e512a5125e1ab84c7127d0d5e1ab8955092e253441fc4d502ee24244a34497888e39aa1abc043107d05be0b78597092e0d5c0b78011098e133c4398d191a7a1c9c4ac88a9114a229c3fa88d911e218bc6ac86ab09de347c3608d2090e700440b7887306ae125c26384cf1146129c44989f12cc61fac3d68ea100b639042b9857119b2015c1ec83a8912705bc00885710e4e111c4ac88a9114a1fd446c96631ab23554b308893091a213a451cd6f1cc634b44ac89032cc5227637083ef0a15125e1ab887302de004424b8e5b2ac6221443f87f51146256473184d51a5a598c6b7449786ae016c44e8497290a1f3a24bc05b092e232eadb87651365125e246816f01260f542b8849714f62a6c31a8a96913b15bc2b88a9300b65212449c4b518bd143e25a8c7486af00440b788731c1a007c2878e15088e387c04983570471143eab1887d1122386428786e11c49143e2b8856d0a1d21ce0b78433003d213e2b785710ada316425a8c60907f1114482416f82de3aaa03cc0790ae615bc21897b7125505be0b78ce48c2315c42b683d70dc22274b12416f82de3934289c5730ae215b41ec8c2682df144c715805b1cde33942898e2b02de) (q (ReplayFast.packedGroup 6 0x440018081010e020c3b484572712134405f84d306ae38540b48dd0817f15bc2b88531152501e6002840500050036001800d09a2003400184c902ee01e405f8d470926003469e8441131102fe03c8d47000a34ac450800d0a1e001469581770ae215b422d83b11a5a10ac62c407999420f9403c800d0ae615bc1c080051a5605dc22d8d2d1a8e23bc42888be80f3001469581770ae615c4619845b1a5a30a42158d46801b003441f807900c715c42b6806280f315c42b68d77194e00f41f2850d0ade15c4447889510f62104255859f071d00361f185710ada00346538063994a1c62006c3e30b9a15c42b6803d017d00160028eab0a263392002c00d000a38642898cb8800b174c2658063000a000c03c8873071e20ec3d688c9199a132466c40798006135c2688e8c80d3032c14f93fe80c7003449e83cf0796334a00ec0030bba4eec008400d800600142668068800b004400184a7001a00142ee84d9277634dc1e3854f19a5001600680051c31003600285710ada003443e8891003a24dc286401d801a21f44248011000617749dd83c70715003600280030ae615bc2b897bd095a12ac00685a3075e212c44a87c507b20f5c6a184d9197100162b9856f0ae200741e58063095a12ac002818680c715cc2b8887d1102212442083a70752166c6cd401d803a20ec3d68146803b15bc2b8818f095a12ac002859f071e0f3c6694011803a0514031816d00f2004469b97bd031f21f442481479192334a008c07900c605b4008801d008615cc2b785710796051c25684ab030f00342cf87a10751051e00e806302da0f2c00880430ae615c443e88811092210413a83a680f3018c0b6800300f21324034ce890a263332031c069028e01e4031858f0b1a051400e838708b614a40b980090a561f442e0416d9c7a00740a28d2b02da01a40318011030e124c72697cb088a262471c418780c6142c03c416d803a0f8c41f4063803e01a400e80110ada10b42228063030e12540b68a7080c7004400e8445028a01a42b8856d030e2a5425283c70762351c72680631d81061e2b9856d151505b6737845b1c9a0f2c7554147828e007a0b4d39d02d1051e00e8011085a11147374145860a01e603c801e825f26cc3b281ac80f30074008844508863ae2034c011003a165c4a1401d802205140a38079025e000c2ee83c70732006426984cd09b200740c794e1291605b49d595b50eca13f4137818710ca10740348ec080f301e449c418f831e254c1f78950831f000c26984cd09b236441e38571030e337c75a8d4307b2354c72383bd1cd1061e1e383ef07ae328465f83bd0aa101e600184d309b234dc6698ea11d4e01e41ed8e5f00b638f200ec5710ada2a540a380030bba05141e38399003a005c26984cd030e1db45a388d50a6614bc0c7840f0781061e0a38003099a51c2097c147000617740a283c70732007400c84d3099a15bc2b683670dee04bc3e7818715390d9e7408002830f1d7c0c783670e3a0e242bd412f80061adc26984cd1a9639fc09795d3030a061c27e8c550a62575c3d2805b09860b6c6fd41ad8ec60d9a0a3c145197224647124145872e38ac008839709660eec2eb81ad028a051c2038495092214042b7856d0aba159c6478635191514062b7856d0aba3182248c397035a0eec20383b10bae051c00884b3028a387c9d584fb1c56111c4274407828e004425985d7072e0eec0d681450ae615b4629856d0ae615bc63c8e2b088e157470f4147802212cc2eb8397077606b40a285730ade12ec24c94e11c5605b463d8c510c6a31f20a2cd270ae615bc20384bb0932051457b8c51028e155470f41458ae615bc0a28b05161238ac22386351c3e155c5864145800615cc0a381451c3e37cc546874509222a42203c5730ade15b42038c791c3212d4be58e14880f007c24a80030ada101c58c8e2b088e18d470f8b1d0e8a37cc6b182a71599101e24a80030ada051c0a28e1f1be62a8c3a28491154d06b61dd85d70ae215b454a85730ae2124c543416d8ab204cc0d6816c877712cc1cb8d2700220eec2808e1f028e101c57445018a02142e2b7855514dd14062b68a70877715bc2b683bb0ac6157462143bb872e387c25980110ade0eec0d6816d026630ac203c4471c550eee259856f0ada140462143978bae12cc00185730ade15c42b685dd072e101c29c85b50c22142c6218c37187a26647978133133626140b683bb1bf1142e29c93ab00060fc42854611872e4eac2b9856f0ae206b40b681330c220fc4249948b2bd631ca308c0030ade15c461d84cd131e50422dac3970a724eac001856f0ae2016c2da81ad02da50cc0998493141230ea2dac39700b614e49d580030a1728243e744078966000c26980031a7a13343104397800600441cb83f1080e134c266850b194232fc66697c70715142e285854f1c7a154ebe58e388a9f153c289884b11a23a22285c0030bba15bc2b8856d1a6e34ac6a18d3d1a66153c2da884b0d062254452850b0aa61b74a60440780220e5c00184d307e2004420381471d4233642898e40880f32846958d431a32173c5e04397800617742b7857109a60e64266801b003a18443178ca11a7a34cc69b83971a421a547c782812bae4f0c61d43978ae615bc0618ddf072e21fc695885500b634b421884068c5f051c310cea12f96) (ReplayFast.packedGroup 6 0x15ee7708af51f8907ee28295bb294e07ea200c2210801073e4f681cf140d04ce09984368ae70d244154163846e058c11c457190e24da22b7cbab065e2e820a3c8e9028d11ce0d38a6485c30b845e782d905ce2f72236d27308e612620f1c01703c5103e1ed92fa8217042c73643ed8d9e1c02138c3ed04e102c623680b0820f1b5408343b58d6e103a182c18f1b5101260248304805f00bc1da402580460092260ce8f094910666bf84fa84f7130420c41f98afa09ea094c1f9025115b65a2900e87d311dc1f44215842a5e3a1c5c38b17f10956ad6939104a9159e2a3975e8a53039ca81417388b6127429481730b1e163400485c08ab3287c4898a568aaf155c5e58bab05ba30822abcb151375154e0d189ca8aa31c8c1df454f8086380200ed2bd003914d632995491c2514ceb16801c8a6307a4126452f84d62032293c3c11cc900f63ce8df6806f00f47288f13006e3f92291ca3b00664eb4047819a8a3f4e446ee92bc886b10d400f4513996e007a073c22101e225f407480e68a1f3c844d68f8a8a1b180c202450b87de248a281c7812dda1cc2016c70d0fca00b2280c6350f061a9428188fd0cea1d5c28045038d4a1d743ac96831735140646f872e89fb178c68b87ea896717543de44ad8d8e24ea151c3ef02b107262ec82a30dca583c0e444ab820258e2254ccad003d126624c8f60894f555c9be4499a4d649b4108821b0549056e03483f682ab05540ad819a83335a9c0cc84d729a9000600090de8923012475f4457808e0114b4344438a3e1faa097c555025d10de0819534885b076c214d6532ada55aca548773044e094c3119502881f1e5413343a39af60e8a006c463001910360bb8f088813165400f44078a5e4fd4354440580a64d9a1f5cf271f9a46249b691e3237a00ec02a824302510f7e15382a9014d0f2e28a9422878b0b046a2438d871a27ba1e0c2a310e90efe29583f6877b013414243bb8e4e4a72167d351206201049a796e50b0619ac3f78809059e321415283af84822c9a09ac715083a1e1a073c5eb0dad035e00d80d701ce04d41a843a983121c7a086c2050b9e04321d3c5692b6614d20b4c80502d10e9621b801e83ff082c0ff439984060fac3da40438dee041435786b512f100f6021803d00923b4a1afcd0d0c710bb69a487292695067e39c873f033d08664b989f883430324b3b41598b96082c1ef4153867e27a46f48f850b3a27aa05fc1e91e1102164b2800e80d31e441f88085017e01a40a987450169054eaa4809b8c9e56ccaf082ec80d3190c1f884950932021404d93fd2bc202fc0a98069046a2fd429392bd1e122b141e381a104de0d4410c94e5032a007c46191492d7e26b43f592e523364b9c28f91c682a715a40d095151c6a0f1205fc3f1010a026c24c8495046e589c05f821716fe52ec29382272a5a5d3c2618d1d06be0d3400f40bf80d251ac04d83f1010a08dcb1395b327fa126424a80bf1e122dfca5d963f257a5a44ba7952d06be54140ca85f71a6102fe04d83f1010a08dcb13821d2b664ff424c84950c8611dc05f85b9078a054cba7952d044e54142b48b17183d054e2d885bf0b724af45c1851a817f1e441f88499010a026c3db809f016a08dcb1395b327fa12543218221017e16b41e285af0b5a0f1c74585f52a0a06542b48d24817f570caa486bc810b0464034c49507e202fc03594bb010a01a4af14085a97602040429483043607aa05fc76b02b2054c00480bf021e12a21cbc60104310e461c883e507c63f221c8d2e907de3e2a1c5cad712bd0e262ea83a30e4e2d921c0c4d509b21d1a1b3c2cd06ce140c2848a9886cf2a542838aa486af03bc3b543318e4e234a182c03b10cd0a7e04e80508507413c83996f1154d09d6214858a83c301740f041ad8652081c0d68acf04ba0e92103c3a107090706113978a835b2c940d68ab506622cf20d6c337151d063e0c783471b6a365a0c7c741068e1cec0c7870f0411063e2ee8695068e0a0c00d81c1130a0e6413f940b2786008cbb283f90bba1a540d681c1130a063a0e1c431088e3e9a0d6c695068e36d42ee87410e7607044bb870f0231063e48d84a0830f0d1c34a812d134505de20481ec8057090401589788007000cb8e416d8006581a0b4c00311cd051e00188c4828b000c46041058e821cec0cf40f988ee1642065c291169d02fe110897e80c7264c082401d901a0fdc1664011aa661a42006c3c1077d002e9ff94f48007000c006800b1d4e35f4105800587ce26b2001c00b000638642ee8004801b002c6694005801600140088e3d127202fc70c400b801a36240068cdf00160f94031400d801a002c02385710ada03e2005c00d000a0044001800b1c0e17749dd83c7099a154a005c01d197200740058e2480f306bca6a400b803a358c1f7820b0c920074006803900f225542b9856f0fd61fcc42387c30ee201bc6d2800b04d63834206861d1c5501e600e83c712aa32e451b85710ada143444c87f50a45007600680110006177405f801d078e1692006c0050022000c006807902ee349c69585dd017f0fc49dd4079801a00440018079017e021c042811107220d5c6b18cb91bd638346e0885b0076081c40187f528d2070c18182891b6a374205fc01102b24ffa03cc00d00f2004411080bf0196054c004897e8197003400893ff017f))))) (q (q (q (ReplayFast.packedGroup 6 0x2eb40718fc10939038e01682cd2e322eb4538802d059a194caa49719175a5784ad9867b08ee2da407182790a1a126cb82851503a202646c6953883a32e945e38c0317fa0742071c02d16d20b345da80e30a2a144c2538bde8a2b301462686772a71038e5b495150a2a0874b8080e28a2b1d8444d450da9fe089c0c881970ec253f2253cba5178e167460144659a5e13ba20bc4a50ed60a42016d4fb0f360db4194951d05f226c419f802d14e1104e110888887a328d453a8a1f148e167453b402d843e29dc50f8a4713a606942a58a75005a167406c813714690f2e23b84a685ab18fcb5f4155833605547f982d487870d1c5d843bb878e05cc406438181e20142198c51529f201f429f8ac086434cb49af903f0abe45f2185d63d23110bb626a874c851b10cc7d141f98b3e57220fbc6030c0e27f20ebc0532d9d07262308b2122f107164fd85470a1a27f20dec0ef0779031e2e480c711a506ee48589fa808306ec0378011037a136402083bb254506f695084d9008106ee26a806e816300443b440418e560bb2008c06f0f8201040b3801109b24d149a185d11f5645ac26780b12d2a03747ca87ef15662024120826082cf01bc3e0804100220f1c8b58fab09b202c69a2803b26864d042e4969501ba1fb43d8860f0c26168419884d51a7500ce03283f88023013c0b3803309b203a400881bd07f2413403294bb021e044405884650a45004626a9793099e136407781bd009e5214081947100ca1d943b680111a760e040ca403382ce1b7426c904d099e013c0748033290a51c49e180650bf21dcc7fd403381d21354bc981bd009e275c17c867b0ee2077479c8935047200cc04181f482cf059c1e384d9009e06ec4fe81c505e628b44ec938b06420fbc8b78c83269d071607081bb89b21bfc0b382ff05ee4e4426a862307a106de0c889350aed059e0b3810f099e013c07481b713fa0be433d8a7526ee3ce41fc893508322e720dbc4d52f26136407782d705fe06dc17e82f72abe2ada0dbd4a52da505c638e869082cf03bc26784d509b205c40b393c30519059e074804f172e17e403284d90dfe1354bc9946501de06f41e194bb08260e4c42b85c502ce1a0c9a58fad24ca07248b64171af265194a4286ff07f22bcc6238c3f1cf207e42a593b31899038610d89fc80ff136437f40558b96583c0e240418f8201bc0208055235201fc8d5405580aa136455e85e7036e133c07086e102e245a48b8837d0d0a06ec3408c31119a237420b8631003d06ee0b8805507de3c620b8c05501c21b840fb867b042e3ec44fd40e180aa13649a8807f8cf619ac10b89fa80ab4d3426c934f22de015411a902d26fe1fac3f8887b11ba133c99e868500fe038491382972c2e141c3a38fae81c345bc9a7934d205a4dfc3f888dd099e4cf4342807f0fde235c3f593990192042426a827d203e0ad42af891f263a16840eb8e3a80ff21340704055a2de08e48e781632bce3ebc02a803b02e201fc354931c808301bc02084d92689010603787c10f3a1e840dd84cf0d464d048d3922322d64d0c40e85cb0bce135499c837d0d0e4cfc393830b0d56178c98c88eb008221ec3f490291bbe185c1e547a1a682469c8b587a10bce06dc2e59343099e4ce40778fab0076135499f830b26321aa474382730c0625a23d0c0c9058a03bc10b89fd09aa5b4c6a5933f149e007a3cec6a30dfe413424c8ae722d51dc61b184d52f251da603780ef0ead15be0788992875b4af41d6406f8cf626ac3b892d500de402c3b4914503e609042d4825f8fde2024130406f80de08d493e91450ee2089c96a89ab0ed207cc96b85c904823e0c01d80dd04be1fb43d8856f0426183a2b7c36503e616842b788d280df01bc3b883fb0ec11dc63b88b2700dd1dc603792bd1e1226ac4fd476993f608447c1406fa28a4aec96b85d51f0600ec101805701ba1fcc3e183c900dd0a868b0918108663faa050c0a122550a26150828921091c6e1ed871a8ebf089c390428d896e0464074828105191d7601985eb1e7d0a3637f904d051a28b23abc3bd047d0aae15580a705523ba2155c2a705563c8a3a3c03b21ce1dc21acc9ad06b11d06ba5937724be5df2398c1a313bd1cbe22b90528e533bd414a8f448e47007cbc4854d259d09d664a942704e9196e32084a10cb51c7e1a58b4e8e03502c6df46fd83620d72372c2810e4104160828350862b0c54a06412980aa04a20ddc1b5037644521e7d10b1a250c8678c8fb3055a2c4c9c58efa81230d1c19040898112024423a415b82b60fea1e6c3cf079a3d4a1e7c3cf07ce483a32dcc950cc50ea632b83a929fd195e32b86fd0cb6064a36bc33f101d1b1ea1686c68d9f0d2c40746cd9c260e12363c1a30a7e3912350c6cd0d41198e13a801e8c9f03bc73a4639859e45ca317c9fd110e2cb2311c547003d11b623686ff13f918862ea8b708c3b2becb1d4611800e4112293ce092a910a367328527051918063fc95488bef014c9ab45478b9a04b42a345d781de1f622a3c5d713fe151c4fc45d78ac617364e385cd0a9a27fa2e6c5d70b9a27e22ebc539292917362a489c68b830b0478440bf83e602fa2dac0ef02d516960778b7a8b3f08441028f208b3727f45b1904c882716dc2094595998622dc23a459191ee59822bdcbf10af515be5f1856e8b174d148b582a92535) (ReplayFast.packedGroup 6 0x5cc3ea4047803e4acc22092ad00a6021c9f984ef008e174c1c788450fea3de406e913c830b127433d40118022431a0bdc3ef16b5059e2ee830482970b5ca5f8b68828b3e541c18f9107ae3eba071c3f70015035e5dc8a2e8163021c441407f87920fcc005407389b2010408886fe808300f4bd8822100e63a0c03f804f01de043c26780b100820fc420d80d72b3259e435084a101d20e4c60d84c103ea023c4be806701c6079c9f740e38b2208e206bc4d900fd010603f84d91d060bfc03994b700fe02c41fc9391099e03bc17e803d2f620e1cacc96bd0082035c60081951e5a385a06bce1714323cb42bf86f48083059c02087c105262cc2058ce83007a01fc26c80e30e9a133c07782ff2f620e1cacc823f094a101c06b80b081c73a0c17e807f01de00f426c95992d7a133c60082ff2f620e1c06b84a50161035e5ab80d1832a2b2a03fc02d007a5ec42528e8305fe0bf41c280d100fe00b474182ff05fa01cca5b803d044232441e58b4f04723b0c11385dd00861ccc1a840d180fe00b474182ff05fa01cca5b8221009a0e1464883cb169e3b0c11a8043099a1ddc01180fd01ad01fe0168e8305fe0bf403994b7007a5ec4252807f19220e1203fc3cb019500d670980350086529201ac54f1c2500b620094d529ea00d474182ff00e652dc1fc9391005a390c129403588023a0c17f82fd00e61b741f8811501fa01fcb3c803481731aa40bd4035870a2d3c4c196a32c623adc8ad80350bf501fe08a80fd28d63a0c17f94f507e20bf4039803d2f62193c1c2807f1c26013435484a10b2a1dda03fc6f72da501ce05c807f00e502e6039804f05ee043c07786590192042413e4073807a53d464b8073281a137a039cc97166500f626a94f50296038c03990430172135417b8221028a034459985bf0b621954b3c89971dce15a40bd803d022a12941ca84110ac905160a2814b01c601cc82180b909aa0bf40d884d32cf206140bd86a9078638ba0c2d04305fa038c17f8206828b052c82180b905ee0bf413e827f0cd2510432a81448297410c05c84d505ee06a472794f50cd101ce82182f7017201cc727827d01fa4f6a039c0b920860bdc039865504fe0a046db810880e7555c0398568828b38bc3ab4073a0860bdc05c80e305fe0bf403986a90d99038e269837e8173038c26995f7030a051402d904309aa052c0d884a1089a0bf417f86dd0171052e82182ff05fa051426a86dd030a016c0a584a1089a02e605c8b4e8373176431040b9ad461f2475b9631157a0eac3d688c722b602e20a5d04305fe0bdcacc814509aa51ac0c2805b0dba158c3cf814b0d5215d4b518eb72c624dcc5a985fa830b410c17f82fd05ee56640a284d501c605ec0d8879f29ea51ac2ba902282f753d457e414ba0860bfc17e8b4e828b410c17f82fd070e05140a58b4f1d86059c149414b828a555c82182f705fe135470b891d07f24e445a9414589aa410c17f82fd2aae2d3c6f38ec281c7134cb3c40df97da432a048c4db047208b46ba402d85fe3c52005c02d0f22002c415802d01c60b3411b822715920b444f7400b859a00b4b8c809101c62234166802d0ca6552401682cd0ca6384c1a8946d001653fa048c02d01c6024478489ee8123088406f80910052008c4be811881bf00b40dc82cc81230b34016971901c6037c16f84991b624e4404840df8f2600b2048d5e1113500b60488a57005a27bc10f853b01be554caee83d081bf0a44539853b2aa6291c1ba85ed136229c453b89d301be087407bcc391615037e4d889d30bda29dc1ba8a712aa6291ca3d937d0fbe287a048c3651d9e1cb41108091060e0514539809106ca287c767872d148e0cac06f876105ea28d42ac976f106220645b9828b14d9037e5238365043a037c51a855901ee05160d381a314e2158c4e940f7943e09941958a7301ee5dbc53b882d025a208437789d281ef099416c832b18b65822048ca75143e1cb406f809101ee29dc539848f13a6009e013801e81ef32c41a38717030a064418f952716661d22048c36501be024476783d103a2046206fc3651d9e1cb40ed82910851024607880d906ca3b3c3968a1f16d229cc04887050ede28d407680c901ee29d43628c4b0e5a0d54b978831105a204c0a280df0c8a291cab38a6a8123312c1b28a7501e203643968a1f16d228d404882630192564449a822704f209344e981cd2e5e580422c4091946a0d945b48a1f0e5a024407bc9d3025a0c241e84091989629d439681a32e5e20c440980df148e1d7c0488a6f2e5629da06fc3370346037c1328123066e0b641b28ecf03e61cb41208a7518961b14bb5814b106220b43368819104203dc15d817b0ddd0c1e17f83a885230bbc1798ece83a30bfc096802d0436038c1668175159207443b58db705e609f420483071236379c20b947b046a242c1488bb2882f246c6f395ef025a1dac50f8417046a1d14331973920290c1e096849f094a51ec37e8235060e23ca204c12d005a038c1668409093e129437e848d11e510260968db7005a038c166817505e609f4096876b1512379c7618a1e83a300b407182cd047208ac110891b094a074481b8e8a83a300b416680e3047208a4115801f14ea088448d8de70c72085c0ee808512fa51ac0e897452cc233ac2ad843683a31024370835281c700b416697190cf6)) (q (ReplayFast.packedGroup 6 0x27ea060d6bf0c7e03041f785f681833cf47cf97851e5502fe1f5805307de3d0c7918f3308865afa034c02d078e05ec3b582351e120d7c3a9841516421ffc101820509a602fc7e5402d805a08d40bd800b0ed60d7c0348e950ea602fc06083f6817f3c240fc801f27fa1aa40c080530102084410280bf056a0b046608f0c818300b40fc823502f6002c3b5835f00d22afc74a93fd1e1206ac00f94371b760abc8ad84e709ee0e2406084c70afa1d4c77583fb08ae163464f83970dc2014a034cf0909a60fdc26482ae805b279c005802d00d20664110406980d219ea110c02d003e05ec3b5823513f608841a5873d068e1d0c1c2852b28f611fc5c48c71104e0c041d193c328163b0a110c9fb005a1dac6db93fd071e0da41b5833f0442502c25f827d27860b0c20d8b34871f007c3b58235202e0e1431a8ba3286e3bc20ccc00b005a05ec3b5823509a60fec0ad8199070a51ec250882709920abc74f419982f6002c269815b07f611dc3a2823501260cfc0cc84a128f627e47c289eb057a271a0ccc33f02f6002c269815b13f60fec23b8ac50e8a1a8c016801f0a721dac1948093092606647c292bd13d62c7c31a8783074a1c342f4845710be243c470838f135a143c33a85f121e90666005817b09a60cfc1b583690e8a00b411a93fd03310e9631a8735122221842258f0520be41942ed90de833313242aa8199055e154459a8f0a805b05ec756802c8713016438f402d87f205ec3b583f7005a0d2c1d1803d104d00b61fb83f902f61dac1c4970f09260e94413858f00590e963b58db706d20dac20d82210586197a1c4c1810106020435483890ad2346c23a43a3846a01641a58b668713060404186a9074e12820bdc76b046a007c1d183a507521aa40c080811596101455e838913f6190ca4189fd02f64c9c8ea8fbb21a245dc9af9785031a46b495e930682f71b840538fc7230601140bd818d236e4af498843898cd61ebc3e5838923020a8c86d43a9874a1dac27243a5874608d4565876b074a2b141d4838b230245fc005866b02b627ea1d4c049038e1fcc42183a9075643649728ac726b50eae1d589fb02b6002c1f783e725b90eae3358bbf0f962b1c86d43a99f763f0c7c383e313590e963b58acb003e4ff435481812bde101404083c7074a0ea43d78f0113f634bc33d80691f2d0ea62e780dd0fd61fb43fd93990f620ea499891dd21b61e1447d94690e0648ec12083031cba46d21d4c3c70cd6025420789fb0d62178433d948300d207b48d043a5a302441478e85c90cd61fdc4fd90f10c860164a418e3503d90e8e00f85cd03f211042178eeb0d52014c10882051e2d0e361e3838d1ae611e4b7789f287134dac8c48fcd04061732110c9e7163627ea01ac221006905c61108170870708843ae437f844215e21bdc2210cad0dc61108e7a866308841d440678442019a192c22117fd0c7e110852280870884021430984423aea045c22101150c1e110898a85eb088451d42e584420f7216fc221168d0b661108e8a859b088445e4293844228e20c9c22103250a26110840a84f308843884177844225ba0b2c22112d90436651829504f102c671a845280fb0cc45bc807d16ed028663b8289014101567bd80470b9202c47b580551db20a4c3358f11040a16a43f787ed11ae1ec40e58f6f00b63db40bb8cae81630b3402ac04705263c447bd820501623ddc00f80551ed6392c21587f31ede210c1dd871880ab02c47bb8f7b008e19ac7888205077a134c7ba81651efa13bc3708045055a04342d1805481633dec023866b1e22081414982d91ed6007c2178f6f00b602c47b6817708c90b662658f7a859b3b642cb8f7a85273c441498f6b1ee20e947bd42939ef63dc400f843b1eee135426384d309de3dcc4848f7c85230a54277417785b63dd2095d277052e47aa02cc0590f2e5344096821727fa56cc800809f85e6086a02cc79729a204b49fe829105b204b4166875700b20b343cb82930cfe3a1429c84d30a4a013409686a927fa36dc26a811905ae007c33d80690c8627f404f808306e25344049822106521cf428d95e102ee53246af87010b6214dc09596d7156a2d345a58d9e85b356cc20642cd82b60a4a15dc79104310a4e19282918ac20162140c2e505ce27f202cc05908a2552202cc28104360162140c0590f2e149c39d812d27fa534410b818785e6400202cc527025a4ff4148834b00b2061c321828080b304b49fe829100d6149c3cb82210bba0162148c7970a4e1ceca688176850357846df4279879a480c8fd83db1e8908b62e785c9227d07461d185a70711015e89f8057001606ee89c8f1100ef0fbc0234057847e0f1c026805707e244c403b913b003e10bc89986a90162216203bc0470bca44e478884d32282135426384ef06f644da02bd13500ae134c3dc80470c2a3c4202bd135227610ec00f4047a566011c1168f79008e024c959807709b24aa495a85d1003e02dc02b83d91b5644f203bd2b3050207442778f79008e06ec02d928d098e4a9403b92a883a3011c13c92b2808f400c14881d1008e400a148d2b30503014c00f4279892e4ab2126d755001508b62cb9284808f4a1402381bba5664a7c1f48f79037607cc89e85d50f6906ee33d81bb161e44f20f3c0730231074641586a8808f0e1c00f92b300a611049568047078e) (q (ReplayFast.packedGroup 6 0x28bc556817b036229dc2cc8aab0652158c4f181a3138220c440c886d150a0004a40958102fe2a6c25d812f15222a8423e8dc8800329dc0d88a850b322aac194856313c6068c4e0883110321b1407a88350fc621b444f826302762a6c06d978309261d8c3b38139004a00c42098ae300021eaa06dc26314ee06c454285991556158c4f1886d113e2a4412e80db15421c842aa8f8081b7191423e81a312b6150c1ff814d0242147422a878501b613a41bc8f1a827729dc0d1857d097604bc5488aa108fa19142a183ff029a147422a8299027638da079ca4302f62ab4194883701e6299cbb5883903462a9c2b189e281e720a440f8a4302f62ab41948187154e1e2c1a4833f031a28bc4f18a55290256041869415034a05fc0798a9b0eb22a843c884b5155613ec315839b14ee0ec45488483050621a20c6c33f145e099452a418794861e9c4148329145e0cfc52a95950a822a820bdcaad05ba28ba063c20b0c9254ec06341738842292a0aecff71fb60a547f541438d9600e2072c2471301012624880490e5d02fe7808bc1216d02c605f871700b2020c09683bd27fa36dc0ba823701ca085c00983231bea06440a186ad0e7e1e64058865a8287085c0ba84512e8213249e140e5817e020c02c8143040d02fe041812d27fa36dc7c780bf028603943db82372a6e5d4c11985810b6e0c040f6869a81cb020c09680bf27fa0bcc0724143810654a2072c7b7046e2e6410b40bf810654a405f812d0ed60394180828b0d6a1abca7a9391153d04a604183bc81cb04b41ae812903121b540724129825a51c41ae86930312039635d898081c70a3c83a40cb8426002a060c80d01c502fe0968db71f1e1b643b5805901061bf417780bf1bce55cc64a40bf8dfa1a6c0ed86d900b20ef411b8249033e196cab984a5019502c69d6847507621292041c00101de057472c408187f205140054075a0125e24bc593770b3a5e32022c0ef0f221f62009c1431cb90006009834b00b208d43b5802d0002011403a82f30a66085a03ad47b042e077c1fd84a10f3206c43e840458016004c1a3834b00b20004016876b046a4ff410b804507922ebc0728761078a5e2c14a83e0808b085c00584a5093e1e64a3d978b1cba109c39d81868027004c0224069890e28aa022c001005a011403493fd042e01d40e9803880eb206c10b4069808a00043b582351b6e0d4403487211c5101a61a8802d046a36dc9fe80690ad2085c189956f01aa16fc1e7947b136d01a66db8001005a1dac10b8dad01aa138a022c02d0ed608d41798351008a56ccaf08069281a51c2034d46b064d01166db8235005a1bf4022835105fe0bcc000801f05ae01a4a3d92cf2f125e2c9bb974b2e7632ec0054069992a128413a86630b7e1b94a1a404596be15a4162951480732034005401385f200b2000c02d05f201a40c080750d52007c01681f30ed608d46db8045048251ec15881db0002004c02984af23c24ccc3c288e3247e2b949b64013802600e42e796bf0fd61fec04088fb26563e9c1518785266e2b9490e4081a3b23d04151878523c62b948e04039a2f63c84883916507de00e447d800b10021f0c138965122e20fc48ac4013803e02049d48083085e1094058822321fe4414881849f07e2134c26390fb2212004c88040b18cd602c2041d15f1e2e43f41f780390446002c40087c319ae09c48a883f122b902062e4866b04be5afa000c6a9000202043358083017e41ac8378eed084a0fbc0c6906d20d2002a05fc61f044602c63fe880704c1020e2e4866b20b64ea482590571dd2088c21283ef0ffa416400587b107e232bc82a40819e0a417c86190710bde1922022c02d05fe01a40c08083005a08d46db93fd26ee0204058978b2f1214e419482d705e6131cbc68217164e52140e680452efa0afc382972d102d02c6040802d001e4ff439e87430d5a085a040c0b100d24ddc016800f259e060404080750d52007c3b58235017e525457e974b2f86152407c8d3a817f007c0f997890e46101455e978b06a21a9418180a726d6460c8ef8bd1044a5134b5f40b180d200b400792cf0302020c35481f30ed6134c2ee8305017e134c10b9375292a06c405840bf8102007c57e974b2f86152464a8405219245b4b0f922480d300b432182cb00b20604041802d2b6608d404094831b6e4ff410b804586a204e41e7956e805b007c0168069078e05ec3b5823527fa02fc40686a90302134c9dd80810ada131c2d685c7025211840da81731cee3534335837d0d0a27ec321948313fa07b42ff80c1008a5afc15684fc82e70fbc1eb8ef705aa3e4a094c0531f924c4c1ec8198817f007c0168069071a05ec3b580bf02520004865805b077504a611a876b005a0f1c3b092bd017e0304034817b27fa0fbc1f18f051dea013412d84c702e5030677f905b20de418c869803b048604a205fc02d078e08d43b092bd003e01a40bd93fd017e0304354804d09a6096c263819902e60fac8ec917b23625e1499541738cd6578c4fd40c1878e1d8495e801f158a115c1c5821317a6071c0b987eb273221dc060819980a64d82060c3e70e06466205fc3c70ec24af400f80bf158a115c1c582130722071c0b980530fd60fbc1f187fb27323cdc4838f28817f0f1c00f86a909a64eec26385c7017e030425783ef0dc23c844fe866b0c86) (ReplayFast.packedGroup 6 0x284423b89e50f221514503898d296604e204dc0351bd20e144f280430ae657747c28e1114262724302833d008d018e02c823e8087151401a804300c6026c31b812d068a029412b8a67148a29942ce8a332b5e010c0528063013618dc08b8043014a095c031809b0c6e00d453286c3025a299c1a28a450b3a28cc174870d0d4a0ca42b1938702fe020c28185392f4e14b2052c063013618dc02183450ac608640968035140e285c5028a15014a16746b595af140502e635288ff122202eca3f409b80c6010c01a813301ea2854174809b142e1a943c080b9067e281cb978831105e206447c88e9124e283c0a8815314061b145cd81fd1e120afc0f58d6a82a700d450a82e9142e1a9450387812e5e20c447c882f11d2249c507815102c607546b54151806a285450b87810a36058cab48d6a8173285c05c83508137010c01a8a1505d2018c3c88347140e1e34b9781a3106a22d40a88791006a2854ad7891b141a28440bf95490b0e14e404d4151942a0ba43c88a070f1a5cbc4168821068e281402c8329140609940c340f58086095c07a8151067e0d1c5334151808600d4031825701ea054c174813306520544000879100b2291451981cf04ca116440b8823030f53dc3774151806a018c021825702a604cc3c8835104ae1e4452295af1236045c10c954902a2026c2ad8a5e81eb010c12b8063006a03d40a9c79114c903d602182570266054c3c086a500860ba412b80630f22045c0b188ff111621ac0bf96fd04325bbcb878a5b0016192c07a84f282ff141c282800b2e1e08620b1cdd32b760864283970f0015054e021813300c61e4435282e902a60864b9d800b0282058c52f820d2b15058eaf0951482a75cc4371413380c6010c4e482570f222742031c043070a0d241a5833f1f0a018c4e4825913bd018e01a8de90d4a0e1405c825914a2167451f82ef14a20dd41698aa300c62a5a05cc6a5140a167450182ef06ea0b4c5088a0d00c714141d940438086018c1c28349138d018e021803513fa0ca43c889c7025a0d142b189ff13d60864352870d13da0a040d380a5033a1f5c4fa8539026627da021c0430f22018c02180b9043219ec01a89fd02a614144fa81d505c611dc45d96d513d9054e01a8499050227b20a0c4950cf502e60318043006a27f43d1891b13fe1a94b87960b0232524c00589f509aa135c28383ad25c5018e01a89fd00c602e44ff86a502820d44021851b05ae0ca40a996ef0f465c3c4d294930016007c29c838d02c627d4361850721de140c47f87590e16222c43584f316d5058e3d1973127860c5464d4153806a27f43c086a50a360b5c10c875b0a965cec0fd800b13ea5e544f68e85013102e601a80630086146c4fe834713d6246c15d95af13ea14140a89549013614e42ad8ecb1699018e3c88043806a0e141a5833f02a63e14177803513fa1a944f5838506ea0b4c4fc88b3076500d63218811008603bc0218643006a087c03180b909ca05840b18229053e2b8a0b1c163102a139209ac0ef29e9018e32180350086018c00582132baa1292031c6430c9e010e10f803500c605fc0c38e130dee195402186b5005608ec2c0819f045208ac09a4187806a5664b3c81870f2a113c67e822b0649061e0bf821f1c2505fe10f8643035a018c041821f0c86037411b40b989c201065a78207087100d603182f702fe018c321821f00e6010401e81a9036200d435480b908e20fe41e58080817359f405c4035806a08fa0bfc64300e64e44a7a8f3480ff308c1a880dc80c7018ca3d95830dfe01fc11581e5032501fe03195830c864e4408c817f00e600e2031c6ff21ee51cc031879f087a0fb467e822b0325018e663864300fe128c87b825300c605fe08c807307ed018ea5d939100ca0464368806280ff43dc321807f0232331c039883d04a501fe32181e700fd037616880dc82f709f413f80232cd50536334824b0a2104ee52e825d152d04e650b812d139103d623c801e81bb0e1411389eb13f6011c339866b0ce2015411f822d227e024c06e87f3108603d41c383bd003e04b42a390170e1a217a07ac055008e0ddc94340f3818a0c7a031c0f1130600a403140db811607d2000c0f500020dd4556800101ea1e4455587a7036603cc480886d113e290c0bd86c505f227fc30286f32886389cb5884770a722a8412c8a170272036c80d8a9a81b7158c4f1882514ee5e0c548864501b6337428e413985f203c4074810f126a14f401085eb03d20e0a07ac00101e6240445c8a4302f62ab4553878b01ea14242828a771536040ca4e812100f25c0407889e3027200841dc82cd160e133c55083f508ee1ae209cc0e901e21e444ff81af03de0e0c6f64121835e0be4a1440f5922a1e44555860513fe0be424c40db87fe2a12000ca670002036c0d48a2f13c62a9c521817b065203d433d847705065b5a07acaa71556270c54240db955a000455380db0a0a2a6c25b8103148605ec5338329107220d43f1970129aa32244f1835101b203c407484f1154209ec58340db94ce00045538a4302f60ca4a0e84990a720a0c054c0832a31000652180f314ce158c1a88001078e2ab406d8507153602a4362817b145e1e3448086e31556180c37697890d46089c3b08c410e11036e5568a4302f6299c2b180f306a20004480849912420c045d68aaa8003)))) (q (q (ReplayFast.packedGroup 6 0x1fe433c877f059611dc00f83c702c6001c031806701161b8455284730b125b5c4588bcd2d1a305a045c2390c82001c0f9808b09b2134c0ae8183054200542e4961f017d022e00381f30cc22af42b884d526e63adc591963080cf2874b6b8a2880c7086c16b832900a6190c165867b003e0fc40b189a109a6018c3e4806680a7258c0b1860104360024141950902c657840298367164e226a029c21b05e60b5ca84800b02c6014c04884811342134c3848067943a5074514405382c60b5c33d8477047e085c1db83292c5a074c56d93c3099e13343e48a1d2a7228a2003c21b05fe001c0a0808b07aa023c00f808b0c2219ec00383f10436019c02994b503324c4c05584c719cd022e33d8007011e0fc4045821a811f001c1e381f3011e4ba44d69184811f007c003814100a6190411c80070282180410d942704de02d2003c01f015a19ec23b95e10136002c10d82d700a6016c0038539098e023c3548757065208e422e95f708d21b8c04084f901b6298455289251529036eb6b8a652cd22972047c0090435001e056809b00a6002c10d879100fe1aa400380b7088e023a056c01f0136014c33d800b0a5e085a04dc01f1f92002c04d80ad07224d82056c00b26c20f6433d805b2625026e7e4800b04364d841c880ad01361d5426a8067010606f2056c4d32bde019a04dd18503e64db40dc82ad0a31023e7e183d926b5022e041809b07ed022610780891eb63a0424c8f651ed21bfc37080e081133d9c0448f631e1e083c5944089811204646ce88db1eb902261c38485003d018e1ab892306a60fc40318fa12dd23b7a031c3571246018c81e9021085e135481c40638332018c98587d322f5018e21992f10fa62e1a012c1b1004a007c005806306ae05aca0784d5099e013c07485b12f622e54a4985930eca1d9c22682f528e211d40e9806701120fbc37a81c505e64e2c04584ed1b320b1a045c75120663fd4810861d207102260448ee11dba10bc772408983860a34163406780a6184420284312665018e00580632f2613541094063804a043c04485630fc2246c005801f036202b41c3940f09aa133c26c804f00b603a42d785b11c4e036c045808f083a019c09e8c011a2a130c03180470e12015416d8117251502b60d883bb0b260ff42bd845b07ca0f64b6092bf088e401a044c1b10ec6189cb4594931c1e117c305819a804b009404487a317d1009604487910f46582c0d894930236555426a93b7004a20340a54089803e0224bd884d70dfd02260d8811b01fe52fc056849f2c16158c079940f09aa013c12d83071236524c2d88e270ec61d9cb1c83430112264411e40f3923606c408d80ff198e52fc056960b00160dd407981d308ce05ac20f8ad11d3105ae05281d681e737f47cd85570c6a0b82056d79309aa032a012cdfd0015006608084932f061d9c01281b10dd219f400c80ad01e503b607683950701040e1d881030f7d058e4b18bac82bf020c08c41578d6e1bfa0a9c6b70b0a38020a8c9a70069053e0c481b6801b065c006414d8ac61bf20a2c0ef1c0504e601a8966801f003c00e41358676053a02fc4890acd003602f800c826707740f0411784161c6a07bc0ef052502a611c814d012101fe05482f3008a0f1c004812d0ac603bc2b58e3f00ea02cc2528ceb00fd02a62eb804585fe00d201cc3c70cba128c109400981521574b808563030a19440548009068a00e44798135102a2c9c5b640398c860112004c0a9035200e42da8157001203dc07e830881ef00e42da8563030a02a40af84630cf503d602383e700a900e6077816b007203bc0268858815302a42d240ab89ae135405a40a58a162fba040c4dd2e0a277203fd37d0101018e02b912e80871edc2b74021803a010c113806313ce02ac052804300c608d400e82270042021c07a959105de01fa07ac01d0086089c19980a513f6018c11a8c2d0cd6011a052c043003a089c03180a5015736dc7c740a58086087400e822700c619ec23b8b2b046a194c0108035010e146c16095a1276a15bca7a40878536309403ec0f103c6264a031c04300c627ec00e8227043a27e44e389ff01ee27aa031c01d2e9e384a021c239003a010ca418197031251ec20d815b0309010e00e947b0042010c1e3823903021284031406f80fa38b42564063803a51ec5b1806f13f626b4b44404380420074a3d800b0ec2128c1e481810471008600e80ab045251eca418b6300860f1c031801d015608a4a41947b16c60064010802913060ac44b28087003e12840b989ad00dd018e00e80ab0452520ca3d8021056200a47f78035046e12840b3859a808700740558229290651ec00587610946051200ec0430f220294031801d1e11018e1ce804380860e14a2c80351bd215ccaee8f851c22018c4fd89f9138e0cf402393810cd6518a031c3851c2257747c2857300c6010c12c89df067a0b4205dc57307790296021823f013701343db817727b60ef2031c043006a279404d8a1500c60dbc50382eb14020dbc503823f00b2285c19c8d4880c700d450a809b13ca010c052800b0c1202ec5089459140e018c50b8a010672011a05dc0a5001600d450a809b0086142405d8a170f2204b4aa48451140e272450085391d9502ee01a8a15014a002c4f2860905ae026c500973b0de2272431b8a06814b026c33d801f2e1e) (ReplayFast.packedGroup 6 0xfc3d380531e124e44049c7a70a82510c76481d880d300fc17c805f807e0dd40164053819600b448d8a2f2f06288451185210a82289a01fc03f143a00b448d84bd139628b402982d7297e2902029c02d0196246c517878300d25b24418882f106604d447c88e911c2289c0978555144a5e4c4128a1f0926288451186350c8a1cd49ae86e10ce900fe2b1802d80be0b5c0298143027a05640498053027a017c16b802d066200fa049c053027a050c02f82d702ae061202fc09300a757742b9803f2aa60cfc1b6801c807f28bc06580691452272ca9588ad1042152c0d28131126224b43c78a1b0e1a014c09183350c52187c499805f0c6619940b6803f2ba21a2466580bd0f8e202c36487e8812704c404980cb00d228a450e8145145e02644e581a901de0ae460380d7182a286a0a2ca1d019601a4514812d0296054c4e54131819601a451481311396051c1b28145013228bc0a5815394360cb423796d6828b051c1b2813d028605140c24147943a051caee8a2e828f28a409889cb019601a415e8a1b2aa60cfc500825906da279a0a2ca290262272c0658069028a28bc15e8a1b1452032c03486d7143a06ac04c8a0105ae0cc20a2c1311396032c0348a290d9e054c1da8a1d0652289c3638dd6805b123c50d8a2905e228740d3802d145e032c1978144826304b45148573143a069c0658a2f02620ca41a28a1b028b1c3402f8a20826328bc5148573143a069c0d481b3019601a40a389bf2f32288451388af0c6a2174668844914360ffc09881452bbe288a0d9c573027906b635d86b3130106ae120813c830b0b5c0acc42d1481052e1a38185046d051e29c82b701ad01a60348a2d08ee555c0ac406980d228943618159123628bc3c484771442510c50e83550ac65e4c25e8555144e26d43858667028d01a60ac8a2100d2052c25d8a1e833f158c2a9419d8c1200e20cbc347067e065a0cdc2510a621dcca804199856208a40f4403983ee0a92003c0070071037600380dc8277001c09d4069800e01a20cbc0071efd01d6003807480e7001c0394193800e1cc20c8c0072011063600387408313001c0d64187800e081a0c2c00703810476003811c8307001c9674181800e405a0bfc0071be105ee00387e682e7001c37d416b800e2f0a057c007015d033e00380ce82c7001cb81415d800e2bf20adc0072f110566003891c8297001c70d4139800e04e20a1c007169d0506003978c827b001cbc54117800e0d8a07bc0072e9503ce00395a481d7001c3d440e7800e2942070c00717f5036e0038a9681a3001c53140cb800e28aa05ac007155102c60038a3e815b001c55540ab800e284a04ec00717b5022e00384a4810f0d5c26c84d709a2021c04583c704261e1c006826b08b6085c312809b84a60072045c4d709b210d426c808b010e134426b80650f0e116c25c8965021e0444073408b89b2135c784808b135a001c10b8f0909ae27ec26c8623177d022e0038f09042e27ec045850f229a461420190f4811719ac1b0914b21e6257478f408789b2030203dc0830ac60ef2035c20f01c1012e084802a80832df40c0401b802e020c00d402b858205ea00dc91b002e0d2c11a801b000e007409c947b000e019c64a904c8037005c11a86bb0d660074015897500f6094200bc00701160274025804d0036005c48d815300821aec3598119016202ac6de87390e7e02b459a95e5077e026c39b806b026e021a056c0410116006c026804b023202c40558dbd0e7e1ce400b81428157022c04e87150ab6516c052c087046d0106045804b009a001c27095dd0081026e1fb8b350c19022e0968284810f001c0d680dc80df0fec065406b84f218b46dc4067800e128202cc9c7000e277c12e89d080af0a3c6554053945e28a44e580eb143500b61a78152800f001c01a8791000e014c00e802d0a69014e01680071aba175a016c64300ce51ac029879100b2001c18085d7104e00b404180570bea130c2e08c9880af014c3c880070bae020c1de815b049900b603380530f22001c41385d7005a016427286a900d6020c02b84ef00aa011c105961f00de1b6c0ac92b080df13bc00386610a8e01bc655871303a247da035c6a90bea130ca7280d080cf0d5c029402d80a60d5c02980070f22190c2eb806702b60134016828480cf190c3c8800729ea175c0338059000e002caf7880d003a1d84a7f82351eb1019e3298643001d014e003801d0ca651b4029808702b601ac00380670015021e329946d030101ee0c4819700ba14a2033c119101a012c07485f30a3d014e04e80f6806f021c143400986ae086a003c0090436001c041882b0252001a004c00702b6030410d8009006e19ec22d80070436020c00f8053069a001c32182cb00b212f2029c0072b66016433d8643175a00dc22d821703a657842b49505096a369a01bc643175a0612003c07b006e014c120800703e6198411c801f00ce05043208c8104be160a033c0532a5e01ec033818480f7086c029952d0ca65d3c03d808b1c2603bc0d4808f872a2b8a045c0532a5a5d3c0048e1280cf030433d80070282116c00580a5003d014e0298063964e0302029c09f00a6190c3fc9549059605040b1823f0472190403185392a320d44a72819480c7014c048867b07e2578444d8217039a086c16b81410472190411f83290c86)) (q (ReplayFast.packedGroup 6 0xa5c7e8801509661a9431e404b800e0f047194043800e1ca2020c007021900f60038efd052a3d3201bc0072d8900a600396b8804b001c0578efe8047001c02a82a7051e3bba010c0071dee0a547a3401b878e084c012808a8023001c1548056800f008c0088007041e0dd42f689b10041001e0118011000e006c026801d2aa600ac15882ef035e5644571401b847e00a411f801106d20dac19f8137015100460118011006e001c2ee801b006a36a201bc007005a008c01b8073030e08dc07781250986037201bc0230022020c107846d0036033a008c23f000e00440c784d32a3238ba008c0230022007411c81090452046403e959080230044014c0c90472042470295910b7e0b0c08880ef011a093a008c02d0046001c1c3801d006a012c08480372b06209c784874b01f2019c4598010804700f410d8217005a017402180731b5a008c01480070582353c11b83a1063a5d040f88581008238d2039c1b900e5010e11b8043022204ca039c00707be145c02a804709de01dc1cc82ad0fa6002c2d583f1251d017611f803d800e086c10b805d00e6020c01e40738d3a0b040b38dad0df216040118c8720010176003821b042e0b04b42804f0192045402e403d8436085c06a82c102121a74048823904921c3c123868d05fe06c40b584de806f001ca06830100e600f426f40178146025a003c007005a00dc00b8087013e0b44153835e813f027c01b8017010e1a5401680cd000e08dc1d0827f026e27ac00c832b01b9027e00b80cd000e3acc1d08d4e802f00b4003801705a20aa474a4017800e00b401b80f5022603bc38380cd047e08dc113801700560cccbaa809e82270f7c1688047185a03de33582a481eb033400381f31d66085c0ee80f52b2208c42b740f5805a03d407b4037805a033400387b7046e089c104803681ef00b44d68986819b033400e409f813e0aa44a789ad01ed027e02a8a19135a027a07bcf8d04e6467a066c0cd042e2b6c06040f587be03d46ad409f84e6463a003c11301ee001c04f9685019203c408ac93503e9044e003809f2b220c4407b947b271616c42df80c9043603c479f8215018101769c585b92d0a07c402e81f481ef033404f80830121033610d801c813f001c07780cd013e001c046c2c105860324162808701e2377479f89350222505c3b3808d04ce055204fc09f000e00b406480f1019a505ca5f8ddd00320dec32e82810112126407c8067040234445d440cd813e0072003c0f7031e1a5408c8007019a0c141878f09095604549ed81b10041033601a800781ee046434a821701aa36b416089c50052008c066831119e20c1468094f50dd210641288007166a002a07bc15f04721b042704039806a00e2079c0990271038e00a801e81a70ab43a740cb853a32ca056c0cb13f102ae05582a716b102ae07184ee80db07cc0bf8139010259a409d403faaa6009a000c12b004e06bc00e821f05f60dcca0b8a3d282e00b40d7837305f6087c0008003816a02c4056859d01cd00062b9821f05f606bc1b9806d282e00b41b681210c8e000401f848901e606bc1b9821f282e0db4000854b29f61dfc016812105f61a940698003149100fe0d2803f14a6293451882dd24e101b6a0b802d06da00044f089cd0b3a273a013c027025e281a013c06d005a02ac1b280f71236044c0ad80270305044e0a88a1481ef054408980f680db05442b1806d025a044c5c8406d81de06a42b18151003a1c9403689951c9e2e1207bc36501ed04be10f8113003a5474508412baa3a0072092c4d905d9044e036801d142e044c1a58b108227285401680ab140e0b9c08989c91386282a091c33705ce141436189290ce654e2089c06d025a285a036c11300da282a089c1a5034e044a036ca15005a02ac25888b9106e122431a946300da044e4e48573140d040e16f84fe81f7090471d4011a2d64d142c582ad0021035e9b68bd9262d01de03b80548197246c4ff81a3013224944fa8135025e27da05cc3df1a11006601a8018815f0a547a74019827200644f6817f017202bc06580d713da1f0409683f10032019c00f801d00b2040c7648a5d0a92156c28289a0819702bc00f80b901a227b430280cb003a006c08196c714b9032e06b801913da019c3e040b9819602e42eb89d0817303443dd80d113da181406b854b2a5622d401682e9067a02e206bc1630197006453040af94ca295c00c8a610a1202bc4f6802d05d2032c52f80d713a25bf46f1801d14ce05d452240d794ca00b417480d714ad032e4f682e90032295c06580d780fe05ea065c9ed05d2034400c8a6109160204b3496ad14ba1afca8a4019806a032c00c80248197209c08c4019803e032c48d801901a227b409c81810c0a296c2908a5e8033032c00e849300320952065c0d10362158c48d89ed0aaa1f74bc98a6508ee124c30280d729ca19041cf8329019600b206bc9ed0c0a11dc01684c301970ba428087ba817b0c849b240998dba0672034c3e707de388202fd6312d460fbc3e44053878204aa01fc7df005b00fc01697b10a725e1c48d8563097a272caab81b1143a067c0658a2f0f061f745138a210e160494a75863501f6288c5c7813d01b2124c0898b60807f00b448d8a2f007e158c4e5854d144100fe029803f05de017a029c06913ce032c7058a2d00d2279c0658605005a) (q (ReplayFast.packedGroup 6 0x8e4042802507ee003c02180a3008203c401340418bf20b6436984e509ea17f2012c02d006608e410b823f008211dc17983f100c20d1c02884cf01e20684a42802700a602ac02b8265004901460198217047e0bcc23b804107e201841a38085047253d4a35805080c308e404080eb01461934117835100d202e403b80a700c20e4c08140518726057407d96612e5202da020c217123606c4249804101060ef40a685b28083085c11f8239014619341a882b3075e0c5c0fa808f07ed00ce0368051005a0c0411c823f02720074026804100360a9478482c1006601cc164810500623b0c04b8ba32d4610fc08e405180a201b604180a480a308fc194823908ee00b404d83010202031402880f1010e04442ef85eb003a01b4021949d020e36e2028c23f065208e41808051003a01b402086d906fd031623b8301202201b600c813900da22cc3d9406d8ea604ec0bf806d0dc2049a04dc09b06ae209a04dc91b003a028a01bcb3529b6026a013c037004d030e1d080268183045401340018482000205fc1ad004d02f60cc8026817309040cb40938126009a002c00503910076120801c816f039401340138482004a03ac24100e902ce0768026815f0e0c01340ab84820642053c2410319028e709802681430014262409f8562009a04bc0050845025600283d281231d84013408d800a0e2a03ec0051bb101de120900080e725940134071800a25aa037c935004d01a6120831880cf00146404063933e009a02ec0b3004d016eac1802680af09040a040538482045a027c0052d49013600296888097094c0134049800a44a2023c247004d010e1158026808308a4013403d800a461201dc005225500a60028f0c804b001488c4023800a44ca010c00522ed006e1138026802f001489f401585020062008c00503760aac05c83ef0a2d001e00280071da610fc7904007800a001c21f9185000a45ec88f830b20bd001e0028fcf1fe23f8c7f6963d1fd100160088005000e03bc663801727fa03c41428235002a0072003c0050022083c152802d000e008200bc0170022046411c84d90036002c1fb83fb2c4e135c3c34017800a004410782a5005a001c025866b00a5005600280070335004600f8005002e151c152802d006a00740038015010e00445de80830e8a134c11c84c928d621e47098051018208a44bd836902ee06fa00ac005002e00d44fe802d003a0b5c00380d300460d5c077823f0472089c00a8d6105de3d7a011c005002e0a9401680071635005e01680070406081400b808713390086065866b0141005e10182050051004601280210cd6004200ac2a5006a27f43c4802d00320d4402c89eb123605244fc85390a7e048ca5289f7137a27d2007c2410a65001610d802d000a003c008c00711ca011c0438010801f020c00b800f010e001401681f30e0e39440e387f31086001c011899d007a00540be9413088a411a00ac00724060a5c975400f802e020c016800503e6001c10b80291faa0054007877d09d626e406f83c7008209ac6e64017810600b40028017010e00ec01ec007063500ee00b808709aa00b400280070d4e00b401d8297092e411a01dc00701c63fe2011c0070ee9005e041802d000a00542ea800700525b3437580b7003d005600396c2801f001c72a400585f207cc00a800f047e0d5c016800701560014011400f802e0d5c0168015000e005c0f9802500420d04266804d042e08dc0078f3928d625ea012c28f0521008600391f7054e4212007c02d004619243f687b1000e2e2c1f7803b068217743358613018e1b74392800f0d7a09bc2358ea5270a0ef200bc23f002b020c00a801701e2030410b8037164d005604181f3002e01242c187f3108600b400a804302de009200ac217002e07cc016800700d203042fc8065001601bc02880150472018c115824704523ce40108295007a16f40b082890d3e12a201ec051000e1e1c9f4841d02ca05e2010c00700d20d6400f40178106005c267804f010e085c2e7802d03e6001c0108297007a062c2dd8fcd1f7216a433580c30fd61fbc3f68239006e202c46b87b103963ea471d830304ee0ad4b168709195e1dea01ec0170b9e00b4010829717b2133c0278087042e07cc11c803700ae135401e40578b9e2c9c06b403d8c921fb43d887ef11ae173c335803d07de002c04a85a10c7616445cf82cf07e240744dc92f6807b40fc98680bd03fe016c1674021805a005c043803d009e085c01b8020807b001c655818b1b423d5434b8d8a806f08e41238f3902220312010c017099e19243f987c3000e085c02e8066802f020c0f9802d002a177410b8239002e092411380e50d1e134ca8c8104802f07cc9b985830fda1ec43f788d70fd6202c10e802d002a133410b85cf002e0a5402b8037004a3b4401e866b03961a2c0618ef91c760c0c13b82b52c5a35e4010405783e64dcc2c187ed0f6200b400a84cd042e173c5ec8071164e134c2e78bd91fae42ec05f866b012a111c02b4071878e0fbc55990b4802f009c1ad81f326e6160c3f788d70fe61f3410b81cd005a001c0388037004a3b5434b8da3002e587430c861b048a1b9c36f816880e3133410b800700ba07cc9b985830fe61f0c033c1f300e101761e383db07de2acc90540578b421de200ac08326e6160c3f788d7000e034c5d180a70cd6) (ReplayFast.packedGroup 5 0xa00240d78003003a0004005800d010e535402e8093000d003600481af00060074000800b06ea50a402e80068013000c00c800d04ba05440008f09027200b400a800900160014024830100fe0b240c48193124a036ca3884cd0119003600182a5003204e43c68151005a00540048001001600f4024866f00fe062402c9645015a5cba004c0010016000c04c815103ee0074079803f01c200e47848211005a083c01582ef0052099404e40058002002c0028009047e0d5c00280110059001600080030026023400284cf1cc23c24152801d009a0034007401380120004001801d00260014a7a943701221b04007401380be00b2004c1510041000e009823f0012000a009c013000200140054013842e0004005800301e2000410d808d099e3b6c0488235004d003e000805b0c4a012a001c001001600b4007821b002e000c10b95ef012a3cec1e280108007005c000802d001e013400581510472004c2668217012a074c2fc90051db64f0c617801b017e000a009c21b001e00b4000800b042e025479d81d300ca004a007c0010436003c00b807b0115005e000808d0015003e10d8001005a002c11c800f042e001403281d30026017c2ee84cd1db6010c172401384720b04084801304fe1a64017400f800208e4005880d003e589c033400781160252000c00701de003c10f80170436005c003800f035e331ca0b811b01fe03c41b8800101790086050806a802f003c17c800f2bba001c08781af05de03c407480171e120a94000803f013e01bc0608063015e04fc3b3810b0a8218bc0274017800e03a400795dd021e06bc17780f1005a03640a7939103ea0fdc1fc811f0836135423b823f062e389c194801702e62ac459c86231265005e1418aca800f001c08c401384fa004c00d4007800e003c17782f9035e1004a7a8079006d001e0078007010602ea003c395072600b4007823f06d60da419f8d5d1ac20bbc17c82fd080202a400384cd09a638d413782e5292607bc0b881951e1218bc0104007803e5a8c5d1963100e2001c1368ec307e23ada007c00f002e086c01a4017808a003e00782d7005a086c00a400f802e003c01182f3042e04b407781a908024f6c7278e1d01fa08e42e180750165008e00b85d7001d005e044803b00923a8c10d80f6801f00b4019800f05e6085c1fd83f9075e013409481cd047e08e405183290036246c04080b101a202d4073847b1381003e01982f3042e00b401280410f6e0ef4a5e8031046e085c1de800f008e030c1fb9627197a02fc6a784c311ca01f400b805504d2008a020c083004b00cc1798217047e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33200 : (runProg 6 (evenMask 217) (s33200,get4 s33200 0) p33200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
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
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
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
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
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
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h24 h68 h72 h76 h82 h86 h88 h90 h102 h106 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33200 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R Z6987 u108 108),(R u1 Z3 1)⟩,⟨(R u24 Z981 24),(R (R (R Z4799 u8 8) u72 72) u90 90),(R Z7592 u108 108),(R u24 Z981 24)⟩,⟨Z1880,Z5714,Z1880,Z1880⟩,⟨Z2658,(R Z6524 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z221 65),Z3703,Z7103,(R u65 Z221 65)⟩,⟨(R Z1285 u90 90),(R (R (R Z4873 u8 8) u72 72) u102 102),(R Z7692 u108 108),(R Z1285 u90 90)⟩,⟨Z2036,Z5834,Z2036,Z2036⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6643 u116 116),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3864,(R Z7196 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1442 u90 90),(R Z5163 u102 102),Z7781,(R Z1442 u90 90)⟩,⟨Z2241,Z6080,Z2241,Z2241⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6744 u68 68),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z737 15),Z4464,(R (R Z7288 u82 82) u118 118),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5310,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2466,(R Z6218 u82 82),Z2466,Z2466⟩,⟨(R u63 Z3265 63),(R Z6840 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7011 u108 108),(R u65 Z24 65)⟩,⟨(R Z1045 u22 22),(R (R (R (R Z4817 u8 8) u72 72) u90 90) u102 102),Z7612,(R Z1045 u22 22)⟩,⟨Z1925,Z5750,Z1925,Z1925⟩,⟨(R u49 Z2719 49),Z6556,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3742,(R Z7126 u118 118),Z300⟩,⟨Z1302,(R (R Z4897 u8 8) u72 72),(R Z7716 u118 118),Z1302⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5959 u68 68),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2961,(R Z6675 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z3978 u8 8) u72 72),(R Z7226 u82 82),(R u15 Z620 15)⟩,⟨Z1495,Z5218,Z7802,Z1495⟩,⟨Z2319,Z6119,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z758,Z4588,Z7366,Z758⟩,⟨Z1773,(R Z5529 u90 90),Z1773,Z1773⟩,⟨(R u49 Z2514 49),Z6252,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3297 127),(R (R Z6858 u68 68) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R Z7031 u116 116),(R u1 Z41 1)⟩,⟨Z1129,(R (R Z4836 u8 8) u72 72),(R Z7631 u116 116),Z1129⟩,⟨Z1941,Z5778,Z1941,Z1941⟩,⟨(R Z2779 u22 22),Z6587,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z424 1),Z3771,(R Z7149 u116 116),(R u1 Z424 1)⟩,⟨Z1369,Z5072,(R Z7738 u116 116),Z1369⟩,⟨Z2125,(R Z5996 u68 68),Z2125,Z2125⟩,⟨(R u63 Z3023 63),(R (R Z6703 u116 116) u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z671,(R (R Z4012 u8 8) u72 72),(R Z7247 u82 82),Z671⟩,⟨Z1529,(R Z5249 u102 102),(R (R Z7824 u108 108) u116 116),Z1529⟩,⟨Z2356,(R Z6158 u116 116),Z2356,Z2356⟩,⟨Z3216,(R (R Z6791 u68 68) u118 118),Z3216,Z3216⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4716,(R Z7421 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1814,(R Z5577 u90 90),Z1814,Z1814⟩,⟨(R u113 Z2537 113),Z6311,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R (R Z6877 u68 68) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,(R Z7052 u82 82),(R u65 Z128 65)⟩,⟨(R u24 (R (R Z1205 u8 8) u22 22) 24),(R (R Z4855 u8 8) u72 72),Z7667,(R u24 (R (R Z1205 u8 8) u22 22) 24)⟩,⟨Z2009,(R Z5807 u102 102),Z2009,Z2009⟩,⟨Z2859,(R Z6612 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z3829,(R Z7171 u116 116),(R (R Z483 u12 12) u42 42)⟩,⟨Z1401,(R Z5139 u102 102),(R (R Z7761 u108 108) u118 118),Z1401⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6020 u68 68) u116 116),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3085,(R Z6727 u68 68),Z3085,Z3085⟩⟩,⟨⟨Z713,Z4147,(R Z7268 u82 82),Z713⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5276,(R (R (R Z7846 u108 108) u116 116) u118 118),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u106 Z2386 106),(R Z6194 u82 82),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3247 63),(R (R Z6824 u68 68) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z951,(R (R Z4766 u8 8) u72 72),(R (R Z7486 u116 116) u118 118),Z951⟩,⟨Z1831,(R Z5654 u102 102),Z1831,Z1831⟩,⟨Z2594,(R Z6440 u116 116),Z2594,Z2594⟩,⟨Z3454,Z6900,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3547,Z6993,(R u1 Z7 1)⟩,⟨Z985,(R (R Z4803 u8 8) u72 72),Z7599,Z985⟩,⟨Z1894,(R Z5720 u102 102),Z1894,Z1894⟩,⟨Z2667,Z6536,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z232 65),Z3719,Z7107,(R u65 Z232 65)⟩,⟨Z1290,(R (R Z4878 u8 8) u72 72),Z7696,Z1290⟩,⟨Z2044,Z5858,Z2044,Z2044⟩,⟨(R u49 Z2927 49),(R Z6655 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3874,(R Z7201 u82 82),(R u79 Z555 79)⟩,⟨Z1468,Z5169,(R (R Z7788 u108 108) u116 116),Z1468⟩,⟨Z2259,Z6088,Z2259,Z2259⟩,⟨(R u63 Z3126 63),(R (R Z6748 u68 68) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4515,(R (R Z7292 u82 82) u118 118),(R u79 Z744 79)⟩,⟨(R Z1733 u42 42),(R Z5445 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2478,(R (R Z6223 u82 82) u116 116),Z2478,Z2478⟩,⟨(R u63 Z3269 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7017 u108 108),(R u65 Z28 65)⟩,⟨(R u86 Z1052 86),(R (R (R Z4822 u8 8) u72 72) u90 90),Z7617,(R u86 Z1052 86)⟩,⟨Z1929,(R Z5755 u102 102),Z1929,Z1929⟩,⟨(R u113 Z2744 113),(R Z6562 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3749,Z7130,(R u15 Z320 15)⟩,⟨Z1306,(R (R Z4901 u8 8) u72 72),(R (R Z7724 u108 108) u116 116),Z1306⟩,⟨Z2096,(R (R Z5964 u68 68) u82 82),Z2096,Z2096⟩,⟨(R Z2989 u42 42),(R (R Z6680 u108 108) u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z3990 u8 8) u72 72),(R (R Z7235 u82 82) u116 116),(R u15 Z632 15)⟩,⟨Z1500,(R Z5225 u90 90),(R (R Z7809 u108 108) u116 116),Z1500⟩,⟨Z2330,Z6132,Z2330,Z2330⟩,⟨Z3195,(R Z6769 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4608 u102 102),(R Z7380 u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1787,(R Z5538 u90 90),Z1787,Z1787⟩,⟨(R u49 Z2519 49),Z6260,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3316,(R Z6862 u68 68),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R Z7037 u82 82),(R u1 Z45 1)⟩,⟨Z1168,(R (R (R Z4840 u8 8) u72 72) u102 102),Z7643,Z1168⟩,⟨Z1948,Z5785,Z1948,Z1948⟩,⟨(R u63 Z2824 63),(R Z6592 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3794,Z7154,(R u65 Z440 65)⟩,⟨Z1376,(R Z5105 u90 90),(R Z7743 u108 108),Z1376⟩,⟨(R u106 Z2168 106),(R Z6003 u68 68),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3036 63),(R Z6708 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z690,(R (R Z4026 u8 8) u72 72),(R Z7253 u82 82),Z690⟩,⟨(R u86 Z1540 86),Z5258,(R Z7828 u118 118),(R u86 Z1540 86)⟩,⟨Z2363,(R Z6164 u118 118),Z2363,Z2363⟩,⟨(R Z3225 u118 118),(R Z6810 u68 68),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z888,(R (R Z4753 u8 8) u72 72),(R Z7450 u116 116),Z888⟩,⟨Z1819,(R Z5599 u102 102),Z1819,Z1819⟩,⟨(R u49 Z2542 49),Z6336,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3375,(R (R (R Z6881 u68 68) u116 116) u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3684,Z7073,(R (R Z162 u8 8) u12 12)⟩,⟨Z1239,(R (R (R Z4859 u8 8) u72 72) u102 102),Z7672,Z1239⟩,⟨Z2019,(R Z5811 u102 102),Z2019,Z2019⟩,⟨Z2871,(R Z6619 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3841,(R Z7178 u82 82),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1409,(R Z5148 u102 102),(R (R Z7766 u116 116) u118 118),Z1409⟩,⟨Z2191,(R Z6027 u68 68),Z2191,Z2191⟩,⟨Z3091,(R (R Z6731 u68 68) u82 82),Z3091,Z3091⟩⟩,⟨⟨Z717,Z4184,(R Z7272 u82 82),Z717⟩,⟨Z1644,(R Z5284 u102 102),(R Z7850 u116 116),Z1644⟩,⟨(R Z2398 u102 102),(R Z6199 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3251 127),(R Z6828 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z964,(R (R Z4771 u8 8) u72 72),(R Z7575 u116 116),Z964⟩,⟨Z1835,Z5668,Z1835,Z1835⟩,⟨(R u49 Z2607 49),Z6448,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3467,(R (R Z6912 u82 82) u108 108),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3564,Z6997,(R u1 Z12 1)⟩,⟨(R u24 Z989 24),(R (R Z4809 u8 8) u72 72),Z7604,(R u24 Z989 24)⟩,⟨Z1912,(R Z5724 u102 102),Z1912,Z1912⟩,⟨Z2671,Z6542,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z239 65),Z3726,Z7118,(R u65 Z239 65)⟩,⟨Z1294,(R (R Z4882 u8 8) u72 72),(R Z7707 u108 108),Z1294⟩,⟨(R Z2055 u8 8),Z5866,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u113 Z2943 113),(R Z6662 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z603 76),Z3878,(R Z7218 u82 82),(R u76 Z603 76)⟩,⟨Z1478,Z5179,Z7793,Z1478⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6096 u118 118),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3151 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4556 u102 102),Z7346,(R u79 Z748 79)⟩,⟨(R Z1737 u42 42),Z5505,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2501 u108 108),(R (R Z6228 u82 82) u118 118),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3273 63),(R Z6849 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,Z7021,(R u65 Z32 65)⟩,⟨Z1063,(R (R Z4826 u8 8) u72 72),Z7622,Z1063⟩,⟨Z1933,(R Z5759 u102 102),Z1933,Z1933⟩,⟨Z2761,Z6567,Z2761,Z2761⟩⟩,⟨⟨(R u79 Z344 79),Z3760,(R Z7135 u118 118),(R u79 Z344 79)⟩,⟨Z1310,Z5060,Z7729,Z1310⟩,⟨(R Z2108 u42 42),(R Z5978 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z2994 106),(R Z6687 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z3995 u8 8) u72 72) u90 90),(R Z7239 u82 82),(R u79 Z647 79)⟩,⟨Z1506,(R Z5234 u90 90),(R Z7813 u118 118),Z1506⟩,⟨Z2343,Z6143,Z2343,Z2343⟩,⟨Z3200,(R (R Z6777 u68 68) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4678,(R (R Z7390 u108 108) u118 118),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1796,(R Z5547 u90 90),Z1796,Z1796⟩,⟨(R u113 Z2527 113),Z6280,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R (R Z6867 u68 68) u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3661,(R Z7042 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1179 u88 88),(R (R Z4846 u8 8) u72 72),Z7648,(R Z1179 u88 88)⟩,⟨Z1989,(R Z5791 u102 102),Z1989,Z1989⟩,⟨(R u127 Z2840 127),Z6598,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3800,(R Z7163 u108 108),(R u65 Z449 65)⟩,⟨Z1390,(R Z5114 u90 90),(R Z7749 u108 108),Z1390⟩,⟨(R u106 Z2172 106),(R (R Z6010 u68 68) u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3050 127),(R Z6713 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z697,(R (R Z4034 u8 8) u72 72),(R Z7257 u82 82),Z697⟩,⟨(R Z1549 u90 90),Z5265,(R Z7832 u118 118),(R Z1549 u90 90)⟩,⟨(R Z2370 u42 42),(R Z6172 u82 82),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3232 63),(R Z6814 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z927,(R (R Z4757 u8 8) u72 72),Z7473,Z927⟩,⟨Z1823,Z5615,Z1823,Z1823⟩,⟨(R u49 Z2546 49),Z6411,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,Z6888,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3690,(R Z7080 u118 118),(R (R Z166 u8 8) u12 12)⟩,⟨Z1254,(R (R Z4864 u8 8) u72 72),(R Z7683 u118 118),Z1254⟩,⟨Z2027,(R Z5816 u102 102),Z2027,Z2027⟩,⟨(R u24 Z2877 24),(R Z6624 u118 118),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3848,(R Z7184 u82 82),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1427,Z5153,(R Z7771 u108 108),Z1427⟩,⟨Z2212,Z6062,Z2212,Z2212⟩,⟨Z3095,(R Z6736 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z726 15),Z4364,(R (R Z7276 u82 82) u118 118),(R u15 Z726 15)⟩,⟨Z1655,Z5299,Z1655,Z1655⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6832 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z969,(R (R (R Z4775 u8 8) u72 72) u102 102),Z7581,Z969⟩,⟨Z1845,(R Z5675 u102 102),Z1845,Z1845⟩,⟨(R u113 Z2632 113),Z6494,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,(R Z6916 u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z7006 u116 116),(R u65 Z20 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z4813 u8 8) u72 72) u90 90),Z7608,(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨(R Z1919 u102 102),Z5743,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2701 49),(R Z6551 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3732,Z7122,(R Z272 u22 22)⟩,⟨Z1298,(R (R Z4892 u8 8) u72 72),Z7711,Z1298⟩,⟨Z2073,(R Z5947 u118 118),Z2073,Z2073⟩,⟨(R u113 Z2953 113),(R Z6668 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z3882,(R (R Z7222 u82 82) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1482,Z5187,(R Z7798 u108 108),Z1482⟩,⟨Z2303,(R Z6103 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3162 127),(R (R Z6757 u68 68) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4574,(R Z7357 u108 108),(R u79 Z752 79)⟩,⟨(R Z1761 u102 102),(R Z5520 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2505 u108 108),Z6242,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3293 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R Z7027 u108 108),(R u1 Z37 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z4830 u8 8) u72 72),(R Z7627 u116 116),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z1937,Z5766,Z1937,Z1937⟩,⟨(R Z2775 u22 22),Z6579,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z408 1),Z3764,(R Z7142 u116 116),(R u1 Z408 1)⟩,⟨Z1356,(R Z5064 u102 102),Z7733,Z1356⟩,⟨(R u106 Z2113 106),(R Z5991 u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3005 106),(R Z6695 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4002 u8 8) u72 72),(R (R Z7243 u82 82) u108 108),(R u79 Z658 79)⟩,⟨Z1513,Z5243,(R Z7818 u108 108),Z1513⟩,⟨Z2348,(R Z6152 u108 108),Z2348,Z2348⟩,⟨Z3209,(R Z6784 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4696,(R (R Z7395 u116 116) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1800,(R (R Z5554 u90 90) u102 102),Z1800,Z1800⟩,⟨(R u113 Z2531 113),(R Z6288 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R Z6873 u68 68),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R Z7046 u82 82),(R u1 Z104 1)⟩,⟨(R u24 Z1189 24),(R (R (R Z4850 u8 8) u72 72) u102 102),(R Z7655 u108 108),(R u24 Z1189 24)⟩,⟨Z2002,(R Z5803 u102 102),Z2002,Z2002⟩,⟨(R u127 Z2849 127),Z6604,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z459,Z3814,(R Z7167 u116 116),Z459⟩,⟨Z1395,(R Z5129 u102 102),(R Z7756 u116 116),Z1395⟩,⟨(R u106 Z2182 106),(R Z6015 u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3063 127),(R Z6720 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z708,(R (R Z4044 u8 8) u72 72),(R (R Z7263 u82 82) u118 118),Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5271,(R Z7841 u116 116),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2378,(R Z6182 u82 82),Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R Z6818 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z940,(R (R Z4762 u8 8) u72 72),(R (R Z7481 u108 108) u118 118),Z940⟩,⟨Z1827,Z5641,Z1827,Z1827⟩,⟨(R u49 Z2550 49),Z6423,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,Z6893,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3696,Z7099,(R u1 Z201 1)⟩,⟨Z1273,(R (R (R Z4868 u8 8) u72 72) u102 102),Z7688,Z1273⟩,⟨Z2031,Z5828,Z2031,Z2031⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6635 u108 108),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z530 15),Z3860,(R Z7189 u82 82),(R u15 Z530 15)⟩,⟨(R u76 Z1437 76),(R Z5159 u102 102),Z7776,(R u76 Z1437 76)⟩,⟨(R Z2236 u108 108),Z6068,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3110,(R Z6740 u68 68),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z731 15),(R Z4420 u90 90),(R (R (R Z7284 u82 82) u108 108) u116 116),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5306,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z6836 u68 68) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z974,(R (R Z4780 u8 8) u72 72),Z7587,Z974⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),Z5696,(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2636 113),Z6507,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,(R Z6968 u116 116),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R Z6989 u116 116),(R u1 Z4 1)⟩,⟨(R u24 Z982 24),(R (R Z4800 u8 8) u72 72),(R Z7594 u116 116),(R u24 Z982 24)⟩,⟨Z1885,Z5715,Z1885,Z1885⟩,⟨Z2664,Z6532,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z225 65),Z3704,(R Z7104 u116 116),(R u65 Z225 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z4874 u8 8) u72 72) u102 102),Z7693,(R Z1286 u90 90)⟩,⟨Z2038,Z5853,Z2038,Z2038⟩,⟨Z2912,(R Z6647 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3866,(R (R Z7197 u82 82) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1447,(R Z5164 u102 102),(R Z7782 u108 108),Z1447⟩,⟨Z2247,(R Z6083 u108 108),Z2247,Z2247⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z6745 u68 68) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z741 15),Z4468,(R Z7289 u82 82),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5420 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2467,(R Z6219 u82 82),Z2467,Z2467⟩,⟨(R u63 Z3266 63),(R Z6841 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3591,Z7012,(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R (R (R Z4818 u8 8) u72 72) u90 90),(R Z7613 u108 108),(R Z1046 u22 22)⟩,⟨Z1926,Z5751,Z1926,Z1926⟩,⟨(R u113 Z2738 113),(R Z6558 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3745,Z7127,(R u15 Z314 15)⟩,⟨Z1303,(R (R Z4898 u8 8) u72 72),Z7717,Z1303⟩,⟨(R Z2081 u72 72),(R Z5960 u68 68),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z2965,(R Z6676 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z3980 u8 8) u72 72),(R Z7227 u82 82),(R u15 Z621 15)⟩,⟨Z1496,(R Z5222 u90 90),(R Z7805 u116 116),Z1496⟩,⟨Z2326,Z6120,Z2326,Z2326⟩,⟨Z3175,(R (R Z6763 u68 68) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z761 15),(R Z4592 u102 102),(R Z7372 u108 108),(R u15 Z761 15)⟩,⟨Z1784,(R Z5531 u90 90),Z1784,Z1784⟩,⟨(R u49 Z2515 49),Z6254,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),(R Z6859 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R Z7032 u118 118),(R u1 Z42 1)⟩,⟨(R u24 Z1130 24),(R (R Z4837 u8 8) u72 72),(R Z7632 u118 118),(R u24 Z1130 24)⟩,⟨Z1942,Z5779,Z1942,Z1942⟩,⟨Z2806,Z6588,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z426 1),Z3773,(R Z7150 u118 118),(R u1 Z426 1)⟩,⟨Z1370,(R Z5088 u90 90),(R Z7739 u118 118),Z1370⟩,⟨Z2128,(R Z5998 u68 68),Z2128,Z2128⟩,⟨(R u63 Z3024 63),(R (R Z6704 u116 116) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z682,(R (R (R Z4016 u8 8) u72 72) u102 102),(R Z7249 u82 82),Z682⟩,⟨Z1530,Z5252,(R (R Z7825 u108 108) u118 118),Z1530⟩,⟨Z2357,(R Z6159 u116 116),Z2357,Z2357⟩,⟨Z3219,(R Z6792 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R Z885 u22 22),Z4720,Z7437,(R Z885 u22 22)⟩,⟨Z1815,(R Z5583 u90 90),Z1815,Z1815⟩,⟨(R u113 Z2538 113),Z6314,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R (R Z6878 u68 68) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R Z7063 u108 108),(R u65 Z129 65)⟩,⟨Z1235,(R (R Z4856 u8 8) u72 72),(R Z7668 u108 108),Z1235⟩,⟨Z2010,(R Z5808 u102 102),Z2010,Z2010⟩,⟨Z2860,Z6615,Z2860,Z2860⟩⟩,⟨⟨(R Z484 u42 42),Z3830,(R Z7172 u118 118),(R Z484 u42 42)⟩,⟨Z1403,Z5144,(R Z7762 u108 108),Z1403⟩,⟨(R u106 Z2187 106),(R (R Z6022 u68 68) u118 118),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3086,(R (R Z6728 u68 68) u116 116),Z3086,Z3086⟩⟩,⟨⟨Z714,Z4152,(R (R Z7269 u82 82) u116 116),Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5277 u102 102),(R (R Z7847 u108 108) u116 116),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u106 Z2387 106),(R Z6195 u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3248 127),(R Z6825 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z960,(R (R Z4767 u8 8) u72 72),(R Z7488 u118 118),Z960⟩,⟨Z1832,Z5660,Z1832,Z1832⟩,⟨(R u49 Z2595 49),(R Z6444 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3456,(R Z6904 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3553,Z6994,(R u1 Z8 1)⟩,⟨Z986,(R (R (R Z4804 u8 8) u72 72) u102 102),(R Z7600 u108 108),Z986⟩,⟨Z1896,(R Z5721 u102 102),Z1896,Z1896⟩,⟨Z2668,Z6538,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R Z7115 u116 116),(R u65 Z233 65)⟩,⟨Z1291,(R (R Z4879 u8 8) u72 72),(R Z7700 u108 108),Z1291⟩,⟨Z2047,Z5863,Z2047,Z2047⟩,⟨(R u49 Z2932 49),(R Z6656 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3875,(R Z7215 u82 82),(R u79 Z556 79)⟩,⟨Z1469,Z5170,(R (R Z7789 u108 108) u118 118),Z1469⟩,⟨(R Z2263 u42 42),(R Z6091 u116 116),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3127 63),(R (R Z6749 u68 68) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4516,Z7322,(R u79 Z745 79)⟩,⟨(R Z1734 u42 42),Z5450,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2479,(R (R Z6224 u82 82) u116 116),Z2479,Z2479⟩,⟨(R u63 Z3270 63),(R (R Z6846 u68 68) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,Z7018,(R u65 Z29 65)⟩,⟨(R u86 Z1053 86),(R (R (R Z4823 u8 8) u72 72) u90 90),(R Z7618 u108 108),(R u86 Z1053 86)⟩,⟨Z1930,(R Z5756 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2745 113),(R Z6563 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3756,(R Z7132 u108 108),(R u79 Z340 79)⟩,⟨Z1307,(R (R Z4902 u8 8) u72 72),(R Z7726 u108 108),Z1307⟩,⟨(R Z2104 u42 42),(R Z5966 u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2990 u42 42),(R (R Z6683 u108 108) u118 118),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z3992 u8 8) u72 72),(R (R Z7236 u82 82) u118 118),(R u15 Z634 15)⟩,⟨Z1501,(R (R Z5226 u90 90) u102 102),(R (R Z7810 u108 108) u118 118),Z1501⟩,⟨Z2338,Z6135,Z2338,Z2338⟩,⟨Z3196,(R Z6773 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z787 79),Z4634,(R Z7381 u118 118),(R u79 Z787 79)⟩,⟨Z1788,(R Z5539 u90 90),Z1788,Z1788⟩,⟨(R u49 Z2524 49),(R Z6274 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R (R Z6864 u68 68) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R Z7038 u82 82),(R u65 Z66 65)⟩,⟨Z1171,(R (R Z4841 u8 8) u72 72),Z7644,Z1171⟩,⟨Z1950,Z5786,Z1950,Z1950⟩,⟨(R u63 Z2826 63),(R Z6594 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3795,(R Z7155 u116 116),(R u65 Z441 65)⟩,⟨Z1381,(R (R Z5106 u90 90) u102 102),Z7744,Z1381⟩,⟨(R u106 Z2169 106),(R Z6006 u68 68),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3037 63),(R Z6710 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z692,(R (R Z4028 u8 8) u72 72),(R (R Z7254 u82 82) u116 116),Z692⟩,⟨(R u86 Z1541 86),Z5262,Z7829,(R u86 Z1541 86)⟩,⟨Z2364,Z6167,Z2364,Z2364⟩,⟨(R Z3227 u118 118),(R Z6811 u68 68),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R Z889 u22 22),(R (R (R Z4754 u8 8) u72 72) u90 90),(R Z7465 u116 116),(R Z889 u22 22)⟩,⟨Z1820,Z5605,Z1820,Z1820⟩,⟨(R u49 Z2543 49),(R Z6340 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3376,(R (R Z6882 u68 68) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3686,Z7074,(R (R Z163 u8 8) u12 12)⟩,⟨Z1242,(R (R Z4860 u8 8) u72 72),(R (R Z7679 u108 108) u116 116),Z1242⟩,⟨Z2022,(R Z5812 u102 102),Z2022,Z2022⟩,⟨(R u24 Z2872 24),(R Z6620 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u106 Z492 106),Z3842,(R Z7180 u82 82),(R u106 Z492 106)⟩,⟨Z1412,Z5149,(R Z7767 u116 116),Z1412⟩,⟨Z2193,(R Z6028 u68 68),Z2193,Z2193⟩,⟨Z3092,(R Z6732 u68 68),Z3092,Z3092⟩⟩,⟨⟨Z718,Z4216,(R (R Z7273 u82 82) u108 108),Z718⟩,⟨Z1645,Z5287,(R Z7851 u118 118),Z1645⟩,⟨Z2401,(R Z6200 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z6829 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z965,(R (R Z4772 u8 8) u72 72),(R Z7576 u118 118),Z965⟩,⟨Z1836,Z5670,Z1836,Z1836⟩,⟨(R u49 Z2608 49),Z6455,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3488,(R Z6913 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3566,(R Z6998 u116 116),(R u1 Z15 1)⟩,⟨Z990,(R (R Z4810 u8 8) u72 72),Z7605,Z990⟩,⟨Z1913,Z5728,Z1913,Z1913⟩,⟨Z2672,Z6543,Z2672,Z2672⟩⟩,⟨⟨Z247,Z3727,Z7119,Z247⟩,⟨Z1295,(R (R Z4889 u8 8) u72 72),Z7708,Z1295⟩,⟨Z2061,Z5868,Z2061,Z2061⟩,⟨(R u113 Z2946 113),(R Z6663 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z3879,(R Z7219 u82 82),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1479,Z5181,(R (R Z7794 u116 116) u118 118),Z1479⟩,⟨(R Z2267 u12 12),Z6099,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3152 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4560,(R Z7348 u108 108),(R u79 Z749 79)⟩,⟨(R u106 Z1752 106),(R Z5510 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2502 u108 108),(R Z6230 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3274 63),(R Z6850 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R Z7022 u108 108),(R u65 Z34 65)⟩,⟨Z1075,(R (R Z4827 u8 8) u72 72),(R Z7623 u108 108),Z1075⟩,⟨Z1934,Z5762,Z1934,Z1934⟩,⟨Z2764,Z6568,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z346 79),Z3761,Z7136,(R u79 Z346 79)⟩,⟨Z1311,Z5061,(R (R Z7730 u116 116) u118 118),Z1311⟩,⟨Z2109,(R Z5980 u68 68),Z2109,Z2109⟩,⟨(R u106 Z2997 106),(R Z6688 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z3996 u8 8) u72 72) u90 90),(R Z7240 u82 82),(R u79 Z648 79)⟩,⟨Z1507,Z5236,(R (R Z7815 u116 116) u118 118),Z1507⟩,⟨Z2344,Z6147,Z2344,Z2344⟩,⟨Z3201,(R Z6778 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z794 79),Z4680,(R Z7392 u116 116),(R u79 Z794 79)⟩,⟨Z1797,(R Z5548 u90 90),Z1797,Z1797⟩,⟨(R u113 Z2528 113),(R Z6282 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3324,(R Z6868 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3663,(R Z7043 u82 82),Z88⟩,⟨(R Z1180 u88 88),(R (R Z4847 u8 8) u72 72),(R Z7649 u116 116),(R Z1180 u88 88)⟩,⟨Z1990,(R Z5792 u102 102),Z1990,Z1990⟩,⟨(R u127 Z2841 127),Z6599,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3810,(R (R Z7164 u108 108) u116 116),(R u65 Z450 65)⟩,⟨Z1392,(R Z5118 u102 102),Z7750,Z1392⟩,⟨(R u106 Z2179 106),(R (R Z6011 u68 68) u108 108),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3051 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z702,(R (R Z4036 u8 8) u72 72),(R Z7258 u82 82),Z702⟩,⟨Z1553,Z5266,(R (R Z7834 u108 108) u116 116),Z1553⟩,⟨(R Z2371 u42 42),(R Z6174 u82 82),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3233 63),(R (R Z6815 u68 68) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z936,(R (R Z4758 u8 8) u72 72),(R Z7476 u116 116),Z936⟩,⟨Z1824,(R Z5620 u102 102),Z1824,Z1824⟩,⟨(R u49 Z2547 49),Z6412,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3413,Z6890,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3691,Z7096,(R (R Z167 u8 8) u12 12)⟩,⟨Z1259,(R (R Z4865 u8 8) u72 72),(R (R Z7685 u116 116) u118 118),Z1259⟩,⟨Z2028,Z5823,Z2028,Z2028⟩,⟨(R u24 Z2878 24),Z6627,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z512,Z3854,(R (R Z7185 u82 82) u116 116),Z512⟩,⟨(R u76 Z1428 76),Z5155,(R Z7773 u116 116),(R u76 Z1428 76)⟩,⟨Z2214,Z6063,Z2214,Z2214⟩,⟨Z3096,(R Z6737 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z727 15),(R Z4384 u90 90),(R Z7277 u82 82),(R u15 Z727 15)⟩,⟨(R Z1656 u88 88),Z5301,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6207 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6833 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z970,(R (R Z4776 u8 8) u72 72),(R Z7583 u108 108),Z970⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5676 u102 102),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2633 113),Z6495,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,Z6961,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R Z7007 u118 118),(R u65 Z21 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R Z4814 u8 8) u72 72) u90 90),(R Z7609 u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R Z1920 u102 102),Z5747,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2705 49),(R Z6552 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3735,(R Z7123 u108 108),(R u86 Z281 86)⟩,⟨Z1299,(R (R Z4893 u8 8) u72 72),(R Z7713 u108 108),Z1299⟩,⟨(R Z2077 u102 102),(R Z5954 u68 68),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u113 Z2955 113),Z6670,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z3884,(R Z7223 u82 82),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1490,Z5188,Z7799,Z1490⟩,⟨Z2304,(R Z6104 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3163 127),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4576,Z7358,(R u79 Z753 79)⟩,⟨Z1765,(R Z5521 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2509 49),Z6244,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),(R (R Z6854 u68 68) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R (R Z7028 u108 108) u116 116),(R u1 Z38 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z4832 u8 8) u72 72),(R Z7628 u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z1938,Z5774,Z1938,Z1938⟩,⟨(R Z2776 u22 22),(R Z6582 u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z411 1),Z3765,(R Z7143 u118 118),(R u1 Z411 1)⟩,⟨Z1363,Z5068,Z7734,Z1363⟩,⟨(R u106 Z2115 106),(R Z5992 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3008 106),(R Z6696 u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4004 u8 8) u72 72),(R Z7244 u82 82),(R u79 Z659 79)⟩,⟨Z1516,Z5245,Z7819,Z1516⟩,⟨Z2350,Z6154,Z2350,Z2350⟩,⟨Z3210,(R Z6785 u68 68),Z3210,Z3210⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4704,(R Z7396 u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1808,(R (R Z5555 u90 90) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2532 113),Z6290,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3342,(R (R Z6874 u68 68) u108 108),Z3342,Z3342⟩⟩⟩,⟨⟨⟨Z113,Z3670,(R (R Z7048 u82 82) u108 108),Z113⟩,⟨(R u24 Z1191 24),(R (R Z4851 u8 8) u72 72),(R Z7657 u116 116),(R u24 Z1191 24)⟩,⟨Z2004,(R Z5804 u102 102),Z2004,Z2004⟩,⟨(R u127 Z2850 127),Z6607,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z476,Z3817,(R Z7168 u118 118),Z476⟩,⟨Z1396,Z5135,(R Z7757 u118 118),Z1396⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6016 u68 68),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3068,(R Z6721 u68 68),Z3068,Z3068⟩⟩,⟨⟨Z709,(R (R Z4045 u8 8) u72 72),(R Z7264 u82 82),Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5273,(R (R Z7843 u108 108) u116 116),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u106 Z2380 106),(R Z6184 u82 82),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3239 63),(R Z6819 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z948,(R (R Z4763 u8 8) u72 72),(R Z7483 u116 116),Z948⟩,⟨Z1828,Z5650,Z1828,Z1828⟩,⟨(R u49 Z2551 49),(R Z6430 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,Z6897,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3697,Z7100,(R u1 Z206 1)⟩,⟨Z1274,(R (R (R Z4870 u8 8) u72 72) u102 102),Z7689,Z1274⟩,⟨Z2032,Z5829,Z2032,Z2032⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z6636 u108 108),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z531 15),Z3861,(R Z7193 u82 82),(R u15 Z531 15)⟩,⟨Z1438,(R Z5160 u102 102),(R Z7777 u108 108),Z1438⟩,⟨(R Z2237 u108 108),Z6071,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6741 u68 68),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z732 15),Z4432,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5307,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6214 u82 82) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z6837 u68 68) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z4781 u8 8) u72 72),Z7588,(R u24 Z976 24)⟩,⟨(R (R (R Z1870 u68 68) u108 108) u116 116),Z5705,(R (R (R Z1870 u68 68) u108 108) u116 116),(R (R (R Z1870 u68 68) u108 108) u116 116)⟩,⟨(R Z2645 u116 116),(R Z6515 u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3517,Z6972,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3543,Z6991,(R u1 Z5 1)⟩,⟨(R u24 Z983 24),(R (R Z4801 u8 8) u72 72),(R Z7595 u118 118),(R u24 Z983 24)⟩,⟨Z1892,Z5716,Z1892,Z1892⟩,⟨Z2665,Z6534,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),Z3706,(R Z7105 u118 118),(R u65 Z226 65)⟩,⟨Z1287,(R (R (R Z4875 u8 8) u72 72) u102 102),(R Z7694 u116 116),Z1287⟩,⟨Z2041,Z5855,Z2041,Z2041⟩,⟨(R u49 Z2920 49),(R Z6648 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3868,(R Z7198 u82 82),(R u79 Z550 79)⟩,⟨Z1464,Z5167,(R Z7784 u116 116),Z1464⟩,⟨Z2248,(R Z6084 u108 108),Z2248,Z2248⟩,⟨Z3124,(R (R Z6746 u68 68) u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z742 79),Z4492,(R (R (R Z7290 u82 82) u116 116) u118 118),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5427 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2475,(R Z6220 u82 82),Z2475,Z2475⟩,⟨(R u63 Z3267 63),(R (R Z6843 u68 68) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7013 u116 116),(R u65 Z26 65)⟩,⟨(R Z1048 u22 22),(R (R (R Z4820 u8 8) u72 72) u90 90),Z7614,(R Z1048 u22 22)⟩,⟨Z1927,Z5752,Z1927,Z1927⟩,⟨(R u113 Z2739 113),(R Z6559 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3746,Z7128,(R u15 Z317 15)⟩,⟨Z1304,(R (R Z4899 u8 8) u72 72),(R Z7720 u116 116),Z1304⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5962 u68 68) u82 82),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2978,(R (R Z6678 u108 108) u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z3982 u8 8) u72 72),(R Z7231 u82 82),(R u15 Z622 15)⟩,⟨Z1497,(R Z5223 u90 90),(R Z7806 u118 118),Z1497⟩,⟨Z2327,Z6128,Z2327,Z2327⟩,⟨Z3177,(R Z6767 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z762 15),(R Z4597 u102 102),(R Z7374 u116 116),(R u15 Z762 15)⟩,⟨Z1785,(R Z5532 u90 90),Z1785,Z1785⟩,⟨(R u49 Z2516 49),Z6255,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3299 127),(R (R Z6860 u68 68) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R (R Z7034 u116 116) u118 118),(R u1 Z43 1)⟩,⟨Z1155,(R (R Z4838 u8 8) u72 72),(R Z7640 u116 116),Z1155⟩,⟨Z1943,Z5781,Z1943,Z1943⟩,⟨(R u63 Z2814 63),(R Z6590 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3774,Z7151,(R u65 Z434 65)⟩,⟨Z1371,(R Z5103 u90 90),Z7741,Z1371⟩,⟨Z2135,(R Z5999 u68 68),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z6706 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z688,(R (R Z4018 u8 8) u72 72),(R Z7250 u82 82),Z688⟩,⟨(R u86 Z1534 86),Z5254,(R Z7826 u108 108),(R u86 Z1534 86)⟩,⟨Z2358,(R Z6160 u116 116),Z2358,Z2358⟩,⟨Z3222,(R Z6808 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R Z886 u22 22),Z4721,(R Z7448 u108 108),(R Z886 u22 22)⟩,⟨Z1817,(R Z5589 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2540 113),Z6323,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R (R Z6879 u68 68) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,(R Z7066 u118 118),(R u65 Z130 65)⟩,⟨Z1236,(R (R Z4857 u8 8) u72 72),Z7669,Z1236⟩,⟨Z2015,(R Z5809 u102 102),Z2015,Z2015⟩,⟨(R u24 Z2863 24),Z6616,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z3831,(R Z7175 u82 82),(R (R Z485 u12 12) u42 42)⟩,⟨Z1405,Z5145,(R Z7763 u116 116),Z1405⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6023 u68 68) u118 118),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3087,(R (R Z6729 u68 68) u118 118),Z3087,Z3087⟩⟩,⟨⟨Z715,Z4168,(R (R Z7270 u82 82) u118 118),Z715⟩,⟨Z1606,(R Z5281 u102 102),(R (R Z7848 u108 108) u118 118),Z1606⟩,⟨Z2390,(R Z6196 u82 82),Z2390,Z2390⟩,⟨(R u127 Z3249 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z961,(R (R Z4769 u8 8) u72 72),Z7567,Z961⟩,⟨Z1833,Z5662,Z1833,Z1833⟩,⟨(R u49 Z2597 49),Z6446,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,(R Z6907 u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3561,Z6995,(R u1 Z9 1)⟩,⟨(R u24 Z987 24),(R (R Z4807 u8 8) u72 72),Z7601,(R u24 Z987 24)⟩,⟨Z1897,(R Z5722 u102 102),Z1897,Z1897⟩,⟨Z2669,Z6539,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z237 65),Z3724,(R Z7116 u118 118),(R u65 Z237 65)⟩,⟨Z1292,(R (R Z4880 u8 8) u72 72),(R Z7702 u116 116),Z1292⟩,⟨Z2051,Z5864,Z2051,Z2051⟩,⟨Z2935,Z6659,Z2935,Z2935⟩⟩,⟨⟨(R u79 Z557 79),Z3876,(R Z7216 u82 82),(R u79 Z557 79)⟩,⟨Z1470,Z5171,(R Z7790 u108 108),Z1470⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6092 u116 116),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3128 63),(R (R Z6751 u68 68) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4539,(R Z7340 u116 116),(R u79 Z746 79)⟩,⟨Z1735,(R Z5455 u102 102),Z1735,Z1735⟩,⟨Z2494,(R (R Z6226 u82 82) u118 118),Z2494,Z2494⟩,⟨(R u63 Z3271 63),(R Z6847 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R Z7019 u116 116),(R u65 Z30 65)⟩,⟨(R u86 Z1057 86),(R (R (R Z4824 u8 8) u72 72) u90 90),Z7619,(R u86 Z1057 86)⟩,⟨Z1931,(R Z5757 u102 102),Z1931,Z1931⟩,⟨(R Z2750 u118 118),(R Z6564 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3758,Z7133,(R u79 Z341 79)⟩,⟨Z1308,(R (R Z4903 u8 8) u72 72),(R Z7727 u116 116),Z1308⟩,⟨(R Z2105 u42 42),(R Z5968 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z2991 u42 42),(R (R Z6684 u108 108) u118 118),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z3993 u8 8) u72 72) u90 90),(R Z7237 u82 82),(R u79 Z645 79)⟩,⟨Z1503,(R Z5229 u90 90),(R Z7811 u108 108),Z1503⟩,⟨Z2339,Z6139,Z2339,Z2339⟩,⟨Z3197,(R Z6775 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z788 79),Z4636,(R Z7388 u108 108),(R u79 Z788 79)⟩,⟨Z1789,(R Z5541 u90 90),Z1789,Z1789⟩,⟨(R u113 Z2525 113),(R Z6276 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R Z6865 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R Z7040 u82 82),(R u65 Z68 65)⟩,⟨(R Z1176 u88 88),(R (R Z4843 u8 8) u72 72),Z7645,(R Z1176 u88 88)⟩,⟨Z1977,Z5788,Z1977,Z1977⟩,⟨(R u127 Z2834 127),(R Z6595 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3797,Z7157,(R u65 Z446 65)⟩,⟨Z1388,(R Z5111 u90 90),(R Z7745 u116 116),Z1388⟩,⟨(R u106 Z2170 106),(R Z6007 u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3045 127),(R Z6711 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z694,(R (R Z4030 u8 8) u72 72),(R (R Z7255 u82 82) u118 118),Z694⟩,⟨Z1542,Z5263,(R (R Z7830 u116 116) u118 118),Z1542⟩,⟨Z2368,Z6168,Z2368,Z2368⟩,⟨(R Z3228 u118 118),(R Z6812 u68 68),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z917,(R (R Z4755 u8 8) u72 72),Z7467,Z917⟩,⟨Z1821,Z5606,Z1821,Z1821⟩,⟨(R u49 Z2544 49),Z6346,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,(R (R Z6883 u68 68) u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3688,Z7075,(R Z164 u8 8)⟩,⟨Z1248,(R (R Z4862 u8 8) u72 72),(R (R Z7680 u108 108) u118 118),Z1248⟩,⟨Z2024,(R Z5813 u102 102),Z2024,Z2024⟩,⟨(R u24 Z2874 24),(R Z6622 u118 118),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u76 Z496 76),Z3843,(R Z7181 u82 82),(R u76 Z496 76)⟩,⟨Z1425,Z5151,(R Z7768 u118 118),Z1425⟩,⟨Z2197,Z6031,Z2197,Z2197⟩,⟨Z3093,(R Z6733 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z719,Z4240,(R Z7274 u82 82),Z719⟩,⟨(R Z1653 u88 88),Z5288,(R (R Z7852 u116 116) u118 118),(R Z1653 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6202 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6830 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z966,(R (R Z4773 u8 8) u72 72),Z7577,Z966⟩,⟨Z1837,Z5671,Z1837,Z1837⟩,⟨(R u49 Z2609 49),(R Z6475 u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3489,(R (R Z6914 u82 82) u116 116),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R Z6999 u118 118),(R u1 Z18 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z4811 u8 8) u72 72),Z7606,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1917,Z5739,Z1917,Z1917⟩,⟨Z2673,Z6547,Z2673,Z2673⟩⟩,⟨⟨Z256,Z3729,Z7120,Z256⟩,⟨Z1296,(R (R Z4890 u8 8) u72 72),(R Z7709 u116 116),Z1296⟩,⟨Z2062,Z5914,Z2062,Z2062⟩,⟨(R u113 Z2947 113),(R Z6664 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z3880,(R Z7220 u82 82),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1480,Z5185,(R Z7795 u116 116),Z1480⟩,⟨Z2295,Z6100,Z2295,Z2295⟩,⟨(R u127 Z3153 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4568,Z7349,(R u79 Z750 79)⟩,⟨(R u106 Z1753 106),(R Z5511 u90 90),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2503 u108 108),(R Z6231 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3291 127),(R (R Z6851 u68 68) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3618,(R Z7024 u116 116),Z35⟩,⟨(R u86 Z1110 86),(R (R Z4828 u8 8) u72 72),(R (R Z7624 u108 108) u116 116),(R u86 Z1110 86)⟩,⟨Z1935,Z5763,Z1935,Z1935⟩,⟨Z2767,Z6572,Z2767,Z2767⟩⟩,⟨⟨(R Z349 u72 72),Z3762,(R Z7140 u108 108),(R Z349 u72 72)⟩,⟨Z1341,Z5062,(R Z7731 u116 116),Z1341⟩,⟨(R u106 Z2110 106),(R Z5988 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3002,(R Z6691 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z3998 u8 8) u72 72),(R Z7241 u82 82),(R u79 Z656 79)⟩,⟨Z1510,Z5237,(R Z7816 u116 116),Z1510⟩,⟨Z2345,Z6148,Z2345,Z2345⟩,⟨Z3202,(R Z6780 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4688,(R Z7393 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1798,(R Z5550 u90 90),Z1798,Z1798⟩,⟨(R u113 Z2529 113),(R Z6284 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3325,(R (R Z6869 u68 68) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R Z7044 u82 82),(R u1 Z91 1)⟩,⟨Z1181,(R (R Z4848 u8 8) u72 72),(R Z7650 u118 118),Z1181⟩,⟨Z1998,(R Z5793 u102 102),Z1998,Z1998⟩,⟨(R u127 Z2846 127),Z6600,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3811,(R (R Z7165 u108 108) u118 118),(R u65 Z452 65)⟩,⟨Z1393,Z5127,(R Z7751 u116 116),Z1393⟩,⟨(R u106 Z2180 106),(R (R Z6012 u68 68) u108 108),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3056 127),(R Z6718 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z703,(R (R Z4038 u8 8) u72 72),(R (R Z7260 u82 82) u108 108),Z703⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5267,(R Z7837 u116 116),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u106 Z2375 106),(R Z6175 u82 82),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3235 63),(R (R Z6816 u68 68) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z938,(R (R (R Z4759 u8 8) u72 72) u102 102),(R Z7479 u108 108),Z938⟩,⟨Z1825,(R Z5621 u102 102),Z1825,Z1825⟩,⟨(R u49 Z2548 49),Z6414,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3415,Z6891,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z194,Z3692,Z7097,Z194⟩,⟨Z1260,(R (R Z4866 u8 8) u72 72),(R Z7686 u116 116),Z1260⟩,⟨Z2029,Z5824,Z2029,Z2029⟩,⟨Z2880,Z6628,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z524 15),Z3858,(R (R Z7186 u82 82) u118 118),(R u15 Z524 15)⟩,⟨Z1429,Z5156,(R Z7774 u118 118),Z1429⟩,⟨Z2229,Z6064,Z2229,Z2229⟩,⟨Z3097,(R Z6738 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R u15 Z728 15),(R Z4400 u90 90),(R (R Z7280 u82 82) u116 116),(R u15 Z728 15)⟩,⟨(R Z1657 u88 88),Z5302,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3258 127),(R (R Z6834 u68 68) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u24 Z971 24),(R (R Z4778 u8 8) u72 72),(R Z7585 u116 116),(R u24 Z971 24)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5678 u102 102),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2634 113),Z6496,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,(R Z6966 u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,Z7008,(R u65 Z22 65)⟩,⟨Z1023,(R (R (R Z4815 u8 8) u72 72) u90 90),(R Z7610 u118 118),Z1023⟩,⟨(R Z1922 u102 102),Z5748,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),Z6554,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3739,Z7124,(R u86 Z290 86)⟩,⟨Z1300,(R (R Z4894 u8 8) u72 72),Z7714,Z1300⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5955 u68 68),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u113 Z2956 113),Z6671,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z3885,(R (R Z7224 u82 82) u116 116),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1491,Z5189,(R Z7800 u116 116),Z1491⟩,⟨Z2317,Z6106,Z2317,Z2317⟩,⟨(R u127 Z3164 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4581,(R Z7359 u116 116),(R u79 Z754 79)⟩,⟨Z1770,(R Z5522 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2510 49),Z6246,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3295 127),(R Z6855 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R (R Z7029 u108 108) u118 118),(R u1 Z39 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z4834 u8 8) u72 72),Z7629,(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z1939,Z5775,Z1939,Z1939⟩,⟨(R Z2777 u22 22),(R Z6583 u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3767,Z7144,(R u1 Z414 1)⟩,⟨Z1364,Z5069,(R Z7736 u108 108),Z1364⟩,⟨(R u106 Z2116 106),(R Z5994 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z3013 u90 90),Z6699,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4006 u8 8) u72 72),(R (R Z7245 u82 82) u116 116),(R u79 Z660 79)⟩,⟨Z1519,Z5247,(R Z7820 u116 116),Z1519⟩,⟨Z2351,Z6155,Z2351,Z2351⟩,⟨Z3213,(R Z6787 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4708,(R Z7397 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1812,(R (R Z5558 u90 90) u102 102),Z1812,Z1812⟩,⟨(R u113 Z2533 113),Z6292,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3345,(R (R (R Z6875 u68 68) u108 108) u116 116),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R (R Z7050 u82 82) u116 116),(R u65 Z126 65)⟩,⟨(R u24 Z1200 24),(R (R Z4853 u8 8) u72 72),(R Z7664 u116 116),(R u24 Z1200 24)⟩,⟨Z2006,(R Z5805 u102 102),Z2006,Z2006⟩,⟨(R u127 Z2852 127),Z6608,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3823,Z7169,(R (R Z481 u12 12) u42 42)⟩,⟨Z1398,Z5137,(R Z7759 u108 108),Z1398⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z6018 u68 68) u116 116),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3071,(R Z6723 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z711,(R (R Z4046 u8 8) u72 72),(R Z7265 u82 82),Z711⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5274,(R (R Z7844 u108 108) u118 118),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u106 Z2381 106),(R Z6186 u82 82),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3241 63),(R Z6821 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z949,(R (R Z4764 u8 8) u72 72),(R Z7484 u118 118),Z949⟩,⟨Z1829,Z5652,Z1829,Z1829⟩,⟨(R u113 Z2575 113),Z6436,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3451,(R Z6898 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3699,Z7101,(R u1 Z211 1)⟩,⟨(R Z1282 u90 90),(R (R (R Z4871 u8 8) u72 72) u102 102),Z7690,(R Z1282 u90 90)⟩,⟨Z2033,Z5831,Z2033,Z2033⟩,⟨(R (R Z2909 u88 88) u118 118),Z6639,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3862,(R Z7194 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1439 76),(R Z5161 u102 102),Z7778,(R u76 Z1439 76)⟩,⟨(R Z2238 u108 108),Z6075,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3120 u108 108),(R Z6742 u68 68),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z734 15),Z4448,(R (R Z7286 u82 82) u108 108),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5308,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2454,(R (R Z6215 u82 82) u108 108),Z2454,Z2454⟩,⟨(R u127 Z3263 127),(R Z6838 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u24 Z977 24),(R (R Z4782 u8 8) u72 72),Z7589,(R u24 Z977 24)⟩,⟨Z1871,Z5711,Z1871,Z1871⟩,⟨Z2652,(R Z6516 u108 108),Z2652,Z2652⟩,⟨Z3519,Z6974,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,Z6992,(R u1 Z6 1)⟩,⟨Z984,(R (R Z4802 u8 8) u72 72),Z7596,Z984⟩,⟨Z1893,(R Z5719 u102 102),Z1893,Z1893⟩,⟨Z2666,Z6535,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z227 65),Z3716,Z7106,(R u65 Z227 65)⟩,⟨Z1289,(R (R Z4877 u8 8) u72 72),(R Z7695 u118 118),Z1289⟩,⟨Z2042,Z5856,Z2042,Z2042⟩,⟨(R u49 Z2921 49),Z6651,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3873,(R (R Z7200 u82 82) u118 118),(R u79 Z551 79)⟩,⟨Z1465,Z5168,(R Z7787 u108 108),Z1465⟩,⟨Z2250,Z6087,Z2250,Z2250⟩,⟨(R u63 Z3125 63),(R Z6747 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4512,(R (R Z7291 u82 82) u116 116),(R u79 Z743 79)⟩,⟨Z1712,Z5439,Z1712,Z1712⟩,⟨Z2477,(R (R Z6222 u82 82) u116 116),Z2477,Z2477⟩,⟨(R u63 Z3268 63),(R Z6844 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7014 u118 118),(R u65 Z27 65)⟩,⟨(R u86 Z1051 86),(R (R (R Z4821 u8 8) u72 72) u90 90),(R Z7615 u116 116),(R u86 Z1051 86)⟩,⟨Z1928,(R Z5753 u102 102),Z1928,Z1928⟩,⟨(R u113 Z2743 113),(R Z6560 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3747,Z7129,(R u15 Z318 15)⟩,⟨Z1305,(R (R Z4900 u8 8) u72 72),(R Z7723 u108 108),Z1305⟩,⟨Z2083,(R (R Z5963 u68 68) u82 82),Z2083,Z2083⟩,⟨(R Z2986 u42 42),(R (R Z6679 u108 108) u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z3984 u8 8) u72 72),(R (R Z7233 u82 82) u108 108),(R u15 Z630 15)⟩,⟨Z1499,(R Z5224 u90 90),(R Z7808 u108 108),Z1499⟩,⟨Z2329,Z6131,Z2329,Z2329⟩,⟨Z3194,(R Z6768 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z768 15),(R Z4604 u102 102),(R Z7378 u108 108),(R u15 Z768 15)⟩,⟨Z1786,(R (R Z5533 u90 90) u102 102),Z1786,Z1786⟩,⟨(R u49 Z2518 49),Z6256,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3300 127),(R (R Z6861 u68 68) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R Z7035 u116 116),(R u1 Z44 1)⟩,⟨Z1167,(R (R Z4839 u8 8) u72 72),Z7642,Z1167⟩,⟨Z1944,Z5784,Z1944,Z1944⟩,⟨(R u63 Z2815 63),(R Z6591 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3793,(R Z7153 u108 108),(R u65 Z437 65)⟩,⟨Z1375,(R Z5104 u90 90),Z7742,Z1375⟩,⟨(R u106 Z2167 106),(R Z6000 u68 68),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3035 63),(R Z6707 u116 116),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z689,(R (R Z4020 u8 8) u72 72),(R (R Z7252 u82 82) u108 108),Z689⟩,⟨(R u86 Z1535 86),Z5257,(R Z7827 u116 116),(R u86 Z1535 86)⟩,⟨Z2362,(R Z6163 u118 118),Z2362,Z2362⟩,⟨(R Z3224 u118 118),(R Z6809 u68 68),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4751 u8 8) u72 72),Z7449,(R Z887 u22 22)⟩,⟨Z1818,Z5598,Z1818,Z1818⟩,⟨Z2541,(R Z6330 u108 108),Z2541,Z2541⟩,⟨Z3372,(R Z6880 u68 68),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3683,Z7067,(R Z139 u68 68)⟩,⟨Z1238,(R (R Z4858 u8 8) u72 72),(R Z7670 u116 116),Z1238⟩,⟨Z2016,(R Z5810 u102 102),Z2016,Z2016⟩,⟨(R u24 Z2869 24),(R Z6618 u116 116),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u76 Z486 76),Z3837,(R Z7177 u82 82),(R u76 Z486 76)⟩,⟨Z1407,Z5147,(R Z7764 u118 118),Z1407⟩,⟨Z2189,(R Z6026 u68 68),Z2189,Z2189⟩,⟨Z3088,(R Z6730 u68 68),Z3088,Z3088⟩⟩,⟨⟨Z716,Z4175,(R Z7271 u82 82),Z716⟩,⟨Z1629,(R Z5282 u102 102),(R (R Z7849 u116 116) u118 118),Z1629⟩,⟨(R u106 Z2393 106),(R Z6198 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3250 127),(R (R Z6827 u68 68) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z962,(R (R (R Z4770 u8 8) u72 72) u90 90),Z7571,Z962⟩,⟨Z1834,(R Z5663 u102 102),Z1834,Z1834⟩,⟨(R u49 Z2598 49),Z6447,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R Z6909 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3563,(R Z6996 u108 108),(R u1 Z10 1)⟩,⟨(R u24 Z988 24),(R (R Z4808 u8 8) u72 72),(R Z7602 u116 116),(R u24 Z988 24)⟩,⟨Z1911,(R Z5723 u102 102),Z1911,Z1911⟩,⟨Z2670,Z6540,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z238 65),Z3725,Z7117,(R u65 Z238 65)⟩,⟨Z1293,(R (R Z4881 u8 8) u72 72),Z7704,Z1293⟩,⟨(R Z2052 u8 8),Z5865,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u113 Z2940 113),Z6660,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z594 76),Z3877,(R Z7217 u82 82),(R u76 Z594 76)⟩,⟨Z1471,Z5178,(R Z7791 u116 116),Z1471⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z6095 u118 118),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u63 Z3140 63),(R (R Z6752 u68 68) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4543,Z7343,(R u79 Z747 79)⟩,⟨(R Z1736 u42 42),Z5504,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2495,(R (R Z6227 u82 82) u118 118),Z2495,Z2495⟩,⟨(R u63 Z3272 63),(R Z6848 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R Z7020 u118 118),(R u65 Z31 65)⟩,⟨(R u86 Z1058 86),(R (R (R Z4825 u8 8) u72 72) u90 90),(R Z7620 u116 116),(R u86 Z1058 86)⟩,⟨Z1932,(R Z5758 u102 102),Z1932,Z1932⟩,⟨Z2755,Z6566,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z343 79),Z3759,(R Z7134 u116 116),(R u79 Z343 79)⟩,⟨Z1309,(R Z5059 u90 90),(R Z7728 u118 118),Z1309⟩,⟨(R Z2107 u42 42),(R Z5970 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2992,(R Z6686 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z3994 u8 8) u72 72) u90 90),(R Z7238 u82 82),(R u79 Z646 79)⟩,⟨Z1504,(R Z5231 u90 90),(R Z7812 u116 116),Z1504⟩,⟨Z2342,Z6140,Z2342,Z2342⟩,⟨Z3199,(R (R Z6776 u68 68) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4676,(R (R Z7389 u108 108) u116 116),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1791,(R Z5545 u90 90),Z1791,Z1791⟩,⟨(R u113 Z2526 113),Z6278,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3319,(R (R Z6866 u68 68) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7041 u82 82),(R u65 Z70 65)⟩,⟨(R Z1177 u88 88),(R (R Z4845 u8 8) u72 72),(R Z7647 u108 108),(R Z1177 u88 88)⟩,⟨Z1978,(R Z5790 u102 102),Z1978,Z1978⟩,⟨(R u127 Z2837 127),(R Z6596 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3799,(R Z7160 u116 116),(R u65 Z447 65)⟩,⟨Z1389,(R Z5112 u90 90),(R Z7746 u118 118),Z1389⟩,⟨(R u106 Z2171 106),(R Z6008 u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3049 127),(R Z6712 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z695,(R (R Z4032 u8 8) u72 72),(R Z7256 u82 82),Z695⟩,⟨(R u86 Z1546 86),Z5264,(R Z7831 u116 116),(R u86 Z1546 86)⟩,⟨(R Z2369 u42 42),(R Z6170 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R Z3229 u118 118),(R (R Z6813 u68 68) u108 108),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z922,(R (R Z4756 u8 8) u72 72),(R Z7471 u116 116),Z922⟩,⟨Z1822,Z5607,Z1822,Z1822⟩,⟨(R u49 Z2545 49),Z6410,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,(R Z6884 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3689,(R Z7077 u108 108),(R Z165 u12 12)⟩,⟨Z1251,(R (R Z4863 u8 8) u72 72),(R Z7682 u116 116),Z1251⟩,⟨Z2025,(R Z5815 u102 102),Z2025,Z2025⟩,⟨(R u24 Z2875 24),(R Z6623 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3847,(R (R Z7183 u82 82) u108 108),(R u106 (R u76 Z498 76) 106)⟩,⟨(R u76 Z1426 76),Z5152,Z7769,(R u76 Z1426 76)⟩,⟨Z2198,(R Z6035 u82 82),Z2198,Z2198⟩,⟨Z3094,(R Z6735 u68 68),Z3094,Z3094⟩⟩,⟨⟨Z720,Z4248,(R (R Z7275 u82 82) u116 116),Z720⟩,⟨(R Z1654 u88 88),Z5289,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6203 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6831 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z967,(R (R Z4774 u8 8) u72 72),Z7578,Z967⟩,⟨Z1838,(R Z5674 u102 102),Z1838,Z1838⟩,⟨(R u49 Z2610 49),(R Z6483 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3491,(R (R Z6915 u82 82) u118 118),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,Z7001,(R u65 Z19 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R Z4812 u8 8) u72 72),(R Z7607 u108 108),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R Z1918 u102 102),Z5741,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2700,Z6548,Z2700,Z2700⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3730,Z7121,(R (R Z270 u8 8) u22 22)⟩,⟨Z1297,(R (R Z4891 u8 8) u72 72),(R Z7710 u118 118),Z1297⟩,⟨Z2064,Z5915,Z2064,Z2064⟩,⟨(R u113 Z2952 113),(R Z6667 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3881,(R Z7221 u82 82),(R (R u76 Z614 76) u108 108)⟩,⟨Z1481,Z5186,(R Z7796 u118 118),Z1481⟩,⟨Z2300,(R Z6102 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3154 127),(R (R Z6756 u68 68) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4572,(R Z7350 u116 116),(R u79 Z751 79)⟩,⟨(R u106 Z1758 106),(R Z5518 u90 90),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2504,(R Z6232 u82 82),Z2504,Z2504⟩,⟨(R u127 Z3292 127),(R Z6852 u68 68),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R Z7025 u118 118),(R u1 Z36 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R Z4829 u8 8) u72 72) u102 102),(R Z7626 u108 108),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z1936,Z5764,Z1936,Z1936⟩,⟨Z2774,Z6578,Z2774,Z2774⟩⟩,⟨⟨Z406,Z3763,Z7141,Z406⟩,⟨Z1355,Z5063,(R Z7732 u118 118),Z1355⟩,⟨(R u106 Z2112 106),(R Z5990 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3003 106),(R Z6692 u116 116),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4000 u8 8) u72 72),(R Z7242 u82 82),(R u79 Z657 79)⟩,⟨Z1512,Z5241,(R Z7817 u118 118),Z1512⟩,⟨Z2347,(R Z6151 u108 108),Z2347,Z2347⟩,⟨Z3203,(R Z6783 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4692,Z7394,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1799,(R (R Z5553 u90 90) u102 102),Z1799,Z1799⟩,⟨(R u113 Z2530 113),(R Z6286 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R (R Z6871 u68 68) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3666,(R Z7045 u82 82),(R u1 Z92 1)⟩,⟨(R u24 Z1187 24),(R (R Z4849 u8 8) u72 72),Z7653,(R u24 Z1187 24)⟩,⟨Z2001,(R Z5802 u102 102),Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z6603,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z455,Z3813,(R Z7166 u108 108),Z455⟩,⟨Z1394,Z5128,(R Z7752 u118 118),Z1394⟩,⟨(R u106 Z2181 106),(R Z6014 u68 68),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u127 Z3061 127),(R Z6719 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z706,(R (R Z4040 u8 8) u72 72),(R (R Z7262 u82 82) u116 116),Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5268 u102 102),(R (R Z7840 u116 116) u118 118),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2377,(R Z6176 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3237 63),(R Z6817 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z939,(R (R Z4760 u8 8) u72 72),(R (R Z7480 u108 108) u116 116),Z939⟩,⟨Z1826,(R Z5624 u102 102),Z1826,Z1826⟩,⟨(R u49 Z2549 49),Z6416,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,Z6892,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3694,Z7098,(R u1 Z200 1)⟩,⟨Z1261,(R (R Z4867 u8 8) u72 72),(R Z7687 u118 118),Z1261⟩,⟨Z2030,Z5826,Z2030,Z2030⟩,⟨(R (R Z2906 u116 116) u118 118),Z6631,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z529 15),Z3859,(R Z7187 u82 82),(R u15 Z529 15)⟩,⟨(R u76 Z1430 76),(R Z5157 u102 102),Z7775,(R u76 Z1430 76)⟩,⟨Z2230,Z6067,Z2230,Z2230⟩,⟨Z3101,(R Z6739 u68 68),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z730 15),(R Z4408 u90 90),(R (R Z7283 u82 82) u108 108),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5303,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6211 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),(R Z6835 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z973,(R (R Z4779 u8 8) u72 72),(R Z7586 u118 118),Z973⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5679 u102 102),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2635 113),Z6500,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,Z6967,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z7010,(R u65 Z23 65)⟩,⟨(R Z1044 u22 22),(R (R (R Z4816 u8 8) u72 72) u90 90),Z7611,(R Z1044 u22 22)⟩,⟨Z1923,Z5749,Z1923,Z1923⟩,⟨(R u49 Z2707 49),Z6555,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3741,(R Z7125 u116 116),(R (R Z295 u72 72) u102 102)⟩,⟨Z1301,(R (R Z4895 u8 8) u72 72),(R Z7715 u116 116),Z1301⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5957 u68 68),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u113 Z2958 113),Z6672,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z618,Z3886,(R (R Z7225 u82 82) u118 118),Z618⟩,⟨Z1494,Z5214,(R Z7801 u118 118),Z1494⟩,⟨Z2318,Z6111,Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4584,Z7361,(R u79 Z757 79)⟩,⟨Z1771,(R (R Z5523 u90 90) u102 102),Z1771,Z1771⟩,⟨(R u49 Z2511 49),Z6250,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3296 127),(R Z6857 u68 68),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R Z7030 u108 108),(R u1 Z40 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R Z4835 u8 8) u72 72),(R (R Z7630 u116 116) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z1940,Z5777,Z1940,Z1940⟩,⟨(R Z2778 u22 22),(R Z6584 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3769,Z7148,(R u1 Z415 1)⟩,⟨Z1366,Z5071,Z7737,Z1366⟩,⟨Z2122,(R Z5995 u68 68),Z2122,Z2122⟩,⟨Z3018,Z6700,Z3018,Z3018⟩⟩,⟨⟨Z669,(R (R Z4008 u8 8) u72 72),(R (R Z7246 u82 82) u118 118),Z669⟩,⟨(R u86 Z1528 86),Z5248,(R Z7823 u108 108),(R u86 Z1528 86)⟩,⟨Z2352,Z6156,Z2352,Z2352⟩,⟨Z3215,(R (R Z6788 u68 68) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4712,Z7413,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1813,(R Z5573 u90 90),Z1813,Z1813⟩,⟨(R u113 Z2534 113),Z6310,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,(R (R (R Z6876 u68 68) u108 108) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R (R Z7051 u82 82) u118 118),(R u65 Z127 65)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z4854 u8 8) u72 72),(R Z7665 u118 118),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2007,(R Z5806 u102 102),Z2007,Z2007⟩,⟨Z2855,(R Z6611 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z3827,(R (R Z7170 u116 116) u118 118),(R (R Z482 u12 12) u42 42)⟩,⟨Z1399,Z5138,(R (R Z7760 u108 108) u116 116),Z1399⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6019 u68 68) u116 116),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3079,(R (R Z6726 u68 68) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z712,(R (R Z4048 u8 8) u72 72),(R (R Z7267 u82 82) u108 108),Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5275,(R Z7845 u108 108),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2384,(R Z6192 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3242 63),(R Z6822 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z950,(R (R Z4765 u8 8) u72 72),Z7485,Z950⟩,⟨Z1830,Z5653,Z1830,Z1830⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6438 u116 116),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3452,(R Z6899 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3701,(R Z7102 u108 108),(R u1 Z213 1)⟩,⟨(R Z1283 u90 90),(R (R (R Z4872 u8 8) u72 72) u102 102),Z7691,(R Z1283 u90 90)⟩,⟨Z2035,Z5833,Z2035,Z2035⟩,⟨(R (R Z2910 u88 88) u116 116),Z6640,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3863,(R Z7195 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u76 Z1440 76),(R Z5162 u102 102),(R Z7779 u116 116),(R u76 Z1440 76)⟩,⟨(R Z2240 u108 108),Z6079,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6743 u68 68) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z735 15),Z4456,(R (R Z7287 u82 82) u116 116),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5309,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2465,(R (R Z6216 u82 82) u108 108),Z2465,Z2465⟩,⟨Z3264,(R Z6839 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z980,(R (R Z4783 u8 8) u72 72),Z7590,Z980⟩,⟨Z1873,Z5713,Z1873,Z1873⟩,⟨Z2655,(R Z6523 u116 116),Z2655,Z2655⟩,⟨Z3521,(R Z6980 u118 118),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33200 ok33200)
