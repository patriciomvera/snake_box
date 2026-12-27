import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s36198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105583) (lf 7748479264659274694668) (lf 57349)) (node (lf 774711505958748292) (lf 107213926858796) (lf 120958896275516) (lf 774711505958748292)) (node (lf 680003) (lf 774711498374479912) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 129755190755423) (lf 1990887) (lf 1990887))) (node (node (lf 11476787339) (lf 3162407) (lf 1044932977064558612) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 954870335869190202) (lf 9002956961756329164850) (lf 8633913990596238000266)) (node (lf 6107553867) (lf 7084369473998944649260) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915977) (lf 1062947375842844722) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161240211) (lf 3293523) (lf 108862657576996) (lf 14161240211)) (node (lf 64324987412501) (lf 1117024662070427760) (lf 8117513256112264724548) (lf 64324987412501)) (node (lf 120410953392339) (lf 123158187737140) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911023) (lf 801730896981164040) (lf 16040911023) (lf 16040911023))) (node (node (lf 121508719763613) (lf 3539327) (lf 101166210285606) (lf 121508719763613)) (node (lf 103916399583387) (lf 1008923973939544080) (lf 103916399583387) (lf 103916399583387)) (node (lf 1549287205854937160) (lf 1008922877649125440) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16577880247) (lf 115454627168264) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1204363) (lf 8658034753) (lf 909804095912099852) (lf 1204363)) (node (lf 100617059360903) (lf 819750800632234030) (lf 120959567364166) (lf 100617059360903)) (node (lf 1026937276495052932) (lf 864783491727261736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 801717705861644300) (lf 7315693637) (lf 7315693637))) (node (node (lf 95117487743109) (lf 3457327) (lf 909834881834975252) (lf 95117487743109)) (node (lf 103915460059301) (lf 123158187761728) (lf 1098979471933440056) (lf 103915460059301)) (node (lf 6241738821) (lf 8855401020266358947884) (lf 6241738821) (lf 6241738821)) (node (lf 9150666052578913616040) (lf 1062957271447494724) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5838921751) (lf 3514795) (lf 6936804524210208047140) (lf 5838921751)) (node (lf 65424633258007) (lf 8855193839290336739344) (lf 8560235114981610897478) (lf 65424633258007)) (node (lf 64327403610195) (lf 123159664312372) (lf 64327403610195) (lf 64327403610195)) (node (lf 140753663541484) (lf 801734195516096520) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86441664369572614215221262) (lf 963877532305375248) (lf 8560118003799113007142) (lf 86441664369572614215221262)) (node (lf 4094124085) (lf 9150341751067296202780) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029675210) (lf 8855392028460266979400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 6125057699778824273932) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 11074117765) (lf 3326211) (lf 9003074034455920082956) (lf 11074117765)) (node (lf 57727112224777) (lf 105564055535668) (lf 14093582418) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 7379562412976084877352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 120952655151124) (lf 7449944167) (lf 7449944167))) (node (node (lf 11745239183) (lf 3473723) (lf 120952453726228) (lf 11745239183)) (node (lf 1433647) (lf 1080973874818842696) (lf 7748542341442337062972) (lf 1433647)) (node (lf 12249124504285802479628) (lf 7379562416274619760686) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 9224444023324234301610) (lf 1044956066809110620) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269787) (lf 3482023) (lf 7748515306650433257508) (lf 1269787)) (node (lf 9076653868811560468630) (lf 963849490866274320) (lf 134148203937872) (lf 9076653868811560468630)) (node (lf 64327672045589) (lf 9150485880549023481910) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 14764703752) (lf 16846315699) (lf 16846315699))) (node (node (lf 1318945) (lf 864776894858919964) (lf 120957688315946) (lf 1318945)) (node (lf 103916399599773) (lf 864776894657495068) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890977949) (lf 8043744299713359953998) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007675) (lf 747674509326467084) (lf 1007675) (lf 1007675)))) (node (node (node (lf 891803995751956615) (lf 3293461) (lf 12348489748) (lf 891803995751956615)) (node (lf 32438747504683) (lf 136347495456820) (lf 7231952437086679138354) (lf 32438747504683)) (node (lf 44535120437257) (lf 8855401018067335692328) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755017) (lf 12617244732) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10035389081661512712200) (lf 3162439) (lf 91270471270436) (lf 10035389081661512712200)) (node (lf 92487031301390908245950482) (lf 1117009268907638868) (lf 7453376426261984362564) (lf 92487031301390908245950482)) (node (lf 7583965263) (lf 837769590141796404) (lf 7583965263) (lf 7583965263)) (node (lf 131957302001836) (lf 163848) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 14698373275) (lf 3506553) (lf 1044925280483409956) (lf 14698373275)) (node (lf 16711622839) (lf 7822320286348798918672) (lf 9003074078436385194076) (lf 16711622839)) (node (lf 103367511432038939215052822) (lf 1008922877246472250) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136355885498596) (lf 1098981670956531720) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 319523) (lf 783718705078321192) (lf 129754318340146) (lf 319523)) (node (lf 11806208975238779568160) (lf 8855301932278463594524) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 141302345474209) (lf 1080987070099226708) (lf 141302345474209) (lf 141302345474209)) (node (lf 14020102023849020457020) (lf 120955675049996) (lf 14020102023849020457020) (lf 14020102023849020457020))))) (node (node (node (node (lf 155655) (lf 2056431) (lf 7305793435686459179020) (lf 155655)) (node (lf 1026915284114751620) (lf 864785697394393132) (lf 108864805060676) (lf 1026915284114751620)) (node (lf 1728707) (lf 7600833269868454576168) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 14965440520) (lf 1925315) (lf 1925315))) (node (node (lf 13624500363) (lf 3408169) (lf 101160438923284) (lf 13624500363)) (node (lf 24741897609229) (lf 123158390063162) (lf 9003074055346641010738) (lf 24741897609229)) (node (lf 129207314800843) (lf 7822284272944942678060) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789388457) (lf 882808887433527356) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 29139004465157) (lf 3408215) (lf 11006574628) (lf 29139004465157)) (node (lf 64325255864357) (lf 6862891436130552741904) (lf 1062957271447437380) (lf 64325255864357)) (node (lf 120410819158163) (lf 963880277192015924) (lf 120410819158163) (lf 120410819158163)) (node (lf 62129856946281) (lf 891802890870751240) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 990895282853224602) (lf 131952334995523) (lf 111061815083046) (lf 990895282853224602)) (node (lf 138001260109979) (lf 8855419019271705673744) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794139) (lf 1008923977160769600) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 129749620555784) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1597587) (lf 17249018049) (lf 9002920912068589207564) (lf 1597587)) (node (lf 8486285992611741450374) (lf 954858789453594670) (lf 13556645962) (lf 8486285992611741450374)) (node (lf 98531217821735768226848834) (lf 981877083783725096) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 945832893937762316) (lf 6778560549) (lf 6778560549))) (node (node (lf 702640716170477700) (lf 3309875) (lf 1044942872669356052) (lf 702640716170477700)) (node (lf 130304812884139) (lf 1080971125838446656) (lf 7453367414664683094076) (lf 130304812884139)) (node (lf 6241738765) (lf 9150666019036560490540) (lf 6241738765) (lf 6241738765)) (node (lf 7315742795) (lf 990900776048754758) (lf 7315742795) (lf 7315742795))) (node (node (lf 1761431) (lf 3260771) (lf 8560118002699601379364) (lf 1761431)) (node (lf 93696104730989123407757334) (lf 1008900884195016720) (lf 9003056051943247773766) (lf 93696104730989123407757334)) (node (lf 51132995624981) (lf 1080983764853276724) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255348851) (lf 990885382684229640) (lf 8255348851) (lf 8255348851))) (node (node (lf 1564833) (lf 1080953530431176720) (lf 9002857875967457067046) (lf 1564833)) (node (lf 35738221977645) (lf 7379472334386467536924) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956382669815962) (lf 8855401035659521736776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283577) (lf 6789140486433576091660) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1105927) (lf 3178761) (lf 891802890870751252) (lf 1105927)) (node (lf 10920940896786378424328) (lf 116559171977268) (lf 134154512400466) (lf 10920940896786378424328)) (node (lf 44535120453701) (lf 9150449844055423057960) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 11006631972) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745222791) (lf 3375425) (lf 990907372917112852) (lf 11745222791)) (node (lf 96218744414351) (lf 963883583041880142) (lf 103359999246396) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 8855337970971087274030) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742765) (lf 738667307118723080) (lf 7315742765) (lf 7315742765))) (node (node (lf 6107144219) (lf 3539315) (lf 8707745998485074772004) (lf 6107144219)) (node (lf 66524279136309) (lf 1116971880478572560) (lf 1044950569250914386) (lf 66524279136309)) (node (lf 134705007206611) (lf 8043744286519220420662) (lf 134705007206611) (lf 134705007206611)) (node (lf 7852679221) (lf 846774590507466760) (lf 7852679221) (lf 7852679221))) (node (node (lf 1319069) (lf 927831143905607708) (lf 8117414162626811232298) (lf 1319069)) (node (lf 864795044787617948) (lf 963856087936040988) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1008927827197329564) (lf 1008926177123582030) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846315707) (lf 8117333081340843999244) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 79791760605864921497911300) (lf 3473693) (lf 13556596756) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 900827140072210486) (lf 7231970451485188653106) (lf 90068884532266470469812234)) (node (lf 57730333810761) (lf 1117015864165466152) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642313) (lf 1564752) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 87970662170764) (lf 3342663) (lf 747687703466000420) (lf 87970662170764)) (node (lf 133603213598867) (lf 1080981569252753494) (lf 8707755023276515573828) (lf 133603213598867)) (node (lf 7583965257) (lf 123157516566580) (lf 7583965257) (lf 7583965257)) (node (lf 7584211023) (lf 107756703088648) (lf 7584211023) (lf 7584211023))) (node (node (lf 51131384569877) (lf 3375485) (lf 9002956954059747770404) (lf 51131384569877)) (node (lf 16711622825) (lf 8855337954478412857360) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164759) (lf 7600959383852160712768) (lf 135804116164759) (lf 135804116164759)) (node (lf 136355885383892) (lf 1044942872669356040) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1368227) (lf 837761900606865448) (lf 12348686392) (lf 1368227)) (node (lf 11806492703664705568800) (lf 8855337961075482624028) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564941984) (lf 8855419057754612645974) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056887) (lf 6789203536828359393292) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1138821) (lf 1958111) (lf 882782498684698636) (lf 1138821)) (node (lf 56627600613383) (lf 981879287706239020) (lf 13154058308) (lf 56627600613383)) (node (lf 125908377215173) (lf 8855211866882985787432) (lf 125908377215173) (lf 125908377215173)) (node (lf 1597603) (lf 108858027065352) (lf 1597603) (lf 1597603))) (node (node (lf 1946263563) (lf 3244331) (lf 882808885621522452) (lf 1946263563)) (node (lf 59926403964941) (lf 900825489529700416) (lf 7305793459875714990136) (lf 59926403964941)) (node (lf 981897982089117834) (lf 8043681230626878980140) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803241) (lf 990896933999181884) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10182981059645553156114) (lf 3211609) (lf 134151425392676) (lf 10182981059645553156114)) (node (lf 64325524299797) (lf 7895909104260166680592) (lf 8707908145663846449220) (lf 64325524299797)) (node (lf 8929206034056162730178) (lf 981897974504865844) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13577380161132323242064) (lf 1044925280483049480) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 270359) (lf 783715955024183312) (lf 120957419880486) (lf 270359)) (node (lf 9224227824150619963546) (lf 9150666003643397701648) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357961242) (lf 1117015865776078912) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528305946681) (lf 1099008059235991560) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1409359877) (lf 1157561459784024256) (lf 8707809035685718540300) (lf 1409359877)) (node (lf 31338833174565) (lf 981880387217866798) (lf 129755928952906) (lf 31338833174565)) (node (lf 118211393167559) (lf 7084369471799921393704) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241445) (lf 1062926485121916940) (lf 15638241445) (lf 15638241445))) (node (node (lf 774704907479523460) (lf 3359031) (lf 1044943972181000212) (lf 774704907479523460)) (node (lf 130303739076749) (lf 954873085252239432) (lf 8117450201319434911804) (lf 130303739076749)) (node (lf 5436383245) (lf 123156979679278) (lf 5436383245) (lf 5436383245)) (node (lf 16846266603) (lf 1062960569982378058) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429642887) (lf 3211625) (lf 846766895268331556) (lf 14429642887)) (node (lf 101717107859607) (lf 7822203192758487072784) (lf 8707809069770579001418) (lf 101717107859607)) (node (lf 51133264076869) (lf 1117024657037197364) (lf 51133264076869) (lf 51133264076869)) (node (lf 111830139851395719213236274) (lf 12348489736) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1564827) (lf 774708756574732316) (lf 1044926379995037734) (lf 1564827)) (node (lf 4362575917) (lf 8043555121041219354652) (lf 4362575917) (lf 4362575917)) (node (lf 761947) (lf 1080987069293920328) (lf 761947) (lf 761947)) (node (lf 1153058410315284664) (lf 7453223273088327909388) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4764803079) (lf 3375377) (lf 1044925280483049492) (lf 4764803079)) (node (lf 128105521160357) (lf 119857706909748) (lf 16375513176) (lf 128105521160357)) (node (lf 48933703852103) (lf 1008916278968647720) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 90166329540644) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 3506497) (lf 129749620555796) (lf 1187857)) (node (lf 1071961176664260774) (lf 1080977171206242382) (lf 1098981670956695612) (lf 1071961176664260774)) (node (lf 131405532717199) (lf 9150539919346505515054) (lf 131405532717199) (lf 131405532717199)) (node (lf 892973) (lf 909804095508938760) (lf 892973) (lf 892973))) (node (node (lf 10537361555) (lf 3309941) (lf 8560181053094384680996) (lf 10537361555)) (node (lf 66524816023605) (lf 7084387473004291375120) (lf 9003056058540317540434) (lf 66524816023605)) (node (lf 120960574963908) (lf 9150666024534118629430) (lf 120960574963908) (lf 120960574963908)) (node (lf 66528306044981) (lf 1044936275599491080) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1319057) (lf 981891931620196380) (lf 101167015591986) (lf 1319057)) (node (lf 516155) (lf 7084387479601361141788) (lf 516155) (lf 516155)) (node (lf 1826911) (lf 1117015866715603022) (lf 1826911) (lf 1826911)) (node (lf 1130536563082215610) (lf 101164465455116) (lf 1130536563082215610) (lf 1130536563082215610)))) (node (node (node (lf 1138699) (lf 3408159) (lf 14764703764) (lf 1138699)) (node (lf 129204361732267) (lf 123157517459510) (lf 9002857882564526833714) (lf 129204361732267)) (node (lf 128106595147973) (lf 837764092583641132) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 14764728412) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3422724115) (lf 3359055) (lf 93469494558756) (lf 3422724115)) (node (lf 1089973376418857106) (lf 123159933378650) (lf 8117477227315245695044) (lf 1089973376418857106)) (node (lf 12396716465226540187664) (lf 900822184887795764) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7449731119) (lf 5905743880) (lf 7449731119) (lf 7449731119))) (node (node (lf 85837127663781805736280076) (lf 3473789) (lf 8707854084876131860516) (lf 85837127663781805736280076)) (node (lf 32439015923739) (lf 8043708236831480463376) (lf 32439015923739) (lf 32439015923739)) (node (lf 1108007568553951382) (lf 1008916280579260480) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147447) (lf 990900775847247880) (lf 8121147447) (lf 8121147447))) (node (node (lf 29140078370853) (lf 954870334661230632) (lf 129754720993336) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 9150512887853136592924) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 942183) (lf 9150666042126304673878) (lf 942183) (lf 942183)) (node (lf 1007727) (lf 9002812825677532119052) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1138823) (lf 1056889) (lf 7453376395475658784780) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1080958479508570156) (lf 134153572876356) (lf 88859811084653856798556166)) (node (lf 1026937276696404162) (lf 7822203205952626606120) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852597349) (lf 127550328922120) (lf 7852597349) (lf 7852597349))) (node (node (lf 3020038157) (lf 3391789) (lf 103359999082516) (lf 3020038157)) (node (lf 59927477723149) (lf 963877535526600768) (lf 891813886658396216) (lf 59927477723149)) (node (lf 5436432453) (lf 1008919577772015660) (lf 5436432453) (lf 5436432453)) (node (lf 9150666052579048063144) (lf 945863680263340100) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1237015) (lf 3473755) (lf 801730899531415588) (lf 1237015)) (node (lf 1499191) (lf 7084306408210998558736) (lf 108857557385286) (lf 1499191)) (node (lf 8929206034056095482002) (lf 981901273039798324) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419347177) (lf 846767993437601800) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 221199) (lf 864780748316999696) (lf 6936777503711955402790) (lf 221199)) (node (lf 35738222026797) (lf 7379454319987958022172) (lf 35738222026797) (lf 35738222026797)) (node (lf 138003542139083) (lf 8855365006862502707272) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950812216) (lf 945832893064839180) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 1098955282677694476) (lf 2483134469)) (node (lf 57728185999399) (lf 100066497314868) (lf 14764703824) (lf 57728185999399)) (node (lf 118210990497927) (lf 9150404808059149271080) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547845) (lf 108858027065364) (lf 16443547845) (lf 16443547845))) (node (node (lf 5301739535) (lf 3522871) (lf 990902974870536212) (lf 5301739535)) (node (lf 1062944631225090188) (lf 123158725419080) (lf 7453376421863937851452) (lf 1062944631225090188)) (node (lf 7315628101) (lf 1008906383766503470) (lf 7315628101) (lf 7315628101)) (node (lf 16040943787) (lf 1062964968028889170) (lf 16040943787) (lf 16040943787))) (node (node (lf 12349341846) (lf 3285391) (lf 9002857874867945439268) (lf 12349341846)) (node (lf 7010591510958326464662) (lf 864770297587728400) (lf 9003074068540780544074) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 8855301946572114755638) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662515) (lf 13556596744) (lf 16443662515) (lf 16443662515))) (node (node (lf 1826967) (lf 107212853116956) (lf 108863060230186) (lf 1826967)) (node (lf 4094074909) (lf 7084333436405832597532) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 8043735292514105196622) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 8117306059743079727116) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355835527) (lf 3522833) (lf 1062940778772611092) (lf 13355835527)) (node (lf 1044936279962468516) (lf 131952334995508) (lf 129757942218856) (lf 1044936279962468516)) (node (lf 48933166964745) (lf 1008919577503580200) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 882796792805621798) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035172900632860393480) (lf 3195205) (lf 1062977062656868372) (lf 10035172900632860393480)) (node (lf 1466419) (lf 981901280086278228) (lf 8560280145480326545468) (lf 1466419)) (node (lf 1071978770998050958) (lf 8855419035764380090414) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1080994218402152620) (lf 1098955282677071880) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12550627475) (lf 3408249) (lf 8117477209723059650596) (lf 12550627475)) (node (lf 12953526455) (lf 7379562399781945344016) (lf 1098999263142838360) (lf 12953526455)) (node (lf 134155184283844) (lf 1008911882130030650) (lf 134155184283844) (lf 134155184283844)) (node (lf 112434528969722038816768052) (lf 103359999082504) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15100813457) (lf 1080953531236483100) (lf 11946033202) (lf 15100813457)) (node (lf 1564859) (lf 8855274910680699322396) (lf 1564859) (lf 1564859)) (node (lf 1843423) (lf 8855401042256591503444) (lf 1843423) (lf 1843423)) (node (lf 7315628093) (lf 111060070252556) (lf 7315628093) (lf 7315628093)))) (node (node (node (lf 9597722763) (lf 3195173) (lf 891810587452260372) (lf 9597722763)) (node (lf 102816082649227) (lf 1116999922186387510) (lf 9002902918560800620594) (lf 102816082649227)) (node (lf 127556839325892) (lf 963864884029063212) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807751488355205353373736) (lf 846774592856358962) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5570453523) (lf 3211601) (lf 97867541135396) (lf 5570453523)) (node (lf 33538661834773) (lf 131956429054064) (lf 990899676335702084) (lf 33538661834773)) (node (lf 102157552558725185994768402) (lf 1080966172666970164) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194287) (lf 134148203380744) (lf 16175194287) (lf 16175194287))) (node (node (lf 121506572230797) (lf 3383707) (lf 93469628776486) (lf 121506572230797)) (node (lf 94905178124558541550600218) (lf 1008922874427899920) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 8043708263219759530048) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 120952453726216) (lf 16712130791) (lf 16712130791))) (node (node (lf 88255274378863047984037892) (lf 123156577148968) (lf 111063291478076) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 8043744272225569259548) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 1117024664016584816) (lf 1990885) (lf 1990885)) (node (lf 909407) (lf 9002839847275296391180) (lf 909407) (lf 909407)))))) (node (node (node (node (node (lf 90117) (lf 2105567) (lf 8117414146134136815628) (lf 90117)) (node (lf 1026915284316102818) (lf 819749701120606252) (lf 127555966140476) (lf 1026915284316102818)) (node (lf 1614019) (lf 6715389554328785485864) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 76972189384712) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3211559) (lf 1062947375842476052) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 963877535123947578) (lf 1098976173398622258) (lf 8633913991695749628042)) (node (lf 7181295691) (lf 7084387488397454164012) (lf 7181295691) (lf 7181295691)) (node (lf 128108608430249) (lf 882806688410271800) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161436819) (lf 3342675) (lf 111061680865316) (lf 14161436819)) (node (lf 33538930286613) (lf 6198808649475800924176) (lf 8707809066472044118084) (lf 33538930286613)) (node (lf 133605092925651) (lf 1080969471201902644) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040714415) (lf 828752495148040200) (lf 16040714415) (lf 16040714415))) (node (node (lf 121508719730829) (lf 89619861889040) (lf 103365233573926) (lf 121508719730829)) (node (lf 138001394393259) (lf 8855401004873196158992) (lf 138001394393259) (lf 138001394393259)) (node (lf 1549304248486510676) (lf 8855392024062220468288) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16577781975) (lf 1044950569250865160) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335435) (lf 8657969217) (lf 7748542315054057996300) (lf 1335435)) (node (lf 127005875364007) (lf 837765199141748782) (lf 127556637229126) (lf 127005875364007)) (node (lf 1630279) (lf 900812289283096616) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 882782499154460684) (lf 7315693605) (lf 7315693605))) (node (node (lf 95118293082253) (lf 3162419) (lf 945863679390810132) (lf 95118293082253)) (node (lf 95119232770189) (lf 123158390112320) (lf 9002956965054864048184) (lf 95119232770189)) (node (lf 7315480645) (lf 8855419034664868462636) (lf 7315480645) (lf 7315480645)) (node (lf 1925227) (lf 909835982755938374) (lf 1925227) (lf 1925227))) (node (node (lf 1237139) (lf 3162467) (lf 7231952429390097743908) (lf 1237139)) (node (lf 65424633159703) (lf 9150341744470226436112) (lf 1044943972181147718) (lf 65424633159703)) (node (lf 48933972369429) (lf 1080981565829988404) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753663541480) (lf 891806189405683720) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1319067) (lf 981874338628845584) (lf 7453331373773036159014) (lf 1319067)) (node (lf 33539064438813) (lf 774704901304713244) (lf 33539064438813) (lf 33539064438813)) (node (lf 8191345281055680184474) (lf 9150539933640156676168) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554745) (lf 6272631652368769122316) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 11006148628) (lf 13221601413)) (node (lf 57728185999369) (lf 109962102112308) (lf 120960372670546) (lf 57728185999369)) (node (lf 8486466154191170060422) (lf 7600923341861002149928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 127550328922132) (lf 7047274567) (lf 7047274567))) (node (node (lf 13892722831) (lf 3506491) (lf 129749620490260) (lf 13892722831)) (node (lf 61026049810471) (lf 1117002671837872200) (lf 8117477222917199183932) (lf 61026049810471)) (node (lf 12249124504285802430476) (lf 7822284274044454305838) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1941613) (lf 1062970465587028060) (lf 1941613) (lf 1941613))) (node (node (lf 1946378259) (lf 3506545) (lf 882795692824231972) (lf 1946378259)) (node (lf 1515577) (lf 981863889644191760) (lf 1062970465587003472) (lf 1515577)) (node (lf 64327135043605) (lf 1008922876978036790) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 15570108424) (lf 16309182643) (lf 16309182643))) (node (node (lf 2214830097) (lf 878307490923020316) (lf 127554758180906) (lf 2214830097)) (node (lf 106115557073053) (lf 900805692213329948) (lf 106115557073053) (lf 106115557073053)) (node (lf 121510733455517) (lf 1008923978100293710) (lf 121510733455517) (lf 121510733455517)) (node (lf 8255332411) (lf 9002758782482003574796) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 40134926016521) (lf 3326229) (lf 12616957972) (lf 40134926016521)) (node (lf 58827831894059) (lf 136352529055796) (lf 7305739413381651562546) (lf 58827831894059)) (node (lf 57730333745221) (lf 1008926174573445160) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500754985) (lf 13154115652) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 87970662170764) (lf 3211591) (lf 6789149506826970382372) (lf 87970662170764)) (node (lf 92487031319405306755432466) (lf 981902379597906006) (lf 891820483728162884) (lf 92487031319405306755432466)) (node (lf 5436465169) (lf 900819985864507444) (lf 5436465169) (lf 5436465169)) (node (lf 1957999) (lf 97859890479112) (lf 1957999) (lf 1957999))) (node (node (lf 1286173) (lf 3539321) (lf 1062939679261327396) (lf 1286173)) (node (lf 12953526441) (lf 7896107262643771342864) (lf 9003074085033454960744) (lf 12953526441)) (node (lf 103367511432038389123694614) (lf 8855392020763685584954) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136355885498580) (lf 891820483057057800) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 352291) (lf 92369915904040) (lf 134152364916786) (lf 352291)) (node (lf 11806492703664705601592) (lf 7822320292945868685340) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140752589668572) (lf 1117015867118256212) (lf 140752589668572) (lf 140752589668572)) (node (lf 14020074998952721350716) (lf 127552744914956) (lf 14020074998952721350716) (lf 14020074998952721350716))))) (node (node (node (node (lf 286739) (lf 2056383) (lf 7453367388276404027404) (lf 286739)) (node (lf 1368103) (lf 927836092177694764) (lf 111063828348996) (lf 1368103)) (node (lf 1613893) (lf 7895981175048344272936) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 90166329114632) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3424553) (lf 945857082320945172) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 1080966176089964602) (lf 7231970454783723536440) (lf 59926403964965)) (node (lf 120410416439435) (lf 1008911881190506540) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835899593) (lf 909830485197799484) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46732801187861) (lf 3424599) (lf 120957285662756) (lf 46732801187861)) (node (lf 64325255864341) (lf 7084252365015470014480) (lf 1098986069003272260) (lf 64325255864341)) (node (lf 133604958691475) (lf 123158724673588) (lf 133604958691475) (lf 133604958691475)) (node (lf 62129722695761) (lf 909817289648668680) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 990895282651873420) (lf 734172510832263184) (lf 11140726822) (lf 990895282651873420)) (node (lf 7010609527555859234970) (lf 9150566924451595370512) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398278219) (lf 9150548936441364922432) (lf 51133398278219) (lf 51133398278219)) (node (lf 2039929) (lf 1044956066809085960) (lf 2039929) (lf 2039929)))) (node (node (node (lf 7158066364012550996100) (lf 17248952545) (lf 76971720179724) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 954870335063883822) (lf 13556711498) (lf 8486322021408760414342)) (node (lf 98530627489893313900199942) (lf 123156577026088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906709733) (lf 76972190007308) (lf 15906709733) (lf 15906709733))) (node (node (lf 774698310208405636) (lf 3326259) (lf 1062957271447273492) (lf 774698310208405636)) (node (lf 130303739125901) (lf 1116998271643877440) (lf 882808886426894396) (lf 130303739125901)) (node (lf 7315480589) (lf 837765192095268910) (lf 7315480589) (lf 7315480589)) (node (lf 7315742763) (lf 1044943972181205062) (lf 7315742763) (lf 7315742763))) (node (node (lf 12282159251) (lf 3309923) (lf 8707691955289546227748) (lf 12282159251)) (node (lf 101717107957927) (lf 8855211853688846254096) (lf 111056580640842) (lf 101717107957927)) (node (lf 64327135158341) (lf 1117012562409111604) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679251) (lf 1044928579017981960) (lf 7852679251) (lf 7852679251))) (node (node (lf 1826977) (lf 1116982327450206224) (lf 882796791798988838) (lf 1826977)) (node (lf 35738221977629) (lf 7600833263271384809500) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810525) (lf 1008926176720928840) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 6936714439023520940044) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 909817289648668692) (lf 1006706695)) (node (lf 101716168335525) (lf 116561319460916) (lf 14764703832) (lf 101716168335525)) (node (lf 48933166964805) (lf 7600959370658021179432) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 882795693293994020) (lf 16040927463) (lf 16040927463))) (node (node (lf 13892706439) (lf 3408193) (lf 1098993765584617492) (lf 13892706439)) (node (lf 131403384971431) (lf 981897979403911246) (lf 990895278289190972) (lf 131403384971431)) (node (lf 100949364644900102929432590) (lf 7896161322331974303790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 925805) (lf 9395339272) (lf 925805) (lf 925805))) (node (node (lf 3959644179) (lf 3178869) (lf 9002893903664964468772) (lf 3959644179)) (node (lf 35737953558569) (lf 7084369458605781860368) (lf 1062964968028831826) (lf 35737953558569)) (node (lf 134704470319301) (lf 1008923976489680950) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121131109) (lf 1062947375842476040) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805813393) (lf 954870333855924252) (lf 990885382684540970) (lf 10805813393)) (node (lf 103916332482716) (lf 123155771719708) (lf 103916332482716) (lf 103916332482716)) (node (lf 123160135155868) (lf 8855419053356566134862) (lf 123160135155868) (lf 123160135155868)) (node (lf 16846250203) (lf 8707628891700623392780) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 9740205152082650513412) (lf 3490077) (lf 655380) (lf 9740205152082650513412)) (node (lf 90068884532267569981440010) (lf 963877534855512118) (lf 846774591849726002) (lf 90068884532267569981440010)) (node (lf 48933703852041) (lf 9150666016837537234984) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642281) (lf 778320) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10738606222) (lf 3244363) (lf 8560036937906308562980) (lf 10738606222)) (node (lf 837769598262853778) (lf 1080981571400237142) (lf 9002902928456405270596) (lf 837769598262853778)) (node (lf 5436416017) (lf 1080963973643681844) (lf 5436416017) (lf 5436416017)) (node (lf 7584210991) (lf 108856348934152) (lf 7584210991) (lf 7584210991))) (node (node (lf 51131384569869) (lf 3391869) (lf 1044925280483475492) (lf 51131384569869)) (node (lf 1116998273120780456) (lf 9150485859658302554128) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 135804116066455) (lf 7822320312737077985344) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 108857020432392) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 878304193193394216) (lf 12348751928) (lf 1400995)) (node (lf 106115557171361) (lf 7822347314543632957468) (lf 106115557171361) (lf 106115557171361)) (node (lf 140752589668512) (lf 9150566962934502342742) (lf 140752589668512) (lf 140752589668512)) (node (lf 1056879) (lf 6936777489418304241676) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1204357) (lf 1958079) (lf 8117450174931155845132) (lf 1204357)) (node (lf 30239724199943) (lf 123156846370860) (lf 120959433146436) (lf 30239724199943)) (node (lf 117111478853765) (lf 9150359772062875484200) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 115455096930312) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 15944059559941) (lf 3260715) (lf 891816085010481172) (lf 15944059559941)) (node (lf 33538124849165) (lf 927847087293972544) (lf 7748515317645549535288) (lf 33538124849165)) (node (lf 1053955576127045770) (lf 1008916279237083180) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789159081) (lf 990895278490615868) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10182981059645083369476) (lf 3277145) (lf 7305712384087305895972) (lf 10182981059645083369476)) (node (lf 64324987297813) (lf 1008892088101863440) (lf 9003074065242245660740) (lf 64324987297813)) (node (lf 8043744303020015894674) (lf 123159127375924) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161132323209296) (lf 1062939679260966920) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 270351) (lf 89619861766160) (lf 127554489745446) (lf 270351)) (node (lf 9224227823600260169882) (lf 6346436651858344083484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 104576584825608357357895706) (lf 9150666030031676768320) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66527500640313) (lf 738667307118788620) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 2483101701) (lf 3162371) (lf 990868890010189836) (lf 2483101701)) (node (lf 22542605918217) (lf 123156980588590) (lf 134153975529546) (lf 22542605918217)) (node (lf 127007486189767) (lf 7379517376979811090472) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443613413) (lf 90166329114644) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3408183) (lf 1062958370958917652) (lf 1171471)) (node (lf 130304812884109) (lf 963880284506996808) (lf 8560172059089269456956) (lf 130304812884109)) (node (lf 7315628113) (lf 1080959575597154350) (lf 7315628113) (lf 7315628113)) (node (lf 15906726091) (lf 115455096979538) (lf 15906726091) (lf 15906726091))) (node (node (lf 14429905047) (lf 3260777) (lf 846766895805202468) (lf 14429905047)) (node (lf 135802102669479) (lf 8855220860888101011472) (lf 990902974870650954) (lf 135802102669479)) (node (lf 64327672078421) (lf 7379562420672666271798) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577896691) (lf 12616957960) (lf 16577896691) (lf 16577896691))) (node (node (lf 1826971) (lf 878296495806578716) (lf 9003074048749571244070) (lf 1826971)) (node (lf 4362575901) (lf 1008900885000323100) (lf 4362575901) (lf 4362575901)) (node (lf 6241869853) (lf 1117015866312949832) (lf 6241869853) (lf 6241869853)) (node (lf 1121531563521933496) (lf 738667310071709708) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4765048839) (lf 3408145) (lf 1062939679260966932) (lf 4765048839)) (node (lf 101166412513444) (lf 119859854393396) (lf 127558113624156) (lf 101166412513444)) (node (lf 57729796874311) (lf 8855337967672552390696) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 990882084351082532) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361898509) (lf 3522881) (lf 134148203937812) (lf 44531361898509)) (node (lf 1071961176664260750) (lf 1117005970372755534) (lf 9002956967253887303740) (lf 1071961176664260750)) (node (lf 131405532684431) (lf 1008923975952810030) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873069) (lf 990868890009567240) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10537361547) (lf 3342709) (lf 8707755005684329529380) (lf 10537361547)) (node (lf 66524279119913) (lf 7822257235954015617040) (lf 9003074072938827055186) (lf 66524279119913)) (node (lf 134155184283858) (lf 7379562422871689527354) (lf 134155184283858) (lf 134155184283858)) (node (lf 66528305913909) (lf 882808885621522440) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1581217) (lf 123156242333724) (lf 103366038880306) (lf 1581217)) (node (lf 516151) (lf 7379535384781250838556) (lf 516151) (lf 516151)) (node (lf 778331) (lf 9150666037728258162766) (lf 778331) (lf 778331)) (node (lf 7852630109) (lf 103363488743436) (lf 7852630109) (lf 7852630109)))) (node (node (node (lf 2885787659) (lf 3490079) (lf 15570108436) (lf 2885787659)) (node (lf 102815948431499) (lf 123158390030390) (lf 7305793456577180106802) (lf 102815948431499)) (node (lf 127556839325892) (lf 864785690750517292) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807456308923179341512744) (lf 15570108511) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5570207763) (lf 3408207) (lf 6789167521225479897124) (lf 5570207763)) (node (lf 8929061901273685835922) (lf 123159933640794) (lf 8707773037675025088580) (lf 8929061901273685835922)) (node (lf 1728595) (lf 927843783054671924) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 120952453234696) (lf 16175194347) (lf 16175194347))) (node (node (lf 85837127663780156267462668) (lf 3506557) (lf 8707908128071660404772) (lf 85837127663780156267462668)) (node (lf 67623924949035) (lf 1008919575892967440) (lf 67623924949035) (lf 67623924949035)) (node (lf 1108007568553853078) (lf 8855337980866691924032) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798679) (lf 1044943972181000200) (lf 7986798679) (lf 7986798679))) (node (node (lf 55528894341157) (lf 981877088682983464) (lf 134152767569976) (lf 55528894341157)) (node (lf 9445602264933595545760) (lf 7896161312436369653788) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 106994141370981130044981282) (lf 1080987070501879898) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007711) (lf 7305739392490930634764) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1204359) (lf 1056881) (lf 8560181039900245147660) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 1080971124496269356) (lf 13288210502) (lf 88859811120682653817520134)) (node (lf 954873085387358340) (lf 1008901985317273640) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047258181) (lf 129749620613128) (lf 7047258181) (lf 7047258181))) (node (node (lf 3020136461) (lf 3457325) (lf 1062952873400696852) (lf 3020136461)) (node (lf 11068316684945203691532) (lf 981890282822516800) (lf 7748542339243313807416) (lf 11068316684945203691532)) (node (lf 6241787979) (lf 1008922876306948140) (lf 6241787979) (lf 6241787979)) (node (lf 8855486620552901755048) (lf 107758515585092) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3691175955) (lf 3490139) (lf 8560090981101837107236) (lf 3691175955)) (node (lf 31339772796967) (lf 7379454313390888255504) (lf 990900775847329862) (lf 31339772796967)) (node (lf 1744981) (lf 123159530078260) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 91264834125832) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 778267) (lf 878307490117713936) (lf 8707664934791293583398) (lf 778267)) (node (lf 35738222026781) (lf 7600815248872875294748) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733373595) (lf 7896161336625625464904) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643491687329514818043960) (lf 76971719688204) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 8560280119092047478796) (lf 2483200005)) (node (lf 57727112241161) (lf 107214597963828) (lf 15570108496) (lf 57727112241161)) (node (lf 127008023109831) (lf 7379535391378320605224) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547813) (lf 111057050353684) (lf 16443547813) (lf 16443547813))) (node (node (lf 3154239495) (lf 3359035) (lf 1062960569982205972) (lf 3154239495)) (node (lf 1062952877763674252) (lf 123158725681224) (lf 891816085681651772) (lf 1062952877763674252)) (node (lf 6241689613) (lf 8855256906177794457646) (lf 6241689613) (lf 6241689613)) (node (lf 16846250187) (lf 120952655151192) (lf 16846250187) (lf 16846250187))) (node (node (lf 1507478) (lf 3375473) (lf 7305793448880598712356) (lf 1507478)) (node (lf 9076653869361651925158) (lf 900799095143563280) (lf 120952453791824) (lf 9076653869361651925158)) (node (lf 64327403610133) (lf 9150449851752004452406) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 655368) (lf 16577880275) (lf 16577880275))) (node (node (lf 1564815) (lf 819744752848519196) (lf 111062083518506) (lf 1564815)) (node (lf 4094009373) (lf 8855220867485170778140) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 1008922878588649550) (lf 6241820701) (lf 6241820701)) (node (lf 1007731) (lf 8707601870102859120652) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11208417415) (lf 3178773) (lf 11408850964) (lf 11208417415)) (node (lf 127555698237606) (lf 131954482479156) (lf 134155988795496) (lf 127555698237606)) (node (lf 57729259986953) (lf 1008922876038512680) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1062940778773078054) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389073414974177288) (lf 3260741) (lf 1099005860212703252) (lf 10035389073414974177288)) (node (lf 32439284441139) (lf 123159530725460) (lf 8707854098070271393852) (lf 32439284441139)) (node (lf 1071978770998018190) (lf 1080987067549089838) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1080994218402152620) (lf 90162369560584) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14698111123) (lf 3424633) (lf 8707773020082839044132) (lf 14698111123)) (node (lf 136902151184567) (lf 7600923328666862616592) (lf 1062977062656868440) (lf 136902151184567)) (node (lf 1761367) (lf 8855301948771138011194) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 990895278289027080) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 15101075617) (lf 1080971123422527516) (lf 11946098738) (lf 15101075617)) (node (lf 1564855) (lf 7379562406379015110684) (lf 1564855) (lf 1564855)) (node (lf 1827035) (lf 9150548947436481200212) (lf 1827035) (lf 1827035)) (node (lf 14020102023849557459036) (lf 9395896332) (lf 14020102023849557459036) (lf 14020102023849557459036)))) (node (node (node (lf 10403029131) (lf 3260709) (lf 97861903990804) (lf 10403029131)) (node (lf 129205167055019) (lf 864793393975787578) (lf 7748542335944778924082) (lf 129205167055019)) (node (lf 15570903238) (lf 123156845461548) (lf 15570903238) (lf 15570903238)) (node (lf 136905372803303) (lf 882803389875388466) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013723795) (lf 3162451) (lf 101166076067876) (lf 12013723795)) (node (lf 64325524299827) (lf 131956429316208) (lf 1044942872669454404) (lf 64325524299827)) (node (lf 102158438002440724053245970) (lf 1116994970222805044) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943823) (lf 747687700647411720) (lf 16040943823) (lf 16040943823))) (node (node (lf 121508719730843) (lf 3408255) (lf 6936741474914936373286) (lf 121508719730843)) (node (lf 103916399648939) (lf 8855391997673941401616) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426882121) (lf 1008919579114192960) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130775) (lf 127550328799240) (lf 16712130775) (lf 16712130775))) (node (node (lf 88255274414891845003001860) (lf 1116985077504344104) (lf 12617121852) (lf 88255274414891845003001860)) (node (lf 565315) (lf 1008923974744850460) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 105015306608690) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 7231970430594467725324) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 155653) (lf 2105535) (lf 8707709956493916209164) (lf 155653)) (node (lf 8412490009117514285188) (lf 878301994438541356) (lf 129754989428796) (lf 8412490009117514285188)) (node (lf 1630403) (lf 7084324435803647606824) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 4228022280) (lf 1892515) (lf 1892515))) (node (node (lf 11476885643) (lf 3309863) (lf 1098976173398310932) (lf 11476885643)) (node (lf 1417261) (lf 981891933633462330) (lf 8707854092572713254962) (lf 1417261)) (node (lf 7181393995) (lf 7822257251347178405932) (lf 7181393995) (lf 7181393995)) (node (lf 136905372803301) (lf 101161445818424) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 945853788618670227) (lf 3424597) (lf 11006509092) (lf 945853788618670227)) (node (lf 64325524332597) (lf 6346382602065745772560) (lf 9002956971651933814852) (lf 64325524332597)) (node (lf 118211795902611) (lf 1116998268757737524) (lf 118211795902611) (lf 118211795902611)) (node (lf 8855513644349823500462) (lf 846766893925957640) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 846764701413228684) (lf 10939293748) (lf 107763280150566) (lf 846764701413228684)) (node (lf 138001394393243) (lf 9150548910053085855760) (lf 138001394393243) (lf 138001394393243)) (node (lf 12691900403601495457864) (lf 9150539929242110165056) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577781943) (lf 120952453791752) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597579) (lf 17249018097) (lf 8117477196528920117260) (lf 1597579)) (node (lf 6715398561535624495238) (lf 864786796906020910) (lf 129755660517446) (lf 6715398561535624495238)) (node (lf 47834058006599) (lf 954855485616848936) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 891789698409218060) (lf 7852564549) (lf 7852564549))) (node (node (lf 95118293049477) (lf 3227955) (lf 107758045659156) (lf 95118293049477)) (node (lf 130303739125925) (lf 1080969474624847936) (lf 9003074058645175894072) (lf 130303739125925)) (node (lf 5033730061) (lf 1080987067414872108) (lf 5033730061) (lf 5033730061)) (node (lf 7449976939) (lf 945864779774967878) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237127) (lf 3195235) (lf 7453313358275015016484) (lf 1237127)) (node (lf 93696104730989123407855654) (lf 774698304234946576) (lf 8707854103567829532742) (lf 93696104730989123407855654)) (node (lf 51132995625029) (lf 1117010363385823284) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663525096) (lf 909820588183601160) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1319063) (lf 123156242235408) (lf 8117414160427787976742) (lf 1319063)) (node (lf 4094124077) (lf 6862963500321660567580) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675162) (lf 8043744296414825070664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456441) (lf 90169349013516) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 13221798021) (lf 3408135) (lf 801730896981164052) (lf 13221798021)) (node (lf 10920940896786378440740) (lf 109964249595956) (lf 127557442535506) (lf 10920940896786378440740)) (node (lf 8486466157489704943750) (lf 1008911880922071080) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 129749620613140) (lf 7047274535) (lf 7047274535))) (node (node (lf 11745222795) (lf 3522875) (lf 134148203872276) (lf 11745222795)) (node (lf 11142328850567594852366) (lf 954876381639639118) (lf 8707773033276978577468) (lf 11142328850567594852366)) (node (lf 1695823) (lf 8855301942174068244526) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 1062977062656868447) (lf 7584194667) (lf 7584194667))) (node (node (lf 1946378251) (lf 3539313) (lf 8117450188125295378468) (lf 1946378251)) (node (lf 35737953558581) (lf 123154966413328) (lf 1098999263142838352) (lf 35737953558581)) (node (lf 102762974726246480931749908) (lf 8855392018564662329398) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056519836713138) (lf 15838576648) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4362346525) (lf 900809546141335580) (lf 129753781469226) (lf 4362346525)) (node (lf 105565801365676) (lf 927827290380206108) (lf 105565801365676) (lf 105565801365676)) (node (lf 123709890928797) (lf 8855401038958056620110) (lf 123709890928797) (lf 123709890928797)) (node (lf 8255135803) (lf 93467883945996) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 9740061023700435124228) (lf 3375389) (lf 13153894420) (lf 9740061023700435124228)) (node (lf 90068884532267570048622626) (lf 878304194132918326) (lf 7453313365971596410930) (lf 90068884532267570048622626)) (node (lf 48933166948361) (lf 8855419032465845207080) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731273269289) (lf 13556768842) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 87970662170764) (lf 3227975) (lf 6936723459416915230756) (lf 87970662170764)) (node (lf 102816619585683) (lf 123159664943190) (lf 891820484265033796) (lf 102816619585683)) (node (lf 44535523123217) (lf 954863182198259764) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584211051) (lf 101158828015624) (lf 7584211051) (lf 7584211051))) (node (node (lf 33537050976269) (lf 3187075) (lf 1098968476817162276) (lf 33537050976269)) (node (lf 136902151184553) (lf 8043681215233716191248) (lf 136902151184553) (lf 136902151184553)) (node (lf 135804116164807) (lf 8043744288718243676218) (lf 135804116164807) (lf 135804116164807)) (node (lf 1117027414004498644) (lf 107757508788232) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 417827) (lf 819747502097350696) (lf 103366441533496) (lf 417827)) (node (lf 96718788228421268288241696) (lf 8043681221830785957916) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709958095008) (lf 9150666041026793046100) (lf 123709958095008) (lf 123709958095008)) (node (lf 14020102020550485573692) (lf 129751768203276) (lf 14020102020550485573692) (lf 14020102020550485573692))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023663) (lf 882782498147827724) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 954857689941966892) (lf 13153992772) (lf 30239724216359)) (node (lf 5704851525) (lf 8043555127638289121320) (lf 5704851525) (lf 5704851525)) (node (lf 1990851) (lf 778248) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3506473) (lf 1062950674377408532) (lf 1155085)) (node (lf 33538124898317) (lf 1080971125435793466) (lf 7305757431078695960632) (lf 33538124898317)) (node (lf 129207314768011) (lf 8855301941074556616748) (lf 129207314768011) (lf 129207314768011)) (node (lf 128108474212521) (lf 945859282216828988) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10182836931262867980292) (lf 3490135) (lf 127554355527716) (lf 10182836931262867980292)) (node (lf 33538661720085) (lf 7379400270195359711248) (lf 8707854102468317904964) (lf 33538661720085)) (node (lf 133605361377491) (lf 1080973869248479284) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323242088) (lf 90165322481672) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 990895282853224588) (lf 756694357259911184) (lf 115459861659686) (lf 990895282853224588)) (node (lf 9224227824150620029098) (lf 1080987065535823888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398212635) (lf 1008926176184057920) (lf 51133398212635) (lf 51133398212635)) (node (lf 66528306077785) (lf 1062977062656868360) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1089541) (lf 17248952513) (lf 1062926485121794060) (lf 1089541)) (node (lf 8486322024707295297670) (lf 963865988708352046) (lf 120959835799626) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 1080956277062271016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443580645) (lf 990868890211549196) (lf 16443580645) (lf 16443580645))) (node (node (lf 774704907479523466) (lf 3375413) (lf 1098986069003108372) (lf 774704907479523466)) (node (lf 103915460010125) (lf 1116999922857476160) (lf 7748515319844572790844) (lf 103915460010125)) (node (lf 6241787973) (lf 900815587817979950) (lf 6241787973) (lf 6241787973)) (node (lf 7181262891) (lf 111057050468426) (lf 7181262891) (lf 7181262891))) (node (node (lf 14429642899) (lf 3342691) (lf 7231970443788607258660) (lf 14429642899)) (node (lf 101717107957911) (lf 783705503489703952) (lf 990902974870585418) (lf 101717107957911)) (node (lf 46734814781461) (lf 131956428636212) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679219) (lf 1062942977795899400) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269911) (lf 756694358065217564) (lf 8707773021182350671910) (lf 1269911)) (node (lf 4362575925) (lf 7822194192156302082076) (lf 4362575925) (lf 4362575925)) (node (lf 6241869909) (lf 8855419050058031251528) (lf 6241869909) (lf 6241869909)) (node (lf 141303956185273) (lf 7231862344203410636812) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1543577607) (lf 3293449) (lf 90165322481684) (lf 1543577607)) (node (lf 128104447402149) (lf 117658683621428) (lf 15570108504) (lf 128104447402149)) (node (lf 57729259987013) (lf 7896107275837910876200) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 909817291058266148) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892968591) (lf 3440961) (lf 120952453791764) (lf 13892968591)) (node (lf 131403384938639) (lf 123159128072270) (lf 1044938474622943292) (lf 131403384938639)) (node (lf 131405532717255) (lf 1008922876441165870) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194605) (lf 846753699786227720) (lf 7584194605) (lf 7584194605))) (node (node (lf 3959644171) (lf 3195253) (lf 7453376408669798318116) (lf 3959644171)) (node (lf 66524816023607) (lf 1008906381753237520) (lf 1098993765584666706) (lf 66524816023607)) (node (lf 134705007206597) (lf 1008926175512969270) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 1098976173398310920) (lf 8121131093) (lf 8121131093))) (node (node (lf 12953329821) (lf 963877533110681628) (lf 1062942977796210730) (lf 12953329821)) (node (lf 105565801250972) (lf 1080949679992504348) (lf 105565801250972) (lf 105565801250972)) (node (lf 121510666338460) (lf 9150566958536455831630) (lf 121510666338460) (lf 121510666338460)) (node (lf 16846250171) (lf 9002776796880513089548) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740205152083120300038) (lf 3522845) (lf 14093533204) (lf 9740205152083120300038)) (node (lf 102816082665643) (lf 981884785264377910) (lf 846774592386596914) (lf 102816082665643)) (node (lf 57729796874249) (lf 7822203208151649861676) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 14093639762) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10738606220) (lf 3391821) (lf 8707610890496253411364) (lf 10738606220)) (node (lf 1089973376620322978) (lf 1117010366271782998) (lf 909834882237677636) (lf 1089973376620322978)) (node (lf 7583965201) (lf 1116992771199516724) (lf 7583965201) (lf 7583965201)) (node (lf 7449927759) (lf 111055640625160) (lf 7449927759) (lf 7449927759))) (node (node (lf 85835946946058649289785356) (lf 3416479) (lf 1062939679261392932) (lf 85835946946058649289785356)) (node (lf 1531963) (lf 7822347307946563190800) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951430) (lf 7896107289032050409536) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147495) (lf 945864778902454280) (lf 8121147495) (lf 8121147495))) (node (node (lf 1466531) (lf 864783498371137576) (lf 120958627840056) (lf 1466531)) (node (lf 141300197728441) (lf 8043708243428550230044) (lf 141300197728441) (lf 141300197728441)) (node (lf 843877) (lf 1080987070233444438) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 7305712370893166362636) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1335429) (lf 9445859000902036996286) (lf 8707745985290935238668) (lf 1335429)) (node (lf 56628540203047) (lf 123156845584428) (lf 127556503011396) (lf 56628540203047)) (node (lf 125907571875973) (lf 783718697629237288) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 6376062984) (lf 1876069) (lf 1876069))) (node (node (lf 24740957921293) (lf 3309867) (lf 103359462211604) (lf 24740957921293)) (node (lf 59927477723173) (lf 927848738507571264) (lf 9002893914660080746552) (lf 59927477723173)) (node (lf 1053962173196812426) (lf 8855337969871575646252) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835670185) (lf 891820484734795844) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 83418980840616371454885892) (lf 3342681) (lf 801730898994544676) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337380) (lf 6346436645261274316816) (lf 8707773038774536716358) (lf 93091568025198314593337380)) (node (lf 8929188018558074372242) (lf 1080977167783411764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380161132188991568) (lf 11140382728) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 778273) (lf 819744752043212816) (lf 129753513033766) (lf 778273)) (node (lf 1548349) (lf 756690502795198492) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 8043708267617806041160) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943320) (lf 9395404812) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 1044912086343942156) (lf 4630585349)) (node (lf 57727112241189) (lf 1080959579020197934) (lf 14093533264) (lf 57727112241189)) (node (lf 113812943986823) (lf 1008906383363850280) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906676933) (lf 103360468844564) (lf 15906676933) (lf 15906676933))) (node (node (lf 1140973575) (lf 3424567) (lf 945866977925742612) (lf 1140973575)) (node (lf 846771849111306380) (lf 981894680869027912) (lf 8707746011679214305340) (lf 846771849111306380)) (node (lf 6241787917) (lf 1116988373152989230) (lf 6241787917) (lf 6241787917)) (node (lf 15906726059) (lf 990907373118521426) (lf 15906726059) (lf 15906726059))) (node (node (lf 12349341846) (lf 3309929) (lf 8117414159328276348964) (lf 12349341846)) (node (lf 135802102669463) (lf 819734300642934800) (lf 1098989367538155594) (lf 135802102669463)) (node (lf 51133264076821) (lf 7822284278442500816950) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846332147) (lf 13153894408) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237135) (lf 783715955829489692) (lf 103365502009386) (lf 1237135)) (node (lf 33538661785629) (lf 8855211860285916020764) (lf 33538661785629) (lf 33538661785629)) (node (lf 6241869853) (lf 9150666034429723279432) (lf 6241869853) (lf 6241869853)) (node (lf 1153058410315186360) (lf 7748371178268217606156) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 79187223900077411688054791) (lf 3457297) (lf 1098968476816801812) (lf 79187223900077411688054791)) (node (lf 1044936279962468516) (lf 15033720884) (lf 129757136912476) (lf 1044936279962468516)) (node (lf 44535120453641) (lf 9150485872852442087464) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1062939679261450276) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 3547567) (lf 1062970465587003412) (lf 44531361898505)) (node (lf 1071961176664227982) (lf 963886881576763476) (lf 1044938474623008828) (lf 1071961176664227982)) (node (lf 1071978770998051014) (lf 8855401021365870575662) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 132507057823917) (lf 1044912086343319560) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12550643867) (lf 3252619) (lf 7748542328248197529636) (lf 12550643867)) (node (lf 66524816023593) (lf 1008908580776525840) (lf 1044956066809086040) (lf 66524816023593)) (node (lf 134154714497220) (lf 7822284280641524072506) (lf 134154714497220) (lf 134154714497220)) (node (lf 7852564533) (lf 891816085010481160) (lf 7852564533) (lf 7852564533))) (node (node (lf 1843361) (lf 123155771842588) (lf 107764085456946) (lf 1843361)) (node (lf 516143) (lf 7822257242551085383708) (lf 516143) (lf 516143)) (node (lf 778327) (lf 8043744303011894837332) (lf 778327) (lf 778327)) (node (lf 7852630077) (lf 107761535320076) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 5033271307) (lf 3522847) (lf 15838576660) (lf 5033271307)) (node (lf 129205167038635) (lf 1080963977066709046) (lf 7748515314347014651954) (lf 129205167038635)) (node (lf 13490503876) (lf 900814488306352172) (lf 13490503876) (lf 13490503876)) (node (lf 108807751456828358694338600) (lf 15838576735) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3422740499) (lf 3457359) (lf 765702101975515172) (lf 3422740499)) (node (lf 31339638579221) (lf 1080983768276009050) (lf 9002920942854914785348) (lf 31339638579221)) (node (lf 50033618231379) (lf 954865381221548084) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194343) (lf 127550328307720) (lf 16175194343) (lf 16175194343))) (node (node (lf 85837127663781805736230924) (lf 3539325) (lf 9003056033251550101540) (lf 85837127663781805736230924)) (node (lf 94905178124558541550665770) (lf 7896161305839299887120) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798001593970114710) (lf 9150485886046581620800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 1062958370958917640) (lf 7986667575) (lf 7986667575))) (node (node (lf 88253503491431971867082756) (lf 123156576927779) (lf 107764756545596) (lf 88253503491431971867082756)) (node (lf 1153027620231151776) (lf 1008922875233206300) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892581) (lf 1117015867520909402) (lf 1892581) (lf 1892581)) (node (lf 974959) (lf 828739302619283468) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1335431) (lf 1056833) (lf 8707754992490189996044) (lf 1335431)) (node (lf 100617059377319) (lf 1116987276527599660) (lf 115462009143366) (lf 100617059377319)) (node (lf 1026930679425286276) (lf 819747494782468136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258149) (lf 76972189450252) (lf 7047258149) (lf 7047258149))) (node (node (lf 95117487743115) (lf 3359023) (lf 1098981670956531732) (lf 95117487743115)) (node (lf 11068532865973856059404) (lf 981891934036115520) (lf 945857082321141816) (lf 11068532865973856059404)) (node (lf 7315529803) (lf 8855392013067104190508) (lf 7315529803) (lf 7315529803)) (node (lf 9150634525732254580904) (lf 990899676537126980) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3691175943) (lf 3539291) (lf 8707664933691781955620) (lf 3691175943)) (node (lf 30239992635415) (lf 7600815242275805528080) (lf 1044943972181082182) (lf 30239992635415)) (node (lf 51133264076883) (lf 1080980466318344244) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153054011731837160) (lf 1044926379994693640) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 188431) (lf 927831143100301328) (lf 9002812839971183280166) (lf 188431)) (node (lf 4362575931) (lf 1008898685977034780) (lf 4362575931) (lf 4362575931)) (node (lf 138003407855819) (lf 8043735289215570313288) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445145505848) (lf 1044912086343385100) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 8707854071681992327180) (lf 4630683653)) (node (lf 31338833158153) (lf 102265520603188) (lf 15838576720) (lf 31338833158153)) (node (lf 8486466157489772093634) (lf 1008908582387138600) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15369543845) (lf 115455096930324) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301985295) (lf 3391803) (lf 1098989367538040852) (lf 5301985295)) (node (lf 8707709974640019669132) (lf 1080973869248479267) (lf 8560181066288524214332) (lf 8707709974640019669132)) (node (lf 7315431437) (lf 1008908582789791790) (lf 7315431437) (lf 7315431437)) (node (lf 16846250155) (lf 127550328922200) (lf 16846250155) (lf 16846250155))) (node (node (lf 12349341846) (lf 3408241) (lf 7453367401470543560740) (lf 12349341846)) (node (lf 9076653869361651925142) (lf 927820693310439440) (lf 127550328864848) (lf 9076653869361651925142)) (node (lf 64327672045637) (lf 7822320307239519846454) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 14093533192) (lf 16577880243) (lf 16577880243))) (node (node (lf 1826959) (lf 878301993364799516) (lf 11409162282) (lf 1826959)) (node (lf 106115557187757) (lf 819740897712701468) (lf 106115557187757) (lf 106115557187757)) (node (lf 761885) (lf 8855392031758801862734) (lf 761885) (lf 761885)) (node (lf 1007723) (lf 9002749775282748817420) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13355901063) (lf 3195157) (lf 1062942977795899412) (lf 13355901063)) (node (lf 127555698237604) (lf 136347495333923) (lf 134156257230956) (lf 127555698237604)) (node (lf 48933703852101) (lf 8855392010868080934952) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 93464864423978) (lf 1908841) (lf 1908841))) (node (node (lf 10035389081661512728588) (lf 3293509) (lf 1099008059235991572) (lf 10035389081661512728588)) (node (lf 63225878470707) (lf 123159530987604) (lf 9003002003250161090620) (lf 63225878470707)) (node (lf 8781650092016033906830) (lf 1117015864568119342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957302050988) (lf 91262015406088) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 12550627467) (lf 3449251) (lf 90165859713060) (lf 12550627467)) (node (lf 12416639145) (lf 1008911879311458320) (lf 1099005860212703320) (lf 12416639145)) (node (lf 48934106587207) (lf 7822320309438543102010) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641205973) (lf 1044938474622779400) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1335331) (lf 1116982328255512604) (lf 120958225186866) (lf 1335331)) (node (lf 1564847) (lf 7822284264148849655836) (lf 1564847) (lf 1564847)) (node (lf 1827031) (lf 1008926177526235220) (lf 1827031) (lf 1827031)) (node (lf 14020102023849557459004) (lf 115458116829196) (lf 14020102023849557459004) (lf 14020102023849557459004)))) (node (node (node (lf 11476770955) (lf 3309861) (lf 945853783786012692) (lf 11476770955)) (node (lf 6862972516324592599178) (lf 878307492936286266) (lf 990889780731052082) (lf 6862972516324592599178)) (node (lf 15570903236) (lf 1080958476085526572) (lf 15570903236) (lf 15570903236)) (node (lf 132506789404873) (lf 990889780932476978) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161207443) (lf 3195219) (lf 103365099356196) (lf 14161207443)) (node (lf 29140480991253) (lf 136354475565176) (lf 1062957271447371844) (lf 29140480991253)) (node (lf 102158438020455122562727954) (lf 900825483422728244) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943791) (lf 765702099425329160) (lf 16040943791) (lf 16040943791))) (node (node (lf 103914654638221) (lf 3473791) (lf 8707628905994274553894) (lf 103914654638221)) (node (lf 103916399648923) (lf 9150539902853831098384) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526426865737) (lf 9150512907644345892928) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130743) (lf 129749620490248) (lf 16712130743) (lf 16712130743))) (node (node (lf 88255274414894044026257412) (lf 783720904101576748) (lf 115461338054716) (lf 88255274414894044026257412)) (node (lf 581699) (lf 1008926173768138780) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 105015977697340) (lf 1876131) (lf 1876131)) (node (lf 2105595) (lf 7305757406889440149516) (lf 2105595) (lf 2105595)))))) (node (node (node (node (node (lf 90119) (lf 2056439) (lf 9002857861673805905932) (lf 90119)) (node (lf 1026913085091496068) (lf 837764099630121004) (lf 134153036005436) (lf 1026913085091496068)) (node (lf 1663171) (lf 7379472340983537303592) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 6375505928) (lf 1990891) (lf 1990891))) (node (node (lf 13624369291) (lf 3326247) (lf 882806686598234132) (lf 13624369291)) (node (lf 33538124898341) (lf 123157785894970) (lf 9003056040948131495986) (lf 33538124898341)) (node (lf 99740291233317385788735498) (lf 7379562415175108132908) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132506789388489) (lf 1044936275599810616) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 29139004465171) (lf 3359063) (lf 115459727441956) (lf 29139004465171)) (node (lf 31339638464533) (lf 702640710196887568) (lf 1044942872669519940) (lf 31339638464533)) (node (lf 133605361361107) (lf 954873077803057204) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974385) (lf 882795691481792520) (lf 1974385) (lf 1974385))) (node (node (lf 990879889489084556) (lf 109964249595939) (lf 108862791794726) (lf 990879889489084556)) (node (lf 102816351084699) (lf 1008926172962832400) (lf 102816351084699) (lf 102816351084699)) (node (lf 1549304248486494280) (lf 8043744292016778559552) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 16577650871) (lf 127550328864776) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1335443) (lf 17249018081) (lf 8707773006888699510796) (lf 1335443)) (node (lf 8486322024707362447522) (lf 878307492130979886) (lf 134153707094086) (lf 8486322024707362447522)) (node (lf 56630687883271) (lf 963862685005807656) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852564517) (lf 909804096918732812) (lf 7852564517) (lf 7852564517))) (node (node (lf 6346382602072256233604) (lf 3277107) (lf 990899676335603732) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 1080969471201927232) (lf 7305793462074738245692) (lf 103915460059277)) (node (lf 7315628107) (lf 1117015864433901612) (lf 7315628107) (lf 7315628107)) (node (lf 8255283307) (lf 108858027212870) (lf 8255283307) (lf 8255283307))) (node (node (lf 1499287) (lf 3228003) (lf 828752496758816804) (lf 1499287)) (node (lf 93696104730989123407855638) (lf 7379472327789397770256) (lf 8707908146763358076998) (lf 93696104730989123407855638)) (node (lf 64327672045651) (lf 123159932780596) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986913395) (lf 93464394285064) (lf 7986913395) (lf 7986913395))) (node (node (lf 1319055) (lf 123158389719056) (lf 8560136018197622521894) (lf 1319055)) (node (lf 4094124061) (lf 7084324429206577840156) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029609626) (lf 1008923977697640520) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 6567779557548658819084) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 107763146522757) (lf 3457287) (lf 882795691481792532) (lf 107763146522757)) (node (lf 10920940896786378440712) (lf 113262784528436) (lf 129756465823826) (lf 10920940896786378440712)) (node (lf 1646665) (lf 8855301938875533361192) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 11006369828) (lf 7986798631) (lf 7986798631))) (node (node (lf 13892706443) (lf 3350935) (lf 115454627168276) (lf 13892706443)) (node (lf 11142328850567594819598) (lf 954876383787122766) (lf 9002920938456868274236) (lf 11142328850567594819598)) (node (lf 44535523139655) (lf 7822320302841473335342) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194667) (lf 76967156219912) (lf 7584194667) (lf 7584194667))) (node (node (lf 3959660571) (lf 3424627) (lf 8560172045895129923620) (lf 3959660571)) (node (lf 31339772813353) (lf 1080943082922737680) (lf 990907372917162066) (lf 31339772813353)) (node (lf 121510330785989) (lf 9150539923744552026166) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 16375513096) (lf 2007157) (lf 2007157))) (node (node (lf 4362346513) (lf 900827138327379996) (lf 134151828045866) (lf 4362346513)) (node (lf 105565801365660) (lf 954848888547082268) (lf 105565801365660) (lf 105565801365660)) (node (lf 123160135155924) (lf 9150548944137946316878) (lf 123160135155924) (lf 123160135155924)) (node (lf 16846315739) (lf 765688907835981836) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 9740205138888510980100) (lf 3391773) (lf 13288128532) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 864791194952532022) (lf 7748461271151486107698) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 1080987067146436648) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454227497) (lf 655423) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9731948684) (lf 3260743) (lf 7453232293481722200100) (lf 9731948684)) (node (lf 133603213631667) (lf 123159665205334) (lf 8560181070686570725444) (lf 133603213631667)) (node (lf 62127843434513) (lf 963870381587218484) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211047) (lf 103358119706632) (lf 7584211047) (lf 7584211047))) (node (node (lf 51129237020685) (lf 3219847) (lf 8707809048879858073636) (lf 51129237020685)) (node (lf 16711688377) (lf 1008916277358034960) (lf 16711688377) (lf 16711688377)) (node (lf 118211661586583) (lf 1008923976758116410) (lf 118211661586583) (lf 118211661586583)) (node (lf 134706416615636) (lf 107758045659144) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1351843) (lf 878301994170105896) (lf 107764488110136) (lf 1351843)) (node (lf 11806492703664705601568) (lf 1008916278163341340) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1153045214564941984) (lf 1008926177660452950) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056891) (lf 134149814779916) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1106053) (lf 2023615) (lf 7748515293456293724172) (lf 1106053)) (node (lf 56628003282983) (lf 954870334929666092) (lf 115461874925636) (lf 56628003282983)) (node (lf 97926681115941660810297348) (lf 1008900885805629480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 107758515421192) (lf 1990819) (lf 1990819))) (node (node (lf 15944059559947) (lf 3162411) (lf 1098979471933243412) (lf 15944059559947)) (node (lf 59927477723179) (lf 1116999922454822970) (lf 7748479288848530505784) (lf 59927477723179)) (node (lf 1053962173398212802) (lf 9150449846254446313516) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803273) (lf 103360469073980) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10182981046450943836164) (lf 3178841) (lf 129753378816036) (lf 10182981046450943836164)) (node (lf 64325524299813) (lf 7822122127965194256400) (lf 9003002007648207601732) (lf 64325524299813)) (node (lf 133605361344659) (lf 1117002666804314164) (lf 133605361344659) (lf 133605361344659)) (node (lf 13577312605488510992464) (lf 90165859352584) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 270363) (lf 774708755769425936) (lf 11140792358) (lf 270363)) (node (lf 9224227824150620029082) (lf 1117015862554853392) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961290) (lf 1080987068757049408) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528306077753) (lf 1099005860212703240) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 872488965) (lf 17248821441) (lf 1098955282677628940) (lf 872488965)) (node (lf 1384489) (lf 963877534318641198) (lf 127556905664586) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1116985074618105896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 1044912086343999500) (lf 15638241477) (lf 15638241477))) (node (node (lf 774704907278172292) (lf 3424565) (lf 909835981346619412) (lf 774704907278172292)) (node (lf 130304812884133) (lf 954873077803057187) (lf 882808886963765308) (lf 130304812884133)) (node (lf 7315529797) (lf 954858784151732270) (lf 7315529797) (lf 7315529797)) (node (lf 16040960235) (lf 1044946171204460618) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159239) (lf 3178857) (lf 7305757420083579682852) (lf 12282159239)) (node (lf 135802102669491) (lf 7084333429808762830864) (lf 1062960569982255178) (lf 135802102669491)) (node (lf 64327135158293) (lf 136354475212852) (lf 64327135158293) (lf 64327135158293)) (node (lf 7718199347) (lf 11945787400) (lf 7718199347) (lf 7718199347))) (node (node (lf 1269903) (lf 878294296783290396) (lf 91265371340838) (lf 1269903)) (node (lf 35738221912093) (lf 7895981168451274506268) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241869909) (lf 9150566955237920948296) (lf 6241869909) (lf 6241869909)) (node (lf 1153058410315284712) (lf 7305649320498383061004) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 2617319431) (lf 3326217) (lf 90165859352596) (lf 2617319431)) (node (lf 128105521160359) (lf 117660831105076) (lf 15838576728) (lf 128105521160359)) (node (lf 40136939708425) (lf 8043681228427855724584) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 945846088077295652) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600842263877932630150) (lf 3473729) (lf 127550328864788) (lf 7600842263877932630150)) (node (lf 855780147877691534) (lf 123159128334414) (lf 1062952873400860732) (lf 855780147877691534)) (node (lf 113813078204559) (lf 8855392014166615818286) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194605) (lf 891789696731021320) (lf 7584194605) (lf 7584194605))) (node (node (lf 6107389979) (lf 3277173) (lf 891802892078989348) (lf 6107389979)) (node (lf 35737953542185) (lf 9150404794865009737744) (lf 9003002015344788996178) (lf 35737953542185)) (node (lf 1098999269653364932) (lf 1117015865104990262) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131061) (lf 101160438923272) (lf 8121131061) (lf 8121131061))) (node (node (lf 15100813469) (lf 981874339434151964) (lf 9003074050948594499626) (lf 15100813469)) (node (lf 532543) (lf 1116978477548339228) (lf 532543) (lf 532543)) (node (lf 123160135106716) (lf 1080987069696573518) (lf 123160135106716) (lf 123160135106716)) (node (lf 16846119099) (lf 97865930522636) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9740205152083120300036) (lf 3359007) (lf 720916) (lf 9740205152083120300036)) (node (lf 96218878664843) (lf 981891933365026870) (lf 8707709977384637136946) (lf 96218878664843)) (node (lf 57730333745161) (lf 819749693805723692) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 778328) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1204243) (lf 3490125) (lf 9002758795676143108132) (lf 1204243)) (node (lf 1089971177395601554) (lf 1117010368419266646) (lf 7748542345840383574084) (lf 1089971177395601554)) (node (lf 62127843385361) (lf 864793387331960884) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449927727) (lf 5368872968) (lf 7449927727) (lf 7449927727))) (node (node (lf 85837127663781805736280084) (lf 3441021) (lf 1098968476817227812) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 7896134284241535614992) (lf 33539064487979) (lf 33539064487979)) (node (lf 999917328870719638) (lf 8043681241621995257920) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147479) (lf 108857557303304) (lf 8121147479) (lf 8121147479))) (node (node (lf 1351717) (lf 900827139132686376) (lf 127555697705016) (lf 1351717)) (node (lf 869299194305118368) (lf 1008919576698273820) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942181) (lf 1117015867252473942) (lf 942181) (lf 942181)) (node (lf 1007735) (lf 7748434228663000907788) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1597573) (lf 2105473) (lf 9002893890470824935436) (lf 1597573)) (node (lf 56628003266567) (lf 123158389948460) (lf 129755526299716) (lf 56628003266567)) (node (lf 125908377182341) (lf 7379481348182792060968) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315726437) (lf 120952655151112) (lf 7315726437) (lf 7315726437))) (node (node (lf 1946296333) (lf 3326251) (lf 945859281344233492) (lf 1946296333)) (node (lf 59926403915789) (lf 954870336271843392) (lf 7453376419664914595896) (lf 59926403915789)) (node (lf 8634058124478159274122) (lf 9150485875051465343020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9150666052579048063176) (lf 909834883244310596) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10182981059645553156100) (lf 3391835) (lf 7748434241857140441124) (lf 10182981059645553156100)) (node (lf 93091568025198314593337364) (lf 756683905725431824) (lf 9002920943954426413126) (lf 93091568025198314593337364)) (node (lf 8929206032956583854226) (lf 1117005965339246644) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507192107241) (lf 828753594659684360) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 221207) (lf 837759150552727568) (lf 134151559610406) (lf 221207)) (node (lf 35738222026805) (lf 7084306414808068325404) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003542139091) (lf 1008919579651063880) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 891789696731086860) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1409392645) (lf 3195139) (lf 1062926485121859596) (lf 1409392645)) (node (lf 31338833174537) (lf 1116988376039227438) (lf 720976) (lf 31338833174537)) (node (lf 127008023060679) (lf 8855256902879259574312) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 107758515421204) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154255887) (lf 3473719) (lf 111056580591636) (lf 3154255887)) (node (lf 1062952877763674276) (lf 981894683016511560) (lf 9002893916859104002108) (lf 1062952877763674276)) (node (lf 7315529741) (lf 7822239238048180518958) (lf 7315529741) (lf 7315529741)) (node (lf 16040943819) (lf 1044950569250971730) (lf 16040943819) (lf 16040943819))) (node (node (lf 1310870) (lf 3342697) (lf 8560136017098110894116) (lf 1310870)) (node (lf 135801968418983) (lf 837748699420852240) (lf 8707854105766852788298) (lf 135801968418983)) (node (lf 64327403610181) (lf 1008911881861595190) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662547) (lf 13288128520) (lf 16443662547) (lf 16443662547))) (node (node (lf 1564823) (lf 89620667072540) (lf 107763548586026) (lf 1564823)) (node (lf 4094074925) (lf 9150359765465805717532) (lf 4094074925) (lf 4094074925)) (node (lf 761941) (lf 7896161339924160348238) (lf 761941) (lf 761941)) (node (lf 1153058410180968632) (lf 738667310608580620) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 11208351879) (lf 3490065) (lf 11140382740) (lf 11208351879)) (node (lf 127554691580068) (lf 15033983028) (lf 134155183489116) (lf 127554691580068)) (node (lf 57730333745223) (lf 8043708250025619996712) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 11140849702) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361882121) (lf 3178821) (lf 1098999263142838292) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 981901277938794580) (lf 1098981670956761148) (lf 8781505959233624260750)) (node (lf 999912930287337614) (lf 1008926174976098350) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 131957302051044) (lf 1062926485121237000) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 14698127515) (lf 3375481) (lf 909817290588504100) (lf 14698127515)) (node (lf 106115288719529) (lf 9150422809263519252496) (lf 1062970465587003480) (lf 106115288719529)) (node (lf 1098999269653364932) (lf 8043645209526441345082) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852433461) (lf 103359462211592) (lf 7852433461) (lf 7852433461))) (node (node (lf 12953329809) (lf 123158389817372) (lf 108863597101106) (lf 12953329809)) (node (lf 1581247) (lf 1008908581581832220) (lf 1581247) (lf 1581247)) (node (lf 778319) (lf 1008923978502946900) (lf 778319) (lf 778319)) (node (lf 7852499005) (lf 108861046964236) (lf 7852499005) (lf 7852499005)))) (node (node (node (lf 5033517067) (lf 3178789) (lf 16375513108) (lf 5033517067)) (node (lf 129204227498123) (lf 1116992774085738550) (lf 7453376416366379712562) (lf 129204227498123)) (node (lf 127556839325892) (lf 954857684640104492) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807751488355205487591464) (lf 16375513183) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 5570256915) (lf 3490127) (lf 8117333094534983532580) (lf 5570256915)) (node (lf 33538661834789) (lf 1117012567442522202) (lf 107758045757508) (lf 33538661834789)) (node (lf 102158438020456222141603906) (lf 123157785034804) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 129749619998728) (lf 16175194319) (lf 16175194319))) (node (node (lf 103914386186381) (lf 3359103) (lf 9003074047650059616292) (lf 103914386186381)) (node (lf 94905178124558541550665754) (lf 8043735258429244735504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603593) (lf 7822347334334842257472) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712130803) (lf 5906235400) (lf 16712130803) (lf 16712130803))) (node (node (lf 88255274414894044227608610) (lf 123156577935400) (lf 108864268189756) (lf 88255274414894044227608610)) (node (lf 1153027620231119008) (lf 8855392004271011168284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925349) (lf 9150666044325327929434) (lf 1925349) (lf 1925349)) (node (lf 974943) (lf 7748461250260765179916) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1597575) (lf 8658034801) (lf 9002902897670079692812) (lf 1597575)) (node (lf 127005338443943) (lf 95668450787374) (lf 13288276038) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 837761893560385576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 738667311078342668) (lf 7852630117) (lf 7852630117))) (node (node (lf 95118293049483) (lf 3408175) (lf 891820483057057812) (lf 95118293049483)) (node (lf 11068532865973856010252) (lf 123158188548160) (lf 1044936275599687736) (lf 11068532865973856010252)) (node (lf 5436432397) (lf 1008923975818592300) (lf 5436432397) (lf 5436432397)) (node (lf 9150666052579047833768) (lf 1044942872669577284) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5838659591) (lf 3318163) (lf 9002812838871671652388) (lf 5838659591)) (node (lf 65424633258023) (lf 1008898685171728400) (lf 945864779305205830) (lf 65424633258023)) (node (lf 48933972369477) (lf 1117009263874179124) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507124990184) (lf 11408850952) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 778263) (lf 954870333050617872) (lf 6936804525309719674918) (lf 778263)) (node (lf 33539064504365) (lf 8855193845887406506012) (lf 33539064504365) (lf 33539064504365)) (node (lf 120410684874907) (lf 1008922878185996360) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955257345633878072) (lf 1098955282677137420) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 9003056020057410568204) (lf 4630814725)) (node (lf 57728185999397) (lf 107214866432052) (lf 16375513168) (lf 57728185999397)) (node (lf 7896134315035445444742) (lf 8855274917277769089064) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074085041038983332) (lf 6376062996) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956871) (lf 3440955) (lf 5906235412) (lf 9731956871)) (node (lf 1062952877763625100) (lf 1080973869248479299) (lf 909830484191166524) (lf 1062952877763625100)) (node (lf 7315628045) (lf 8855274920576303972398) (lf 7315628045) (lf 7315628045)) (node (lf 15772246187) (lf 129749620613208) (lf 15772246187) (lf 15772246187))) (node (node (lf 1507488) (lf 3457393) (lf 882795692287361060) (lf 1507488)) (node (lf 9076653869361651826838) (lf 954842291477315600) (lf 129749620555856) (lf 9076653869361651826838)) (node (lf 51132995510293) (lf 1008916279908171830) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315731) (lf 720904) (lf 16846315731) (lf 16846315731))) (node (node (lf 8191210140627507527822) (lf 864780749122306076) (lf 11409227818) (lf 8191210140627507527822)) (node (lf 106115557187741) (lf 837755296490618908) (lf 106115557187741) (lf 106115557187741)) (node (lf 123709890978005) (lf 9150539936938691559502) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007707) (lf 91268860657676) (lf 1007707) (lf 1007707)))) (node (node (node (lf 13356032135) (lf 3277077) (lf 11945787412) (lf 13356032135)) (node (lf 1400875) (lf 136350381572148) (lf 6936804531906789441586) (lf 1400875)) (node (lf 57729796874309) (lf 1008923975550156840) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243881) (lf 12819333180) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10035389081661512728584) (lf 3342661) (lf 6272640672762163413028) (lf 10035389081661512728584)) (node (lf 92484965266054652776169490) (lf 1080980471888609364) (lf 9003074060844199149628) (lf 92484965266054652776169490)) (node (lf 5436465225) (lf 9150666020136072118318) (lf 5436465225) (lf 5436465225)) (node (lf 130307833233580) (lf 93461307097096) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14698111115) (lf 3473785) (lf 990882084149657636) (lf 14698111115)) (node (lf 136901614297257) (lf 9150449830861283524624) (lf 1099008059235991640) (lf 136901614297257)) (node (lf 103367511432038939215151126) (lf 1008916280176607290) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117027414004498644) (lf 1062952873400696840) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 303139) (lf 774711505823563816) (lf 127555295051826) (lf 303139)) (node (lf 1581121) (lf 1008911880116764700) (lf 1581121) (lf 1581121)) (node (lf 1827023) (lf 8855419056655101018196) (lf 1827023) (lf 1827023)) (node (lf 14020102023849557327932) (lf 9395961868) (lf 14020102023849557327932) (lf 14020102023849557327932)))) (node (node (node (lf 13624254603) (lf 3326245) (lf 97862440861716) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 927848738104918074) (lf 1098976173398556722) (lf 8633859947400709554314)) (node (lf 1663051) (lf 1116987273641361452) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 1044932977064927282) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013756563) (lf 3277139) (lf 107763145932836) (lf 12013756563)) (node (lf 64324987412517) (lf 136354475827320) (lf 945863679793578052) (lf 64324987412517)) (node (lf 102158438020456222074355730) (lf 954868679756480564) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911055) (lf 11006148616) (lf 16040911055) (lf 16040911055))) (node (node (lf 121506840682637) (lf 3506559) (lf 97867675353126) (lf 121506840682637)) (node (lf 138001394393267) (lf 8043744265628499492880) (lf 138001394393267) (lf 138001394393267)) (node (lf 12691900403601495457864) (lf 7896161332227578953792) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577880279) (lf 134148203872264) (lf 16577880279) (lf 16577880279))) (node (node (lf 95119098552453) (lf 94568939159596) (lf 12617187388) (lf 95119098552453)) (node (lf 614467) (lf 6420241649148895789096) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 107764958093380) (lf 1925351) (lf 1925351)) (node (lf 2105591) (lf 846753701128798220) (lf 2105591) (lf 2105591)))))))
set_option maxRecDepth 524288 in
private def p36198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a72779c6f50de6184a19cc3db024e0ce24adc95d12b53b367668ef302d205ac7634ef39de6059476954a38ca21a62766cee71d9a059c7ad5029894612f4814543f8c7a50faa50d0ad2616148c982530fa1ae4c3c296934ea93f0fec01e81132882103a28ac7430a29527620484030aa9526e0a9809f030952662ee8783086e15caa4bd09d25a614b495b5495a43241dc2969248a927075409c451582061452a48c4070d7e184a058c041056202c2a47c603003e08aa1c7c3d9071d523635580730be6099c4968897918e225aa45c0450841522632c86551029521e136838c85c30794170429985323e92a42c4090a29520e32180510cea5206035947f926a213648f884ca8fb049c19f547b83d219441135479816e0b1aa3bc5f30436210c496439187b20e42a3ac6bf01120a02a39c8190e9e1f7aa38c1cb014603a216ac3dd05a951be1eb81cd07dd51b6168946b8e021bf430945858aba1612a33c1e300e609a22f5c82b0bd54c1ea33930708b64b92a33c467089e4c8a1fbc82f07ed519669894351a55404ea3294672026128c81e5467a8ca519c2509014a8d3119c30d840ea8cf129ca32d027204a12e480554639e62035c7e85461897a4652a2fd18504764852a2ec1290ae1516e1ec87350e720e4a986c4a9094a4c32a2cc1a3035a04daa2bc3d90e6a1ce41c6545583c601dc134545383ce0ab410448dd923e2372a28c1a3027b06b409e544f8c7a0114103544d8c761d82a25c0f300760c4c29793c12795512648f8860a88f0104100544583da049407d822b0c020bba104c0410411510e3198760a883237c431c8c710c550fe02280b0a87b17fc30087d09a77196c69d543b821605ba26cc5d901861362a1cc82f03b60fd2a1bc6eb07aa02dc162543590361efc36585b10fc21c4449ec96b12da24f2a19c0c101d150c637586cd0e2150be0eb83f4a85b188c35581e300e64f5c133942b911e21daa14c72d0a7603c408982e101da216aa05c1d92815508e4179422a84f1e943d68814a84b14ec08948a380ee099a076c9651145039e07681a701cd508e2ec81db0bd550860e8941f81860392a0ed41d0c4e188c989541da292187c8a5413fa1fe08cc8c2413b8276069409f541b82061462193c3d3064d506642588d8a82f101402c80cd088950561958d3aa0574bdc25e902aa82701fc2485411919222764bc889ca81f410c119905690cf25b4433540d825204f2a05c0c101d55026882918b04663cea102c6b70e0902c60f38204815b02b400880b0845307a4114540780fe124a69dc1e91a754cbe91e92ed894648a2810c3d710520d6c1fb500da0424bf480692eca043408425284a32059408699784bd204150161eb83f6a807066406e540183ae03b29ffc1490b25403625584a320194ff6375820d058d4ec62ef80cd27614fee03f8494a7f31f1c28385a4a7ef1aec30953f58c561acc36d53f38f8a053c1bb53f187b21f3437988148bcf17642e285e6a7df176c1ec87cf10294fb60ed83f6a7d71d0c08182eea7d303040eb80e2831b1ccc30987790ec9062e0c581a303194f9e180854301e204529f2c61d03f54f8e3248053085d4f860e8813ca7bf21e4425c96710954f7637c8720a7b7058c2e647b782c616242e647b38f6e1ffc3d953d9848207e29ebc1df00720a5c0fe53d583a604e242fc1c9027120ee46d883b10be043a9e9c0f302254f4638c871710294f3e3a087cf05e14f3629780f302294f2e313831303f94f263c381330ae14f1e08a93c590f64f0e49c885ea78321ec41d885f02251e9e3d087a710294efe021841ca77b1bdc39053bb834e069416a880d067d4ee637c82d4a76f18c410153b580fa029a9d9c5d90bd520fe203883e8e4b1944127833100b608aa38fc71f10021c9241fc6bf0112124a41cc6191096213441c883f129a24d43ac85f10ce94ea63e6838ca74b228c4b2894a910319d49d2888081ab03549d453b18e0613629d7c3dd05a54eb62ef870309b94eae253910aa75300c483548e1a426129c90548878bbe1362421c843110d20d641a88e0a74f079c10353a592ca24ba447c965111d4e8e2539212a74304a40df48ff907623fa9cfc64308594e7633a8931907224c2453c83b114d238e41c88e2a7371e347f353998c7a4e42441c96711054e5e7e982af1fc90b3e1ee82cea72b25944405393914a22464aa8890a723079c104538f8c8a19d242ac94110a91b86096813100551b7637085f70db904be097812b00554e36092812300550fd61eb83f4a71702dc06f44c18da2026426053898e4218ac3914d3b80be08aa61cc3bf039a0fd23b4c8bb12f225a21f3c3cf07cd1d8e3b485f90ec530c66188351068a0d3c61c4c31986234ec1a38c4898630d241a98c30a70f3f1414b91c4a70b3e94887829121e14e0e14b8fe6873f0e7c6aa538183924dfe093813ca6fb054c0ab8494a6f7113423384631edd07e60ef81f8a6f307a430082e704593fae7f58fab05fe401a9bbc8050ffa09cc1c85375900a1ff40aa838ea6e743f417f91d2a5bb101c20192b7258e128496e5371a40a1c2c901536da6da36c49b7c4eb09be2dca9b6c4e909c2365a9b5c05700b606fa9b4c35d024e04ea9b3c04308414d9628f853121913e4e9b29367005e00cc7c95367a6ca3b6c01c8ec6a6cb00c401b803b1d910a3e147829521e1) (ReplayFast.packedGroup 6 0x2baa83c4af1fa954164698944aa0707642f4550183b24ecaa7fc1cf0bd153f60cc8378a9f707249d954f984da53de37c93aea9eb1c0c9d754f38de20b1aa4ad0a5292953c61569446a9df18bc20c54ed81be2164389486990aa21a2a75c8ff11b524f649e87e0a9d308ec88654e792921f821fbc3d707ed53960ea93b299db0d2c9c08ceca9c7225c43954e18c624e9aa5cc83d10dd52a6327862b0d3124ae0d0892aa9430374388885990b22512a46c6f709b5521e31294c2a90718c423e547d83925362a3cc6f70e3551b6218857292bb1efc4ae54698dee1c8aa25d0ff0c4a4442a22c1b5026d50c637c82d0a85b040c3a182f0a85325243f2542582e2023407353ff8fbe187c3f042cd87ba0b329f6c1e329194f9e31986d685a707a416953e587b651f29e5c3dd28d94eee22d9482a73f0794a14538ba14a5282986c0312849260640d943092ff174ca54497d89564c324bdc03528d10a6614a829892f30f54a3c497787ba521a4b6c127288925ae0ef944a92cf0a5ca1648a38d5a228a4b2c82d0e4125762e993fe92ab06a49dd494f90564fb24a0c3fd273d248601d93ca923f077c9f2491b807a4f9a16fc1e505bd07d60ef81f487d30f3c1f442c587aa0b12132c1e304c909a60f1826884d7078c135426783c6099a243c3ff090d23560e3938a88530ff4214442f87fa10ba194c3d30651086e0f0821a8433078410c42c787aa0b1a192c3d306490dd61e8837483f7077c0fd41f783be07da0fec1df03f90b8e0f282e287cb0f3c1f243e3879e0f8a1f0c3cf07c113ee20084fa88570ff4215442d87fa10b227bc40109ed13fe20084fe89f3100427c45938ba6164a264c5d70991163e2e9858e908f235442348d391aa234a462c8d5118922e646a88b890b3235442c41a192420682435c92110d523be49088ee91ef248447b48c79242246a42bc92110ad0036463800c90ff231c43f484f918e213a455c8c7115520f648f883c9203247c48048419282210249fc941127d23d64a088f491432504450489b9282226a493c95d124d24164ae8904915f2574457490b92ba242a4a4c96d12d5245e4b6891691db25b447648bd92da22f244cc96d113124a64bc8928908b25e4422490792f2241a478c97911e122ee4bc88ba916325e445849399272253a489c939122523ae4aa88ea9223259c48848f992ce23e243ac96510e920ce4b2883291f7259447d47fb92fa1fea4a3c9810ff524b64bd87fa925725fc3fd492992ee1fea398c9490e61249e4a387308be724a42f94925924e17ca491c9250be521d649185f290e724b42f9486f925617ca0d0c8730341211e43a81a0908b21bc0d04055908a0152420c84700a90036420800c907b20f40064837906e0032419c83300190dde1e8837686f30f441bc45918ba616422afc5d50abd158e2ea85628ac317542b044cb8bae132a27ec40109f94d9629c9364a923100ca5c45eb8bb217aa1fbc1db07ed4d9e2019366a917100ca45545d8bba5172a2ac1eb2921505632d94148413079c104544783ce511aa0dc6ad28a9504e2039412a80f1d0ca0d53fb880e4fea9ebc62327ad179e0e785e6a79f07b49e753f387a24fca9dbc1e7276d4fe62039406a7c70ff49f153bf88064efa2edc5db27f14ee61ee93b8a7530f649d442d187ba0b4216bc3dd05ad08060f382008407079c10144dd8bbe137213ec1eb04f909fe0f5827ea96b101c9b3441f8806107a20ec403083916862ed85a08837100c20d44218806108220cc4030831125e20384968923101c248448f880e123a26bc5df09ad13562ef84d489b7177c26d433b87b60cea19fc3db067d0d061ed83408a231024288439387b20e4a1c6c3d907190e2e1ec838a845707a4115422783d2089a116c1e904590a060f5828085d707b417542ef83da0bba28cc4090a31144e2048512844b07a41124443880a110a2bac5dd0ae915ce2ee85728ae317742b8433d87b60cf261cc3d918710bce0f682f285db07b417642f183da0bc2141c1eb05051116202844488831014220443d880a10f221fc405087d124e2038492892b101c24a45178812145a2b6c5dd0ad915be2ee856e87e30f5c1f843f387ae0fca1f7c3d707dd16a62ed85a88b4b176c2d245a38bb6168a2d3c5db0b4d4df6203937c8bcb17642f245e38bb2178a2f4c5d90bd152c620294b4a91f0d84a5840b18c6e02c2a3ac1eb28e91846308948ea89f079ca2753c98bba4f229f5c1ed27d51c960f48724a9bf18b43b054dd80ae08a2169c2250456195416954db83920daca6cc127026d06f60de881490e321c40d054d7807a103aa6ad441081d218648f88610225534e316869929a318043b0488b92ba222aa67c129026d2436490890c916b257445a53a5a74a0b82a66c6f90e39532e093836b027553260e48136a98f197423e54c582aa0612103c225044e003c2fa8206a9871d6420788dd12a15306078949ea97f07341fa54bd83a60fd2a5dd44912a152e631a8420a96f017c23c42cd902a0b340df54b580be196c22254b381920314015440f87f6103aa58c3db0efa049c19e54afa0e248040b28fe0a6ef05749bb50a5a14a1484a56c53b0a6e428a852d4ad0a5e14ac85254ada18e150c97f451588121452a4cc129293152ae297930090db235443654a9829e1f1427a8590a94f15e462f54a58ca2)) (q (ReplayFast.packedGroup 6 0x55a2697c043292134161ec959298ff4b5c84c8543255d2f3e7ad91a5046644d25a4c1af01d504d65a481352b0a34c209acb49026a1384a968d2e96932d24697813509da297469848ed90ce05c209ac13523f62f3c63f88ed07623412476cbcf18fe04d447695a52b5a34c25e7cbcf2ace23b2997d32f241956d62fb95b38c0e1d92ad8c63b040556761008203002217dc13f5585aa3234baac1c43509b555be7bd8f0d046a3c6a2c9c8c70b2534ae1f38d1f82e2345e43588d099f702e406e48ed826a560c68288ed18fe0ec48fd4cb5aa8e103a14ad23d052a4412476d58316922f3c682813523f656c469781cf073a33ec4768cb52b3a55bc2e080cd1a56345ca098481245123b640e81cf011a04d48fd95852ae6214c476957b1a6220ac2f485ab0b8a41ac68f8763247e1f542a184c2ab63341409a91fb073a33ec0aa81352b5f07240c24bcf979e560c6828135076647eaad6c6cd0dba48f2ab6d57104da0fd40d181a72ad956ae404953cab0704d4ac155a983a206faad3c6310d395696416942eab47097cab5c1472ad5054e0a88153005556860948572aad70e9cab548f3922e23caa76c66d00c653b2acfc1c928b20612acec1550311566e7f08fd509423f62478c48111e21322accc77f1029565e24095958de21322ac9c7c9071e1cf639e8814ab230734ac7c82d07e9563637882c4ab1719d4ac4c93110f1561e43b872d10e955be0aa956eab0b04d40e38d052b0750e46975581ab0212ec254920aab03484c252922caaff1f341c8557d8a0216944038570aaf71b2cabcc0b70dd65282abbc7330ec929861d98a60aaeb20b4a5e5573816e0372ab8c26d0ffa20041c881af2a7955be136956daa7a20241c8556b8f820de2ab4c82b0bd1559e05180e6a74317749d05565903a5572a19c82d0e4504d6a1981351a5e558e41594faaabb0f9c3f095559292232aa97c1c701325502a28d451030d50ce6988d2f2a5e50caa32c0a32aa950ce09a8d2f039e1794aae8b49026a34bc0e78d31072a060c2e094650dd650cc65a55618d9648f2aaec1351a5e34c41ca881b0d96557468281c72a2e232c4678949127e1c443f887e10b56557e0e785e4aabb34c436581351a5e073c41783c318fe1b7404c8fe5030617a2aadc82f29cd5566a2c94fcaaaf0d8c09d55558182253aaa9c50128b95546021841aaa9f0d0c09d554d859e0b5437e8280aa970664aa0554983f6551e43f88deaa8b1f142408592aa7f02f42654135826a34baa9dc82d29cd54ce3e785a8a9cf074ca994143828605ba687c6d50c25298e21285618eea04842b0494f83a2038a2b1c127067904d62b194e7026a253c1e64a5f8bf20bba09ad4e710562f3c68785d90ac60e545318a5f2a7634141e3881d038a54fc5a48097026a550e05b9540826b32d437c953d034e1be4a9e81b5035e09b4168821f026a1b4c36a86130f920b3439e8392826b1be416894cd049e04d2aa0c3e72a260372a9fc82b03b254fc15980e6aa7f1c8438f88090de61bd4344861301ce028404e82a72a7e00ac05f80eaaa7f05641748392aa77158c4a7c3d706c6253aa73cd0f179e0e54698881b0d96539c400882f1a0a0f341e39539196a09b49d780cd2a7554e63759538aa7b09b49d754e7a9ce34c2a9ac0ad1fc9539e365881b179e16f468783952a6a3414a8d953911961fc4a73553b9a2e1ba4a9cd51b2a6f5414388465f8d96206c2de81490f7e12043f0865f0b2554d62b181db2a670d8ca0255318fc2548e43689749a1f158ca978d311056548c5a484eb09c6343c68b869328d1548e2b1952f1a6220aca9880e705660f340ec952f1a6220aca9883d7129e0d5ca998d0f09be548aa99c1d910561a4c391940b01d61bcc37a80bf0dbe08b431b8256aa631c8438f86f70d26345c26f8d0eaa5f13b42708b492a5b345c0ec95209f8f0a5c7e3552b90d20372a94c14f0b25549e14182b88ac7158c6975445834e5112a92c4330c25548e68b9521818603aaa01d40302e1546641595009a4b19441144ced8c6a1062617d51307cd298640e83e68ac7158c52ec82b29c9251631b82029007055c2d347ef8dd213223ddc65b088503960d780e48ccf05242da858f8f7e164a2b1cd2f2a3220144018801102e34c46178395105e34143658563039e163c5a481c709da0f9c46588cf129224fc38887f10fc216ac2f2458f985e34c4a8c88171002200c402882f0ac6341436583950cce163c687866d0e1e251446983e3068633b22c7c1cf0bca34c436585c128ca1ba468b80c3110e136c23f84310b1e3492333cc2f1a62546440b8801100620144178563039e1b2c1ca84e109d2345c68780c3110e136c23f84311a4a17942c7c5ab0b8217146958d1f0f7e13d43f0858f0cbf231c4b945639a0a1b2c1ca8a6114ba2f3c1e385bd2a36233446588cf1216252449f87e50fc21fbc3f887bd0f7e1eec388870d1a5613b427084e90cbe199c0b08b491a2e343c43a81d90186136c4a581bf084610c43ac81191a4a15842908562a9fb07240c3493b8f82260437582611276227445d94fd0589547e0b087cf0b4d547621884db101a15ca38ac37904be4eba387c7150fd61c3aa8dc1c52a2d5466a728d2eaa2f208c1f355158fc21fc4388551390ae2342a88c0c1275d543e093836aaa1b24fc389550ba42612c47f0550980fe) (q (ReplayFast.packedGroup 6 0x904b3f92a520a24a24840830d05de0bc496f831906560dec8d991cf0c8a013c039821b110620da840d64f22ed4146120802d2cb140fe81f8f7f896e3dfa81fc0f30c2a00b425b903f052e09040fc887d289221349a0846f00de025c087503f896e459281ac32b05dd406e22d89409f1f1b2c6d04ed58bf217d40168013001e3e3c76a935d01e600b4395935b22d640d40ef82970626406c49084fd10fa1624a2493cd0fa6058c2e69354a0370c4c7ced6ed12053e3e86c90db20a23bd47ce8f8f0ab6110c858855d219d3e3e8678f8f0886366c22c90b09f1f1cac27993c920364f5c43b88fb09f603e47c7501b85fe3e3e17790809dab13cc76a84430ab64f2481f901b1f1e4d8a81fcf8f207d406e0798f8f22ea406c88dd3c127ad406e17e82ef250d3e3e079872b09f6240c431811306020c4c177911a9dab3b5480d9151264e4ca414b896a9dab03cc2ae970f08b23e347c78f111daa1cac0ef829709f65a24490570f8aba13cc6cd970d825215baafbc5230a42436a453c7872bed224e01f81fc8bdf00ec1b780f104d2224c44788a710ee0b8c2f781fcae17220c43c570990420f94b7a8798ae0f00840555705838a34aab81c0f127815c0607c872f09f95bfe3198766adfb1acc36f56fb873a31cab7cc6332cb95bde3cc83e92deb234c4b156f3915621cab78c82107d15bbe36182b6addb218c08956eb90c22542b74c84311bd5b9e00c80aaadcb004c01080a8adc7008417556e18d965282b6fc04f00d55b7630382ecadb70a5c0fc56d988da190c028867300d2139c21656d788b65ac2b6ac06928fe19cab69d3df2c715b4639b9484ad970f641ee96caad9f506420756cd861207eab65c2bf056a1ad414156c98d5a538ca0d56c7848600d4b5256c58bfe1b7ab61c5ff0dad5b06319875f2d7f181c36b56bd8d664fe2b5dc6330ebd53062a194c0ad731e3c09a56b7807608f4b1056b58c0e1d82b59ccb503f55ac6028806aad5f0bb417586012d5b006c11656ab80fa0a0ab54c183056d5a76028969cad270144b49568780a25a1ab53c6bf01120a0ab52c8df109e01aab51d68909f55a8601982ff123d55b6ab68674ad3f5a4c0fc569d909a01aab4dc6ab10e95a660098420a97703c4180968d29764c32b46c61906025a32b4bc42f0be213eab4ac4fb11cf23fc473558b8c3a562c48f5693a7be01aab48c6190f1a4eeab47c5d7017a0682b2cc0f105fa5962b46c72d2ce5045643b887d106651240488114ad1721dc41a8940ad13240443e5687909201aab42c83d10f95a0e9b78d9709c62d9ab40c65b00be08b2b3fc03b060e5962b3ec68f0f5d59ee35993faacf300640545677996a07f2214c643085159d62ca93faace71e3429d8758acdf18e4b3756718e6e1d7ab37c54d26cd59b635986d6acd718bc9b35669822652ec3ac56678e720bb2b32c63705620822b31c36927c159864438444ac97592c0fd565f8c5a1d92b2ec7370ecd596e5e0839d177d596608993c5123d595e22d864300a210bab2ac03b2c9d594e3278442aca31cbc07c84faac9f4f040fd564d83fa592e3ac893910f559263968758ac8f06dc0d48136ac8b0eb41f0564387a21f044944cf1ac8633f41ce8cf0ac870e841d68d52ac830e74090877505b60d1419383e111622322b1fc8232a83071caa0563d97860e9c6785547aa8e07e2b1dc1eb03d20b4239ec7410e794a863e087e0a11342249508313224d56b601594b32b5958e601d81f4ac6f025c0e18170ac6b18e49df55039056540ab19d3af05aa09c410f86128f2b1dbc2bd8794ac631bac2778712ac5f20049d9562d834e221ab15c6b50dad58a60d685a8ab2b02f4aca5627910e136c2449524ac4b1ffc406871cac47074c1f7562180d6587e9ef81faac3b05843e785a4ac37209c3d856198b8a585e41394feaa27544c1f44145812205140b85615828e1f041bb55bd83b656f2b09c7850681584641393b287eb0f0c1fa560f8eea0484194560d83ae582e1b29604aa9b0b54aa688011871582645a88beac0f18a4207560590525012a98c3a72a61580e79891ef048243eab00c6e10ae557fe7f18297221957f604d8fe4abf7442492782971fbd57e636687e4abef04cc2ba55f58ede1e62978d01312fa4bc425e93368203040407e81beabe714042b655f1839e17142f255ef971e138c6e855ed903a1efc2d8955cabd70f640aa81beab07032c37b9582abd305541c855e79bf22e3c2738dd0abcb1c0c06684daabc743f47e98289236957862388256ab830484ae055df8f8a54a2aeecb8f09da37e2abdc345169d50de0e394371046227446483e88d43070c40d80972af51a7e34f85f50d41500e0e1885710d6500a110c0c904420b52aedc5010ae15766027821aab871c0cae155d7859e57560da8340aba71af414055d1905e179aae7c7bf0fc1573617f8f46a79f201c9e7833cab970b6c9f955c9826615caae3c8070b49571620484070b45570e06682d4ab831dd419355bfa76251d48d255bd905e17a2addc7fd1002169cadcc1af110d0cfe1ab94050ffe200419f55b7aa4605c2a98c1470f8254c40b855ad84de4ebaac9c12928d956160d785a6aadb24c4491433f843a0b540da833eaad314049e45567841a0d1c8c0552d877a55b2a7ac26d234b0334a7a414384d2013c41e8894820f041c0a14d31839e) (ReplayFast.packedGroup 6 0x3bfa76cc78d0afd3b36188816527991ede297872b01e6079401681df06261edc76693cd10b64f0c47d887b09fa248414282890dbe1ad43598f290b163c92766c7b703ca010c0b38ecd1daa3ca476bc28912d53b5635a82a90dbd1ede18981df0a5e03cc01687b712420a1476a809b27993b56395885b11f613f42c486dd0b9a558c2e347b7862614bc39580f30f6d2abe300822a94bf0c340b293c703f924de3598492890b0a149fa448383ca1064022802d090a11c424180f30e5614bc49b81df0626297c7c48f750aba2abc27d4a5f862614bc079911a890b00b4241848514bd3b46365867094bf011449bcf13096e3c32242c52f0e5603cc18984851f1a4f5c43b887d11f6512427e93cd0fa616240b185cd1f1512162428f448f6f21dc43e88fb289213f43db93cc8d9317fc11444ff8d7e1252242c627062614bc49b44839efe3e4220bd58903f1079602180450c7218d420a84170c5e07940078011002600b4241852f0a464942241c4832bee433a241c4831df2148477844838bf217dc30a85f509061b2424284ff096e43124a5c5c702ae173a441c5c70b9e210e0ab85a889ff148425b90be890b437482990bb0e5609042428495092621dc43e8589098a20d447d884d14be42cc221855b218613fc23680d7001201a2364c4ab21ba148486844858482220cb50908289073e7c2908f9a83cb00b40098011001e3b5436488431f2a17e42fb86150bea10040f290dd20a61cac0ef8241090a42cc22d80510906212443b8069013207e2241c643106a21d452f8483098a124c85d448584821cac221855b1da2420c441848510ee42ec47d894b09293b46120872b01f25a8cb5044858482077c3958401110621dc43d88fb127213dc24288750c8a4164768830905de0cac8464ed18eb21e34868488383f20a4c144909b20ba1b1e1bd82f083cb17e42fb86150bea12dc0f2904d096e4314120829703f221e4498887703be1004395888309561b1c27990af08863b269e482ee91071cac120829703f221dc47d8835092a124c2c484c509fa13dc004855b0886406c83341e58c2a079443b888304825b6a441c4b7209907962fb85f5080223ec4419055208a1cac0f280f92e0213ec2c4855b092a110c825904900ea0144419488391f617dc44190852e0212ac2c484952179220e30a84b70bee220c763c2ff20f51b1e321845b10ea1b1c33948838e560a5c12081f910f624e43ac878d110641fa4a5c58909ed220e47d97010956162424a90b6908717e42fb84011dee3b6c77c8ec70e56210c9eb8877111e23ec3ea8ee711063b8cb808589092a12ac776488385e20db41bd8fbd1dbd210e0ef85f90c2a0bfc18783091dc63b9c77282ef05e20cac1b6837b1dba3b7c32286ab29c63ef2364c5f90bee18542fa802d0026004400780f311061cac42186c91e263b243ea8f051da2240c47d889712963b5c1808f0105e20db41bd8fbd1df93b5e39596731e1d3b4627e8589092a25062558f0a8d931cac079840103be0c4c4a08ed70d9213ec27e855b0b12110c24a8ecf1da2190c354858b0be63b4c9e193db27991b2618981df120623fc47d887f1296247c49087590cc61b242f949418626077c4a08aaf9206218c43f93cd013624824a0c9410e5603cc27d855b08863dd42ae8f8892830c4c49bc72b01e64f5c43b887d10f623eca24893909fa4f34b3987d30b12058c2e68f8490871cac07985f90bee18542fa8ed9108624dc189824103f621dc43e88fb289213f498693cd0b12058c0b384950b9a4d5c2559332926f1cac07985f70c2a17d42008937155e079418089412892240498693cd1f6e0144048883c955f12dc88a4a5f8c86116c028842c92832544395967327a6216c47d8fa6926f1cac079911d060224dc4a88fa8926f03cca24930d22d9210e30a85f51f42210c1178243047624dc8958faf21d924de39580f30bf217dc2fa87d514be0bc411d8243126e250444a890109f613f42ad8589088612547e649419f860cacb01493788b601442558937092a124c2c484c509fa239c4a04937a24a0cac87348438bea18547d0872b01e617e42fb84011f560c4418582ef05e2210c4748903126e13ec27e855b0b12110c24a8fcd0c86116c028842d0ce62abc24088730d8e456a7e6d15309564532421c36d0632225c4218fa31f860cac89591211f7a0dec8794fc386da43b47de90e506f6437a7dec6ab0522519a7dbc4fb0ab6110c8a74fab81e65bac30a8fa10e5603cc2fb8fa9ace63e747d3c72b01e613f42c4849522da12ac8ab4fa181e60c4c120964e9db31cac07984011f4e3e847d4824103f621dc43e88fb289213f498693cd0b12058c2da8ed89f5310043958fa11f523eaa7d7c32b04553eae39580f3120613ec2ad84431f5e116c6834fa988021cac7d080f310c64c347db4fa38c8a57627d0c31306220c2c17782f11f763eac7d4831906560dec7d08fa303c2191411d804f0d5651da7d3cfbd06020c4c7d34fbd9f7a09047d24fbd8e5603cc089885b10ba4f0c47d884b10f613ec48f855b08865b5c7d74ed98b9a40ca441c5f90c2a00b400988831f7a3b641208fc32cb23fc27e1c0f31f7a0904b3f8ff92082593c120830d05de0bc4803831906560dec7e18fcd0c8a013c145821b2e1607e2441c0f30bf218540168013080240fc8bb8f9103be)))) (q (q (ReplayFast.packedGroup 6 0x8aa80dc73d05e1401e80384b909464b0a803d2b1094e4aa27f8c5d51bdd3f361cb839b17950c5e16d83169f871bec3094fb79012221a7d5c6cd10361c42265c0b909ce1ba42654fa980fa0a02108c829042103a60ec80e88b2716c43df95cf2bda25cc0c785928e2b05040d787149f4f1cb41704fa1889a535a7cfc8fb09f53e762ae96509f3703c417e949e9f231cdc28c4f8d8e7240d27c5c7390ec13e2601d93c703f53e1618381fa9eff03c439693a52d193dd60ef89212856228a7afc63926cd3d2e18596b89e9303cc29181128ccb092ca274663848207ea330c5ed0be21984a61840f0cc65522330c5ed0be21984332964a9097212c42e4f2d8076044a795c03f08c65aca794c6070bf21b7a793c03f2d653c8e03e827e9e43213c4744f13809e5882785c32b05d93c0631a93be9bb714846ed4efd83c6185cb4d4ef985de0e4a362c6c50ce13bde19582249de318f4a4542198c8a013c11d82189ddb18749ec4ee78c3a07e2772c4672d8d3b8e35a82809dbf23dc2644edd926219c276dc36f2835224e31488929daf058c2e54e09855a0822702c5f92d3134ae2fa96c494bf181c28c496786da0f1a4a9c0890d7e125a4a0c73905e124b6aaa87dc841318ec1044925817a5632455c91111b106e60dc81ab026d225e41186e9038e139c41ec83d07d121ce41183e2907b543446747bbaaaa1f7a3dbc93912651dce20494068edb0abc4a246c7862607ea2f9c6b3091d160e2de84ed012e070c40d83b32a9634aa241c7cf02c20e42213c2b3015909ae40e87bf2ab90956ac0959a842f3e5483484a520c908460e983672809047e0f481e704a9039602f87ba80ab068c072400d801a015208ac32b26f20bba07bc6192ce501560228efe801b3d1c24180551dc20034189851b005a446a006cf471dc225ac07b802d00aa3d1c31384830a363b8452f8313001a07940088285022a189c43e86df11561edc7af41158a36218207bc02d00aa3d1c2418ee1001a0794008896b050a0a5c14486270a36297c189872b10c221f445480f70dbe0b8c455836d050103de7a48f4b1daa3c8205dc69b0d3a1bdca1340738ca23eba006c00d00ab03cc770400d89063d1c07b86070d461cac209851b008a00b4009800f0802003476d8eed03be189c03a807310ee01547c2830f06120bc41778ee71dca0db41bd832b1dbe3b74144946703f25b2444a8211107901ce2ff86a3080223ec43a883309f6156c2138ef080ab4f5c0fe8ef705121ad476f400d89063d1c2ff872b0a3600b4006830100aa3e7405d40559e8e120c00683010a3600b488d8f4712d60a247a286b51e3d003608f800d0c4e0c4c022805500e617fc351872b0826146c0f2802d0802240c4a9887309f61d643c582170c86109c08a892103f60a24117869d1f1a1ad479542178826003c2ff855b08863dd435a8ed71e45047e016800d0a360c4cb76400d808a015403980f70bfe1a8c39584130a3600b4009800f08023c4c7858f010d6a01d477e80bb120623f44808863112e00344888f0f1e52047c43782171e060c2c08942178c0e1a8c17882ef06da0cac13582171df5047e787851b02261d442c140bb8826146c022800f09f63ca4787407383be078c78986b51df9015607b804500aa077c4a040558c3e1a8c395840100aa01cc43a405580aa1f543038045002621dc0488efd1e021b1c7824091852e2482039c02d01ee17fc39584130a360114007840111f613ec2ad844300e620cc2138f090626446a039c0751e160c4c0488ef880ab00b430f87d50d461cac28d840103c60a44039805510e901ce148807303c600b430f86070d461cac209851b008a004c0078877124202ec780405580e6078c447946700aa099a07bc6070d461cac209851b008a00b4009800f0d661afc2f980f71db63c4c77e80f30c3e0a440f18073017724947bf4055880223ec41984fd09f6047c05d8217084e4fcc45e805481ef17cc16c800f002600b402281e50a36104c70486bf0d661a8c395840103be189c3b988ab01e603dc43b887b1c0e381477b8edf111e21d449c82970faa259ca3387590dde1f0440c876d125a23fe45e83768be717cc3b980f901e63b8a3b9c51b0c4e003c009802d008a07942098e090e561acc35f88ab10f624e43ac881903be1a8c200887710ea23ec2ff84fd09f6174c2ad87bf088623fc3b98f230aba3c9a3b9c77303be01cc4b3883307aa1bbc08f80bb042e109c42087fa91ff3cb47ba8073084e20ca455d3d703fa0a2479645f3801e004c016804503ca146c2098e090d7e1acc2ff86a30e56100476d8f131dfa3c04079861f0522078c039892504ce0b047878f2909f6240c47f88ab001a17cc1708217063208b477d4f298ab6157479449258bfe1a8c20088951122240441e892509f6156c2138f289c1338247c2cf8505fe0c0476d4f859dc60c4c7804e098d7e1acc30385ff0e56100417882ef06da0f647048edb1e263bf4079830b03c601cc7de8f03112a0cac480883d1df613ec029855b1e53110c7844e098d7e1aec35b86b30bfe1a8c0ef83130c4e0c247048ef71dbe3b9414b8fbd0656223c4488edd10ee24940fc8645045e3ca477a4f7fa8ce0db41784f29a84e1a72792c64f0881297e1498a5e9df34f1c9eb4ef188863baa241c4831dc11ede1bd82808907120c7a380450f6e) (ReplayFast.packedGroup 6 0x2f665ec8be09edf3ddc7c3846d08a63dba7c3cf8708aa4c8a7bbcf772632116c99e52b38b9e172c2a385a8a55f4abc231846f1ea54abe95984651eb93d6696a92af08ce3d62aa5c6b905054146828954b1eed5806329843c97c32f841d38d5a9f9b5a8cb0040eb834a03aa5ebcfcd17ae0ee467b57238e725c8ab9fc1eb03ce0ae2b96d73d15fd35061a88d40a65720844118db4a5ef4cac97b84a12675362e6c5972d0af615e46b5573d95ce15ec55d573b85760e3c1414ce78ede339ab9cc1c507565c4c68b816cae6f07141d58d1f2e252f665ec8bcd073633e25ecc3ab072e2f62b95c81310122044400972aae6b1adc249544d8e725132b99c07b00f206fa1bec0ff06fa0baab98c05908815cbe16d95c0ae5b35d42bb8d849b17362c6b6857d1afd5caea44822cae530bc41a04b4983462d22b93c5510ab21cdc3b057258812100c2a7572392aa1552b90c6f30dbd5c7e3a7874d178d5c760f581ed1536530453d53d7834a4f5a1dac09b07695c6e3b1935ead67170cb5955d783d607a40f695d6ae332004406967cae2f192c34d5715824e0d749f05713838a0eac1f2571183d2079c129570f838a0ecc1f096f52d891c1630086070e095c2e4a49472aa47548ca395701834a15c25d2cba517460e6c6384ba587560e5c5d240eb836a03aab76c6930e3d5bae2818570ac2b16ecb0a56e98c961a62b6dc64b0d2d5b2635786daad8f10c4b3f4fc38dfe3f0ab62c8190e9a1e62b5cc017004a02bab5bc3b9174d5ace283905cacc704a4b3156a5ad46184a098c5710ada04c422056a3881210142b6413382660d049e4895583da10243a18612867f0d5c19f821d12a9285e5098a170c255a861a88c00ad370c448b7511986024462b4cc7c5029e1642b47cca70af6327a8a8d151089e451a3f4c1eb03d24e923cfc50328b91e6e3cf87e90f3559fe281856cace7184c28193c8acb30d74116564f8e9a1f7ab25c0cf037d58ce09494c8ac4318d423e559b8ae6566c2b651b3810209fa479d1b311e6473ab0fc5a9035a15d2b0ac7df2c07548c0b755ff8eae04d2afcc7c106e9562640c874d2b114c1e9838798876b0ed440c874f0da216f40b995230fc957de04b8ba8abb304cc1a055c990ea212288ac1210abd3b1e7639165209a0c0488a406980a2595c7908068ab5b068c2d2559b825a145aacbc1ad06814c1e4a489589ecf4c1c7b3513b88ce116c89d4065ac3e0192ac4c5b70fc9560607f81beaabb115c9745429a852232aaa5d319089e4bdaaa4c16102b2145a9ecc1f927b221daa3bc0ff28ed55160e283b307c1550e48b88caa9170524adb95ce82eb522c2d3417382e6063c0ba5539807607e2a0bd4b1282e0b3aa86c44101920b3aa71cb4b06922ce2a61c05b0455457661b83451859456e2df95bca27f01fc0554fbba2923eec252915a9e1f3c3c89f846b08ba3c1a89fd13f08ca3c32787cf0f22ba11848a154c182c20e4a8a2d14522b645242509170a96f017c11453fd80b64ff29bdc3e52dea1e727b3cf8726f63d9aa45c16102ae0f2aa3bc37d05e1519e280854e8f6b200440687b4a82320643a78798a80f52dc1154fa1add23e829fec3310455453e8a793fd1e0e112c78453fd88b2119489d44c9895613229fac8cd116a583a9f9c54928b9453e7879143089e453a9f6cc0927da301a1c0c38105014fb62128c0aa7b7013cb5253d9911e228a9ebc1b501c54f4e0eb9404a78f008405353c3830602b29e0c1010a314566400880d0f5d45168ac9145094e44f28acc4a3097245629d2c0c1059d320e1d683a119053ec606081cb01d53eb67d8913d09563eb27d8c4bd09463ec29cfc07d01554ce69899339094a41029bcc6d118214d8e01e85430e5a521a9aec30129814d6e0788fa685e717e42fa832b1f5e006c1794593903a164a2f7c2f90bdd4d5eb1d95aca6ab51acb19533385224fb27b2c1c71ec9198601f86609e57186c79553298076596298ec3072d6d4c36aff9258a5f7206cafc46a189da1a82973c8232a7124ee1d2893aa5cb071caa152e386024e7a86dc53721b5412632590488cc7187433152a580725b6a7c2c03b1f093e8630d8fa09eff0c047bf409183be0242766c0371d994a261ea968ea39f02f4acb51b3829e55128bac1c72ae5081e0f38206a2d70f549fe5157905a5012776c0331dd93e8e11d8fa2a29b0e9cb0a4a61838a2982895c1d5281925ee1fd897a9147078c451492183be2482892c0c3291944860f681eb223b0f1488dc3cd21e705541c950e78c7a514a86fc6ab04cd43762328539081d436e3128465081d43662ca8494a1a31e1cae450cf8c96193440a50bf8c5e4efa1fac1cd07e942062e19080a17b1dc4193425b84a618c412d50b7878242ce1368482a11b1704698508380fa01e49d750818a0241760ab85a4a0a7180c2fd8696a0a34144230845525c941467b784491ecd412e0d681a5030d4126357862b0c2540fe32984409ee701640df4f6b89d613a45c64f69a46e3cfc06b8fde9ecb0f84a0889789ec73d8c7b2903f08b63dca7b2cf631ed63d942298f689ec73d8c81f90491ee53d8e7b58f62a09340fc23692e29ee73dcc97d503f88c240fa7c4c0f11f113b1e76382fd062649fa763cec7218940fe233844f26393dce236845525cd3dae7b98f7b089a3daa7b9c45f08923dca819d48926d6)) (q (ReplayFast.packedGroup 6 0x321612986510d2d0e7e3758928872f0e7c6448c77072e3212644c3a9073233d21cfcc89073e33faa74d7b52f3a53a2643d7c318ea0eb464357c3876e0ec467e57c18aee2b82bdfc6012e614f7e9ef921324ae150c83856fb8bea17fc36c503989ce58fa02cc44300b2221a638d6fb18e123fe0e183bb012a522a0c8c6bb091d063e0c8818f11fd0c9e46688c9116a22ec81c8326af7b3d042538f38af7720243fe871caf731ff440387aeaf6f4dc48fd578d90121ff439056eb824e0d02b59c1d52c2154de411953707c5045e3488111904a1c8a002c117000a0442b42c62b0bfe1ac4a13869883eb5a140fa416b82ce05ac831533d8c6a1b5a806c40520192f5e5eb933cacff150c65a55878cda1c3a8e1cfe30512470a86ec03121b945ce3149172aa7f1b0cac354ed8efe5baa7c3c81f1f0d52de3bf967ea7171bc4a9f50db806a436a331c0330cc54a9631192a4a70f209ca8053858f8e5aca3cfc77f0f3d218632d94b68bbf03cc43040bb8bbe02ea9a5c4ef29d940b68168db2a5e74d2c628500d8ca6184a805d00d25e612bc25b849d20154d3e381840727165cd23c9c78f0f221e4c92d5163895a126c9055129a70a4d3c9c382891fc940b6bc68d9e8c97192c317869a9f673ecc894902d0512458abdad4e92f6714dc29c9076af63091c44588cca5e75ec424f84b125e55ec680a8499204d4e2e011946aa14b4e2c85285390a3e432abd7d109249a08d48c757ad8c561b6abd5c809101a15d4b64c1ad0b4916ce2d98ddcacef00fcb3b54b9896a12ec90653dfa7be41dc29e9064a7bf150429f9218a39b0a247ba51299f66473232ac655044d43d62a38ef09f8f44a4bb84fb39f660a2c7e34fb39f660a4487a534fa70a0a2c9c351a1a4b23d14120910ea2d3545c894d5052edd43ae2918535269d432629d85330a424322847c6352d91422e02994b8996b224c314803f1969421e852916f2716429428f91689ea3421c847852b21153c5611e8f149e3b074409b4f1781e614b4a4f4f038066019c9ef81fc9df7189c92e4239a1d63c5c7888efb04723c0a78bcf17047e08c478e4f179e2e3d42875d129048608dc11e90eaa2534684871823b225146861208233234145ce310861b22e54c4630e86230c524c42bd4c65504515e9e92e854320e93c5e11a8f16af4b08d4ac5544ba896189c3149218a5475e942a1852d25455e9694a852f25255e8e88797a1a2061274882579fa37e0a2c927579da4a2150c83754e9a432484429d90649e3353a47a18f191dfd53a6bce94e921c15e761208233232544de83490710942419278cc241046a3c52782d1371eba3c1411a8f18a26f5e7489b823b21c95e761198241234d5e6e7a28eff05163c7abcccf3f231e5e5e1199108af2b5e4c8285313a6265e4ebc9846b08ba3cd2bc9cf3b08ca4832989d313246d5e4691e828b23791e6e335879aaf1f3cfc926823b231d5e362bc8da6af175e2c79d923b08ce4832bc5d78b08be11b479a578b9e86118490a57898932440aab7cf3f22120904926535389d22be29a5cc690af6317a8d8c6fb27f64b52874d56f236208ec12090e8a363458411991b0a6273cfc2309210840b13341025309a6964c24989852126054d2e9a5851f0a6e4d4a9a5d35f0a564d2abc3c03d0a86521abc2c051009e461aa71c74329c55e0e31181faab0f1884a0e4037a49e46fc928924d1fbe487cafd910920de476c30b81e30d5600dc1fe86432b0e07f2bbdd105052e3f6a147c28f2ef55e067a1846524295dfe24e84af24155df68db828b21fd46e6880828b23710a3e14791c5050e443abbdd1b5240a0a2c87e479b90421e6c1f457798202144abbbc015004602babbac80d0ca604c4b005773a19214ac853577190460fa2bb7c8230e215db69259211094248aa3c7d1eb249a1e3c928470d90461c32bb5c8230e1a4b0ea829516a5634ac4256849b25514ac6961849925615da6202840308e95d9e0818554ac07580c3f05765abb6172a5f0c15b17c158be0ea962eaec7141c2e75429875a50a4b8957618c663e2ab52c79f2d4920de4988836aebf0a8412b408b835a06d4045938c91ff23fc85e554b83aa4cd61ae937e9027204c40886b90506552c04081be918b0f443b8834905b6251c45c88c525e342f481cc19706ed404e81c84ab266925f680992f112fa12fc25d92f29dbf3b7c46854298b7a50a23cdd6f50f355d760f581e70569568e1dc8b388437014c10d4d5b875a356a5a8c8bb2b452c265848b0b074e2d4247fc8ff11655d6e36592a090071704401575985b6359a7acd2af1eb15d5e12e833104ad2c261ce83b316115d562718dceabeb1d3c40c81c706a25914b7a95f4aea7060ca7f5751861a4312ba7c6af0dad355e3df8d569ab70e846ad4b5b8862434226fcb5909be2d6aabdc1272925538e0818516966b2cd4a718b5e966b55ec1a8834d166955eeabd81349eef1dc41a68f76ae9b1714698574b875a0ecc5835523aa4605c2b63c80d2d8e3f0aba4c015004602a2ba3c43500c12f4e1d08bd2acf3003cb3c561f90122034b0f57458766522aba1c6890daa1c7aac0c813102203ecac0541f83b2507aaa5c0852a955d061898a48a6f720841f2533d97be0e9c6ac53238ca611125f0cbe10b514c6639c82eea5ab030c26b4f879042363a7bbc82126f52f862d385090b9d) (q (ReplayFast.packedGroup 6 0x384a034d7d91c9239d4034808d0cc239dc2108ced0022127c7268b6d01ae026470a8e071c163b64490887f12292db62ea8b6d0862375ca0f8b7496db175c6dd8b6d126e4e1c756878d1b7d393624f80111c9a035c74589371d5a14ec71d4e8b811a17542188e8b1d4750845c04e8ba83e17543a696b31709393670a853b1c0d38e61d995649c67390429d8eba9c1b14cc2a08e3e91d31acc30940698cba198473b847b083a1064008802d0a3601a470684b511d1383600684f709f2240c728887f1d1923a604688e880d317547038e331c72090406b806891d33a2c726849f085223a443f8e0d1c8238f4c1a8e3a9c1b3a347064e4d9c3e393c729849f306a3932745cea91c4a3a9424f98351d453996b4484f69c935f647318e491cee1864722803d1dba3afa724ce771f0a12c425696610c32126473282b11c923a2c29b86b330923aea745c2b305620a147458e531d823a4a745c2b10d660a14b3a8e8b1c9e3b0618796769c9318647248ec0acc318647158edd007a3872724c03f1c913e1673b866109325bf430c8f851dba3ab27c2c03d1c75121e2eb85d300ee1ab42434e838bae174c2ea8de7086237220fdc6190a7600ec1898ed9121e2454488883510fe25342148f8503f65a3474a8e83045e08d4c1f46618cc2598431797d91c333af42358e18afb311a42368e14acc3198431786351cde1c7cb3056cd8bae17546e18ff10dee209438d5661ad9a39dc3c6866130a21c2cc27862f0bea175c2ea96611b6237b4bec8dceacc3010c2ea985308f661548ac93872c22209c0d381cf0f5e02a4b3c877b00fe5982c2ac5d70baa374cbec8df0b0a736a46da88272fc5614631a8e749db3175476c584f8c6a18f4c278e55096e387ac27c6350c2a613c718870b30a221e6701803304825e0c43c89310cf21e34715585186263872c27c635096e39d2c26c5c12abd5b36330862f1ce553ae11f96cc9c5f17543c6857f0a7638da330ce631cee38bc33094eb095a611ac25c8fb09ed611e2578ec2b08b12b476154ebb07a185431b84ad1ca600fc75d8edd8baa14dc3c68edd081d3a3618986628cc312c43308e77307a18547468ec1006a12bc70586371c353a363308e8d0bee53ac31b8e4f2cea126472654eb8b5617dc257849930893b76455857e9d1b387c31b84af1c611986717865d1cee60f42fb861503de00fc31f8ec1096212643308edd061e0c4c70e8e8b85663a2cb3a8e8c9dbb198414284990c2a00fc76085f72cee14dc2a198471c55198624c8615007e3b042fb86dd0e0e612c33080ad02c6611c01f8543081e237c43194ea8cc3185401f8ec10bf217dc7148e2721b2165401085171c3a146c189840f0cc238ac46c878d1db9612e3838615007e3b042eb80d109e223e446c840f0a6e38ac2fb8e65309359d47364e2f9cee60f4739862b1c5d611e71d96751c7953ae2a18313000938be30a94eb006a3b042578e2ea9d712bc70d4e2f895a38ba760c52b1d8138be25884991c5d3b0620794eb09ed38be2fb98450c5638bc7608eaf2cea3adac22cec31c623ac4b3a8eb889ef174c2ea872b09ed610e22f845d1d79610674f84691d3560fe73d94151cb160f6c1e8e0f9d3611ac707583d88c2117470a583b895e3afac1cc58100a2243c41a842a89f31754291858109f260de47d890eb06b1acc86c58338c7a1072c18c07900fe221ab6fc0312dbd10a62eb85d508513e1611f8f8489f3174c2ea80f309f160be41585e2b05b1deca2e4ee5809e3b929ccc045273160ae9db982984a204eac13c4e71a255afe31996bf288560960eb9520b0470f6c3be88149a1f1b4c68758218df2045ac0fc6b50dbd5f3641197cc89ff022427f4f1180be3c42b16d62d0bc960760ea85e4ae0f1a1433d8612abef004cb83536b802a008c0555151a6d608b289dc0992bed3c1e783913b22a13c4632d84409e1350ac0fe4f079e223c1c2268f08b0370d9c1fb581998ea325e3a78c96b02f1e0c2b955d38706574a062c6f92772031416858158bfe17dc34e58138e7a0bb2c08c22b06662052c07d5ff1a0e1d3c6d1564d8c4e593285dd5ff15c21d3c52550aba1aa42ac25090baabff1d34aff580d854e02b2c05c73f0e762052c04c2b32785601e31a841cb00b151c67640c5818a0a02b98cf250c9e5cc402f93b8b00709449db58018ca208aa3b4c8190f8255ac3b487deafff128c91957fd8e6a1ccc40a57fb894a3f9abfcc24f29495fde3d58762afeb4974bf9c4bd24315fc60e183bb012a05c2bf7c63b0ecd5fb69fd87cd0d7e0e42bf5c1c707620f9abf4c82527b953ce05e94f2afcf1bc41068978ac6318ac34b47798ef21ddc309485989de208c46a88592c611c4637484e70e21544e0e39512afcb0d849f257e38ef61ebabf0c77b2fbf10c4a3697dd836a136aa89d51301bd5f6e37b882b0e455f66218847aafaf1fd438957d580461252be9c1f1053d5f462b3805d0885143e3bd857280df143c2d4406d80de000403640e9818203a2be7c8270bc55f3637580b726955e06bc0846f08c63cd2a9bc6e92a6d5f2e32b8814af93433c34b4c85990a1a7abe3c82f07e9580607282d50e065802be2c8270bd15f0e3348c2caf6b07a416b579d838e45a27c8c5591f2215429c0c35d27014f160e383e699eb00ec0fd810da78a0432617c1c7185e0362644c7370a21) (ReplayFast.packedGroup 6 0x17540948de696ff15bc2b681b5101a136a5b2c5d30baa379c406945c8bc317840fdc5d50ba653944158de909da2dfc0ec81fb0bc92ad6b08877b2e011786080945d0ffe5392282d7d50c25040628294230baa174c0808d8700d239dc3fc819529ca209c4158deb1bd21d346ea95f117f20ecc2f087d32ed51786080850529ca39c40fdc5d50ba620ac6f485d71b821784276952116fd040628281011cee175c2e981fb08622ad46dc87571a212ad62eb81011cee14140fd84310ba657c45f694231af20ecc55a81d916e2066c3f680970b7a5c1255ac5d70862174caf88bed284635e43f981950bca17ac2d58dcb0d9638e20fdc1fb03aa17942a3847483f70754b0893b30ffe20042b997dd03f50406080850519ae102403486610bae174c2ea8b651002209c415856703b217942a38b891b4a365455a8dad0a06136426d86cb08761a5c30986b31d892e2633085d70ba62ddc34b864f09b613a46e54b7780d22dda5b2c50519ae508c33085d30bc65404a7d93b30b56159c0d48b6517121bdc44384db09d61744c0584090ba617544d18b7f0aca10ec9fb881496cb174c0cd87ed1ade2f945b283b30ce3025cb8241018ba639dc2828cd7020219c4a724b898bae174c2758b708acf159c6a68dac8acf13ac2748b8882031744a8081d91002201441385e5020207ec2e685130a2e136426d86070ace4df40df4b779d7a117474f4671904e20ac3388b771c1e13bc5c54e0f9c5a367266bc1a7276620ac66b4b8b8e9a37da0fdc5d70ba607ec6dc4b7796ee1d345c54cd78bae174c66b84e91b2a030c6a6c4ed16c9335e2eb85d31b9636b406184eb171114162eb85d31b9214146d58e3d1a9a174c2ea8de719ae15942eb8dc9087614146d58af10812198473b888709d213ac6f98b871ca2184c3598e5b1c1e4efc0734e5b88ba60ea728c5d31b5617546f385d10a061cfc72d8ddd083237d420688251ca1396e2e985d51bce140c7468ddc9cb314dc74f4d4d8ba617546f38cd70aca14146d58af10bae372420480690cc2200437b8fc31be6140c2778ddd170e3534b8b96632db535362e987af1d7a15f46fa4cd78ba614146d585d71b92335c73a84da99af174c2eb8e3d1b9114162e98af10bae37242ea8de70812198474190d12bca353466b8e8f1bba1414b6384d509b606d406180830196605ca368b87092a00ac11687ff09da1acc2098df30e361a4c631820d1cb212bc72d4e8f8ba6175c6e48e830baa379c73b8e8f1be613b45c380c309b620348d893d70ae53a3e2eb85d31b9217546f386f72fc237d4746c7531a4d3a2e4438e3d818613ac5c34e379c6e3a642a18e3c9c6f14ac71b4e758dee2bb2737c4d509ae2034736c1b50ae938de2978e369ccb135426b88092b09168e2d085a3101256e2729c1612a6539466ff88149c9f2ae427589a49c07175c2ea8e029c9b3abc24c8e9e9c932dd42768dd883f7175c2e981fa9c5f587c26a4e2d96ee13bc6ef4e298f8e1f2c3094e278dee221a712c8252e0e1c8a710cb811c3f13b46f64e179d56112474f4e0b8186136a701cdb70e9a371a6e6c05109ee239c2154dbf8bae17546e18da709d213ac6f6912517012db66d58aed89d237ca4a6c087092923e640684cd0ae919c66ce874d1b5d15fe46f887f11ae23ec2a184f71d7238a436f82850562248472744f1a6a62ae2214c64d0efe184a0fdc74d1b9901a673b8069095e07ec2bf84f1096610a22bfc5d51d363a64234878d0a42382c2bf44f183f65f64034870b1cee175c24e86711d663ab471f852f09ee23f447c84f10faa12dc0688e8f1c56060c499c043120701fc05446719cee19c429d88398a4238f2338ce770f1a01a438586191db2243c489891111f624cc4a684f70ce219e42f8822f0eb238f4189944f1c9d10a675d8eb508d2148470b41fb80d21c2c21484691cee1e3425786190cc212dc41c8e231c5e244c71b893303f619e4725822f10f301049d3483980d212dc259870b085211a424e8e770c3220e47168e270a8e165477894e31c3e388417f8878907301a42598661008610842a38e70885301a425786611d3612cc25b8ebb1c56151c9b340699cee186433097d91c9239d4034842908423bc4697802d1c3e38ac70e8e03062609043c6853b107201ac0049654885339dc28d84290b56151c4818ed9121e23ec27b8e2916da59946df49038a3638ac71f8eb309ee240c5b6887f1d1a59947284915819600aa214c5531cee146c7268ed9121e20d42148911129a245443f878d080619743308aed1c5a38747018e252d1a3a347108e1f093607b43a180451c4e10743598613086e10cc7324aed8806010c9df847b15da394c28485070a02399421a8fc3306200aa732c5d70baa371cbe78dc29ca7175c2e9967b1d06178c40088272c5a3732576c5d70ba62bb4218850115952bb62ea8ae52f9e2bb2726c4030cba19842ea8ebb1c56010c9df847b0aa6126c756967b00fe24dc2848501086a00ac57295f10bca07640544069afb239240348e4d096a39c2726cef10a3639dc2a38e6f1db2243c47d84f71cd9385e75d8eb51db2382ec1b84f680d35f647248e77096a01a428d8b6d1b7e3b6475d8e511c7e151c7468e651d6536fe28d890f122a23ec43f84f71b7e151c7208e8d1ca536fe71e8e8d1c9d2db628d8e151c2e3b642a3890f3096))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8639981b70ae1147644384db0862146c20c85d11bfe3a6c28e8e990aca167440a451d8ba237fcbfe851b0a3a3a742cc88150ef61d92330c0690c7218cc316871b0cc21b8474d8e9f08d21c2ca728db08dc301a431c8633095e19867508ebf0a3e14c475c85951d85040603486f70856040431c86330c5a15fc2ca84cd0bc635342398db10cc261147504661895e1c2c74f410180d210ac39b880d2d461bec37f81010c2515fe03486330c72136641c84879d621264750442b901a2e245bf41018dee203428d801508420404a8094fb27665d240d2974f0ae6133480541018dee2034ac984f080d310aca72842b303a040421584870ffe15fc26c882b284601a43fc85d7032a17043708d771b7a2fac36586608dc3175c73b842b104e1364080882b11ca170437048e58e9a374a370c4d90856209ca1180690dc239da41cc49d095e3a5a370c7f90bae06543a686cb1afa2fc4330c3b32ed515fe2df95db0a5706942f244d9890e10ac08086610a1a136420c85bf0a02154a26cc4870a1a10ac08084d90b7e519a286c8010ffe5f7a26cc6610202121c3ff96a309f210ac41588270d2e136227cc6010c0a10ec6ca44d98cc210ac415810109f259b473b8069090e200441384d916ee3e3c76244f98cc201a40808487100210ac413882b2c5a13542df84310876106434b8e4c89b3146c41c84d5086210ec20c86970dc1121e21581010cc239dc2eb85d5090e13e440088271056371c6f884ed0d962e140ec84d90bca1654b3685bf1d72376c75f44f9a9ca10aa27bc68f0e45121e73b874d085604042eb85d5090e36dc2df85e30bca20ac0ec8dc509da2dba243c4870856040433084f70b7e5c942f1955f0bca56ec41581a3034e0764244966d0bb6136c2ea84f909d613b46d48ae92a4913e62ea8b8316221b2c2de8ec289ef04042158487284601a43308e770fe6066c0ca87ed0baa35fca72882b1bb213a427686cb1b362dd406181d909b2136c2f284890b2a59b42d585c11d8a3afc5f9847107663a8470d960321b612c42bf44878f1610ac0808e770baa20042f195010b7e380c37b874d1c9110ae08080691cee17545a4842b090e13dc28d86e10a1a13e421885150a5637bc3a98d208a5710c429593b10d2a218434a85d519a6317ca478d4b041a395a286ce77090e38dc27bc48708562d242ea84f709f210c42aa8dd689f32d24243847489ef121c5a48475081210ac5a481010cc21754218843315ca375c2838fc30c261224245d445110d121e2158b49020219842ea8403090e13dc27c8431086a2b946eb85090a0e104c0158fc30916031c44344f98806175427c8ae51bae142428384130a8e3f0c73284db0916245227cc50d0a022b6c6ca44f7890e2d2422380691cee175c2ea84f908e213dc70a8eb31b9a3a9a27bc5d5169201a42438e7709f211c422385d711ca23f427b8e1330723a92472c5d51692121c22389110b0113e622384f8890f121c73b8661020210ac41c8403169201a4708847109aa4b5426b880d11ca06d4a36842b0dee175470f48e58baa26945c084310a1a3652243c4871ced20e67068e330b2a121e243853b0a5e3aca243c8391c7d10ae5a48dd51a222d2470c84710bae198403481010baa370c5668acf1b7237a46dd84471cee38a4707850d0c2638747538e151d5a014421588e511d6121c24e8e5d0d6a3afa70ec5d70cc201a40808b490baa370c5668acf1a2237a46dd8e770a76175c5678acd0cc217546e1810100d22d246888db91bd24d9c70e849f1c7538662eb866100d204045a485d51b862b345678d111bd236ec73b8e119d7a14ec7214e0f8b5206b42b784711d7a148475b4de9888e37a26dccd110bae2b3c56685d51b862d24223810100d219846dc8dbb1bd31404209848d08e213e675e8eb709f2390a6e5c15b005536e608080691cee372c75e85211b723ada6e5c1011cee36e46e54dd58baa175ca4c8dc29b972d2468884710bae1754b868dc29b7316547068e328a5714ac29b85330a423a742ca8e988a573a6c295853d1d66165475d4d118bae39dc0808d111b761d5c6894d118bae17546e185010aa92f963cf86128dc3396475e448d8a0252dcaf9856f100e1e0c0d686e10c2612342d44b498bae2d246cb8be519af335c228846b1c21335e75384551c292f962eb8b491b2e2f94034864f1c312f962eb8b491b2e19845f28440969304043308e770ba22d242048cd70a0214346888ab91b3e3f0c6ca8565087638a43098489110e06ec061881516ce36e46dfc4ed1b6136e6412874d1b6536567e184d509b612240da98170c2535366a68e9b08923a9a6a6c45108ba3a52688ccd7169204042808661083260f266bc5d51b4e198466b4b498cc217545a48da719af36fc2758b8119ae193c5bb93bf2841335e330844317cb003c20e983c971706b40da8fb70b512d260808b7f169220345c4c809099a58a42b84b4982522dfc21d8405020219842b888070efe178444384890c26005420e8ab916ee2dfc33085710202122440385e1101e101421484eb134a2d242e895a88bc306bc26785a88203175c2e985d5020217846f38dc916fe3a0c6d58b8b1c7a2e225c5c5e102022d925c4c5e10ba604042ea8de70bae37245bf8e831b5610ec5788af30cc2221c5c485710ffe1dfc30986b309d21c846f94b898ba6) (ReplayFast.packedGroup 6 0x3f0c27c8d951c52184c2448887037615d440a44d1883e121ca72810100d2174c2e88af31bba2bc42a4854d16fe10c421d8dab0ff215cc7e1861309a2201c407877b2f924ef428e8e8a89a315c40da81b7110e1aec40a441f890e539403485d30ba2107c57884d10ace10c421d84cd1b561b8428e88ea8ae701a431c859e8acf121c03485670e6e2dfa2b3c5d329ca107c5798af1090e04046ee85671f86136c0da84d100d22dfcc0b854b0a3a27122b3c0690ba618e4316856708e636aa268d4e50ba6107c5788af3090e01a42bf84d11cde135439b8fc289a3539420f85d302023774243879f29ca107c2bf85d315e22bcc7e1841f29ca174c24384311d1636aa20fc48729ca040403484d10b46399420487370a021594218843b15b6367c20f8573110d107e03486fb201a107c2cfc62d0ff1134624394e5020201a42e8859f035e06ec26884cf2ffa15cc40387830b4a140456d8b748b3f122424394e500d223a42cf880710121cd426d84310fb600542fe8e4f083a20e436f947113a616f473847db880e01a4309851d0c7220e22cfc48711d2101ca72810100d2174447c87db0862136cbd585010b3e2b6c5888d7c8fb71744034848711f223a424484071afe1f6c57486128fb7539408080150bfa1f6a6bfc5d100d2121c47c88e929ca0404319851d002a1f6e56d841d0fb523e639b85a5035a06c447c97fc8fb7121c03485d10a0216940d681b111f25ff43ed863313891f6e24384db086223a4244840729ca184c38dd83d1571121ea7285d50e3637b43ed81011bae174c6f3806909da2e040618d7f0b46152c2434d7fa9ca04042ea8dd70fb61c6c6bf8ded0d9635dc5728ae70ba6379c03485d1091213349f389c51c0218e4bfe86129aff17546f684ed1702030c36585d31bce01a496a84db091220249f389c51d86152c2de905d17f535de2ea86ff09d213b46d38b810866382a38dc7db020253942ea8dd70ba6379c0348d7717f62b9c57286f70e364e140ab8d7d0ec219ec3914d7d9c52184c24485a69aef01a437b871b0fb653942ea8ae515ce058c6bb8d7d1afe36dc3b083c707962594391867b1a1d36de2de8e929b5358e401d97029aff175403494e50ba6379c37b81631aee1c6c3ed8ae515ce547c9f784890ef21d823edc10129ca17546eb85d31bce170c5fd87db1afb0ee469047db80d2539408085d51bae174c6f385c30fb61bdc6bb8bfb0a9a16ac57287470fe6066c0ca87ed0fbe25cc435963702e22e0425884b7093e4494a348ea11d2e193c28e4d778baa2fec2e98de70ba21cccbfe8d2127de0f5c1dc83c71bf91f6ea7285d50202375c2e98de70b862fec03485ab0e8e1fcc3f68ded0d9613b43ed8b8112e621ac0cd81950baa60946c483b3284934464b7895b2d89334e25b84b11d412fc61a6970e89a71cd439b905c820304043c5851b0ec601a2080c10100d21d1c3f9819b032a1fb42ea94e509a62fec690810b17e20e54b0a4bf383361fb41a1973901ae381a5f8d4e50baa04042698bfb1a42042c1dc8e34971305843e7838e90870d9c1f844d3a9ca04042ea80690a36174c6f38ff102ae3484269884317e22e243b34bf18baa1ce439a948f071e352c6b383a105b639e2421c51b0202539403484d317121d9c39a85d529ca04047f880690a3617442e98de715ce2b942698b890ece1ce4a478d4b1a42210c82e8489030606345f88ded0dee5ff49f797591bf52fc62ea84ed1d452e2603485d50c7218cc3168bf12d9a37b45c48eb90a5a3a82269c1c90ba617546f381571fe201a42e887370a2a52143b3948f01fa17dc319862d2d9a37b426987cf071e0e4caf583c1019a46ca5f8c0690baa18cc31696cd1bda39145c4c70b1ce5134e2ea8d671a42352c17682db1cfe1c2c74041018202069c0da80c309a62e249d985d3170e37d45f584eb1b552fae3bd946c9713134c08081b50a3601a42e9878b17122fc46d5843117d655dca364bf189a604045c48bf08e3718cc316871a97e3174c71e4b898202069c9d944d38202069c9d984d2969312c471844d38202134c2b98b490aea13542ca87830ef606ec2e880692ffa2e225f5c6390c5a11ca5c4c51b00d22dd42fe876497070fa45bbd6f50f2d2dd62038069162236525b7c0691d7612b425a8e9b1c5618e4a5a4b4989a604042b9857516fd16766df8b668aeb201c2b285e08ae7030c0dd81b50ba220542b984050876133c2188e4f0afe38a22b9c5750b3a1352269c101036a2034269857296231474574c639138b24544e24a91963e13b463348398ba2245441c88150b322716c238e9c907337fc2578e00890f221c41c857f0dee5d3c2434915895a12cc750441f8c72107c00a861291d31bfc21d84da8acf385c22f84531d29040603481010ace2034474873728b923a640696a30a36566c26688e90afe3f0a2b3c10100d2174444384db0dc210c421d85668ff3610cc20456780d2146c47287f90d86174c48a9501277a159a48ac6c30ba636ac475c4e9277a37ca474c5d329ca2bc2472c63908311fe620380690cc218cc35985048cc33a8475f85391c891476203863311d1040628d80690ba2040444384db080e1224218843b0cc2106428e86e10c26398c3f98195081a12b455c942329f62a4471c89c48dc35ff439b86e08a3b040444384db0862198403484af0a39)) (q (ReplayFast.packedGroup 6 0x175c06185d51b8258cc2e64195883e508c06180690e8e1fcc2eb85d3033606543f685d5085637046bc848d0a564eccb0885eb0ffe4fcc03496c109b2030c24794130d6607ea295c1cf17da07645b885ab076613e604b8100891b607420f442b885601a431985f7018615fc9fc81fa8857107c034842b0e6a1cdc24385bf0ae9121eb5987628857107c03481d5085510ee2d287fd0bc510ae2f296110b7e1d7a20fc0c300d2175c2ea8dc3083e10ec5f78487091a10dc27c842b025214ac2b887330ef6597a295c5d50bae030c6e18069083e10ec2468487086e13e45f7842b0e6e597c2ea85d70186370c034848d09f204a434787ab1b9e4f842768b728857175c2e98dc9159e2b3471485d51b861fcc0ca87ed0a021d1c094945d0ef63744a2c85a50b5604dc09d81d3068610ac6bd44f98186175c2e98dc90baa370c27c877b2aa6175c0618dbb0baa175c0618dc3025210ec5f781370276344c0e981d1021635ec5f98b7289f317542eb80c31b86107c03484f90a5606b43b287370e6615c2295c41f0186175c2e98dc9159e2b342ea8dc3090e123421b8e290ace16a4295801109f201a4ad984928acf01a427c841f2ce114ae27c841f091a108423e41fb83f62d2475044f9883e030c2eb85d31b922b3c56685d51b86121c24684371c5210e4034850108fa153420985a502bf057c6e5448d8bae030c6cb983d091a2394034448d8186175c6cb841f0baa370c2e98dc900d214042a6936f277e4f5c02a95c72bb5121e2eb80c3090e335c6cb44878186175c2ea8dc300d2121c39b87330ad9121e06185d7083e2b3c56685d51b86174c6e4806908ea121c094850f0ec9121e209848c887710ec3008486887710ec2eb80c3083e2b3c56685d51b8601a430987370e665172278c3c32b1d10ee06185d70ba6372421d85c3083e01a4269c6070ecd121e2eb80c300d2174c6e4843b083e170c3b341fb896e07ea21dc43b083e175c0618acf159a17546e185d31b92121c9df80430842420424684371c51121e2eb80c30ba63724239c15729f910ee03480c30bae174c6e484d302ae107c5678acd138a10ec2ff93e70ec23bcc712443b9c5214742d3441f8afe01a431986390bee030c9fc841f00d218cc31c8cd2883f38c40fdc4af1c450406adb87de8187030c03486330c7204043ff847303f6107c4e2859528b9107e2bf80c382021ffc23996a30a1a10ec0fd841f100213e424384f10c26122444380c309a33dac2ce448782021ffc23981fb083e01a4aa984d088e7121c2ea843b15ca2b9c0fd841f02022004034847309a237b427684e91702369c061962689a320943af4473820210ec2ea8473090e107c5728ae703f656ec24486131aee37b4412876100d111ce24385d508762b9457381fb083e040440087fd00d215342a485670912184c239983d1b4d11ce21d81011002175421984db08e6030c33e8e20890f10ec03485d50c7218b42b9847d1b4d10ee0fd810110561ff403484d10b7e56ec2f2848903464f9c2d2854b138910ae1d9859a83f7553c08085d30baa07ec6f3842b0a1a36aa215c42b090e07ec08085d3032a2bb4416843b1b19121e03487470fee1fb43cc84690f2d10ee4b188d32c8a349a0fdc1fb020220ac2e98487087614346d6443b820220ac215878b083e1ffc03484470ae61d7c2958d4d0ff210ec34b452b8a9615342958570890f0404417842b00d21d1c3f985d3032a1fb428684e91ade121c31c863b0c6618b42b5859f1d4239543308ec50cd63cac1d689150b35167e03487470fee06543f6870b1705121e034841f08561e2c3b0442b8202121c2cf842a890f040424388010ba637d441297e116d9167e1a1912b090d10ae080842b090f174c2ea8de7104e37aa215c42b0202201440087fd00d2174c2e88df52fc21e9c3d48dab1d0e11a4742442b8202174c413882b1bee14342748dae883f040420f882f104e121c03487390ffe1d1c3f985d3032a1fb42ea842b1b0e37acc0e85ab0b3e166c1a1834d0ac635222cfc5d30baa0e541d9839d17f24dd46b2459b8fbe55549bd456b80d21d1c3fb81950fda5bda20fc4870ba604043ff880100d21cdc2ea8de7083e10c46d5860709d62e1c061888727f61ffc9eb8570890f01a439b810110021ff43ff85d50ace121cb0e85a520ba068c0d6856b0b3615c45b78dd717f616e475a85231c81166e08087fd00d21cdc24385758b4a068c2f2456b8bca01a439c87ff0baa53b45fd8d211ace16f41dc8e7d1d260b6c1e38d4b07da0cf2243c0690e7216ac24385bf0a9a170c3ad879f0fe6066c0ca85d517f634846f783b928e625cc435817102de12c425b809b1cf63a247508c9f05fa0abc7254487820201a421584d1090e20943b1456789aa178444344878baa37b46eb87370bf2181c36b86cb090d13460808069099b209c3b144879d7e3ae42918e448857040403487370ffe517220fce6d09b5040603494e5090e040439b8733083e10ac5c58570885701a439b85d116ca1b8220fc06902021cdc24385d10dc213345bf4101820215fc03481010c6618b4a3c85730bfa17dc2fa84d1083e121ca7285d10b2a166c2cc8b7f0856178421887db1b62203c2b584ed037e07445b34101890e13442ba841f29ca040403485d10ace2b6c280854d16fe10c438d45758812101c2028e2e8acf) (q (ReplayFast.packedGroup 6 0x2a8c52e87109c1f025c4e24a99880a2a62388c99b1c162a5455484e71546383c40d87109c2317044cf4e0f88064832388ce0b152a2aa437484e70172383c388894311ee1fbc24084a1094a2a74a5081c30ace270c2e093429c1f101c9764e0d874e4a8254cc76b0ede568454c4e0b8e06101420380cd09b9381e30685fb0ecd1dee3bd96a29c031014204970c945710242be857715fe60b457349cb8dee13524cfc1572b89095620184071396267c12a497d8806101c4be499f95ba38040aa8a810bf618244cf950301462b7c50786db1c0e1b3c1cc9204933f38040468155150206bc4cf9439152e28ac20284071a62135c56f8ac7073a40e2515c405080e02dc05c8a2a9c0f50e454b4e03a6ea52fa700ce01149528ae56393ad1455380630685fb0ece571456c8e01075a2a5c0e6958f0b62159c56f88430d9642ec9b04e018c1a17ec3b38add039e5f1485d92dc864f17d4300867b064d37feaa881869bfb0d849bf4dfb9a76570a609cc052d42304a6fbc1c92bd537d67d68fba9be70ecc4844df183a620b41ac94049bdb452c94a8307215937ae7b58c509bd3379c1878ae89bcf379c82a82fb2089379e17c8311223d3776bb285ce9bb70aa41e641d783ae40826eac3c12989374e1ac83389ba30e749504dcf8d5e1ac440a4dcdae66592a6bfc5f52d852c763148d7e886f13b42708b1c826710dc3c381329b97434c82782ff20fd37263ff94049b8f51ac30986b5275d37163fe87449b6f570cb9a8db69b8312544434dbf8bee5ad26dcc801275d36de41f82d09b570d446164da7904e53ea5f7c3070a722fea096c12d17dd365e39b85169b2b4c448b991490c2e451a6c3c3c328dd35fe01f9547081d31fe63f8d7f212214dc84e4d7f8a7214ec95b4d7bab8620fa6bcd0370a3e40c26bbc77d0681359e2e785cb1acb16542aa4be197c2172a6a6c4e31af52dd63038b749a97101421b967297cb101421b8be49a93138c62c4cd7857e01f415b4cd38ffe203439145df8a46177a5fdc6291e4d2fe691b923b0f1a48fa5f9c6f72645079620d81e508312fbe3bd857097db17ac0d388870d664ef25e8c12729852e2ea6a800485330a6488782931fc92e0e3c395d89703478c17e907696ff1f341c94b7584e24f2a5b8c3a105b6572cb0495c0846f013c11b4b6f86ba5a0211bc23700d52db689d8b269623152458846c9892a2db436445998d76166424a46858d0a1de25b6c4ff234a124247ec6010bf21a5a0c8c59903211b16115947b00ae4eba005c55d0c860ff43c685210e5623f40058009085e20d4471892f0d8a248a47ec72b0c86187c2ae878d09f623f44988ed096cb12dc8ec4b518c721d9a5a4ceed04825a4a588c73715db165428b4ae995d20bf4186927095d3427417b908495b71df4bf24aa786c6588a550c1c3012e55e250ac3b90e9e1f924eac5bd2a622714361886516a20ada1cdc39b2a3527160a383a702e127062da948a908720a442144d38bee134a493d2af1ecd245e2a68762922b0624b378184922315347784909acb60eb41d08bd091f31eac12948eb8c0217e434e48e983725ff22eec5dd2b31231640d96e0917f17e436b48b989ce45a2278c1cd09e122de2ac90d90aa922b639580f32cd121d62a681938c721082070c6cf2edd036e06d819301c11e7640f88cd119e256c49f97d70f3914ce29a853320ed217640e81490b6a5c12420c0b9207120e625193a2900b20b41f847f9860244423fbc81b2eb51fce04d86d1053d1fb62fa86010ecd1f6e1d0811a846308c41198f308e633c548c0471ba5463d42384d7f52082405c257902e8dc344143708fa48df748647f384b1247d091e33582468dc3127c258913c8d4b1acc24a46618c1617f436f46418ad65cfa2f0c62b0afe1b5a2e8d02b096e12bc80845938902164a2d1d55507c5167e36586d1195115fe2ff85f70d3115d630185fb0d3115ce30285fd0d3115ae30585fd0dad159e30485fb0dad14ae2ff85f70d2d123e0f597b4891b0f7441586f910290dd6317864f08e21a72193cef30e3905ae0b58f9502d23f4a192c04530650c5e0f0908a833f1574b2b419b81e614bc0cbc72b09f9063e31a966c829b010c054414b911e099a08dc34905b61dc43e088190e9e0c9c246818f115a255c4b483e1062e0c54a0887970fbe1f7401d81df0a6a185c2d5811b117e45341bb83750332065c0cd814102960534355828b217a231445b88b90e1219040cf866f048208d4087885b10ba24442c0832510ea20cc398855d10810c9619289d5154228540e683c303110c96ade89c12ac62a9a0cfc03b03f221f4a24810e82371d3c3e0881905b60d2424689690fba1b0c3ef85ab0ee2255c3cb86170cba22b418b94110a6a0c54193818f07c20c643c588b5064a42f4ae082350c8a04640cf811b118a1b8c38486a5091e1364295836327a914ae0ef803b1b02363c5508d890a561ffca2e95db09e6363449385b510ea216c087452b8d861c7226cc1d5026d123e24795bd06d6524a247cc67188a20b438e418f86920b6c0c7448d916222ec97844878b5e25fa21dc77b0ad910ae48b8908883f1d743ad861283f70f743808814832b3bcc39140c38c9e10f2034c41f00d2065406181fb0c7217942f181a3104e10ec39b854b0ebd07ee20f80c300d216fc24340c3832a01a4246854d0ba6) (ReplayFast.packedGroup 6 0xa410dc35d05dd007e00f85fb0c0627bc10d91092f2e090411e918f249a47aca528faf0f56476c92882ff1489086e2fd8017274d075e90884a32455072e0938361292506ae324821a818b026406d40c1954603044e181cf0bd603044e180c50b8a2aa42b386cb152e18342fd840308121d9c98440c58182270c7088a9d0b62073c20284070bd234c44008aa90ace13543659325152a4d0c2639336818303142b38aa3018254644cd40c18812101c55180c50ace046c54a81ab1ca629f40608a27017a16f40e1809709c654ac70740c5954603045138405080e102406283a714fa394c0d58a9502362aa435092d5133506ae54e85bd0182289c240895d123223d48e784e309c2266ca8c8aa8818b058c0128403002e101c0628aa920165464054411b880a101c4e540c58182289c20284070d42266c06292d5152903160608a270d42266c375881b0b7a101c20485d70cbe2a747298a7d0fee25a4b218a99270e2ab2060c0c502360304551940b018903063068029035654b417880c1003e180c19e81cb04564e9416a8801285e0a9c9f441cb8182539c553894f10020a9ca8841bd93e22b7c3358ae083575ae49f4411b818a046ca058aa28237072c060860d0bf6009420184090236267ca32954d037a1844b0581aa837b046c4cf860d0bf6100c20481d703571d842ab90bb0b15046e2fd801702360cfc9d381ab014613c437641ab82360cfc0e580c1003e009430486032a9a06aca888281077e229c7d783ee8357072c4068801102220249e994bf066205ec166411b8c1a00a4012860905de519445382812a222004a5f818327d1031670587110356095408d84f9018a06f41ee8a4714b6139c3f789430e2a296c52386e91f5628023f7c4e7017223dc3f78a570b82294a38ad7c714ad0f761ee8715108e54b41e183f510522bfc3ed8aa713d5229e1df8e02908f17ec30486d9004a100c00b84070156402a38ac2551c1618342fd8025002e17042e297c70ece159c0558847114e2b7c36680990e29229e42385670806101c3ab86d126710f7630685fb004a100c00b8407045e4e9c1ee85c50ece159cbe380ab108e07c46fa48478ace100c2048a1b141e2016365930887bb007c18c8603045e08ac2fd8017274e20140f8884707ea20a41ee48478c1a17ec3048603142d20162fd8017045e4e9c20385672f451aa635483168ddb0f0c2b382be837b031418c801f0c0606f411589af0bf6005c9d3821107bb15d478c41bd86c60fdc4eb40c5863206f4062953b135d031641685fb0c1207342788c3922ae03141ee8610837b20b400f86090c0608bc11581bd2846275a27cc11b0e2206ac2fd80250c12005c3768805114e060c1df83c305024e4427c8846914f17ec00b88a72722211c1ac860d0bf628ec1db884306c61d8453c89e70e9e07c489c48a7af8e0d64539484786b22812402c1cd0bf618248ab8d870db217ec00b93910c1a00a4012860928de060c1df828105e244a419e8a048ddb183401485fb002e101420489bd1372074c453833f06b2455c4e693a7135e1bb4a9682f106791bb64ed85fb0c12101420489b30db207c4366915322ce15748b644f98dbe44a208dc71103562014a9682551c16046c05c8a7f042213e452387db15a5046e402952d04aa16ac08d84f9838616ac306802904220bc4376833d14f228ec53288190e9e1f041d384f8867b074c1ac81271b920cf2376c029080e10240a08149028e2a1453285a906b2049c9e7411b9c161bb4a96801f0c06101c204831907a6046c0a08149028e2a1453f85a904221ee43fe8809147e2a3ca7394bd077220643b8947306921d3c115896f12d20b444ad892905521e5c374865d299a2a32376c405081217542eb970d1591046ea9681c3108e084437681190242251c10889a7074e2bfc08d8a56928f1014204856f15051bb630685fb0ec20f4c42281a110ca230c3768a3f077250eca4e8a808ddb25d41e98e0b05820fe43e083a7138a55ac8a682db05ba291c09a88190ee238349ff89470dda4cca423c3d32a5a070c4238119024208444be8a4f15061f6c57749a78422048408c9439072a25f45278a8302362bba4bec405081215ba402c8050c1a17ec30486032846285a402c25502c6009400b80a7012a17ec3048403080e3f647ea86df09463f9238ac403202a101c81384091af22b642408ac6837b13c461c80c483571c440d581bc84ab508c4d341bdab7a269a0d5c711035606f40e6960b1c2a09521eec6df100906f64be899f07ba183400f80250c12180c38a86f9105a13c461c82810fa203149d7822b066606f238ace0b0e2a0f0ca1c856715f6385cab04e158c1a17ec20184091c2925f612a860d0bf6100c204897d1c2b1d842ab497d839a581212ac2550e29162e201840708124f7c91992572492162c56c4805a99a093c06247158bf60094304801701561b7c4be425582c60f0c12a943909e2382c20184070ace385c2db934325f2128c99641ab8e22009400b80a912fa38542fd86090dbe159ca9686f9284606ac1ca871513ad06ae41686f92a5a0f74306801f0c12180cac788050346069c0d595c527721f44c0847158e2a2a2270bc4e3159d1c567058acf012e070c20385bd1c1e1f048128865090222ec57987152b8938564be953b0acd294e2408a529c27275c2dd8adc8e23)))) (q (q (ReplayFast.packedGroup 6 0x5044e685c5100905061d6874f06a220842038409038a5cdc2cd814102921ee42d48ae2837b1cbc171413d839204f40c240f98bf6005c9d3836908061014204928b24be4a3494781bd0b0a157407c872f306e13ea388cad514562aca304c34514e506f622584651ea9046e38889691c022b9c28d811b0bf618243fb86df055e06f44d783dc8e2325a43888e0115cd1c4630685fb0ece2b7420184090e2252b4924413986d204ea08dd76902721fdc4b4855b02360b642fd8609080e1024b96948f14e61b7c52b82db1512394c2e581c91ba9246615f82b9077a0a0a453c8230e251fde2018405081224743fb88a709562464807491d880a10244368987094a40c42ae901c9233157480448a7880610142038409128d1fde25e84a30fed21b6201840508124c0c2ae92e89023100c20284632ab91fde2028407081240642ae90228273380409c4557956217144e341398272155c56a413982721fdc57788112ed25cb2408c819072a16ac2e285bf139a2b8c3df8149102226840e1809702021d3c52748118806101c4ba47f782720e542d58ae70b8a209c2df89cd15c624640a48ac90902197c4ae8aeb123a54644369637134104e63fb8139139a046c16c8aef0c1a17ec2018407149e1d841dc874f1fd64adc25292c68fef04e44e6811b0b56210c06082d9149e1fdca478a6a8fef20741d9840708120b6c1a28a832a8a394c46888cb15c621ac4a487bf0fee0c043ef46ed9ca6172a09cc5c515cd046e30685fb0272380445386ed139a046c408811b080610242aa8747149e170c57181c9108637f40608a6b075a23d208dc11b100a210c06083ad149d201656a860d0bf6100c204875f15ce297457585671009046e56a860d0bf6100c204811b15de1d7c3a692d30a3e4ada08dc84301822b544cd85ab15ce38444138ae30f7e120456495010236268457581c70d9655924cdc403080e1024960851f25511bb609c8969080e10240de86ed0a3615e42e38aff1ca6210c4d38a888ddb04e44b481bd135e1bb44cd8ae08ddb18342fd88110272229c4b481bd13ae1bb40e48843030a03040aa839d147d1bb630680290dda0bbc4d9c1c91bf90f7657f8a57075a0f724d7c60d0bf61e2c4088adc934f0e74060499b908603041d68a4a930f101420384092662157498a48a7914e25a6201840714ba25a24bed423018125d6a8c89698ace402a48cce0b2a02046c51789a10d422baa388c403080a147c290855d25d51bb6376830d0e2123d61a288f48aeb101420490930aba425a0dec1bd123215d2453ce0115ce095409c88a6928f4bbc2ae92e092331294423c403080a102442348a788061014203840915e6394c54483a7037a15d42528847a55a1574953461189da2a822bac40508123ff42ae900084ab162476b41bd880a101c20492b90aba4b0209cce010c22155c30680290bf6095456a81bd15c21d9c2ba82ef06c204e22bac6ed0e220c4c42341bd8aae095456a878b15ba42ec52e85fb0c1a1d940148409108e0bbcaa58575037a24642ae935084ab18342fd82550f1620463b0949c8fef07140a4816e84ab1fdc1a1860d0bf652743b08255291e229c1b380c110222b8c53795c111622324aa28af30b8a2742453c7f7293a1d1c30685fb0ec20954a478343072a0d9c06088a711eb16ac414896f12ea22d446995c12a8a2b9c2e289cc914f16ac4148a7312ea17144699545137920a63df881d0fbd204620384091ca6170c1e34255a93a18342fd8761005209523fbc6110c1a00a4203840910221fdc17782f11ca620a45778dfd03aa172a414c405105223d44538947094a3fcc1838f96928f101420390af060e4a5a453c403080a4a44183909e9053100c20384090aba20a44538403080e10241838f992146129485a4919880610142039317203e129497548f5880a4402453d14122aa12947da48298806101c204929b1fee129494947f78c221fdc4144847880a1024940855d24f120a63088aef291e29ac2018407042203041a292611fd2129493248118c2218342fd81810b8a52743b088110fee2b9a408c60d005237f417747f7880a10243768711060e498c2ae92668e23101420491170aba444a376c405081241f42ae90788c231bb43088e01149d184630680290c220bbc388857b026a295c1b0877d2c351c46bb48a448c23101c20487f70c2215743884611880a101c30892768fef100c202840924ea157493947ef847a2fea3bdc0952e0904e6093813903aa2b72376c60d005217ec3b086ed05de1c561b0813a8ddb18342fd8403080e10243b0877b149e1bb42ae92750e233fbc252927a8ddb100c202840724ee49cc308c4a51fd9155e2018409214a146c70343f987f2442227cd79f22110fe68df82891fbd06ce0d9881486df1df419d42e381f20dbc171939328350fc60aa838a87df0c3c18690d287bb210c060433f8c1a17ec19ec7612c321d9a12ac36105dd01d641483f0803f5da430680290bf60fe42018017080a101c2048f3f24224904828921f2456014401a8987003e08bc12a9109067a29a49c88a4505de476c07c82db2d0e0a144478833283601d48df82a31fbd0cf6bb48403080a414479f9369003d095679f8403080a4144908921f00a218a412a91eb263a41ba12ad7691e7e100c2029051003e291412a82cda3b60bf483742558c1a) (q (ReplayFast.packedGroup 6 0x26824dac81d2fd526be543857515e1269e0f381e9281126860b687e9090e079c0f48af92812139e24389a5090e05b424784e715991c36386950510e5267e0f681eb21e5266e1ce8a0693230d543358408867b183c2fe833c930f29044bfc39d147923c61ca860f004e17f400a84210a2e1d9ca4a8ad7158a1ba4a1a4803900617043fe94fe90831f042d884812a5100a60e380288cbf0e5432f897f012e070c4208acb10ba2a4a32fc99d1346197c4c548418dd202e442080dd153623c4428497f9392273c4df86e9017212040e38edf2a2d25f61ce93c4918b1384276899c891f0334381848e885710ac4bf40f98eea03e2243c1eb03d205b4167963b01661b8ca1895c30fd2183c0f385fd269e121cba4856b0c8244a450c89b1131e025c0e184ed1189121e40085fd002a179c21094ff1012200c0f381eb0ad605bc894864114162844240848682df079c0f596a926d505b60b689fd02de28d4367860b0bfa1b6c0f681e720ea443c8f082fd143d25ae30585fd0db6079c0f5936b225105be4b5816d02de5ddc0c18d31146505be0b7816d13fa25d60f381eb225125ae0b689fd03ce07ac0b7828e908f079c0f595e282df19840b6c847144a079c0f5816d136a07140b7881d07660ad44ae808d146215d44ea8a2292bb079c0f582b7056a1b0c04689c082df05b40b748b98d865cfa0b7c9b5108e287c1e3816f0aea28c22c8c68f28f105b60b69563146505b64b58847144a25d44da81c50766287c4ae88d1119221ac45d816f146215d451183c7229a05b418088b882df211c51281c512ba232c4a488d1118e21ac46688b512fa0ecc0f481490b6a1efc4b4947302de164451b830109e62b6cc168a212b8228b20b6c847144a0ecc0e2814702da0234bae497592ea287c4bec847144a07a41a88345146e2b6c5104975928e288c3e08847144a0e7451a882303ce287c4ba897d1196252432082b30d961f74887831320e925f650f8847144a59140e38991014619024bac847144a079c0f5897d12ea59124bec6cb128e288c3e08847144a0e7441188cb12921f743a78757146e28a4b0c8a3292eb071c4c880a3056925ae3a38847144a183c0f685fd03d2287c3b08767075a28cc4139619136a07144ae88c9119622ec4a48969146215d42df8a230bd2453416d81a51aee28824b4c5b5105125764238a25075a07b40f483e106860d1419c8a20928f07b40f583c107e12476046973e908f07b40f488471ba62882423c211108d08e62b98238908f28dc4238a230fb6287a47ac1e703d65694436c56b056d211e0f681eb003e211c1c5838d03461ff443683f2917307b40f38ae9227121b643689b5143e0ee430781e70bfa07a442183630ec227848d4913904663d82436ca1f0e9e0d9c51b484783da07ac00f83bd13fa079c0f59777107b1984894457582c215d23f3c3670ec51f964109512839f073c2e281868fc71f943f387e290770e3c1c586bd1e4520e6a538c5a902344242919106900b191430e82350ce91fde314861b22191cbe01e872e8f371e6c83a47bba0de14cc838479ba4b2465488791e1046a4ca23b2d235247e41ac4b591048e6300f4079872f9076103a388cd9d1aba366c5b88d3c8c9320743dd83e28c1b18348b1922d0932484a306d229247212849064609a6e6481a301c0170f921f34b8343178c920c5a2fdc2ff2c991146228845908d64c6a228cf7908a23dc20b5c16b295d162e37b81108b0b07140e18b5c8aeb07b40f587cf0725159e0e281c31331155eba4975c89f70eb41d98bc6890f3f6490584bd24611026411883c880f18ac36b44058c4a103a201c8252cf90f7615395d2804b1dd4012423184621cc219fd255107248b2171cd112b1105061aa879a82374ce481492f50956405a07cc0250856121a060d007258a4ad425092da804b13d488a401f877e0fc200bc01f1c02005c20184090aa2009400b80f92f9e2b7470980c081f3005c30685fb01f21d9485d94592b8a162a07cc409002e100c2a7860d0bf61d82060c017080610249b290a70a464c02012c0c1004a005cb0b80f92ed21c4207cc0172c2e267c201840901f24d9457984f5214614d498040f9802e585c0128adc8183009440297690b0900a637488b8804b005c20184090aa1005e700833f2ed25cf4b968141023618340148405157628ac56e8a570422030400b818305c6170ca4e8a7305de0f745798747068a23d4423857501f2112c17e912e802f046c0128017080e02a212cc3690d220962203c33f2ed22aec7008141080a101c8928acf084a100c90484651e6d101e19f97690bf6180c55d84070d36100c2028f62880f0cfc57d833f1c025da4b9683691576295c0a0811b004a005c27484070aae02a4171821109f5155eb06971509f718240604407880a102494c855d25390cfe19f95191056046c012801729f602a219fce010282101419f976920a6159c203857b16021b2c436881108964c9a203ce0102820cfcbb485850a36046c27d808d0b562b042ab86cb080e25f227dc33f2ed238040a084fb0b7e16162c28ac30af22ac22c2c57b2f8113ee57b857b156d101e0e288232e890cfe08d8025002e4e1c6d380a882832b9c4be814115cd0b8e0bf8dfc8283293c08d84030812050417185c5067e429456a42e3804a005c9c380a882832bbc08d808d0b56) (ReplayFast.packedGroup 6 0x694aed46778e6e152ca4245ed8cf217b433b4a17806201aa507c6532f9510ae2158024802f005c6e34327802e0c9a342c0170d09281600b8b74883f005c20f4a01802e35f24fec0171c5110a600b842882bf005c0af4195802e06520a9c01702a51de600b877893e3005cb8349ef802e343a045c017011527ae00b8fc293cf005c82449e1802e4d5a4efc01726a9277600b946a93b7005c77949d7802e4f2a0c6c017031904be00b812e93ab005c9c6402b802e00aa309c0170c2527463348794939f0eccaa295550fc5143628694e48ff31fe487c49cd807617ee39685fa93931bac7b24591904a16424e3c0b303ce07a4106834721c5270e4048722836706c40d947eb83da07a41b587eb12fd27060f681e91aed21b62fc886c937b071c1f4497d903a25f24b4c3b312d126ee40e8dd0914f1bac45349b987be37ca4d6c3951bd121761d9885c9343591c474499b8c3a53aa4c3c1c72f9925fe890801e92bb20b49ee45d9838e5dc2246c5d9091901be0ad806e87bb01f41ee48f580d239aa45cc017058202cca59486d8c025c8a3c9c3430f2516ce2dc85b290ab14ec875485181965d1a423d1a5282d03ae07581368fd7201c1a046e18c1e17f43d587608b275e4488242178926402a013c6c3003e0e540138a9f159a164c57840278c1e009c0f380152e9a0cf4a488517292a085c37097410df51ab61198f1e8bdf071c4288855113a233c4bc87eb07d1168e7e282871f49121e1ae8486803f007c14281e703d61984147455793a616d4578450591a20f821f9c7b90f7e1f04b8e43219192227446883d5016e071c4bc832303410af640e93c514c2262a00fc01f03da07ac19083f3057a14141d9838b02aa26c215ec2bd07e6155c1b4860f0bfa27fc3b086ad240d155eb8882bc87e70c8415e81e703d2094c00f8557128e0fcc1d6898687e75d742ab83f3014620741a181e703d60adc36185ef0d5a211c3e085a30fb9211e4a39207067a2a1a356c1ed03ce4dca2f7c993038e57b4528908d14a9155e40e834303ce5d7404685570bde07144ae86ad14a215d44ea8a3c8d5b079c0f582b703da4dcc40e86c3285117be2ab8369136e183c2fe876106de27722abc3ad076626da190c2bd003e2824190855706d217ba2abc1eb03ce0adc2ab85ef803e290430785fd15561d841b745578bfa182c08f86910dad0c8600f8a092eba007c1908999014626fc1dc8a408643007c19085ef14f50c86068975d128e5d2215ec01f057a0c8453d85570bdf0e84520455783ce007c2ab89ec86430c8415e85ef075a25fa2f7c1e70aaf07a4240d183108e43f2190c2bd01660f540f681e903d6277c4f48481103a155c4c691831cc246d48e980b7038e25f4161837111a223240d0964302320c843b5834113c9155ebae808d103a079c05189ad038a2752282c99b1411123e0ab85c329f912061ce89e887e7079c0f5886c857b07b40f5838b02aa007c15e83f3137e0eb44db43f38166007c0f681eb0716055415e83f313421204106857503ce0ecc5048a9b0b6a141415a857503d2123c8c885fd0c161b5c2e595192e91123e2ba81ed03ce07a40f590ed233645f424791ad0d5a01dc2f790588a0b007c1d98a0903d6079cb77448f802e183c2fe860b0c0a1412240ca67076626ea1f9c9ed076626b215ec01f01660af41f9820d091e277a15ec1ed03d60e2c0aa838d0f7226842ba81e714ce280c53689bb038a16d415e43f383d2079c87281ed233207ac8bd838b02aa0e343dc89a10aea0db400f83f3091e12041a382ff233e46a41b587ab1e09123e0f681eb071605542ba89ed13e626b440e81c512b90af642e82bd2ac912060f681eb071605544db801703d207ac0f6838b035e0e3440487b90aea007c30785fd0c16181424785bd0aae2a6c28291a30902221c5494893a83650ac4494557838a5592247c1e903ce007c1b6857503da07ac1c687b9071605548bd919921ca5bbc1f9ca0913be28444d8834b0b6a071442e864904d600e417f86271e123ef200fc1ed03d6007c47a8aa71172277c247838d0ffa0fca247c01f11ea22e40598557154e277c10681ed03d2281c24789ff05b646622abc5fd0c16007cad288f50db2143c2ab435b83da07a41ad48b98bfa182c00f95a511ea1b6445c49a183da07a40f5838d0716201cacb492b93fe28743ed8a069173079c0f5828e8aaf079c0f5828f1405007e553801e86df1d3c90342bd8d86023415e401fa872007a1adc35b06dd143e0f681e91ba50fce059860f03da079c2fe81e903a6210c1f98a1d0ec227fc1ac874f140608348ce91a905ee43ba00fc50f14aa07b40f583a107722a1c00f89d28a1f27dc0f4850f1426155c57c88b910862bf42b9866b234d22e64fb80b303da07a41068dd314e1211e1198f328aaf20b41fa85568a1f143c57c828500460054ac880a7108d143e14285fd0c161c1c36686d92409139e04688b8891f123c4ff83a51479123e1d083b7140d121e0f681e906710dce094850e863f079c0f48f18863b54bc4ef416d8db244a2059c48702da123c56689a113ee26e457c86e90bae07b40f481eb0fd258ec16789a509ce20344008809016606bcaeb839314e22a1c18e94e7153d0c761e981ed03d207ac41181c723b246f48c5837106e60c7418f892a937307a40f59430934305b40f481eb2862))) (q (ReplayFast.packedGroup 6 0xcf41b4898c82db07b40f48557052205b453b833906ba0c844fd416d8aae07b40f4816d024e0ce41a0835d0ffe15cc18f94e513ed05b618d82310522155c00f83950166079c0f48a6714ea159c0e3835107c2233c49f825702da1974453431b8522155c2878a710a1e079c0f4955b0ae63c644f242bd814e07b40f3831a85230a4418c85570462163417f8099012e0af432089b0857b007c1e183bf0579163600f8023002a4dac1e180a8852308c42ab83190ace079c0f4825702da0a4217fc1ed03ce3e947e782ff1fcd0a46118816f83da079c763416d8c160a44a72981d0ffa25fc203864102de05b22b3c36b18620cf22abc55706d25c4218dc31b23c60c2487c45578462029c0f6948f01665acc273c9f7041a29c2053c1ed03ce07a405340bd83da079c05e433d83da079c8f990fb05fe4742118c60f0bfa08c4273876084630cf41088230863b0c7c2ab8211143908c611889a70639155e347833c863b08c44c689ed0e8e007c1ca881d278a232c4a4831d0d861f743df87c113e615d44f4431d8166007c1ca92e5011a02dcb9f831c89cf079c0f488f904ad0d6e4b58a18867749f48af82fd218108c630785fd04621d84013833b003e508c6d397490c820f3219dc60f0046182c37b882b067a4ef4b7f85e32c2216fc0d38dc08463009c11882910dee045c19e429195f213b44d2423183da07a411889f7063e15cc3d587a1067629c405981e92acd08c601386f7067a2094391868f13ee08c4148834f153d0cf630785fd0ec10a464fb831f134a2ae450e80630f563cc2118c9f7063e009c30781e9105a4ef4a2186e106b629c411889c6817b3bfcae68f2e814f45fc87082ff232d009e05e80a7004e0a4405e802714ba138c566429189c62b420fac1c30b7a383a0edc5b5003e0e5442e84e704d502f605389a914ba2692053c8c5004f02cc01386eb003e0e540ed80b7014e02f454f979d2c7e1b0c366808d2e7e284a05ec0a70166076c05b8027017a1bac00f839503ea26fcbce963f0d861b34046973f136107d630580270046124c00f81f5014e02cc0ed86eb072a0a44a1a880315350c8e05986eb003e0e5452082c78d965e720fac0a7004e076c19e870712d5029e05e8027014e007c05989d307860efc5238a12814f009c05e8023003e182c41780a70926179c40188f0814f1c1c053816dae921902053c70703ce17f4011860b03d60054053816d1361076e05e80271316076c00f80b307860efc49d898e83b7266440d80b30dd6264c0ed88cf127e1b2cbb741db803e0e540f681e907c60d0c1a28339132902f605980270dd607d42ab899d134a265c05e881b058e02cc0ed89930a1e265416d87db229a26ac460960b114245ac4c642c7828e02cc05e85d7003e0e540f681e90ace26641f388d111924a2444e964302320b1c3b5832306822652148c0b3016e1bac00f83950521155e05986a1004d109683b905f05fe410a190c573063d0a46bce84e72c7d07d60138575016607d4350881b003e0e5405989a3131e1efc2da86cd127a26020fac0270aea058c00f83bd0cbd009e00f8395004e07d421282910c8e2a1c4e98575077a070c5788a9f14aa1efc19085572aca1b0c2c64647852210940fa80270166284c54389d3012a15d40e1957315e2214c0a4855710ce5fc2212c027084a26922c6c0b3016e007c1ca834507c2234442b891d01b9109601381f50c8e274a148c027134907d600f81f5077e0f0c01380b3072a2b345098a8714aa0984492889f117a57e416d850f14e107d60fa8027134a0a44190c01f072a02cc0f381e9153e2b3440e92e5278a2344464885711ee227446a938b29e600bca0481e903da29c45c18ae5084a06acb4e88848523007c1ca80b307aa2a7c566881d0bae1bc497293c511a2232446588f7113a2524aca89252fce27dc3548a870782267c2ba8a130f722bc414889292b9e163419046a983ce07a4b21877104b22bf215ec92b140507d657c8027804e297456889a913b207d415e8a8b0c8f025c0e180b3016e037442988670b7a271215ec1c3003e02cc2ba83bd15ea28640a485b5012a5fc4434957283eb29644d489d9038602cc37885d71312007c1ca83d5078e2a942ba881d057a2bd497288d11192232c3df85b5011e024c43588c711ee22744a489290fbe1f8408393ff0cce4e2ca7986470e4e1aa208dc0f103e9009e08d883d1056007cba9801f0c16008c24983c32e7e4234013483d8c16008c00f811b0786124c1e089a915a22a2c552897d11a2231c401884115e9046e0f381eb26d620f430580230926046c4c7833d94162824059801f072a207497293c511a2232c47b8949239e565450884ab095215d44dd8a0682374dac2fe8015105e198419e897513fe046cae884208237046c2f38757141924ee49d8996948f24ec5434a4593aa04da51fd6ff0f5e27c4bd64a3b80ba3dca51bc68b0d02184a47fc5b511fd28d604b94029467206c3a783510fba55544394a31812a5502517c153030d28b604486bf04fd28ae19987889453032c0154a27869a4dea512c393037e0b24a6e4a2390c24ec47884a218d6618d43278471083a003c0088443092a10a44fe93d1031d287e317804308e21072000c0010012044a27ec0f309f9287630285fd0d390e161c283c694374fe472941f583be07d233cc5bf0bd2) (q (ReplayFast.packedGroup 6 0xc2c8b749758ffe2034390485b81e63d242ae8f9f10b525ae183830b22c9258e64984e51931251e1898b80927b46e4912493ba216470414592548d8f189c01d86c691c7238c09a4557883e155a495c5db092d24967ed9105051246f2491c3132129247618992d69237191c177490faf620fa247cc9fd0b4d23c61ec86030b010b36166910891cf50b4a8f877284c31574079872b2d2a0982471cd0b0af63482469c30d061e41da462cdcb06260bf494148c1ad1e324a45ec6f72e2d227e7ea920d093e482a442cf0101cd21a6997977f2462126490b412b82560412433c3db024e06fa432d11b0719214e31a801690970deca16405b80b6015c0df474382061d0c81a484588ce09045fd484180a2090c22d8a16907b18649c748158c523e6a401c62529ad1fae180935a8a7b150c48d9441080914963f58525219614f485145258a4a149c85647ebaee6435a27bc82509ed1ede05c86e926951ec636886cb19291e9e189967e8f43444492d82411e8d1d667f18fd508ce3b2a0dcc1b914491d460dc8a3a8e9706e4507473d83722882394c1b930251c9e0dc8dcc8e1b06e46e746f1837237da0fdc1b903f51bbe0dc97788dc306e480d46db83725cca356c1b930151aa60dc91508d4f06e4b4246a18372608a330c1b92065197e0dc90ce8c8f06e439e464183723412307c1b92911182e0dc94268bc706e43d345d383724f422c6c1b927e116060dc8814837f06e40df45759032593a2b9c1c928a1159e0dc980b2781155e3bc87b08a1f18643ac87b70ce9139e47587608017115c30c800a898b18042fc869a890f15e4690442d88ea193c34c43f38bf21a621eac03304663c4a1e4c62526b90dc6312949e86b7213c50b433d8022124219cc72b1df90c8e128944e83573e840d543219e42098218fc0332c0e506418d431d88ca2c7218dc033009e08cc0354073849e01ca140c02105010b1e22c82c685ff506450b42dd8c9e1112163c55d04c2239cb2842c38ca21a6a148c46f00d6043e425810e84c700f45c542618aba4f8a12cc03b2f4908e62bd8dd68463213450b41e78c6a1b6a0eec74f18d1076ea6480ac82df003cb7340f580a203d20a7c0b92b19047eba189db032a1c8433f89ee823b1384a9b411990c2434207ac55d01e61604487883511f65a5a05ec251287d029e31687ab1f1501a69f58e52804f16c4693402383d607a430585fd03ce02cc0348023004e27fc0538a39041a45e4870828b0dbe4652053c027004608bc0f681e9291e143c19c81270fd5009e03480a7004e143c51c402780d202f400f80a7078626dc1de8a3d004e21940fa402780d2007c05383bd147a07b401181e9016602f4106917f05ba07ac8bc82631cae0f0c4db81470386261405b822f004e13141ea81dd113a21148b589790242047452c86ef149a0c741089197026a1d2c18f8923143a238c2238431085a461a053c069004602cc05e801f072a29040e3881d278a233446488b5014e0f1c51e811f02ae03d4106834b2c8e583ca2281c92742293207ac069016602f40f681e914722e0c52685d501ea046416196430ed65baa08cc02303ce07ac35690f081eb07a40f68a39170629342ea889d130a02cc05b83d50c1e17f40ee81eb22f245fc4bc826306e21bbc422811901ea270409a8761232e1cb47d3874b2de5047e51e801f078e29040598395103a4f1446481c7016e0f5452885d3029e211408c94c8814f15d44a38a5103b626da011c0691326029c013811f26d605bc11c802306b613b411840238cc2007c2fe80230c16005441594790d26107480584950aea42341e442398cc2007c1ca80b303d6284c1488a9f0da23f2c0e395ed04c226ba0b7c661004e05bc41693bc82df19849b5806903ce07ac1ad84ed1f6627fa08fc16f00d2047c2758a42823f00542fe816f083a009c034811f0dee045c9068a43026a103452488192a76290400f839501664b9452a80972e9a26da0b7c069023e079c0f48238823f047c2768a58823f296408f816e846302cc375801f072a25ac1638a0882df02cc35089b6823f007c1e18322817b01a44c940a793c601a60348a5d023e08c405980a709ce01a452e89a5024e143c0f481ed067208c4013806902de1bdc12c872106360bfc06b80bc8637155c08f801f05661faa12cc557023e01a411881ed03d21ffc41696eb0acd047e03481e703d2096403481e703d2047c11cc69304ad047e08f823915f90af625f9216823f047c4d2823994ba01a208fc487047201a4a9d811f04620af452e80b3016e2ae454f84eb0fc90af6a9d81e703d2095c15e8a5d15710af632e877106362a7c41582bc8637197400f8395038e3ddc235816e857b007c1ca874f10321e5c4ac89631292234c4de8a9f07e607542f485ab28e508e60348a5d14e1047e03481ed03d20d0c08f86912a760ce415e823906a2299a15ec319069208e2148c099142508e653b8345155505b6bf187fd210101a60b6829100d20c844c6406983ce07a412b816d135208e41a1801f072a0a444d58363133221cc467893f119a256c4648231014e08bc40f80b30dd617f4302865d0d2e111c05e870d114e01a41ae83431356260c05983d503ba26543b8821512521e5c03686a70e521d44ae4423982da0a44b8881e703d208e44c6429182da08c405981ed291e265405382bd041a) (ReplayFast.packedGroup 6 0x21b6303886c93af145c4ef48c58a2e275a1bfc74106fd1fa601f960680df1f1c03745178fd2008a24ac5950a8e17dc24a80210bf2145a01bc8c5006d22b629788ac8ef70ebc3bd41338266434250ac82b17d91da640c8a148d5f0e9c3b446a78d5e1a9a12cc64504b129ae2de8bf4913f29ac44f9229094a3f6a174d04320ea0a5c7ca415982b20ba25e0d1ff249e1f549284bbfa0ca43fc17e91d4949f03ac0118a4e9717484483791090f4e49425c1c5550ab2170c28c4b81a43243fc18990648ba317449274b75a432475487f89cd20c925ae4b5908895771ce455d4af395e60eb41d98bca898f47dc26391fa961b12e491c4b018b6e360257fca1b078d2bf62d485a715f7151c2e74a4b94961a7257cc2b915ea0a0a4f4c52913d24c1257bcaf71fca541c7ed4af795ee483425e923c95ef12dc258921695eb0ae41bd82be94cb20940f6871714c92bce68083b917bd2bc61dc8bdc95df404c9af459b9032166a575c5a90a8e23e2067c0cf068a3502574c6ad0ae12b9e139839285d3007c174839095cb03fc0df42398472378a571c02102ba3be2570cc35185631a43ed8c3c95bf0d941e34adda0d212ac7ca4adb9a2e05ca496c81d125a0f8256cccb919ba32c43ed8cbc95af20643a7879695ab3d1c232921895a727f43a242e984ea0ba41c74ad1874e33ba567d68104ad293e4ed8a4e959b3104660820d1a650216042828281433d048c882332215027604e80a113aa3c724f2d30f13ca52ac2924acb8bea4ff2564c3d706d52b1e5e183b319f9165e2e785970aa91c463888d068f071e0c2c04327904a0c9a554caa918e52b166418c7095870eb4b5b4ac1ab020baa55dc73702091136783844d061a249a55cc6f90ca92ade1a98aab191d0dfe1bf82ec9567016c1144ab18d0e184a495c92b0c252ab61bf86e095570d3c1aa813495530ecc5d143e7925a0f9a552d2cf1ffe12f49554aa38a8614bc9564aa19936329c2bc8c9e953f12bc25b8ffa8c1f089cb23860e953b107c472411982322e0a54dc47b1533017409b44c7898e47e254bd1351eb6090496c428d9f720a3487b429385260a1c7e44a95876e0ec45e043a387462f021ccc399075e2efa549c39102b2246c1c64a8fa392400c1449134951b11bc79b4a8b85de44723afc8e90ebd2a262de8b9c950f15542e34a859fce444414491c68937126c91b4a8387b206fa24dd22b0936492a09fc13f1e692a067ea90ff051246da032c03300c9111631180f12ca9017602e81290889266611d8998862f0ff418b4a7fa3ea11947994a7da5be4ad484d83c924dd29ee10182010bee00442494a79866628e253bd2031e6608ec8c14a75aefa485a539d0fd24060904799464d8c9a1e22538d0630626481a537d20523f2128c8fa45a3abc6168c149828d21e10a6614c90fd1fa60a5c90241d18d621b7a075c1d101d529b639086f327f221a2535c89f096212647ec4a69807a410a533c6231df526c67e78b6523c125ae4d8896b06124312532c64713e1296e0e991568ac71c042b143dd8c561b7a0fdc64d0ca207ec1ee943094b306d439282d4870302141c04a57abaa4ee252ac0cd2c025792529c37b05da181c7d44a518e020d0212dc25304b6514a527c6c10c2528debb185ca8f9b1f343e48a36949b278c51c832f0725292ea52961294931f0461e47d18d5a1f42523c6250c5254fc8bb444f87261f242274a438c5a23a43b044dd80fe1372520c8e90d5a155251ecf230b2528ee327981694730f642c089d98b1a2762512c7c9072528863198a1d8e1a1b6250dc7cf29811de63bc8402943323a4a214a138de6107cb8c4a11a99e1e22507c6ad2909283612e825716de11e2505cd010e9e36424e9cd5f1a7e274c68549c38ffa270a3a8c751088520e641c8c689413016c1124a07ad5a0bba501c77117e127fe30e8cf493f71c042c049f780ae08aa4ddc2010406003c4dd49f392921f8a4f6c60f045527a629f852493cb14942a1930e93c71ac44ecc7c90c251e0e2ee87830c25262e4c58d90918b372c462911922dd16be2d78d8c93a71f6c6d949c78c6a3b523c2d5bf2961113e3e68612889b11348548ef5089e42c2226c78508ce113477547859dd2116c84f47018f0a1e0430946fd858202cc38086fd083e45624e2c7a30f5216024d2c6b50c2511863a78b3e88ab02147714449934a11547aa84491ea5115622a8461254d033e69983491ae9020604080ce937f26fc7ae89c51ead26fe4df92bd08aa4b324dfc9bf138b114c2368f549383026c04c8b0c937f116c95d49bd8e1a1b7a41dc25108f909f603e883b04f9143e3c6850e937717d41154337ac8e191c19b870d0c25269e95889a7255502be02186f9210602ac7d880ae936f093ca51435b8a72437439788df00120d6a4d8c96b2099125e03e86bf28ea286c24b49af860e59524d5c1c92741269e95889a6935318d436f42e985d2184a491c92325a1269e96584a1257d269695d8f57089e4aaa4d1c9d50de1267e02180aa933b0cacb404999809e1914b6a47b5904a1ed439149978db602aa4a3c6330dbd1f663e987d9240d04060a487bf02011fe64a387f8932b18e42a5965c93270c1c1859110931f0c1c882498d93aa217a4c5c3491a6d26261a6813492c7258c5944985aef648f24c1c15f0b492606ad088c092ff27f42d0497d860e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3c8564649875a19225f1c47d295211d2308cbe31ad63684663861116c10e9e24183a6823b314c620811d189539f60e38d469c5f1d04af44389837e0e247174e2385ee0c3c7a68241250d387e00d8fae9b0b3c147284a8395065dc26a7c1290ae21e0e3ff87828e7f36041d98bf4871b120ca71838d07161cfcaa44d478dd63f1a2dcc66b0e1d16b62d685b917f91e0e403880d0f0534d61778123026d08e611c902c9507541438746a78d4e101a407c807101a203c3c1494d8d6625324c6ca8305dd248e4c689229827387c6964ab7935a4faca4a498d9c464594188904c8e4f2adc609417f82fe05e4393413d931a04f2672c6b307b916a64fe85a88d8333943608351068a351a672c6c11a6a0d246c24673809e19143394c4d9652025c5d9498b931604d4680834d19d1113e22783c68d8304d467f834d19c9190632086c11899262e4c5834506a2353a73dcfd323f6035c799406193aa018271ec70127c9283e1ec8a0f1ca5313e00d8442931b029404f898c819f033c627813499c713ac5944c4f99c60d3467e4c4d8c8238f261dc013278d2db60e395ec938327045b640c38186110c00c80cb0d4a221a215c42b187530ce0e38f76885730cc626842b189d39e61d68c449cef39ac60083ad180939d64438d550196110a1f3c81d07cd39ce90392050fa6480226ec07909b939c679d9105247621149064ca78112329a585d74b2b462c2a563cbd5158d39be2758b1e9cdb020c0df45098a124172735c3b707623082732d679045119cea4086729cc71b6c0544ae9a826293a51dca3b0c2610a45744e618df2323a726ce4d18a109de13b80a89cbb2894153838e8d8309d430941d783ae493a13bc07f04ee1b0272dc04129c1140e281855486a70d4c6208c2306a2315202cc059018539666348c4506a230aa243c135090e346a6a4cd49163d184641186109caf1b2c6084e358c6a38d272acecb001a3cf2728cb1b1882312c0148c52852f11bc14b44a1894248c2727d3ed2435393662f857718b5392e327875086a72aac6ba835319f92ade5558ab718e5392626d80cb1a493916a3191e89c8718bca514b038136026458142d78e060b5a720c701147138fe07882de85af033416b4e3daafe184a362c6510d890a5e7a28eff052e3b2a033c03500cd38ee43084748f0b1e144304e3983e20d6a71bd29f1e9e09048934e358a9a1062719c0eb16751966334924c8adf4f2469d856d0ade1964a614e318c9e1a6a717c9e905e138b617793eb025938ae36793789c3f13b45a24d5593d613525edd77107d23e1c6fc4af189624ad227dc4fb15e233fa5eac3ad07722f6a1d3ce1f17aa0e9c6aa4e2998820e7461d4e199c32110a712cd1d081233fa711c30f2ea1248e49191309c4313b4baa4e1f87662f526a6cd4d16b9387638684068b6716cc5fa4e1b8f1a09624d6c9ad0c113866a1e874a9c2f1c0c9914e1590621c32709c4ff276128c60d68a30939b273491b4e118e1641d2707c259230938360be8177037d382e2fa94d09c0f418c903830123a5380e8358311247d380658e90649b6736cc8214ae5a49e4844257923693d303ec57249e5a0c647d4903853d23a514964f285250a8227a26fdd0d90c0e2bb26e0d47705e20e1c15d4a5fa0ce370491348b78aaa156445b859514bd37de98c8739150703fc07d8a8305d937d618991089327264c87d9061062647ca6f9c1351be6308c3358d0c9be719bcbe14519861a14626f4d101220e3e7487c4bed917e2fb215ecde91faa0af49094de99bd212e425d8fe49bd349546f1c4bd1fc1374e894837b0531146617e91d2891322dc2aa8607091214626e8d0fd1b9f2c748fa4dcd8a72147c83646bb8d6e1aec305857e9b971ce43b34d659aca15626e4c31124b5371e6e384ed09c22cf26e3cb4709c634524c9c99320860c2618490769b830c4c8804db3862244426c3cd2d304e2d1220bc8050c3a105a4c7c98f20d51fe63fc910c9afb134c9f34d79a41a441491f87a720d535deb1582b49abf09b41e345fb8bf64762538ca7121f9350651b85549a7f2bd41784d31a0d60c4c91f4d278d7a1ae44e247f9a0e60c4c92d477d87b61df4386441f8f52107a212c7f90849345e6938d311a2e3f92698c4b7093a3f62693cfdb245212ac91e4d17893e48c2688c49f2205343e65e84069a0b1fc4ab249fb87b627ea653cdb7194d33d6b9a849309221f2c4e24cdd996a410c87c9363222133066fd95e4844709c41114cbd8bfe17dc34d4cb982aa02124e6d06b220a48fc8ec853b139932c68358541247d254e4a996a6994f13fc5c496a692a72e244a943f38c020fca408c81120852f7682b852323192f565ea839d17b914ce29987bb0a76495a3c9c6a72f591e3e3c9878f23de1e348f94c9f93d6136a647c22113c131c68d28860987b48348ec923f0a7a41aa618c53d21f12fc6905906521fe46dc7ba92188447088c30948bf8c0e22fa5f6c5590aaa16fc28c4ba590c2196c4234ac3a0e6443417e91de94a74864bfd9232883f1e8c386841e946306940c2435b88ca0d6a429c51710a523c641288f0875f0ebc5184731824e5ca2296c52d0e61005e28b801687330e645d243a9876e2b0a1ccc3a90731285635989a894271bd450949d1854e294a29ec03d0a79207e40f89d0940b17dc50249df8de628523f9c3bb0fe5) (ReplayFast.packedGroup 6 0xdaa620c013145740d43008fae870b109460941bb837628ac1c28e5e982f031c26d4beda1220c4c95b4b55a42a2c748864b4d9a5a13bc5a24acf87b20baa0afc15f0b510476137811c93a70ef41764385878e0f641c249c99bea41ba00fc01f2f2a274c00f84470c9e2724b1849d3af16007a4e4c01f088e0da46c2443f870e5a02203c77119cd0b0e12782c2870b06fc1c28580870f46941c340c9ac020324066843e870f3a5c78885f52a190b5e2a49670803f0b5c00f84071a1e0da429542d7803e0b5c00f89c90d2a0e1a4e4c01f0bc2093c315966d04a208bc14294e9289635e44e98b81139246124e9c285163a5e224e4d0ff07aa3cd2308d111232e08cc7a34609835217a2214c4292b4116ceb23860a8b3b5e6458f406980d20bb227dc8bf0c9a38721c3d6470d4d0b5e3d596be80c3349400794e080ab0184015401f80aa508c00f420790d6025c0b9401f80aa0d641b3801f077a11f44e941d995222dcc6388f18823b22e416740e9a31648ec11d8f3a81c713ec84a92d1060249aa00fc055003e50bc6bf880106b22a9c07182b1055654441138e8a81c70154a00801f803e01541eb828508fa08a407182b11cf9038e2ce8923182635e205fc357159d028e0518311060249b2051d07f05f6426204ecb8f01132d343ed8b5480ab022402a809d0ad60b5a04ec055003e591c1144055813a0acc157839501121b0c1a180a308fa03a4a0f8055017e3c6408e405586ba015412b40a3813a0abc361834308fa028c07181d91e320e1a0eccd7f072a076411340e388fa028c04e88bf1afe0abc361834306ba095c718822d00360bbc21240a3811202741548db8813b027423e828501c60ac405182070c122b1c2d98f05240e37443ab8c228c13027407182ab011258bca884207813a038c05182b1011211f4142835d04ae2b1ca0596811691038e073809d8d860d0c071809d040e0ac412b8f1908fa0e1e58d8c4118a6305c0e384ed1a8d081e071808908fa07543618137299e53a40918a3117da184204ec0e30112075414286c306860274158847d1c62081c4d6896d026d081eb2381d506ba5a04304409d81c602240ea86c30686272443084791c620274a6c8206813b591c1a182b504be02746f38e9b06560e1c50449c98112038cb2381d5050a0d74125968108f218265a48d7f19e2399456340e38d8638a430489c905620aac78c82cf05a206bc404839108fa038a4e4c6091392182415a826f1d5518267148089050a1824158847d2d6635e4754836a8c1338a4044847d0c120a946dc4609856a09b445f8cf11e163ccc90190fd0c1209046114e29803e38a412b8a050c6e1b5a714c0891c520aac6dcd4e5288a36e2714c24b003e02240ea82b504de011c52249c9854a511416742d7917e08a46be944307b258641e341d98686082c19584251676343467e89c91959038e71482d6817f076407180bf1d1101560ec964700a939960aa86a89c6339fc7184e239afe399202ac0551d0d379e3048e231bcd10be2ad842e813b31046298b1b286e305a044c47d013a0aac35a93e71d1e227c04490d9292a15546cf4eada7622dca755cdb7113d3aa619589ad1cfd3a9e12b835f2d013a9687f921504823cd260acc21162e50dc60a438987120daa4a5c94b2b5e173a751c09f014a00aa750d211163a442274fc0a515a13a6e19596ae929f0be428c90f8813b253c04e82b3003e352e052809f15a30724522409d929e0ac4159809d04ae11f45684229917e35fc6a58d7c813b253c23e8ac71afe0acc00f809d2cf23a6c116835d0451211e5d288472cb116ce4308b488b5b16b42d94b49a1fa3ccc0198b489d3b43f49018f3323ee3bb4028968a96df2dbc12b4b49a1fa480c7998b4923ed3a6e8d28b7323f53a663808dee8197135c26a80cb2f513a5e8d28f11118a5efc1674e958496505227dc4fb20f60c4493f44fb85f20bec862438d89f624241c685249d27087412b4e039c0647ea747ce8f2a1648e2747d4b91faa12b47ed4e8d9dc23cd4797853d1e8d06160d781a703093a266bf8228929f253c73ec6372cda227a728d1d320c647d41e49206929f0a1415a8e7d1ca208bc1ae836904ae1d8c4a7968108f2603c888921929d22c724a7c763288a253c8d293af1d1258cc23e980f26da40b49a04e8990121d8ca2c83c707264faca4a847d1b3d39f602382b528b2591c2b58e5106ba0da412b847d1d1239f474681c91d0d3a361e38a25288610946854e7da88a51648d293af10120e4c1e381c92ab2170c2f98e7c9d135d849f585549ca30ad4a22894f050a3a241b08e511d1635fc1134e89a88a51641b5812729920f1c7448e8b9e3211f46284e8986d60cac5128393288620249d7886102322e2c212847911c53a1e6bf86a89d0b29ac9004e51856a0e5436191a508fa39449b68e21a20a48ec1208f3a871304cc41c41b3865a0cbc1c481b3037d352e20f944297a758f41dc8bd294570f5c1ec8908937315bc515490993720ee44844ad198a22b1c78249b993722b444844b8d9a76352ca584b739c422dcc2708b8c94531d3caf340c7818e28a2741c05709b53a0626d80c70d4939f604581369bdf5bac1b545778afa15dc6f74e31995a343459d8e7d19f9389667f8e25038e2cfa037c06f05d536163158e3085af0b5c6c24e7f9a1a13b459d4da1861a)) (q (ReplayFast.packedGroup 6 0x108409d945926d251145b780132b5e1be4a9e890905d639ec4d68b44827b04f403ac0230ef2210c34a860907ae1a9c03a48438f66210c0af47798daa1b4c3bc42c98b6e346a040c2c901012cb616e847491e72cb45a18b3711e62cf257ece3715fa3dec11f8f0c95fb090c11e916095d710cc64f4aad8a9a5aea549c84d001201aa547c6950f6503d629180f48bc31784b524a338f92397249bc7fd126d18161db8c828a13170c28443278c0a0c9a4d2c1eb1349278e075802283730f640dc485b93fa2baa080c5b502010cde291885a83db07b419b494d875a28ca49bc809155924764f195e8852710d460b428d85260a34547413d827a1b721d1ce1b232d0e661cc8cef074631ca473cd7b14591a964a68e6d0d49203e59484ed19490a4e1498a8e8ddb22e4216c9dd275d04f6216813d02be0734a4d80231d3e567a09ec42d004604f22f0c7ff101d10b621686090bc2513c00f96228bc310b42f086ed11ce007c31a818f0dae5d3c35a82b52dca59e402180a913c201e4711888716e6248c8748c2a91cf588c304477d8b6e29aa216caa70c110fbe216847c860b0c141f746eda84618260af813a860b0c1483b8303240d0c16182830b20c50fbe8f291f306224182099c9e905d5046609990d1133a04620ecc1d907de5a6c827450f8c121c321edc6b107b24ea454983db065e1c3227dca3511a1076684c891d2265057e00f801702be0aa40ec84fb104e18d499e9807117e10643be80132c320bbc1e3945916fd13ee0ec815f05660abc00b850f09f51a861898efe8bf72d3468544fb803e1e2c31a82852e9e1b5c45f841d09a21ac47c980131cd213ec305853305dd143e00f818f03b2057c15780170f1618d41429805117e107426881bd00260f0417889cc83b3005cb5981d888731a5475341d9803e005c0af82af055210e40c7863516e6339c9d884711d4e076221cc01f0c6a1b5c358974f002e057c15782a9031e111c1428e69237a41ac91f9229220a182c7ba8bf9246e0b0470a832b2d0211ea0dec6ed078d057e00b81bd02be5f3a0dec01f0c6a1b5c35a8937003e18d436b86b50d625d3c0c7815f002e1e2c0118285037a34bc15880430aa6143c9f588e7285a040c35090d10872397a0dec2b506d2513a0afc0172d66007c31a86d70d6a1ac445f8d7f031e005c3c58285037a34bc15880430a8e057caf4850f06c20bb2287c9ad182627320dec01f0c6a1b5c35a86b1117e5d3c0c78017050a0ad4022944f0cca0c9477890f504a20d7c223851b0a1e0614af4888705da2dcc0de91fa8a1f36e42fd8be115fa0bbc287415f804659e40af85ca8bf72f8457e82ef01c513ee882923f09f617ea57ec02317c23a645b94a058476415a3ddd2c9259a1e34968453397f248dc91d8f3b065611bc70a452b8a661eec92885412495005e00b836b024e0f6c29582a9003e18d4a2c81370392075436b83c71aee0cbc5bf452b802e007ca27852a8a1f476491d918b247e3cec39686450476143a295c0170bc2005c1b581270a56281426c84d1124637cc91d4a05888e136473e452b802e007c1b5832b289e26b40938e43050a13646098bf889f732c491c4017803e063c00b44a9884a01de6098de6802f005c00f863509520abc36b80770a56095a03bc01709520aa400f86352e9e22fc36b82b3055e0d7411782852bc23e4c12b84d52c8e281427d883103aa34d42128dc700ed2816a2c96332e1a0f1c9f58b7e8953007c31a86d70d6a12a449bc3251e020ad2254c017003e18d436b86b5117e5d3c1ae844709520ac4af0945909aa55fc17689ad1b8e379a254c01f0c6a1b5c35a86b100461b0c15a80450116532426c945915fa55fc2e584a8802f007c00b8635083a003c1ae8d7f117e08b4a2289d6802f007c0c7824f126e007c209801705520acc1258023050a022c26c8e8b08f628141608b6e802f092c1278023003e18d47548d2f288a352c4998e8b08f62dbc32d94b10f3e005a745c24b049e0d749d88b6f1d153aa612582b50d6a3a7699e801e81974ec443080ca9d33031c4f588869d2f51dc0c34077a0d63cec90d9229220a47648de978500ed3a2e26a84d700ae5caa08dc3fd00a2046a03bc07707fa046a744d2e323b1379e835923f220a0c4c91f8f3b220a379c8c540a381464b5a743cee120e6116c8334e7d9e322a4470a92369cbf4ddc0154e1ba0ae0c4c8704e15a0d648fc882923b23160c4c70d4bf997f227326bbce150dad28165b991bd20d648fc8828f75245124de00f86351de2397c73e83db024e136449b8a051e321b5c418870d065e10946154a05803e18d4210800f1d1124de00f86351cfa008c49b8a050dad24de160801f0c6a108409384d9002234bc778832b084a304c6bb82a9234a46f449b922920d648fc7ed91cd220939f672f836a9ccb0754a674e5f803e18d4210800f1de2095c1ae974f0dae35fc35a822d288a4eba718d32d22be472c9a28f75218138a67a080d71fc114be86693590a5e4d1a70ed39b1fc537d67b48b1e9bcf189c1ea4db99ed22c2c8ff44a9921212a20dec88716e606f491f44a9a72e480425491f8837b47649149235237a0bec0de4d85a3ee460c8fe91d3058e3cca6bccf3b2316486c8ec82c72469131e2638e9c9a8f480c3c6920699cf008c45f966d1aaa2dca3c0c36b28861e046f74c719d32) (q (ReplayFast.packedGroup 6 0x182677086a11e8d17be21280868baf0eec54a45339f2a3f9c1808fce871b0e340f64519a0c6146487e450f959e246a1c6c38d0549017602e94c91bb910e69088bfb2211021e04390ff20ca3e248ea408797f6021c88842a5854a10e43d687a50d1e18ac03a9647143910e603a8f29087218cc3b382a5087201d401196471a56107a21cc2a500ea456408886dc85a353dc4fb82d0854b2f8c15283db80ea0d963198f290ec10a9603a802308fa18ac33e87190e2e0a941b28359079a10e41e2436580ea11f433e847506d6074ca228364854b11d423e87170e3201d44a28a5d088e008caba836b024e0a941ee86b50d660f6caba9445026e379c71381c91a92242424042a58e2e1c6433e862b054a29e43c2443982aa3b545264365826e01746728e268667069451d42a58c564ff4152964714750a96b2386b50e1a0ccc3624229a0763b4c1208fb883db01d436e41b1847646320d4cecb04763efa043cbfb1862410a03ac075055e021c0d482a50d2a09720d4c087054a0d940118075055e07b421c815f056635f411481a907b206c456f44398d2a608421c847a8453008c114815e83db0a940f6808700ea0abc34a801f04b90fb629c906a854b04ec0f6801f267a36fc1f641ed810e01d4157869304ba021c349807505520abc23d850f16dd04f62ea85d71b85045e0f68e3c810f04ec03a8087022e0f0c09e81bb02bd04f603a81170786021c34794da822f021c09e81bb022d04f604380230da604f401180870cfa27bc38b87190da618ac03a82b305520abc347867d14ba0a1401185330bde0d6436282a48bdf0f1c720836a8a672974b2394450c8e29043568471291a10945a28765090f138c68942a58b9e008cb239459054a1ab46a78839014204ac3e385a4854b3da42ce408780ea0acc011808707860a9400f815f039235f40d8c54d045206c40c342a5890e1b4c36a8075010e07241548023054a1fb43b188250a661c8a152c2a50bdd121e0118075010e0f0c3bc94da810f121c00f86350c12008cba796bf04520d9c3d187a90352021a304c48707db01d40af83ed03a60d641b383d7003e4cf445f8d7f14221c32243c0750552008c36a86d3090e17bc4128367032a5164a2d83c68bdf1d8c7058f8b08f62f945d2878103a650cc299c6f71535143ea2294f6890f008c3bc848706d601d41e382af05521b544e18a5d050a5164a22839306560b9c78c89ef15d635242994487a8661bd437b81d3153506ee3d594d2822f057c1eb86a6813f44148fd830d20d501d603a813a810f06dc0dd4075810e01d4011801f1afa26540c786330a9a35fc36b96bf045225fc3d187a907ae06c40d483d90a1e245404f4087810e04ea04fc90902563a42043c09f06d2021c3b18074810f027c01180871426045a043c09f0d26334c03a94430e6e517401186d3013e1a4c4e18075288655d41c6854d0e6e104c043982f090e17bc0958d4b031517be03a854d0c663e2ca2c8257071e0ac4acf850b92124802243ce0b08f6017ca58884709fe3a2a219c5b11b19027e01180750da604f404f418d9cf230aa09ec6330f56537c38c87170e6a04f4521409f813e01d43b188250da6008c319818d2df21c8c23d847d0842003ca2e8bf2813f01d43198023013e0a96412875b0329027e36980750c66008ca218e0b1f161cdc399847b08fa104caba945928ba31c41b5805f013e211a09ec9fb159104ae2de85b117f904666a085ce816317bc8ba40878b4a260c2d080872b06124a03dc5b1170d01d609e9575013a01ec09e86d30daa01d401180b1055659e4b72813b28b2591ca2294f7023219f438c87171a4a19043708c70823304f436980b105565114a7b807b0daa04ec03a836b023251641588a5d013a270c23d847d07222e9449989091e32389c6a491fa816304f452e809d00f602c436986d500ea008c09d964706d61c04095867d0e321c5c4f786470d5a0e242a9412b80f604ac0e0d44f08f904ae03d807502760daca2c813d14ba027405886d30daa008c15a847b08fa104c04f8f19173a2c7c61583b91cf5027e5c68861282a1bdc647812b04450276acf8089813e02940118ad080f702c409e82850046121c04482b10556352c209869304ae0974054807929ee01ecb729679088e4da45b7822d0c020bbc1c58608811304f434980752b3e29749b49459138602249f5838f121239ec04e8b44811304f4349847b02762974acf80b10aa6172c04490b309060a945b74089816204f436a80230da61a4c23d8be5288a591c9b48a5d2b3e01d44848e7b168a142c21982eb13d207040448b4f170a2d7cb208b56886704f434989c319a601d4011874513de10cc04495ee8e8316f45e5460992122d22285c7bb171d121e09e838d8d2611f21c4c5cb146e2b4a0a9c0a5013e054c015812b8a1604aa164ce29247102c609e86d30daa01d40118a5d0c1255d40588d2f1de2108409d801106d65b2c4a594450e02049caac82c90cfa1c6438b8a3b0ba627bc1c6874113590b261b5847b07120b24615838d152e0464a7c8908871326b40ec94151e320e221c6c2c9090e492a058c13d2aea182452e8843054a02c4a2c95af12960e3463f8e84908704f452e80232c8e11f433e87190e2e27bc3568647292a158e4d68d1a83db07b42b14609827a297436a86932a7611f423d8d2f1de2) (ReplayFast.packedGroup 6 0x2ec32787190c5603ac0118613087b591c38640bb8176181c1ee40bb8c9e18ac38c871701d6008c4f781b702764c4c292843d018627f4b2380ba8a4b18ac34e96470f5618ac011860b0d5a27f455a8a870a4a153c6cf41b78c9e18ac20e8ced001e3c9422194ed036a06dc39e88869007150c4014b8d8f663d2a5c3c46517f52e162388324846f119411b4b6f8c3a090422d8b5f80a22a6a5adc0eb00e9018612680609333035c4cc4b5781d660225a7c25129c1098e29c846504c52d365a683b9076630825a6cb95075a2e5a5a4c7ff105a37ba538ca7111a636ca59ec38d02752cb603a82be960b58cc32640d9838e0362523cda1148d2be6027823315352bc60118013003657dc51742f195e257dc1784af19d2e062a1c0cfa907011b5685586d5214e129c8504aeba7be17ba1c0c381030d034e0cc80d302e12ba65928c7500c63002569c9f12f712b3e2d1816b0281263604c8b3a836706cc4c644018bf217d470f90348673100419c49dfa8124ef4b41402d81d600b24afc13f289610947468263281d207e194857d8416570a0a0c0eb160a2b3c5da81410dba13b43658f7c82832ecca118bb303aa04ec1a180eb160a2e9c0e38141176e2e8c2eb96450e9e232c4a485eb176a607436585ab0fc505060758b05174e071c0a08bb303aa5f3c2df85d7176257b436585eb176905060758b05175a2ecc4ef8acf176a05045d48063172604e45db857d103e2ebc895834306c60e645d3481f959e2ed45d689df02822ea40758b0500c62e4c09c8bb70cd21d3440f895f127e1b2c387414182762eb40a0836906c62edc2eb83cd2e3e1d8c968414186862ed45d98b9329ca2ecc0758b05104e20bc5db8ba70e9a19ac0e3889702822eac2bc850d175d0e661cc85d8959f29745d949df97662b4c0758ace866720ac2f5938913be0ccc3914ad394ba2ed2568c40b08f913267e388d110ae23dc26480dc959f13b45824ac98782549a554cb2d08f90a068948dd305020baa54fc6ab04d1229e96188a6947b0ae466b8273078d1f8651e89848cf320743f044f589ea60b461345e981d602a22bbc5bf0a0219e42f488072b5908e6349869114ba08e42bb902c953700ccb4f4a99ad023a0c1164a97a3be3cbc12090f881c706bc0714a95a08641cc546c2411dc129fe7d28ecb04823f8a14bc297261929f67158e569307260c9014a79af4e485a535ccb52219295e90c8f4708ce496a527c7ff1b892936bf98fe6887353a4884906f24a20c4c21c47c98c5e107213ec133131a05543e4827d0721291e5f6912c940f17d42fc8a069477217465146538ca608124ccc70b133128de24e922c8a7b14f422b8a8c8fb314ac53547d78fae1f6492e4a1da4aa1f5492b48439086419239dcd6509fd195e30f861724b515962b286570e761e22508c6cb1a3928163658d0c93f70dec09949f78afa280a4f4c57918f1115614c84550b451d2e3a5844280cf013c0334989a0e628147704983a4b61f5492c497f879a381a13ecf2304fa181c4c649519ad634f41a68da29297291ca0e43e3a7ea0f8a48dc34f068e3202045c0470115165e2cb8f44908741cc2338ee08baf0ea42eb47f7841a33a23e3d0fd23ea12045fd47bba0c643f48fa881523a51e76bca96532f151e1653f91fe8ef30d141a88d508ee726246754765803e1b72033c067006a5b3a380c47d08ea193c38040c9aca603245b745d78bae2aa236bc8070ffa288229ecf4308b2488a283c32b28f5120e2de8be888632bd4b6e8af8873319a43ce4341935a0e3c1cc400d88ae11bc7b6800d1d9d09ee4a894491e5907ae0d683cd078e0e4c0f5827313a909de2d88c90844745c486a82fd250906e690b925d23c214f483a4181a42e2fec88741538d96319a08cd2190faa485a071c1b5020a031a051c275056d017692a8de3242500b61c684312dda00b43b2836b21a21e1c5ad949914ba01742ac402d805a0e343bc876506d6049c52e85550ab21c7c4ba978d0cfa028c07183cd078a05ec0c085c30ee606e452b40e38406111ca6480e30ee650b44aa827b0905038e4d68c7b0bae3942051c5551c760d04bb3886d0ee635948058b83015900b63b2836b024e15541c68785100200b40519445299254f41e340a3871a1d9438f89750f76049c23a94c910c20f1c1a08af506f60462016c023071a15543b2836b0f0a200438f868712ea29742ac82772ae20884a168def005a0afc15b82230a0e054c2e5402d871a1d942aa836b0f0a200413b9571285a1c7c18c8a5d088e538472d802d2b3e242473d8a7d01462d1407184af256e49a497190908147028c5a24277871a1c7c343867d2f1a25d409385550f760afc23a886106825114a6489550dae09da3ddd4e1288a1b5c23a47858e3e1a1c33e89750e424f7437989550f0338ec6f747798d0e11f23b2c38d105a1c7c9de867d0e67074c380ca9908e91b8611d925a88631a3c21846d7801e004400982dd116e389a281c4ad242d122654f86d68863589420141198e3e1a1c33e978d0aaa5b94b3c81190a0614042188ae882331c7c2ac82dd17e64ef4c188489105619f434381188daf2bc480245979e661f547a341198232172c2cb8a4e8dab12e425190b887db48341f692368d4f1fdc87f861d242919063c686408d43470c8864641a4322fec88842f785ee417a10ec21d2b85)))) (q (q (ReplayFast.packedGroup 6 0x31746168b21188e10943ab89b50f52319c46594ff0b8225242d5882918c909e6142851b0dba29f43cd41e781d60a141b494c902460494b19944502aa0f64011827703ce09e416a95c313aa203440088091c2e45641c796d114420ad417495fb052e0a1453e92471e8a03d491242b5a992048cb1991592da20a140218183092e11f4be78e4d2ed909de142815502c603ac011839307e2289450d8b7f100e1ff4bdc8a3f0ece44a427c979b0c2a18e40c193fb226e0d6c53a41e786ce03ac142836906860f6412f8c15084a349c79187a90e8e0d9c1b48e6b29920d0c82585ab03ce21cca728c4483cf232c4a492fa83a3057c15f41b787b2008cb4184d1277a180c2e941b38c8e06ca0c8c6b303cd05fe1e983cf190104c601c8235082d047e2448aa4822f52542aa8da2817b02f42238c2b022e30942068c250b6e072408f85c1185204c4472876303224bfc39b817e832313cc27a413183224c2c0f2813083233094b5995fe82ff533c2884131a6164d3420c955119da1254577411fac2e1d8caff9358822f02f4b0c84470bce20ac34f8df3249902f608b81350af602f208bcda7185502f6b198c2681771ffc197850e80f756ac4bb405994ba1c5c38c80bb01d6008c05e811f0da61a4c315805900f610740db801109260216a2284da80f71c5c38c9647017603ac01180bd023e23a43568693292a29049898d9e80b302ec09d824f010a50c438b87192c8e03ac01180bd023e1ab403d82510cfe1a44349862b00b2272cb418117026251642d441318b565a0c47486470b9604c478082b51d8e0f044718f6911e504c652085c6822f1c5c38c9647017603ac01180bd023e23a4356807b0d2604c2042c7170e32591c05d80eb004602f408f88e90c8e1ab4369807b0276093c33f86930c560aa41558ca700b2272c52e9683010a045c098c553032102162d481af05aa394c0424117ab3e172a05ec07b017602f433f86912c8e1c643158117137901ee05d813b049e02f433f86910d26591c38c87170c5603ac011807b02621ab4c028613134a27bc46286b30e1a15942b489cb113e05bc0bf80ac82635c3407580230c5602ec33f81310c261acc38b869303a21074007848b1e490746b2380eb004618ac05d867f0262184c35886b300f60cd452e8555110504c603d871701d6008c05d867f2c8e1a4c38c862b0c0e23a42ee877f085227f409881b706662a1a03dd82f0e2e03ac01180bb0cfe591c09d8251049e02f434886930e3218ac0e886ad0c2626944f786b30e1a15942b489cb2d060cd403d8ced2f2a379a03dc5010ab23c044928277059201ec228933a85930b24a64812a84ef2c9c13b82c8866b1c5c38c86911431074638b80bb2c8e1a4438c81d11432154a0e8c0bb0d2618ac67681d10dbe1acc30641d18c5603ac01196470da6353a0c8cced04724bda08bcf290f11030e74085f2817b030c05e80eb00461c5c05d867f0d26591c31581d10dbe3ca42e986b30d6a1e1c73a8a5d30521a4c07596830f0e1a4434980eb246e2304492812710be02b2061c0bd017619fc38c87170c5603ac01186d3022d02f61ae80bb94ba02ec075813b071a11c403a862b0dbe1acc4e581910e2e030c76a86c50d1e591c0e885d31e52193405e87192e1a10ec57d8341066910ee3478b04868304ac280875f0fb10cd691c80a11a91064606180eb017601d46f8812729920f32061c1910d6a03ac05d8075018604ec38c96470e1a181c24d943f0a9e149419783350d621a3c38b8a5d28b2532421d8a43068225fc63d452581d601d4a1f868f160a2974292454f81d6508cac88525815a2bec567449b8176030c238970d017619f40758075018604ec0c886070d1e1c64b23870d0d6a50fc3c4832f066a126c55689ad14ba01d421d8c7a8937064435a80eb017601d4061813b0e32591c386867d0d1e181c3c4832f27520cd44dc84710d6660bc21d849b1542146c6c28df129922f5a21dc075287e076c2d144298f0615b20c8c0eb0c5602ec03a86de818702ec0758b3c8177591c38c87170c5603ac011843b0da610a440380bb0c9e27bc4fe86ad28ba030a05dd64708761b4c21480bb0e2e06442ab871929790646292964708761b4c214828501761c5c0758a5d0b3a064415882ab0a9e1354c18967b0b321f3c67891fb23ea12b4900454fad064fe490691fb220a46f49148d71073a0eb44494191817610ecb2386d30852064438b854e8b3b1c5c2abc2b30322153e26d84d5010616647474191913e0644747452581764c4a21dc62b0dbe591c38c870d302a1e9409d40bb864a297405d42c7a2023bfc8709107058e43e2214c7190c5603ac01185d30cbe1a1434e40bb81d63c0405d8f690c5610a420e8ced001e10ecbcc8b1b1cde48da21dc6d30e3218ac07580230ca25294c0083610aad10a60758f0101763da43158429294a1672214c13b2c8e10ea05dc0eb2c8e1c5c315832519da02ec2a7813b085210eca5292f3288a1494a04443b8e3218ac3d289bc885318ac075802308766054214443bac8e1c6438b80eb00461e94305843b0c061c34af987d08a9f18ac07580bb00461b4c21486d3050a18ac20e800f01d60c9405d96470e2e008ca22813b09b65a0c2a7940925e61e2c33d8a9d14ca27322a7c6511f5e6004a4797f88a4b136cb4140bb8c9e18ac34e813b0f4a) (ReplayFast.packedGroup 6 0xa961fc8a5b2aea54ec10881d301d61c5c21d82a500ea0acca67942325e637d2152c6f70de61c5c07586df0c6a18cc152978b18462c6c62a8c4b09c61d3c91f443b9be254ec55c8a5b2aea1db48748a5d08531bdc37980eb2d060e34206c07513510ffe5818141012e2c521fcc05928650fc6019803b1ddd0f8e2368f3e87b33c6412b8c0687a7570c32d95e48763215429743a58bb628021cfc24116bd0e5e11e8a9a870715746cd43418c3a119c57c406f81d60e32034d3eb00d2394c0374335a63e3e0422d9348866716f45f3432f815a3f4a174d15902210b4e1fc86a10f1a2a12165c18b159d0b265a284e51a250a5e0c5814084b339cc3eb8a1c83c312e425041c181d602b20dbc0590e41000e4978935111e2134134800300d504c6402947f0635027611d88811f45021e09d8087039237f409c87a9052e0b24a2294c92c66049404e95c305aa4c8c23d409d852e591c03b8139039237f4043813b0f5202740db82c904b203ac03a9667088e0704142878b1e320ae469396a7159201c4098917f21c2415c994919282633e4c0f08131221a410c87c910f22063bfc32280f10c2e0ffc02788370ce904c6165861d02622be476542cba0e6477c92c8ac308890b26b238d3b03925164aac84790cc21cd40d94259810e04ec0db829701d601d409c87a90a36070415c87ed050a01dc0e48dfd2cce111c3c58ad1059218e44ca876710221cd412c89a105a60b2c307425984b241cc0988f9484b30ba412c813105fa3f3a174d24d0a464912169cbdd231d0b262239407177e419487f8e0f24290a5e0db808981d6022213bc2770a7e14e49254277a0de14c4838409d81d602740dbc077039237f409d966706ce04e422395b1036e146c1e281b90a9a08163dd80bd8c0a02f20dbc13b027256c41b38077039237f4b338447036e0e5c10285190f7631dc48a863926ce1152102c13b06ce079e03b83c4836f04ec09c95b106ce01dc0e48dfd036e0f14b3386050a3106de09d836700ee06da0dcc1c928b206220dbc3c5017a418c8ff85390a4647d44ca91fc817b2b141d283b119dd021e0f381c9288a37f403b96470266532409d87250f5a04e4223816301d6539405e838d29d206e40438e5b187a053c25b8532829f03ac6094087884a021a05ed4c902761c9422380eb289e12a203bc1c9026e053c0e4815507b203ac0948279305604ec09c87a50f5a1c9403b80590d1e392c6d3802311e21be42c686f70d1e06dc4ef87e11c9d01de0a7813b0e4a1eb41b38343027209e4c1582770cba07246fe83d901d6008c05e84470f9a1a0430586e3052e0814164961900ed0b2668e8b3f09da3892043d44b12be021a102c13b0e4a09e4c1581b507b2072453884251a6a27ec3c982cf0e0a53941648475040a21a2164c44702761c9413c81b501d611c46f384d7101e374c15ac043227d0a5e0a780bd0d16111c13c80eb02761c94c1582770a3653a49b38da71bce1b7460984251ba6203a05ec27901d604e409d8367029e1c943d687a53056048c0948125036a09dc32e81c91bfa0f640b184c505de10941648a5927de159c05e8297056902f60a78279305609dc0758139027607246fe8123098a0bbc21287252c32304ca0480bc85935c5c325861529d21e744af85ee856b30946838d1d167e33fc657806310b10a5e28d94ef292909de0a781e78f5604ea0a7c14f027506ce2a68b5082ff2ca42718c98829f06cc3d481c91bfa5324091931902fe053c13c8125288a0d9c1b4815507b23c64169956f1a764ff433083830a7a1fb448a851b08f2321c3dd41b382fe053ca648369039237f40aa83d92f723c64ab7866112da209c2128d3b0a7a11ec685417f84f25324091944506ce0da40e48dfd02aa05fa0a7c2792992048ca22836706d207246fe8155029e05fe4dd8203288e56c42fc95af2f72456454582d52b39053e13c94c902460494a228369039237f41ec814f22b205fc69a8a2b0366181c2fc8825104e1b6416a8c0f27d60724075828104fa4f0c2a9852b18b505fe0a797b904f258cc1b38369068607246fe815507b209dc73b81e7041619842128817183a30841f18c26829f09e4a64812306ce0da41a181c91bfa05541ec80eb0e8e4c6473b817f052e301458a81c7103a0f8446488cb113a252415a8393138a097c37c86f717fe053c60442b58f721f7c2d597cf181d0a5e0bf836904f207246fe94c902464c640f393fd1a560c9a0bfc36906ce09e40e48dfd2992048c98c8e770f520494a22815507b205fc0f38d3b27fa198416987ed0706146c48a89270f7505fe1b380eb04f20da40e48dfd2992048c98c8e770f520494b19944502aa0f64600817f0a3219841c182d284f3072407580231a9637520bfc34302aa0f6473b817f180630146058b1518221dd40e385d5103a0f8446482790dc6202449483930f7e097c6069437052e2ffc37e96d0852f239c7294279938a0b543dc839f17fd09de1b481552f720e3c1e084251801079ea6481232c6605540f3882504ee09e4bdc87af07260e3c3bb8b83138e589213cc0eb00462094142875d0eb61e8c4ed858d14721b7c193427783ce51141b493b904ee369c62d96332992048c4128285145a09e40aa83d90392171c0c3852b1a4e3c8a13cce53141e5b448ac40bd817a308a0f3c36906ce39ac075827903ce)) (q (ReplayFast.packedGroup 6 0xa5a2b7c6f7036d15b603a8a148977357c1e6400b801641ca252c71f16e5041608285a71911116e5ec84ed1611002e00590768363591c4cb41a9827a0daa074cf19045e15bca27945f035206c47f1966524b212bc07441b18ade08bc78c944f28be12c407441a9931215bc1178f19047606a42b681b11f7e5994a7891950faa29da0d8c1a90ada15bc1178f19289e517c2c4897b11be218c11d84bd094a12ec8ca9189232218dc3b686b3274e29dc0088ecd21b206c20d4c56f045e3c64a27945f0c3608ec31d95b110f206a42c7918d0b3a29dc0b2845b2f1d167615794608b1f3c642b7822f0c7621e40d4944f28be08ec39b84bb23221524bf74589931214e4bc741b1836249122b7cf431e3215bc02081a9045e513c79a84b11e7515be1178f19289e3cd49d386371e8a12bc79d456d9e8e1b848cb4569849610049d34567ad024f24a5845658dee5794724455d80822d3c09d45578c5e193c238869a882f1e3420b454f8b6a1efc0a481c511a2232c43588c7129205c42c784ab0cf114fe5cf8095182101ee136838b035e01ea04ec645013914f6b2380431cc514ce311861d24b114c6313848986261222296c62307a914a631e93668673191419c45258d2653ba290c0eb1669043e77889110cca13942a5851b249e513c117939920ea3d1492c919524aa043c923804f072a439c079829102ce4e5a28bc0c709ad143e7f280d7247906ce39c81b2852300c4148410f821e4962254c04f09ea1e34254410f9e8a41d4902919524aa493c9238031009e05a427a80f3021d13e60758b1689eb11bc50b44a9a8fe12a2272c4e504a2513c90b44e589ca094472d8fe489cb12c491e44c78ade2e92254c23b1079128612895a6892b2a8ca4b43b1876221542a08529269911de3c69192823304648fa445780b2044221ac0590d32007cb7d43efa9060fba217c89b053d10464308d2508ed0fc61f8904d00623c3200cc0eb026a5acc2fd400b803218dc83a800b20ca1044020842f055a1f4c83881832a12128c834442f803218dc83a87d520c5104600c863720ea002c149d065032f12f47ca4019a0de1e3400590650a6e1d1c231865d0bf21854821863f007e1fa446b88df11b6236441a884f10fe24e4498899b100a418482b906b00320cac770829304825b64422906714e210fc1bd8f0a80331d1c82f84252c91002e31e9043151a41bc24a8415088e18e483b863520ea002c835878d0bfa17dc259870b096e127483885ed1f2a41a4497967500fe4fec47d906d0056162429080ef032d002e20884470c7241dc31a90750bee00640059067086a41ac249849d20d1002e00d80490f1a17e430a86430016115c836892f290a20d421744958c6a41d431e9043151a125483884b320d5125631a907509420794aa8906d1f2a12542559068894318e483b863520ea18f42fc85f50cba151c837906d0f1a41ac38f870b08d2314c6da87b306be002c6869067084a04b462782ee88af190c22b86748937126c7f1409188a2024224dc4b72475125e24a8547084200440098dfa82ff03ac0bf40838106031c249448980761b1cb2a8a9310f9121e183823d2ca911560758454889703acb3c412d825a3b221c1c44b0705116e232852c88ab0ab49e1445190fa00ec18985de852718acb104237806a08da00ec01d052503d622c80f4888b20ac9de40bb901a02ea0aec15d15cd020602b80808877202c49b442d881621a2203c22b0c0207a42fa842d04490fe64df84c6817f02fc12e43d78cb6211a07fc0ff1b810a4e007829287a3145c3764389872a253a1b8c30b06e10e0627684e31b310cee2df97c4836f06dc39142d18f7e166a152c2bf0bad085e29e8f6e83f751fc50b413d854a1c7c09e81d3299d04f66f89575105a54ec52d8211042e0cec1de813d07020a9c0fd82a5284603ac16886e30e410b4669085d5071107ee37c81fb05a10e2667b81351032101c1e887c10ff622846158b4515b21fdc4bc413d826a19741a1953b105a0f5c075874729be1f9c521879f0dc61be437b8a5d027a101c40c879712ae2274b218cab183e338459b97e719e50e0619d84f12aea0ef410b82a52a7620b46f880eb00461c849ee89750dea1bcc55c83f914ba1a1c4ed8381289e246401082eb289e0e243a080a118550e061fc8687054a20b439086f3277a4f7419d9575077a54ec0e9843b07024e9a21dc1d305722464409801902522aa21fccdf12a760a94416872115721bd410b821101d61a743188a5d13be30aa19dc33b14b6600c10b82a5105a03ac52e83f90e424ef437987e1090e2d121fcc2a512b90cee10b81d30bd631ea10bc2a5105a4ef4a9d81d3042e1a1c19d93a7289e0e0600794cf15510cee152882d0e42085c37a93bd0e66296c1fc87e70a360a94416872101d6008c10b868713b61ce439b94e5088e37c4a9d8ab90de65e349de82112aea074c1ba891728b2169419d812b07ea30e41c082cd1af205fc6a4893d2f3607c4a0780f5220d0cee0508d4906750fe64168df1054a1c84aba81d3084a0fe41de944515810fe66f8953b054a20b43908ab9042e539421284470de64ef40e980eb288a379c5608c39015a0a040bf4217aa760844152882d0e421bd434e86310c5e23aca6f8df1054a55d441687210de65e349de80eb084a0bb4177837b18720ef45718c3b042d) (q (ReplayFast.packedGroup 6 0x279c316963104de184a1ccc0eb16250d4e2bb87ff06a5063e02c818e86a71ff426f42dd88c6186c207426f8d62174a10cc625080a521c46c85f1273907963e08d56839f1b2c3688c7c81c3110c26785e281bb0bac70282ec808f07240758af0806f05541df8188801b5acc01b80dd0786003408b40258786045a006c00d006e532409280892ab21704a22813b2c6603ac52e81ed004a53ec023880104a20b7444384ff01c1011e006954b004a00dca649633011255642e080472d0251640e7847d1de25782023c125288a385c16a93af296213fc245402583920034a2c8037299202240e796332ab2170410c8a5d01ba07941e0954b288a04cc09d812301d607b41a9826f01c20094023841513ae293ca72426f801a04ec01b80892ab2297406e80eb03da09ba1a9cef106a509be1e0847b04a20384b538d1681bb00dc06e826f03fe0b421a9c25108f10b460e480eb0046526c522426f81ba003452e944f29ca209c1f7410d807604340fe41e5810e1d8a06ec037011200dc075800d14ba07b415f402581d6008c45c826f004900de1688a5d01d600dc06e981d0b8a17041a98077042202f41e281e481bb003452e808701ba607201bc037001a297407580230732021c06e8dbf0c723e2cade813b18e20dac19884d887330e64c0e43d7aa1e13621ccc2d101d6003452e81ed0b8a0d4c03b8211017a0f14831920723fe4814538853b14210d4e01b813b09b2049ca11836a806f03ac0068a5d03da53240da80370d1a0d4c1cc94fb2be2613440093670842136c00884911a2d0e66006847506a7003401b822f05a203ac52e81ed088e11c4a7d981d2be21334a74852f14e20cd60c18af6806f532409481252a9604ec1688257006e08b419a94b107ae6134709433588f6003201bc00d299204a4168825708fa06b409c955b2a9603ac52e81ed0392008c2fa85ff0c02196c10f8e0b1a6a109409a8037084229142e285e7039e01f40dc827f8ffa447201bc0110826010c13f9129006e27a463b4329907604ea168d399305611f400641e598fe29c467f8d19167e28445b640f98b666052070d6a905710036006955e804b27540df400dac6607242e285c1043203e4012945901c2554420d841911ca53bc0f285f50c86003499084591f05038601280e12f29045ea6594c8804b5acc08b80f9004a17042e285ab01d651f41ef980f019e0ca42bc8b631a1236940e383ad05a10ca609a8daf16d60eb40e3881d07ca55544144117804a0f7c2e085c50b5603ac6cd8b611b3a071c3df81171b460ca44a8980f0812341a194c3df27020d4cc0786491a0d045e01285c501d62d840e380770396357469e96411a0d03e60e485c50b8208642d580f9027653241a18127022e01dc1b4871108560ca4a4a8ef1083253bc56597ae86531eac3f693fd01d1045e07c81c90b8a170410c802501d6603c3b1934d03ca525408b8d9b16c257d468340f9839217142e0821928b20ca4070945906525e52070d459039219e4bc540258b8217140e480e1284604ecb1994c928b20d0c10c8127004a03e4194c41929de07942fa8643066903e62e285c101c2508cb19813b068653240938025024a1e72012cd6b1ada35bc699802501f21dd44838d5312ae01dcb628d7481c3508c0704219a88a17f2070d6330b8a0382080c125026d0386b598d8a81bb17143b140d583860402062c47b10c203a205ac0b52d66333205ac0b514ba333205accd10dae330c3628ccf0dae330c0758b310bb2233c49f88d110ae233445a859b18da071c1cc844719a213b407080990d9e03143fa80dd0e1e16e40ce80b501aa30640358849272a08641948cb72a9633322cdcccf0d9603ac59884ed073201d491e4409875a166a1ccccd1198e0e642bd8ccb199a03ac59886d71986071c52e8ccf0cd213bc89583430bb2102465788cd0fea256c56b46d7a84633321ccc399199903160758b31018a31b21ccc39914ba333a32cc82b036d0e6666383991986556c383869f0cb233421ccc0eb1662331c2778cd107321b161a88cae8a5f28440c0452785fa36a21d8c5270762432483b4527876214bc83b8527218d1aee33180332d251ab6195837e8d53591c3a5427dac8e09f2352d6470f2504ceb2381328d33591c559468bac8e1a92342d6471c3119e6b238e4a8cc3591c35d465fac8e1b5a326d6471c19191eb238cf4883f591c20f4643ac8e1d4231fd647148518f6b2389ec8c1b591c4e2460bac8e2822302d6471355016eb23805a8c07591c39445fdac8e1bba2f9d6470db517aeb2386a88bc7591c9d045dfac8e197a2e9d6470bc51606b2385d28a03591c2c041bfac8e06fa26fd5db0a025b22106c71f01d6209434793bd041a137c27584e31ad108362f5820d2d661c7c34885df188917ae38f88250d1e5fa4348978d0e2a183c566918a8bbf018c79d420d81d61c7c34897e9104a1a3c5ac978d0bbe04ec5978b1906c2183c5a59409041a513c8d784652355177e075871f0d225fa44128b2f16325e3409d83610c1e2d2c1068f1a8bbb01d478045db8bb632521cfce872086419c8398ee10a660e7a2edc09517d11756008973483cf079c1e645a588c62fba264c1c70dd202e426485d885f70be417d90768b3b201c4ec458f81d65a0a08ec011023916262098046823b008408e42979b7e184a0b5c29902d6) (ReplayFast.packedGroup 6 0x9ee91b906b00ce441411b923b00761944127827b0f16390c02c822706320cac7444227844e25741b5427ba46e41ac03391050c4e0c4c01d853b115a48d43a191d901e209ecb2442378a7611bc2484067a0d648dc0338045289e3cec11b8b4f049648ec8c5837188de111211bd23720d61d1c033944f23d21e441858135151e0c92033d20d0c4a41ac91b853b0e8e3cec989800921b60f2491d88d711be4764447884f06e2462c11b806723d22d3cc0180411fb6169470182af15ed1696142923720d6098c78b8165011e48d48fd942d10960abc1b691bd153e48f21b8d06b0792476412694e1001e01cc09d43039e760be623287ee84df017c039424381d644fa0d5c05904dd067e88286b11a61039e34e8f3a80d72bf42d2906a801341ac073920d1e7625ec46f884f10c6119ca63861b0cba00d40cf91e904863b94420806b2316486c004800101ca0dc43978303247e47ec39c8e0906be1a24bf792390a9204b20cfd20d12f6237c42784670cba48dc0cf921b1d2a462c07496de833f25ec46b88350356067c91a41ab8cba4fac3a18319231603a40d540e78d9e48fc83591d901e24834a63865d2f16186ca4f872f05f2058c8fd8e091fb6039c57b82af13811b3e83591d9241a1974bc583c88d8b38248fd46b1a20a0bf405391d88d4b193c2c545a5a3d24414906923b0b4a48da34ed7952d62486a2b3ce9907a2159a34bc09701320502315c62b0b151a4e2c28bde89ab13545b94691ad664db2017c02f0c2e11b44cc468d8e4a04ea1a9c5bf06a50d7e1af8fda8d1341ac185898f05ea48fca2691d88cff17fc2fb858a8c9304a4abe45df8bbe162a0b5c2bf02d5183e0b58a710a8e2ba472a432180765b4c035405380a611641908a1684c314ec13045fd896e3f8a146c9ad1a15062e0c5812b0519135603a8191211e13522d0c5a120ba24ca2f8c5b118c517b61758e2f05dd174e2e993428bcf35244e58a908bc71b2c6f045d58b6e316a2e9d2cb0faa4d122e8ce6f18a1170652e859a8b7301642cd40f581ea47f22cdc0eb03d9162e34e80390d2d02a602180ad0152177466b411182220164bf44379828e0684461837882231be40884231acaa21f4004823084df22fc137411d823a36da01bc1cd006d15de2de8adb14c10c9e117868f064e533411380e88ad71cb41809786885723b4215452f81d601d4292c0390e3d146637b80eb00ea2592281c6f708ae1642123c247041603a227ec8e1242d137e2a6863908322ab403a8f28895322fc55643378e560cda248c61904821222227c3131f4a0c441858447088a1e34227944f045e4e6424893970e1617b449a884d00da39143328fbe89233f043328ff4889f111c2228301061619747e88fcf08f23a547df4445847612a207bc78d00760c4c363958b10f617c449c80f6848748ec1218f3a867b00e412b427d81d62a4212ac40701d108e613b90650a6a48420ebd04f0a8645ba048c3c715ea0f3201cc13b007208e4a22835d2a76075c04898290d121a4c02c867f12ea2bdc0db8d1709b61f24292800f0026594c094879f2c6651541778ddd057209fc165403983ae024401c98290d221a4c02c80eb2d0625d457b8d17130a1f2441f800f05723c944c0423983ae1a4c02c86f715ee345c2ea87c883af04ec0eb825501d65b9401c82390d2602443488689277e60a41ae876329d2346c21293eb0176517212ac03903ae58cc11c41d78d261a249df809103ae4c4c68541d781d61a4c3488689305200e404893bf09be075c09d953b0cfe5b94056802306ba516412a886d05dd095617b82a7089d075ea64938103925c9cb19813b288a060c4718a59011209f417b40918d26024402c882b0d124efc26f87208123016457b8059088a60bc01c98290d2608bc3e485250a9a151c00780110a3616fc79284911caa0244912907501ea491a048cadd0122116407a91072492188c2444091a202489c7eb8091243900e634980590072493c92584b9097e484485f8fde807300e412a85bf03ae00e43498059249e17442228fdf09561f2419e922a83af00e4344869300b24efc0eb844528250956349805929de2b9201cc6890d26016401c93bf15c900e6c148059045e493c7ef91090ba212ac25f8039254a1494915924b10ee21f4837851b092e153447d94492482095492844f185b6478a26fc05910021bdc536428ba4ba0a2c8e3425586261cac27e825527990c262de8b12860f0c1c18442c98592342a010c02105ca0a0a1afc16720d5094e1af8252899f03ac01189da81670b0405989dc899b478488782fd20e910ae47a8870834323d40d0441b91ea24a21c4c03f14d243fa01fc03f0076419217bc51907120bdc82140c1a28a1b5418680c0882b105491e850324a9105620a920d0966484a20ac4af16190fe639383f90e2a246c602834518051026212832b132508ae02d822a87f331cc600872706961c5463743ef80b21a921eecd9f09d62de21dfc0eb00ea285435983dd08f90aae5b38be71ae2324c40e83af03321dea0cac0590f6a0fbc319882501d6008c3d58409050a1774158807505560acc088819528ae162c3ad87372d7a5e2cbba83bf287213c42e78bd3134d0efe37a80eb00460efc1fc440987de20943d1843d128d101628f91fc87df016417443e58656183a1dfccf1123a2b1a137c56b1afe))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc3ef896f12b6022c6b896331b121dbca638ad681170034aac85c31b1a16ac14f8d910276567c6808343072a03ac5ae84eb01160f046ac87db020a34dc1ae8c44871b10cc082429f801a04ec6808343039237f403b8d371ab20a7c2398d8d065f2dc4a678d88853f003403b8d59039237f469b85c30a923634111d82d16e236220f9c7db26fe34da082c7c51b22282c40c94730cde25bc4b9895b118e1e5c3ca96990ed63624279945c811700340758b5d0f16022a06dc00d01d62d743c580db0116567a06dc0db01d600345ae8d01191607240bc8183288a219c4c583b7065d036e00680eb16ba06e4045c395008f0e7404c86d1103203ac01183cd02c600340e48a0b1a02011c3f1896f12e625c44ad885711de226c06d84c109860a7414f97d308fe102c12f81ef03e6311499a898b1a6e1dc43cc846506b6511409b813b1ae241dc6fb808b071a4f0c1114047879a00341e28155039216ac2198b01030e1454a8f807f01d60ad40238163116e5c9c08b83650c2a08bc082432f873a0264075832f02c600340e48a0b1a6e340483187710fb635640aa81890b56145e04c86d10fc625bc4b9897112b6215c477889b15ae036c261829f2fa618741ad439d81d6322c0068697015a0f347ff41bf8b7a55141d98d1e825f356c1ce40c78a2e031c03f812f037d156e0ca871e8a5f513c9cc852f064914560ab86488a230bdc0538a7089f70c4482f42fb85f6381a264ca91001112960e4813705a20294518448596e60022233c58f00110e76681839d19f111666f08dbb112e3602222c00d086b03ac268800887fb3a7436e43f1807215921f6c4e109910f2e3fe859c870313ac1c043a18bba02b200ec01b00390de607589de86ef512c5754281850a0a021afc03111590c8615986dc86370f7c5ed40d38386034a17cc5bd09f50b86634942318d20be417043038d9616dc682916885c3003417042f994ba31a2170cba101d631ac624858316450b7e70e8fde854b396c38f42958582349212ec25d1a72340c1a48d9284bb1de43b94253838a071c5834235a4963d04885831d242507a69b6800883bf43fc77f84672219067e35c86bd0b6505a60758b2c82cb19f4558415b874a3e42098c3950549043696a80230a2d041699f8f7d21860d6c97e40fd81d61292077c4d113965a0a073c51b032614aa071d5f1084102ce3e082db07420dda04fc819260e1f7a047c2fd1dc1020647e94de80d710241d1406790c2195426d40539aaa135c39b873901c50026004806b289e014c7108f3b00ce48fc00486390102023c7c5878b131e47a4029923b220a1874835803b00d648dc23793bb24365054098918a811f41ac033923f0012023c2a5923501e6146c029923b220a1874b2a80531c41023e0408067247e002431c8dca8103441403580532476019c91f80090c7241ac91b8e6723b203c417e8081231607a404f8f3b1c42023c237866313fe148c35d887710fa48d490d888f01da21349b387370cb6218469d84f500da3f6c30982c10632001c026804b038602540b286a304ce0b7c17087c306f1027e28d808fa20a014c91d906b1c424ca2040d1d900a648ec91b808108de3cea040d06b05fa014c91d803b046a247c43e884d06363cea035c05300d6095c0408ef1001101ae047824b00d5023e8828081045e014c91d8067247e002431c906b246e372c8ec93290a46265491a4081845e014c91d8067247e002431c906b0a36152c91a80f3011e0204882825d0c3a4ca4b2a91d9013e1ce4195903506fe006c7c5860d0dfa5caa040c08f01020c94004408f9e7641ac033923f0012152c91a80f30a9a48e428d822f00a648ec91b918b04ae013c14881690d8a0d7a040c05308f641ac033923f0012152c91a80f30a3608bc91d863902761994882861d265259548ec809f0e722674195837f016618347c5405380a601aeaa791e880a70024033923f20d648dc191819f0f56441479d83f103be01ac029837524360ff402880e71c861a3405380eb00b215948ec923d01e2188c04081fd021a3c0c43b887d106651240478f2d1fb614d4b3792388103002414282950b2626148fd8081008619349da40e780123cec033923f0f56014c1ba921b00a201ac8358323220a067c8c594090a5a0c8491e828507dd014e035923720d6002479d8067247e0c8c88287ab033e18e4117824f0072462c0278321063614b41428849247a20d4242865f01ce486c9f180530ab648d439b854b0cee2ab428a851102b603f408240e7abc21a92035c0091e76019c91f87ab0c7248dc22384590b16193c90d4009a0d6483401e83ed246e3cec98980ef247611f4004897b0c3644147388e2100d6237c1ad831f102a027c18e884f02c6462c8ec828501ce0cac1e5837b087d03be077855d00ce48fc316954f23d21eac128843515ed03be91b906b1e764c4c1f6920d00ce48fc882881523b2029c8f4898f05f1019e8358067220a0c4c31380ef241a094c181931328120f2478b91d90e8648d2181c0ef241a41ac0339105062648dc29d8b871e7509ee57b80591a1d094e077920d00ce44148358313246e14ec18191e881df04ec91b906b00ce441479d8237247618bc31383130a761d1c13d8de72812111c22c86c72caa486c22880ef01e2193c91a91d90b164faca16895501761eb4129858d1979) (ReplayFast.packedGroup 6 0x5fc37b808483cb03ac0ed80ad00b219740c7802d057a29742e741dd92c600220edd80300b2564401c800d0a22532434681db104a1a3c1bc8c2a83b7049c01c836a839b01644ae41ab85320a3c14281ab1e461be452c80eb03b506ae1428299051e1afc075939f008621a20cac64f2f29063e57b818d832a01640c6818f24a648542568008832b063c3b2418d8c66063416b818f0eca01643b28009248a4854075806f249a5e2c28f8a5d07ba10a4a1984b109323f8c9178b572cf6480c2e18bd5015a0a141588a6a831b063c3b28059242a156c0c68fe2831f18cc0c78e3501d607b403a84df104a1b7c3d1843c831f063c0ca81ab039a1ea43d1843d01d610320e6c1cd01d60f6a0e6c18f032a06ae7808fe3096a00220cac00903561eac0ca80eb00b2170426a418fa4a616e4004818f1e0248b424f8fe0832b11c40b6418d896200220c4d1ff080a47d20b6c64f0c55054e2b4800f188105060a08c9d194a5acc6548153194215e400680eb16561a5c0568fde828305b46468ca5001a05040758b2b303a1a5c2df8a3a82f716f451a416da84632920a9ce65194905460a3842a82870d54335899107d21fd45bb4037820a00dc00685d4806f16ac0a195bd020a050c07585ab0be2055c6159385039a00dc0c48187078653c460782f10da2109426686dd032a0d920a1c105028605445248077022d05460a1818d0b56041407585f102a2311440e83cf163e071c0ab802303ba05b40f293c511a2232442b841b0ed605ec1f381f102a6306a0f8c747104a4e1437c85010f962b4a0bdc81d02f507960a1810501d617c40a881dd02da0634622881d079e2c7c0e382e11cb20f84464841b0ee21dbc61a956918bd07760c68c2b188a03ac58f81c71a921744259850303ba3964496416d8dc61fd40a1818d1856041407585f102a2311440e8b1f038e008c0b682e103ba39641f0892d119a1b0c36884bf12b6303c9728ad71836197485b97bb15c214241108ea3091d05b658f81050b5605b20bdc4bf25ca05ea0b6cc45103a055c9e288d110ae05b40bdc111183505b66228153a2ea0234a7e4151988a207458f81c713f227d4548815318ce30ac0c693c5005245a44678c590fe21b9437386eb127e25341f38c1b0e1e0b843a387490eaa1974ab6816d088e29520a1c00d020b2a242d5981c81bb0d641fb40db94c2550c33340a392f2050c16240999f2a3f9c2a18fd481170b9c0518164808f003404580470132322c05282a705a102660068d01001a58cc6c4808b008e01f404c8d910392037462293351a6e1dc404680eb00460d2406d8ad7282219742bd8a451ae2010c23e40db876e36441a4825f12ae256445888992c1e0a6c14e820b03de1b3419e8d8e808f5114075800d16ba036c6b884eb03920374622933501323644680810502aa1bc4091827919160edc02385ed071504160068099053e364206dc00d2c6636240e480dd188a4cd404c8d91011603ac5ae8089020a036c6a684ed1b1e00e471382b508f904160068c8b0132262c69b81211b221dc404580eb020a34046c8881914161b441db941112c2256448689490abe1f8c3ee84f30b5610cc3dc85a10aa104166808d370ee2360436883b705c5037604c822f022d027e1178254813303ac0068b5d013235c404f8d8f09de002204fc09f0115026604581c9001a04e46fe8c45013220940ca8326813300340458d010272026404384a5288e29c204fc19504190266045807701d6008ca648123024a3a8c1e2408b801a340404f808b1b02567c0e48757020a16ac04c8077078a03740a8940d0116003403b8d811a021d5c04f959f072a07246c48dfd1ab2340469b966705b65cbc7f488b316ca27ca0a8c00d1a0226cc69b83470272311206ec00d00ee34040458d812b3e072483b8151060e0bd48f18dfd285a037484382af0e11054600680771ab2340404f808b1b0226cc69b82db23c64fac06e871a813300340458d811a02027cacf839501d62d740e48d910ec6026464583c103e6356204cc75701321b447fc9589060e10bc4b841058ae6027e006808b1b02567c1ca81c91a021d5c082818708e605440aa8d8d0b5e07946ac817b013e0d846c8857512e6231cb4c84f30761027e04f8d0082f70d0c3b1836103e234da082c00d0116567c0e4817b020a1d8c3f697f706c20da4622822b01d107c66c68d9704450416006808b1b0234043ab959f01d62d74082836906ba364469b87db1ab20f0464580991fcd0416a3e800d0116360468087571a6e0dac03b8d5905b6478c9f580dd2929027e69b837d09e1022e006848f1b1a04ec1a1959f072a03ac5ae81c9020a1efc6b88d01011634dc1b0835d1b223114031866f013e0f041c68d58813f3114680839519160f140f881550492061c44485ab2e15022e006959f027604146b88d01091e36343df808b06860e540758b5d0392058c1978d5900ee05541e08d911416061c645877120ee16ac04f84eb0a2d0cbe1a181c9001a0cba082c00d091e363409d83432b3e072408283c11ab234041ce8d911bfa0cbc69b439d801a567c1e0829f9ab234043ed947d1a6d0416acf83c5001a322c045813b2b3e0e540758b5d00ee3644505804701321b442768d4d2082363c1df84290915022e09d83432b3e0e5400687471a020a7c6c895590b56170c2a688191b1a)) (q (ReplayFast.packedGroup 6 0x62e144863500125bf424f91ba82db18bc23886a480bf10944c98321056603acafb8427017610ec0be85811e520bbc19681b1008601bc02f40e181861c7a06bc71f16b604ec061c05900bf030c06594691056017a065ca5d08cd017e04d805f02ae04f407580090ba21b0c5798a7324063cccb32939708da035c5b340c38136017c0ab813d01d60aa40708801105600242c785d1234a03a443080cb09b6030c0d781a70c160cac57f40e1a8d20734004409b94ba51646958f2901d6017c056805902ae251409e8023288a026c2e8858f1c4e285428e978b1ace27042ac877d0451026e056894501c205b453f86971626026c626416d9a5602b44a2802307fe1d6431a8419142a607c42d83cd181e172c0c540e186660aaa02fc05901d6055c0e4800d01c2017ca2c8d2b001217442c795e50d3203a202fc15700b20034075805f00121acc2e88a2301d103860ab86d3031a017e00681c901d600242e8858f0852115c0b680e91446017c32d937d01c1063600680090b1e10a4042415780ce07240068157031a00242c78429033e0cf404280e5a99e03920cfd665055e56ba0c6c15700ce00340e4835d01d6008c0048d2b0b1e0634a678642831b34ac04595e50dbe17ac31b833c82af019c00681c9035a06bc0ab868b1c4e119a033c03906d20d7409e870701d606dc400882b00122bcc0c681e116ce067c1e68ddb0566019c21f80850b1d07860c681b7001220ac01c80eb2f1614bc0f084eb168907863fc846d0c1106360db8009105620041b4835d027a03ac01186330ec6382c6df818d0bc207845b3846907c50786579846714aa2a6419e96651cf6019c1e641b7836e002437b81cda9ca163a0cfc22f240e3ccc9019063301e00c430c851b0ce612448c1824b21f9019e19e82af1cf5015e112805700cd05960858b9882b3361c004411184ee08e490940ff8c7621e2077c5fb0011037631182312f05029619f81e109f900de01b8b9f001a319a01bc0dd18c203bc170876f014a31742bc80eb1642070c616875318ce00dc62383ab06a25c22077cc6701de00dc62381cb22b903bebe78c2d006e311c1d580a518ba042c2d580eb01de2c8206ec0a518ba319c0ea8037188e16ec1d980dd305a13cca0683432a8a30b446688d102161d5c482886b139e151425e817281bb319c01b8c4705c236ac06e80eb1642319c01b8c47014a31742dd83b301df551410388d081bb029462e810b18590296633800d173e00dc0528c65018316fcc0e40a581d62c8462383b30292029201bc16301d62c8406081410a7e084417080dd103202b436e8a7d006e23fc81e85bf18c9037662e821105c203040a08c2d02160ed2060d439077a30b461f821105c21f6c06e8c36814b311c40e80370ce102863bb8744811717dc30386b31aa9020e15b81da80c300e443083f080ab016452e803900aa23aca6f806103b60adc15f807b0cfe5aac041837514e2218400480eb05921bdc4b28279262653a457987c681070024041803900aa23aca6f806103b60adc15f80eb217e1cec077408392ea5e3401c805500c2076c15b82bf00f619fcb558cd701d6008c04580a12b2202941b58def0012268c172808301dd02862e7807b00c2076c15f82b700aa5e34045803901d600243be80a10ba1022e01c88eb29be19fcb5580eb2ff210041f889ad071e2e241648cb90b5a17242e9405583b6129409e897500c2076c15f807b007203ac02a80a91c7600b40538dee80ab022c2e78054811700e409e836b12ea01840ed82b7057e01ec07580232d4e24cc045878080ab1d8c343867d00c201ec0ed80eb004600e4a2c88f90b5a01541ba88610142030202ac2bf08ea010c3b18cd701d6008c4ba8fcd2f1a04f4a22945906d623e42d680ff00aa144c19583b10ac503fe0ac850a81834f7c0608c2480c301ec01c8b4f00c2396c008801301fe076c02c82bb0d1e03ac011803912ea04f41b58def0222059413a87308223181c173828281ff2d3c008800f0072396c03d8631289e076c075802301fe1eac33d80590576067c14189f103ca0f2c37b903f2f2a5164b9d94e910da367a07fc0391cb601ec0308631289e076c07580230cfe23ac25087610c9e0444638805901fe56bc5798e7b08922cec1b78b6a822318c401c88eb099e01644b2407b80f604440ed803901d607340f8805927ba55c40f9944f054a00b415d825f022e242473d8c7f16fa0c245a984610d5e2c3a0f9c6f914b2532407581db00b20afc05481f103b601649ee9571088e073403d8475121231fca2293b904de1eea0f8c1f12b8601640ed811107a6128415f803907e20dd49ee95712ff20bcc52a80cb12ea19fc03d86f914b215c4b3a89ad27be156468d41f183e251149dc41f1ae620444bfc862f2f2a01640ed865109424f74ab8803905e60a3403dc0590c5a044401c84e70072197403d944f1cb6063a03dc0eb0046076c37c81110cfa18fc4168447014e01ec52c8039057e0adc138816516921d8c113851b04425324a2c89091576278402187ba83cb03ac01187a511e1076e07581db015a079401c81f129de09ea0f8c0592f1a03ac0ed80ad03ca600c0d5803903e618bc20e81f10f56183a0f9c0eb03b602b40f2803904f507c60f2980300b206ac31785df0a2220ac63d41e5b00601640d580390d1e07941ba800914ba) (q (ReplayFast.packedGroup 6 0x2aa444393fb15ed026604587ab010100ae3d5808b0102022c075802b303a1212029c0eb090900aebfb809301d6008c007862d00a6068c0d381c903a602640578683074a00ac4f5888709fe0ae41e682ca80570264bfb809300a6162431687ab011626dc0d2885103a607240d180eb0046003c55d802b02d628f41e6409980a607240d397f701d618b405980c50e6e15442388098818b008c4f58903110d02ce31680eb00465fdc20985510e6e1eac14b808b0165030e2408dd080a718b404597f701d6008c02980130826533ca2c815b01671a0c0dd4053afee02cc09b80eb004618b40d681b5024604a44ea807f110e1bfc0ad847100a502ce080862d2fee024c0758023001e28bc057868306ba0d8c09b94cf28b251146fb812302b611c4042880903d605aa057c08b0375027604587ab29a618fc1b18830813324cc26b4095946a1412045c0a7027a00e43d581170f5600e4316813d06d6049c525808b29be1d8c33e80eb004636fc5288735001e0f341e3815d28b2516c519826d1c76018448b892b1a2d024e316832304a221e432e818e81171eac02a4083af2a3a841638b1d177e485c83280dd1e6901d6007808280df18b4642406796e63b1c0ac405f81d65b92001c05f0392346c0018d6104222de46c080671bfa350a033c1c72c8258cc6eb405f803e08440018d6117ea346c6c0839b119222ec0a3914d01660b64a478d4280072de400f84ed00be2de4108801f000602d403380b91b7601bc6eb8d81038e01dc5fa8d1b0756545c46688b50e2a350c1a2857d2c1d019e6c081c7003e01dc5fa8d1b0756545c46888f710ae233445a88230f160ebcaa080df1936024c38a8d43068a53d422c8dbb0052132c30b842327760dcc11d960f1bad000e03b8bf5088e0db46c0882316f2071c3c586eb016e0ebc68d83ab25ce545c45388d11192185c42b889d0006235404e89788007071c4538617016e1bac4118345286e544c7b286ab0476085410980030ce9017e6cf8139003e08446c0882316f2071c62d89870cda1edc03180b51b76570c105890f069e346a00fc0671bc2007c00ac0150275007e6f096b31bc2017c03a8bf70b7a03ac5bd801f028226d44658949113223444358de500ea2fdc1dd8819012a08bca01817301a630bc36887f309d614c43f1405faab6360a00fc01f1b06556c6f0401f803e02bc02f401f87be03ac5bd80991bb202bc6f2876f0116233445a8de1018602dc00f80b4818702bc6f2808b119a256c45a88d1013237643b783cf01d62dec03a8bf70386552c6a281212c1e57040d0820b05b2051c0a48d631bbe286c5c482a104ae347432e8ad6815f5acc6f04099a99e07546f0408b904201d45fb97131a3901d60068de080df04a45f54067a846378202fcde506a2347200fc0eb16f6067405c801f1b7a3514360881e80b3025c0df401f816e02e405a821d1b79005e1428b75084a337200ac1d52c220f5a007c01f00b2003c00a8017303e18d403780d7001200342c74017802a030c02f863500b23ca400a8017099e34ac36f815706ba055400f80eb0046005c54c95e10115017e0ab8067015e026400780591e5234ac03a806f002e005401c80eb0012017c54086a1150a031422f96832e9a603a057c0591e5234ac03a806f015e005c00a803902be017c06284411ec6606437d405f80be29c20afc0591a5601bc0578015002e31d401c8f6308825f6c63d409980b23ca407580170132057cafb821a82bf019c09a80591e5234ac03a8157002e005401c82d28133005c00a809900725e2a04cc067026a003c02c8f291a5601d40ab8017002a00e4353806f02c603ac11783770bde26343a68099238e44445ab828713c9055e00a801700b24e640378156803f057c037801e82bf01649cc8015002e0cf410f8f29288a214a0aac017001e58cc00a805927320cf4a58803908f5031600780c52b7e295406681550c09031600a80d7018a18dc9c88013002a1bdc00b80392866270c0078f290dbe1acc713818506ba2a2a062c01501ae005c01c86f70e46115ca1989c32fb602bc19e83651a5608b419580c481af1ad451691b31c4d0316075827f10ca168c05e8e7b164e2c946718922815f003c09294c880eb03ac0119443083e5bfa033c369002d003e007805996b6007e0618014801f003c00b80670029003e00b836300de4e6400a8017067a005c1ae8015002e007c32c806f0072270c50a939901d60e8431a8023303e3ca40078059001211ecb4093b1030e05fa02cc41317c2151c2b3847a801f34ac03786350dbe607c00a801f09ee196450a939901d60e8421085cf0efa56d4007822d05824ec40c3817f1c61007e03780150c6a5c8200ac59b086a00542fb83fc802b1b745ad801f083a00545ad801f19da508c442815f2d7e35fc20f401780ea02bc00f805903aa03acb0885e5284612a400b40af80ea1b7204dd043048241ca03ac0c30b82016600480eb00b201d41f7809b015e016403780eb1a921bdc2b6848a8137026c0628058815f03ac0f680588137026c075805900ea01bc057856d2762035a0c3c5a329ee06bc0d381870799035e075805900de15b403a8635289e05fc6a4981f14fe062c688409b81d6016403a806f03223ab202cc0eb09a2026c07584d100b203ac06b84d0831b1fac54b418b928a00240c584b11501) (ReplayFast.packedGroup 6 0x3e3418c8331073e06ec54b803b07d60bf40fe887701da259c71f41dd801e078411981e503ba41d20f2c009096628da0f0d7bd1e89077692e91c5234248c48ca82951ee9076e007910f2216129c88141d7801e10520e9c24108ca32d4084802b01d23e34561410982121fe40398424820b0704156828503a60444082823483a7041402180e701d601c40e082ad050a062c02f844b001e41c488591c124aa3d0431185272a72477443b888f14562a7c8c8836d15f22504a1684470aa655420a6d2190972495a075c0eb0299031e4f180c683a303ac12941cd81d61a4a0e2c0eb056906fe07585e6837b03ac22d41bb81d614f20dbc0eb07b906d60758e7e836303ac51441af81d606c20b7c0eb02dd06b64f185a8834f03ac58541a581d635220d1c0eb1b8d0686075899e833f03ac9cf419d93c629120c8c0eb0b09063e0758436831703acc0640ab81d602aa0c3c0eb167d06160758b3882e703ac5a0416b93c6184a0b4c0eb165d057e0758b4682bb03ac583415b81d62e420acc0eb166505560758b42829703ac0a5415398ae2e6c42e8c42828f1c2c2fe4145a3ce43fc11e8f34826f3d640c48dd08263187411f89ae824701a403e41098c221824189940e81b717cc6ff93bf08ce154c2fa97d109b9033e3a6876f0af25c2203ec07d086902f617c8a6080fb5acc0068be9284601f46b94087810e2fa40068db0810f34341dc8087003e34340859062810f36c40438d73001a2fa40848dad017716d406d4087817604246d680cf010e171436e87b10b624952043c0bb0212033c0438be8817704246d6961917d25f3c2d580db1ae603ac05e80ba81b7071442e80db076612ac13541099b6216fcbe7915b001a35cc03e8be8815b03ac15680ac820f03acaee40ef8c5238e413140e5891a01ea070c041169d03662a3966a81ab18e47c540b981a620ac9ee40b781a61c7a051c24b02a501f66d8807d0756343203ec07d265603ac5b4809725ca550466480b901aa366203ecdb501d62da404b81c507be058c55f8abd00fa0e04b7880d511a223244658cc910d6215c44e8949016e036468683ab090607d42bb9473020e1da40a281090fe21ef436880a281ab0754af280e52b8503460078af68133025c04c40cf9b5a20bc06783f517d1033e6da80eb16d2343440c83b90e9e025c06a40bd812e2da205dc3f702921efc2de80eb16d2070c1b38d0d1b6a0ee4a914087810e03ac5b4408782c603442ed86dd0f6254d203ec0cf068655ea034c0d30a49015e29b8586804703ac5b94003804604ec1b4944f0006523c03397cf01d601a400480ef03d237ac2128057005603a2034c02302760da4001948f01d633040a34023810e040409d8369289e003c001948f00ce5f3c0758023288a02ec0218a4500fa335c2038069005602f205dc06702760da4001948f2f9e02ec015847b1a7601a61b480eb00d102ee043813b06d2513c1b380eb0176074405ec13b01d6008c0338087012204dc1b4944f06ce000cbe783c70f9a07ac20984250a56346a05dc06702760da4001948f2f9e03ac23d8d3b00d102460449558810f002409d836901d6019cbe7944f00060e1409d836706d2019cbe7944f0006021c01585d7079a29cc17b8c2a800737f400187391a69000e6fe806727d6154c1d880672f9e03ac001406782760d8405e806700ee0bac09194c880d303a42644067ad66172c09d8361017a02ec0338369289e0d9c00780eb00d224cc070813101225edc0b4829902810386b598434817702ec009887500ce0ba205dc0bd00ce04ec1b093190176100c07040bd81d6008c09d80bd02b20554412800f00ce1c720acc7a90a9a18e44d084d30fda184a0aac0092d6604ec1b480eb1826513c21240bd80ce45642a681551002239404394e501790556404880d027603ac01186f702aa100c52e8a13132a21d444180110c8d055603380e10275019e09d8369289e0d8400780eb0f5a00ac31794e500ce42fc0aa88bd0c961bcc37c81590012109416441598502077421882b904e65b8a0abc1c90c0a19e20aac13b0b660554007978c82ab04ec3178067288a0da40758023098a155c64f81478d220022033c13b0f5a53940158369289e0d8407580230d1e11c4a22814709b616cc3e6860300cd052e1c28008828f202434084710d1e111c317813b00561eb43d28369289e03ac0118147092e1984309874510120024a72836901d62dcc5488c132bca0f94bcc861114be18241d1940f04660984883414788e204eca2284d70d1e1eb4a7280528257125483140938126075c8a14121878e242483140df8256480206bc035081d034e007813a8043008469f40c5a21e497492c80f720e902f62a685ce816719a433682e0815303ac05440af90ee1aac0a540a781d624ca04ed7cf305e390a04cc4e319f5024ebd990470a76452a045c5cf04b100fe01f81fc8107003c15f81da80571eac045862d013a5ba41b18099005626dc3b1854d288a02cc04195c3059e12ec0e48700810702cc05787ab011618b404e96e900561d8c2a6851b05ae029c1b1822f136e024c0078389066a0f3414280830ca606f2059c7ab011618b404e96e900561d8ca2c854d0a36029c1b188090132111c049838f0f7602f42528908815f58bc04ec09900561eac00794df0ec636fc04e879f0a9a13642df9445024a)))) (q (q (ReplayFast.packedGroup 6 0x146c56f8bbf14362c7425193fb220502d60e082ad00660314057825700be112c05a800701d9005e01980c503820ab4057822f084a005a06cc04b03820ab401980af04ae062c06bc35d087d0316bc580afa62600cc0e082ad001e00ac4a5824f045e0a1406b802b0189012e019822f03820ab4142800f088e012c015824f015e252c062802b088e035e82190ff22223bfc8708803009e0bfa062d4e9017f2c7406e40af8066012c34a824f0056111c11781c1055a0a1400780a702da0024bd18a67015e3d1424e8f38815f5e1454d40a19c02410a00bc28529d210e45aa8641002d00ee01d910d1dfe43e488894bb221100ee0fb803b01b1012e2238033045e070415682850316017c225800f0096029c075804300e2028412b80ed015e478483a910f249e149c062966f01cd02be225805f031607041568033014e03ac03880a104ae03b41178285001e02bc05f80d7221a3bfc881910921f252ec888966f2755035e2999538817f029c0c580d703820a14075807110ee223c54f836d055a11ec05f83c6807700ec43e884d01f203dcb58922281f300ec16691db0236487a07bc03b10fa213402182372dae489c8eb966f01ce149a057c0a701f241a2050c22f050a003c16080a101ee410c770905b20e602bc77640f781ee5e8207cc49d001103de299803b03f221dc44790df01af46ec24e91bc8143471483a910f246214cc01d93d88097111c019822f03820ab40c5800f00960b048d2825701ae001c90b84cd0141001e160818b03820a141568033045e026c353838921fe46dc79a81f90d5621dc4478267000e2a6a06bc1c1055a00cc11782850316017c05a90350e863e34303949527f22fc458e80d681db045474d40b5845e0704142805f001e485c8878b1d14f23e3412b40a1a0ea060429c924e809700cc0e082ad141900fe27584e902bd00ce0e082ad050a017c01f804b014200cc07b8217001e14cc1c481f910fa237405a80ed08f23e345cc839f1846042c3f48bbe81ef00fc0e0804b014200cc0c5978b01ee218423e838681ef0a14076c00f0a66037407680f19dc2415c1a0907281db2c7429c8f3f15f2463a06ecf3515f2461205ac43929d22d543f48f3520ca08dc90c4033801e012c0508533007e04140e082ad050a062c02f844b014e03ac021887500f202d406e8033088e55449df8547001654e443b80f101da3d1c2288f3c81e349448c7924f237e493419c924081db11bc92d8451248900ce14280ed1dc241dc82b906f20e600cc20b40ed801e0a1406c8009016e00dc076922b093a493a076c533018a2be4385919281bb101c43091a51cc200dc0c7800881b33d1c7a180f71e7d02d60508105008621d4025803f03820ab414280b5042e308c30487f916de297a05ac47b014300fc082805f011a028405380432cd642fc2388009021a06fc2df942307ae1a3c0a984e1006d028601f81c1050a012c007802b14ce0ab41c481f910fa2374082805f26260284a7487e91e6a00ac142800f14ce0e240fc887d11ba53a43f48b8101ba485a050c02b001e41d483284a3163a41a4a4a807f0169026e2578008809b2b54928404b807e0704156818b0896410c025802b2222013487f809b21c2349403990f90792111c1c3914e813743fc77f804f01361194884409b8056444417f8802809b003c05397a2809707041568eff208600c40c590f1007e0414046910d0096010c43a910922220dc4a5d969121c243e4a0a910080973bfc87f81df009614e4884404ba1fe003c887910d0c2e1aac72385ab050a0e544bd910911be213c46b888f06b613d40368007009601340e1815104d100fe08281c1055a062c02f844b001e00fc8878eff2086026c888802b2cde1a9c074910921fe28ac86e853911ae23ec25191031622131c6f4409b83820ab401f90430316017c225809b01d2028407590ff03be0f2451590f8814344340748079013e0c6419590f91efe442204dc1c1055a003c01f910f0c3e3bfc8218031031643c43558105050a112c04d90e101da01c403f910301b2441c05080f30e5642fc23883172201036606c84a321fd03b60e082ad007e112c1428105031643c4821809b0e8e003c887805f01d643fc05080b501af128c88140b5acea166430386b701f219840168aec814343fc1fd87471dfe03c4870800f221e187c35581e3050a441c39580a1112a21bc10788a3220604742aa80b4814343fc77f88dd1e1e035a04dc65d001e443c35585ab0686082c69280733002091416090f9063222343f588c71152229448088911146099c13291032bbe01c4364819b0b2a441a01fc10503820ab4142818b00be112c0dd803f01d6044c0768ee1281e028404d41138f421844050c0d9014103b603c8285124221dc076811301b20284bcc8451231a08cc79e40a18c5e010c69280733002420c73083d110120284721411381d2027c18c832b031900fe225805f03820a141568105037600fa078d40f027e150c308403fa9d200fc79f8f350c125e4c65a403fa9d2076c0078a670482042401f887d28922b941c481d31d4a04fc089807301e247520edcee120ca074c83741bb805659bcab7978101d23a947c68a97037614e454a41bb83a6023c65a410583820ab4142818b00be112c007810503ae029c075807903b607740158f5f0a9603a4299809f098e) (q (ReplayFast.packedGroup 6 0x381c17d84fb23c50046008802d0066009c2e781790b8e18ecbf787ed0e6e06b2016c035005900ce008802d004e0ac4000863b296a04442e38595013641949078523242100b6158802700660002013c2b1055a0a8c013803b001a00b4be7403b8ec60042013c027006b3bc4088402780220ab40ea813b299e009a008c011055a00ec01a82a300820ac40168ef1016a0292016d439008214a405a802d0b9900ee01a82b1055a022a01ac2b10002003477894e90067001c2f1402d874e29ba008c52929d10016000870b26e237240194001800200447a24001827641d47a2800100e6021c332925924ba46541b8924e800304ec83a8f450062443c00292590a6646840008313061a133492e92050e72035492786390ece26543c5851b248e04b49dd80f3244a00b41488049009e465419586ad296200ec306402da21e41d4000831324ba0c3490284cd0366495409d8167002e3f92000d10f000a468492c90751e8a00c448f887d28922134016925d249e11bc50b806d000214d492a966f0a1d00b68878f4520ea001492c8237249d00160039075027600ac92e831314ce18bc7a28005058642fc8ca850f009e08cc0324005800e001492a9075027600ac92e831314ce18bc7a2844707aa465403389b6800b001c83a813b005649741898a671e8a16ac2a08005088e14c41ea8009045e465404e814e800b001c83a813b005649742a083130c5e3d14161919504661b1c43e9449000a059c85f8fe48023493c90b8011221e18a4232907521ba237c43f803501de00b4afe4035a21e18a401a81f90f4e468411e925d005647c2016c28501de058c0e04011a42e2bdc2168415008201fc05a8455094a02aa003c00700aa034c68b4007827602dc0088007104a15ba003c0110dee001c0b68084800f0044003800914ba01e401594e9036e35942e58558802304ec09e8011000602da008c13d01a620fc0088055057202dc1e68082802304ec03480110926513c52e846700ba00b43238dbe80bb01a453d8061012201a4a27805501a60172030c467027601a409e944f08fa000c2e7401180d2513c00894e108fa032a02ac13b004602dc030868f00a9018609d802300c202e409d807b016d018606b813b00d202dca3d832b00c20384069807512a642fc43440d7827a04ec011813b016e2974001800901c22bcc79980d3035643f48ff92052306188c2358af8819b029c95940c988fa119a02ec77d00b9011e0238bb8818f0f342eb8f32818b12dc00440b580fe17a202bc78d21b622ac02b40b1804606e2057c0af1a0606142768008815f2974680409f815a07fc9bb85e88133008c09d408d9e8e0c44770408983860262043c00f021d01ce00784e480730ecc2a74003810e00ac04681c900720d84347800329d201cc070807703925114044813303ce0812039c039010e1a3c0e4800301a62bda01cc073001a045c01c814f001101ce00481c9020200ac057842500e6023400680d32992045c0938039013e1d3c08340af84a2045a04fc02b1e8e49748cb91110c462be4296938305162744288408d888e021e2228079827a01e408b963329920494383812300725e2c10b8325019101e60068467104a034ca2286f728f2136ca2c8156804b064401281cc80e325f4183904e80b70c1c6f6830b208d00ee381972a806700cc839401d85d60bb400d8aae800f04ec003805b00f211f2003d445291a034c2c8803b01a6164452e8007027a11f401c81170b9e070415e400794ba034c2c885250a32016c05b8087003a04ec0158071005a20e408b802b0b9e1df415e93df000e038439f8bce810f04a4a22951c80e302dc02d813b00e201e6015802c803b02dc33e805b0a32034c29286f7003a10445e880cd2a7a25d4bc6813b29920f1c0724071816e016c28c80d30a4a29742c8813b00e22d3c02082bd022e173a038c0b700b604ec0158285088e2e2a02dc0d30b225114a46803b82da02da019ce110011009ea1c800d00be59bc015844b2f1600cc01d882b08fa009a019d66f0056017c225805b0b7e00cc23e8ac680b759bc007805b158e5164bf68a6e80b759bc015847c807724240908f33006615242df847d0d0a47dc07a91fe80671fb4b68847d088647dc8ff91f523fa06241c14027801e021c67897b6804b071c1cc4023800e005c0c181d6802f001c0bb818302fa003c02190e7002e197401590bf2cd618bc238855301c6002401180392f1a1a3c01981a5004a05bc0e2819f02fe05d449d802702125e8a019c0390352003c06393bd07e2040c5a440238012052c0118103018e4faa00bd0e7000e060c0488007001a005c003817d008606bcbab819f04ae00cc007847b2d0200248d280fc802f00ec00b805b04fa002202dc00702ee060c0be80e900b6024407480430342067c0d780790662027a01dc55b000e04f408b40338086001c0bb818302fa58d400b843508ce1bdc06d819c802f0034003c05f0316070414282ad0066012c00380eb217e4efc03882570bf240d400b80d7042d005e03490bf04ae082cb1a93bf00161854117808d0686109401d843f070e0d5c6568cfd036a02c4719400783820ab4142800f015e0364003910f24b23d145b79224800f00cc1ae80af009607041568033018a01a405a8017000e095c11782850316112c11685f50bfe18043b38761140a) (ReplayFast.packedGroup 6 0x440068083076604d440e8039038e0f7c03f80ad144e2344465886b118e25244fb801f00b201b40358353008a199c2da81492b9e12ac0b8406d8072071c1d98a2711a2215c46688b5121615ec2b0960f14c63ddc229820b00ea2354ae1807880b3004400680830072071c1d98a2711a20164619846b02f50166008800d010600e4236817a8033004401c878b001a006403b80bd0105001e04f807d000e016401c81c700220034be7807700da020c2d5834b01290166003803900c600440e3813515561f940cc800d00b2020a04fc039045e071c04680af026a021404f8aab2de22a0c46680ab1116018c12340af807202bc2ec88cf127e0044006808d0072160c3659587178502be01c8011069600340e58583177901b600881cb00fd00e605a8187002200e4c0d800d034e02bc068806d011a0c0a05ac0390022606c006815d03aa02bc19d80d880730044a1180af026a004405381a703a200e40c380b50686033c7328172816b04d405781d1002257fc05a81a72a96148489580cf02e502d6057806d103602340a184f88073029c057801102ba00e41a1957b0a4100e60089545007203040aa40a7801a0042004c08d001100b6136802c80ef0f7c1d980b500ee020a008c0d300220002046c08d026a5acc053408d89da02340b980a701a61b2ca1180af001a60740ae80d7030e16fc06cc0bb02a9035e3c5851b2bfe15e4b8d408d814e13b4003808d0a1a38ca06ad423015d034600681d0805b00b415d40cd8cde00fa065c053016103160178af68043008415c4005800a511a05fc0d301731b2c000403f816600da003c007007d01be003806e80fb001c03e401f800e007a01bc007006d02de003859e816b001c09740b1800e0502056c00704b9020600380808157001c5024019800e0062054c00714f9029e003814e814b001c0d840a3800e0c6a04fc0071be5027600394d28137001c2624091800e32f2046c0070345022e00383f2810f001c2bf4085800e1a7a041c007179901fe0038cea80f7001c6624079800e32ca03ac0071a2901ce0038cd480db001c0af406b800e348a034c0071b1d019e0038cde80cb001c0ad4061800e056202fc007197d01760038cda80a3001c5dd404f800e32ea024c0071bf101160038d288087001c66c403b801e365407480be805f012400386c3005e00ec02280430c2e013c02880c51fce0b7c0048d17028e11a424b807d1fba3e54765844f06bd0146062802f008a3f7a027c02f008a013c0628fde809f00bc022804f018a3e52027c04f005e21d400980450d8603147ee8b111a2d013e003802f0a9a00ec0228523003e051c0044045acde013a021c49b0077001c01786c30c5e002425b803b1d963e5468b8fdf0062125c2358fdd01e6148c0218fa50c46121c7e8802b1fce015424488ad0a5a08bc3c594a31f7d010e7ca8ecb00623f7c0228b85169e21d47eb8fd11fce0c2c19b403b80ba001cb3790bf08e2010c004803b0046060c4c980b500be04340d1403b800e59bc02180090c5e02a453880e3029d00be361802f03ca002425b84b300c23f847a0910b217e287c0e28623088e48841428051072e47b4015802304b100be0178043009e064c28d854b001212cc24e925320e2490c91680f30076029c8858131016247b2017c0c5005d018602e802e809f001c09d805d004602a4027800f000212940e7405d800a4e6202ac313002d00ee00281c4805f3f842598008804f00041ca8a71002e0c14013831101463e5401d905720e60234017800880770944a27803a80a7034c3688000809f008c538404181c2034201dc07301c20a4a01ac0352f1604ec0038631088e09440ca869a806b005c5c0860908ca272200bc035002e486401d8305001e000438480050082090cbff403b807601260698000807700d400b8a4d015a060c0a64035802e00d44c98a57001e4444538842524324944a748f470e121e8418e831f007500d600b9219006a29c44c9800f000212f40118fe680770a2c03589d0806b005c318803510f24edc526800100e60abc1824035802e0944126830504b6294c3188a4d00020abcb7e4017806a005c0229399169e00141828fe7055e00ea01ac035002f29c44c9800f002d00d683b8f47289e08bc92d80d324a200d40008657007a465c332813a807b11bc322804f03f619d201ac78f007a199401a8f46807b1e3c0698a71002f005c7f3803b818a000201ac03524b64944237907701d2034c00080310cae19cc3858008806b463c23b9196803b0cac00e4033800e10d2016c005056d004600386cb1a5900160038041006602d40168005002257c419484348067002415880012efe00b6004800702761994002982928b2511415684a5154e004415182b1005a6074a72854d013e06f490381210b2e47fc9018371230500b6053802d110e20241c880cd0b4e2f5c06f402d800e014a002c00701fe0ab4158802d00660c1472d80a301d200dc00280088067513c07f82b1000200cc04d9218806700b4158800101fe1f5415680331cb6480a019d44f0cba0ab48ff8d47240e418c008851b1eb247d401e821901d2028c5c691e4805b0ac400080ff0022146c15182ad050a513c43c8e5b023217dc4c185550ab2002c5e09675007a118c16e88d7111e00b49038d470ad6474a016c7d5238e478c76d9232804f))) (q (ReplayFast.packedGroup 6 0x14c024802d001e00040288617002a1e2c1b080410062011c01e8d3b003a4eec02c83ad14e50036008800d003e00e40038011001a010c022801f006a47d402d92031eb2034c8ff8057240e00a408f4011800e08bc09d8033005e00e4015824f009a011c01b944b08ca0042019c05d006a11f4019405d81a608bc00f816300b9007e0038043008a00ea004c009003d016e00480c680b300240f34055801202da027c0090161012e0048944809300241fc404580120ea2021c009079900fe00495b080730024c15403580124e62014c0090411009600493b68047002410040218012080a00dc00900a6005c01a8c968013002406980430042006c012944f0012008a012c00901a6010c010800900360214028803f005202cc0328063006d008e042978a8037002400d832500460084004808101a65e2c02140238036008c003800901a600d4021402380120c9200dc0210012008c0128023005e00e4003801b12d6016422e8044807300bc0078038808b016c027403980120134023803708ca010a012c02b00dd008e00480d3004a010a010c0090042034c0214021804204e40048023005e026c048862d032a05aa011c13900460096028804708de00da010c00901a600840214023a89e5e2a010c007005e00d200dc0d3000200bc0268621045e264c1278010801304ec004836700be006402f800906c600ac04583590089002602f8003088e017c017802b001208bc128824f16b6252c0038011871200dc01c93db0045002602f80190012017c3c58007005600bc5ad844712960044023803911b6244c2c34009800e017c00480190a21002602f801900be00ac5ad800706d6049c26c80250116021c21284090012012c0104009872a0b641a1801501462334457801b0012233c49f944500aa1b8c32e881d014a1c4c3a78048807b0144074803d0045017e017847c80bb00040288047006e010430b835b005e0132010c2c10041004600880928013570c004405585aa0022028c0112219013e0089122809b004487f404780224422020c011208500ee00890fc806f004477f402d802243ea011c01121c10076008910080370c54008c0d30276006c00880068037001c016802f00460072008c01b005600440f78037152e0904047401d803a00de00881ef084a00ac561401d80a607bc1c48ee710fa237430e8011177e000425e801d1d9500b600881ef05ed007600881ef177e000416690dd032d006e0f78425002300bc0f7804100a6001c09d800f003600ac008822f01d229cca0a830d073d004609d800f03de006c0158d95000e014c020803b0022011c01b8c07282a11e2008c03b0276003c0f7801b005636540038011008200b400e8036807704ec00d802b000e004402081ef1d264fac02981ef008e04dc186906f20ca3734050401b8082001c0f78a70802301040f7813b000e1444003813b001e000431181ef0082006c008803780a6011c01b830d01e2419201bc0531e662be48c1401b806e001c09d8041003600ac283803b00a607bc026830f2432184458e404d80a607bc061403b8f0a0c3c026401b80a600dc003813b008207bc538804700763bdc00d8f8c808f3d641868842806f04ec02081ef006e00440f7825700560d7403040118a36001c3a1832b140e372c008403780a608bc003813b008207bc023802b11a600dc0ec831d1e65011e0f78053045e001c09d804104ae26742268b1d008e0c34832404780a6373a020c1ef008204ec0158053008e013c7c587630802146cbc5803a809f011c0298041027600ac003873901a607bc3d4978b06c24c64b33837f1c5a006c23e863d0d520f64074803b073e0f040b24047808207bc09d802b0e72095c7c6832b1e1603ec1bd81391f16281c8d284d90191010604c8040808702e403e404182760104003800f000201540cb4041800e07bc5c04039871200d45c094e9081d00de0f78a46803300bc020400980be00dc034955b003205a4023800900f5006606980b90032013c02f9369006d006602f80370272019c1a6805d001a0144aa288cb129223344ad88b50ee2017c01b83190196001c3a7801915ae25a432e80430f9e058473280732c1e570410582d907265d7c5c440098072002202fc0bf045e017ca11805c80c32adc003405f80d20034030801500a600dc05f80b101a60004017805114c20ecc04b85bd11a2500c25780c523ea008c02f4069817e0172030c0bf00c100de06980010d9600da02fc001018a12bc156814480b301c48f54045800e10944e98a708013206c27686cb0b7a002200ac0bf002a01a201cc3b9000d00a63c580cc803f02dc33580a88033019c02f87db009d004684388d3025500260bd894312e65452003c01101aa004400396b30269001e053800700720044004801900d6020c2868a6100ea234442b808880330024053800700720044365858300522f242868bc480130064004801e805302340538039038e0f7c00886e900520fb44c88b4d069a552c5de401f814e004404180bb0182011200cc76f0f16029c0088019003e020c2bc8a032e1e01fc555954b006d0066053803900321764466895b00b2160c5e340598ede15e4b6240198f16006455583df00223094aa586c080331e2c3b195ff0af2034c365935e800f034c05c8019000e00dc03e805906ba049ca49801080b3) (q (ReplayFast.packedGroup 2 0x1d3c02a400baaae000a002c053009d000e00680070006012c01f8005004e513c00581170086047a005c003001a001c01f8017004200940058301027617e40258023002600141b082ef1361000e0068053000e01240168015001e000c008400f801e001c0068117002a00461d680430075003e0068037000e) (ReplayFast.packedGroup 1 0x9d800b01a60004003800304220014a278019007e11f400d4005800a000c108800d013a0024028400d802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36198 : (runProg 6 (evenMask 217) (s36198,get4 s36198 0) p36198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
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
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h48 h62 h68 h74 h76 h88 h90 h102 h104 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3250 127),Z6986,(R u1 Z3 1)⟩,⟨(R Z911 u90 90),(R Z4260 u90 90),(R (R Z7518 u24 24) u88 88),(R Z911 u90 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5194 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z5947,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3498,(R Z7104 u74 74),(R u65 Z232 65)⟩,⟨Z1074,Z4488,Z7622,Z1074⟩,⟨(R u38 Z1873 38),Z5341,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2681,Z6443,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z450 65),Z3704,(R (R Z7206 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1298,Z4724,Z7755,Z1298⟩,⟨Z2110,(R (R Z5538 u48 48) u90 90),Z2110,Z2110⟩,⟨(R u127 Z2850 127),(R Z6751 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z713,Z3886,(R (R Z7308 u24 24) u88 88),Z713⟩,⟨Z1481,(R Z4890 u48 48),Z1481,Z1481⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5734 u48 48),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u127 Z3057 127),(R (R Z6869 u68 68) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3271 63),(R Z7009 u104 104),(R u65 Z28 65)⟩,⟨Z960,Z4318,(R (R Z7535 u24 24) u88 88),Z960⟩,⟨(R Z1763 u102 102),(R Z5224 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2547 49),Z6051,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z285,Z3540,(R Z7129 u74 74),Z285⟩,⟨Z1107,(R Z4539 u48 48),(R Z7672 u104 104),Z1107⟩,⟨(R u38 Z1929 38),Z5405,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2699,Z6563,Z2699,Z2699⟩⟩,⟨⟨(R u15 Z531 15),Z3763,Z7227,(R u15 Z531 15)⟩,⟨Z1357,Z4781,Z7784,Z1357⟩,⟨Z2139,(R (R Z5573 u48 48) u90 90),Z2139,Z2139⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6780 u68 68),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z741 15),Z4028,Z7340,(R u15 Z741 15)⟩,⟨(R u62 Z1507 62),Z5071,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2342,Z5771,Z2342,Z2342⟩,⟨Z3099,Z6901,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3327,Z7036,(R u65 Z67 65)⟩,⟨Z986,(R Z4378 u90 90),(R (R (R Z7552 u24 24) u88 88) u108 108),Z986⟩,⟨Z1814,Z5258,Z1814,Z1814⟩,⟨(R u49 Z2595 49),(R Z6155 u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3594,(R (R Z7154 u74 74) u104 104),(R u79 Z334 79)⟩,⟨Z1129,Z4580,Z7706,Z1129⟩,⟨(R u38 Z1948 38),Z5454,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2750,Z6691,Z2750,Z2750⟩⟩,⟨⟨Z618,Z3830,Z7251,Z618⟩,⟨Z1393,(R Z4820 u90 90),(R (R Z7826 u104 104) u108 108),Z1393⟩,⟨Z2155,Z5615,Z2155,Z2155⟩,⟨(R u113 Z2956 113),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z758,Z4147,(R (R Z7407 u24 24) u88 88),Z758⟩,⟨Z1534,(R Z5104 u90 90),Z1534,Z1534⟩,⟨Z2378,Z5823,Z2378,Z2378⟩,⟨(R u63 (R u62 Z3128 62) 63),(R Z6925 u104 104),(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3418,(R (R (R Z7083 u24 24) u74 74) u88 88),(R Z139 u68 68)⟩,⟨Z1025,(R Z4415 u90 90),Z7568,Z1025⟩,⟨Z1831,Z5300,Z1831,Z1831⟩,⟨Z2655,(R (R Z6359 u24 24) u88 88),Z2655,Z2655⟩⟩,⟨⟨(R Z379 u24 24),Z3642,(R (R Z7174 u24 24) u88 88),(R Z379 u24 24)⟩,⟨Z1259,Z4668,Z7733,Z1259⟩,⟨(R u38 Z2033 38),(R Z5509 u90 90),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2805 u102 102) u126 126),(R (R (R (R Z6734 u24 24) u68 68) u74 74) u88 88),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z660 79),Z3863,(R Z7275 u104 104),(R u79 Z660 79)⟩,⟨(R u76 Z1430 76),Z4861,Z7851,(R u76 Z1430 76)⟩,⟨Z2214,(R Z5689 u48 48),Z2214,Z2214⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z6838 u68 68),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4194,(R (R Z7499 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1627 u24 24),Z5145,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2496,(R Z5847 u48 48),Z2496,Z2496⟩,⟨(R u62 Z3201 62),(R (R Z6955 u24 24) u88 88),(R u62 Z3201 62),(R u62 Z3201 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3254 127),Z6992,(R u1 Z9 1)⟩,⟨(R Z915 u90 90),Z4270,(R (R Z7522 u24 24) u88 88),(R Z915 u90 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5200,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z5960 u68 68) u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3509,(R (R Z7111 u74 74) u104 104),(R u65 Z239 65)⟩,⟨Z1082,(R Z4500 u48 48),Z7632,Z1082⟩,⟨Z1911,Z5366,Z1911,Z1911⟩,⟨Z2686,Z6495,Z2686,Z2686⟩⟩,⟨⟨Z476,Z3718,(R (R (R Z7210 u24 24) u88 88) u108 108),Z476⟩,⟨Z1303,Z4756,(R Z7761 u108 108),Z1303⟩,⟨Z2116,(R Z5545 u90 90),Z2116,Z2116⟩,⟨Z2860,(R Z6755 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R Z720 u74 74),Z3963,(R (R Z7312 u24 24) u88 88),(R Z720 u74 74)⟩,⟨Z1492,Z4895,Z1492,Z1492⟩,⟨Z2295,(R Z5739 u48 48),Z2295,Z2295⟩,⟨Z3068,(R (R Z6876 u68 68) u108 108),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3297 127),Z7015,(R u65 Z32 65)⟩,⟨Z966,Z4342,(R (R (R Z7539 u24 24) u88 88) u104 104),Z966⟩,⟨Z1786,(R Z5230 u90 90),Z1786,Z1786⟩,⟨(R u49 Z2551 49),Z6079,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3560,(R Z7134 u74 74),(R Z295 u102 102)⟩,⟨Z1111,Z4544,Z7689,Z1111⟩,⟨(R u38 Z1933 38),Z5415,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2706 49),Z6587,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3771,Z7235,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1366,(R Z4795 u48 48),Z7795,Z1366⟩,⟨Z2143,(R Z5578 u90 90),Z2143,Z2143⟩,⟨(R u49 Z2917 49),(R Z6789 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z745 79),Z4038,Z7352,(R u79 Z745 79)⟩,⟨Z1511,Z5078,Z1511,Z1511⟩,⟨Z2347,Z5776,Z2347,Z2347⟩,⟨Z3110,Z6905,Z3110,Z3110⟩⟩⟩,⟨⟨⟨Z88,Z3351,(R Z7044 u74 74),Z88⟩,⟨(R Z996 u24 24),(R Z4394 u90 90),(R (R Z7556 u24 24) u88 88),(R Z996 u24 24)⟩,⟨Z1819,Z5266,Z1819,Z1819⟩,⟨(R u49 Z2610 49),(R (R Z6179 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3614,(R Z7159 u74 74),(R u79 Z343 79)⟩,⟨Z1167,Z4628,(R (R Z7713 u104 104) u108 108),Z1167⟩,⟨Z2001,Z5470,Z2001,Z2001⟩,⟨(R u62 Z2762 62),(R Z6714 u68 68),(R u62 Z2762 62),(R u62 Z2762 62)⟩⟩,⟨⟨(R u15 Z622 15),Z3841,Z7255,(R u15 Z622 15)⟩,⟨Z1398,(R Z4824 u90 90),(R Z7834 u108 108),Z1398⟩,⟨Z2168,Z5638,Z2168,Z2168⟩,⟨(R u62 Z2972 62),(R Z6807 u68 68),(R u62 Z2972 62),(R u62 Z2972 62)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4158,Z7440,(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1550 u126 126),(R Z5109 u90 90),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R Z2397 u126 126),(R Z5828 u48 48),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨(R u127 Z3163 127),Z6942,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z164,Z3455,(R (R (R Z7087 u24 24) u74 74) u88 88),Z164⟩,⟨Z1048,Z4432,Z7578,Z1048⟩,⟨Z1835,(R Z5308 u48 48),Z1835,Z1835⟩,⟨Z2664,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2664,Z2664⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3651,(R Z7181 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1280,Z4682,Z7739,Z1280⟩,⟨(R u38 Z2042 38),(R (R Z5517 u48 48) u90 90),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z2814 63),(R (R Z6738 u68 68) u74 74),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z690,Z3873,Z7282,Z690⟩,⟨(R u76 Z1440 76),Z4865,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2231,Z5709,Z2231,Z2231⟩,⟨(R (R Z3017 u90 90) u126 126),(R Z6845 u68 68),(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4206,(R (R (R Z7505 u24 24) u88 88) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1631 u24 24),Z5154,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2504 u104 104),Z5854,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3233 63),Z6959,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3260 127),(R Z6996 u108 108),(R u65 Z20 65)⟩,⟨Z927,Z4294,(R (R (R Z7526 u24 24) u88 88) u108 108),Z927⟩,⟨Z1752,Z5205,Z1752,Z1752⟩,⟨(R u113 Z2539 113),(R Z5995 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3521,(R Z7118 u74 74),(R u38 Z256 38)⟩,⟨Z1086,Z4514,Z7643,Z1086⟩,⟨(R Z1919 u102 102),Z5377,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2691,Z6518,Z2691,Z2691⟩⟩,⟨⟨(R Z482 u12 12),Z3726,(R (R Z7214 u24 24) u88 88),(R Z482 u12 12)⟩,⟨Z1307,Z4762,Z7766,Z1307⟩,⟨Z2130,(R Z5561 u90 90),Z2130,Z2130⟩,⟨(R Z2883 u24 24),(R Z6761 u68 68),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z727 15),Z3990,(R (R Z7316 u24 24) u88 88),(R u15 Z727 15)⟩,⟨Z1497,Z4901,Z1497,Z1497⟩,⟨Z2318,(R Z5748 u48 48),Z2318,Z2318⟩,⟨Z3087,(R Z6883 u68 68),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3316 u126 126),Z7025,(R u1 Z37 1)⟩,⟨Z972,Z4350,(R (R Z7544 u24 24) u88 88),Z972⟩,⟨Z1796,Z5236,Z1796,Z1796⟩,⟨(R u113 Z2571 113),Z6095,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3572,(R Z7142 u74 74),(R Z299 u102 102)⟩,⟨Z1121,Z4564,Z7693,Z1121⟩,⟨(R u38 Z1937 38),(R (R Z5427 u48 48) u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2731 113),Z6623,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3794,(R Z7241 u104 104),(R u79 Z556 79)⟩,⟨Z1375,Z4806,Z7806,Z1375⟩,⟨Z2147,(R Z5584 u90 90),Z2147,Z2147⟩,⟨Z2935,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z749 79),Z4126,(R Z7380 u104 104),(R u79 Z749 79)⟩,⟨(R u62 Z1515 62),Z5083,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z5783 u48 48),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R Z3120 u108 108),Z6909,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3392,(R Z7050 u74 74),(R u1 Z92 1)⟩,⟨Z1011,(R Z4402 u90 90),(R (R (R Z7560 u24 24) u88 88) u108 108),Z1011⟩,⟨Z1823,(R Z5273 u48 48),Z1823,Z1823⟩,⟨(R u113 Z2624 113),(R Z6215 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z353,Z3618,(R (R Z7165 u74 74) u108 108),Z353⟩,⟨(R Z1177 u88 88),Z4638,(R Z7717 u104 104),(R Z1177 u88 88)⟩,⟨Z2019,Z5492,Z2019,Z2019⟩,⟨(R u62 (R u38 Z2773 38) 62),(R Z6723 u68 68),(R u62 (R u38 Z2773 38) 62),(R u62 (R u38 Z2773 38) 62)⟩⟩,⟨⟨(R u79 Z645 79),Z3848,Z7262,(R u79 Z645 79)⟩,⟨Z1407,Z4838,Z7841,Z1407⟩,⟨(R (R Z2184 u74 74) u108 108),Z5650,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2980,(R Z6826 u68 68),Z2980,Z2980⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4172,(R (R Z7489 u24 24) u88 88),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5127,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2401,(R Z5833 u48 48),Z2401,Z2401⟩,⟨(R Z3175 u126 126),(R (R Z6947 u24 24) u88 88),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩⟩,⟨⟨⟨Z194,Z3462,(R (R (R Z7091 u24 24) u74 74) u88 88),Z194⟩,⟨Z1053,(R Z4454 u48 48),Z7587,Z1053⟩,⟨Z1847,(R Z5328 u90 90),Z1847,Z1847⟩,⟨Z2668,(R (R Z6387 u24 24) u88 88),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z414 1),Z3680,(R (R Z7188 u24 24) u88 88),(R u1 Z414 1)⟩,⟨(R Z1286 u90 90),(R Z4694 u48 48),Z7744,(R Z1286 u90 90)⟩,⟨(R Z2055 u48 48),(R Z5522 u90 90),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u63 Z2826 63),(R (R (R Z6743 u68 68) u74 74) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z695,Z3877,Z7288,Z695⟩,⟨Z1464,Z4878,Z1464,Z1464⟩,⟨(R Z2238 u108 108),(R Z5713 u48 48),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3025 63),(R Z6852 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z875,Z4228,(R (R Z7510 u24 24) u88 88),Z875⟩,⟨(R Z1654 u88 88),Z5170,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2515 49),Z5860,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3238 63),Z6970,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R u62 Z3265 62) 63),Z7001,(R u65 Z24 65)⟩,⟨Z940,Z4302,(R (R Z7530 u24 24) u88 88),Z940⟩,⟨(R Z1759 u102 102),Z5215,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2543 49),(R Z6019 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3528,(R (R Z7123 u74 74) u108 108),(R u38 Z263 38)⟩,⟨Z1096,Z4532,(R Z7653 u104 104),Z1096⟩,⟨(R u38 Z1925 38),(R Z5393 u48 48),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2695,Z6547,Z2695,Z2695⟩⟩,⟨⟨Z512,Z3738,(R Z7222 u108 108),Z512⟩,⟨Z1341,Z4773,(R (R Z7777 u104 104) u108 108),Z1341⟩,⟨Z2135,(R Z5567 u90 90),Z2135,Z2135⟩,⟨Z2896,(R Z6768 u68 68),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z732 15),Z4006,Z7321,(R u15 Z732 15)⟩,⟨Z1502,Z5063,Z1502,Z1502⟩,⟨Z2329,Z5765,Z2329,Z2329⟩,⟨Z3094,(R Z6895 u74 74),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3320,(R Z7030 u108 108),(R u1 Z41 1)⟩,⟨Z979,(R Z4370 u90 90),(R (R (R Z7548 u24 24) u88 88) u104 104),Z979⟩,⟨Z1800,Z5245,Z1800,Z1800⟩,⟨(R u113 Z2575 113),(R Z6135 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3579,(R Z7148 u74 74),(R u15 Z309 15)⟩,⟨(R Z1125 u88 88),(R Z4574 u48 48),Z7697,(R Z1125 u88 88)⟩,⟨(R u38 Z1941 38),(R Z5439 u48 48),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2739 113),Z6667,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z3823,Z7247,(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1388,(R Z4815 u90 90),Z7817,Z1388⟩,⟨Z2151,Z5605,Z2151,Z2151⟩,⟨(R u113 Z2947 113),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4136 u90 90),(R (R Z7402 u24 24) u88 88),(R u79 Z753 79)⟩,⟨(R u62 Z1519 62),Z5091,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u38 Z2366 38),Z5818,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3124,Z6913,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3399,(R Z7066 u74 74),(R u65 Z127 65)⟩,⟨(R Z1020 u68 68),(R Z4410 u90 90),(R (R Z7564 u24 24) u88 88),(R Z1020 u68 68)⟩,⟨Z1827,(R Z5288 u48 48),Z1827,Z1827⟩,⟨(R u113 Z2635 113),Z6255,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3633,(R Z7170 u74 74),(R Z374 u24 24)⟩,⟨Z1235,Z4656,Z7727,Z1235⟩,⟨(R Z2027 u104 104),Z5500,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2801 u126 126),(R Z6730 u68 68),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u79 Z656 79),Z3859,Z7268,(R u79 Z656 79)⟩,⟨(R u76 Z1426 76),Z4849,(R Z7845 u108 108),(R u76 Z1426 76)⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5659 u48 48),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2989,(R (R Z6834 u68 68) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z793 79),Z4178,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5135,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5840,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u62 Z3197 62),(R (R Z6951 u24 24) u88 88),(R u62 Z3197 62),(R u62 Z3197 62)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3489,(R Z7098 u74 74),(R u65 Z221 65)⟩,⟨Z1063,Z4464,Z7604,Z1063⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5334 u90 90),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2673,Z6407,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z426 1),Z3690,(R (R Z7202 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1294,(R Z4710 u48 48),(R Z7750 u104 104),Z1294⟩,⟨Z2105,(R Z5529 u90 90),Z2105,Z2105⟩,⟨(R u127 Z2841 127),(R (R Z6747 u68 68) u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z706,Z3881,(R (R Z7293 u24 24) u88 88),Z706⟩,⟨Z1471,(R Z4885 u48 48),Z1471,Z1471⟩,⟨Z2245,Z5727,Z2245,Z2245⟩,⟨(R u127 Z3049 127),(R (R Z6865 u68 68) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z887,(R Z4239 u48 48),(R (R Z7514 u24 24) u88 88),Z887⟩,⟨Z1659,Z5178,Z1659,Z1659⟩,⟨(R u113 Z2527 113),(R Z5869 u48 48),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3244 63),Z6981,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3251 127),Z6988,(R u1 Z4 1)⟩,⟨(R Z912 u90 90),Z4262,(R (R Z7519 u24 24) u88 88),(R Z912 u90 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5195,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),(R Z5955 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3500,(R Z7105 u74 74),(R u65 Z233 65)⟩,⟨Z1075,Z4492,(R Z7626 u108 108),Z1075⟩,⟨(R u38 Z1874 38),Z5352,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2683,Z6455,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z452 65),Z3706,(R (R Z7207 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1300,Z4751,Z7757,Z1300⟩,⟨Z2112,(R Z5539 u90 90),Z2112,Z2112⟩,⟨(R u127 Z2852 127),(R Z6752 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z717,Z3895,(R (R Z7309 u24 24) u88 88),Z717⟩,⟨Z1482,Z4891,Z1482,Z1482⟩,⟨(R (R Z2265 u12 12) u48 48),Z5735,(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R u127 Z3061 127),(R Z6871 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3273 63),Z7010,(R u65 Z29 65)⟩,⟨Z961,Z4322,(R (R Z7536 u24 24) u88 88),Z961⟩,⟨Z1765,(R Z5225 u90 90),Z1765,Z1765⟩,⟨(R u49 Z2548 49),Z6063,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z287,Z3553,(R Z7131 u74 74),Z287⟩,⟨Z1108,(R Z4540 u48 48),Z7677,Z1108⟩,⟨(R u38 Z1930 38),Z5409,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2700,Z6571,Z2700,Z2700⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3765,Z7228,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1361,Z4782,(R Z7788 u108 108),Z1361⟩,⟨Z2140,(R Z5574 u90 90),Z2140,Z2140⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6784 u68 68),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z742 79),Z4030,Z7345,(R u79 Z742 79)⟩,⟨Z1508,(R Z5074 u90 90),Z1508,Z1508⟩,⟨Z2343,Z5772,Z2343,Z2343⟩,⟨Z3101,Z6902,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3328,(R (R (R Z7039 u24 24) u74 74) u88 88),(R u65 Z68 65)⟩,⟨Z990,(R Z4382 u90 90),(R (R Z7553 u24 24) u88 88),Z990⟩,⟨Z1815,Z5260,Z1815,Z1815⟩,⟨(R u49 Z2597 49),(R Z6159 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3595,(R (R Z7156 u74 74) u104 104),(R u79 Z335 79)⟩,⟨Z1142,Z4584,Z7708,Z1142⟩,⟨(R u38 Z1950 38),Z5457,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2753,Z6695,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z619 15),Z3831,(R Z7252 u108 108),(R u15 Z619 15)⟩,⟨Z1394,(R Z4821 u90 90),(R Z7828 u104 104),Z1394⟩,⟨Z2156,(R Z5634 u48 48),Z2156,Z2156⟩,⟨(R u113 Z2958 113),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z760 15),Z4148,(R (R Z7408 u24 24) u88 88),(R u15 Z760 15)⟩,⟨Z1540,(R Z5105 u90 90),Z1540,Z1540⟩,⟨Z2381,(R Z5824 u48 48),Z2381,Z2381⟩,⟨(R u63 Z3137 63),Z6931,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨Z160,Z3420,(R (R (R Z7084 u24 24) u74 74) u88 88),Z160⟩,⟨Z1038,(R Z4416 u90 90),Z7569,Z1038⟩,⟨Z1832,(R Z5303 u48 48),Z1832,Z1832⟩,⟨Z2656,(R (R Z6363 u24 24) u88 88),Z2656,Z2656⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3644,Z7176,(R (R Z400 u68 68) u88 88)⟩,⟨Z1260,Z4676,(R Z7734 u104 104),Z1260⟩,⟨(R u38 Z2034 38),(R Z5511 u90 90),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2806,(R (R Z6735 u68 68) u74 74),Z2806,Z2806⟩⟩,⟨⟨Z671,Z3864,(R Z7276 u104 104),Z671⟩,⟨(R u76 Z1437 76),Z4862,Z7852,(R u76 Z1437 76)⟩,⟨Z2215,Z5690,Z2215,Z2215⟩,⟨(R (R Z3014 u90 90) u126 126),(R Z6839 u68 68),(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4198 u90 90),(R (R Z7500 u24 24) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1628 u24 24),Z5150,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5848 u48 48),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u62 Z3202 62),(R (R Z6956 u24 24) u88 88),(R u62 Z3202 62),(R u62 Z3202 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3256 127),Z6993,(R u1 Z15 1)⟩,⟨Z917,Z4282,(R (R Z7523 u24 24) u88 88),Z917⟩,⟨Z1712,Z5202,Z1712,Z1712⟩,⟨(R u113 Z2536 113),(R Z5963 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z244,Z3510,(R Z7112 u74 74),Z244⟩,⟨Z1083,Z4502,Z7633,Z1083⟩,⟨Z1912,(R Z5369 u48 48),Z1912,Z1912⟩,⟨Z2687,Z6503,Z2687,Z2687⟩⟩,⟨⟨Z478,Z3719,(R (R Z7211 u24 24) u88 88),Z478⟩,⟨Z1304,Z4757,(R Z7762 u108 108),Z1304⟩,⟨Z2119,(R (R Z5547 u48 48) u90 90),Z2119,Z2119⟩,⟨Z2871,(R Z6756 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R Z722 u74 74),Z3978,(R (R (R Z7313 u24 24) u88 88) u104 104),(R Z722 u74 74)⟩,⟨Z1494,Z4896,Z1494,Z1494⟩,⟨Z2300,Z5741,Z2300,Z2300⟩,⟨Z3071,(R Z6878 u68 68),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3298 127),(R (R Z7017 u104 104) u108 108),(R u65 Z34 65)⟩,⟨Z967,Z4344,(R (R (R Z7541 u24 24) u88 88) u108 108),Z967⟩,⟨Z1787,(R (R Z5231 u48 48) u90 90),Z1787,Z1787⟩,⟨(R u113 Z2568 113),(R Z6083 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3561,(R Z7135 u74 74),(R Z296 u102 102)⟩,⟨Z1112,Z4546,(R Z7690 u104 104),Z1112⟩,⟨(R u38 Z1934 38),(R Z5419 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2707 49),Z6591,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3773,Z7236,(R u79 Z550 79)⟩,⟨Z1369,Z4796,(R (R Z7798 u104 104) u108 108),Z1369⟩,⟨Z2144,(R Z5579 u90 90),Z2144,Z2144⟩,⟨(R u49 Z2920 49),(R Z6790 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z746 79),Z4042,(R Z7355 u104 104),(R u79 Z746 79)⟩,⟨Z1512,Z5080,Z1512,Z1512⟩,⟨Z2348,(R Z5779 u48 48),Z2348,Z2348⟩,⟨Z3112,Z6906,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,(R Z7045 u74 74),(R u1 Z89 1)⟩,⟨Z998,(R Z4396 u90 90),(R (R (R Z7557 u24 24) u88 88) u108 108),Z998⟩,⟨Z1820,Z5269,Z1820,Z1820⟩,⟨(R u113 Z2621 113),Z6195,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3615,(R Z7162 u74 74),(R u79 Z344 79)⟩,⟨Z1168,Z4630,(R Z7714 u104 104),Z1168⟩,⟨Z2002,Z5488,Z2002,Z2002⟩,⟨(R u62 (R u38 Z2767 38) 62),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u62 (R u38 Z2767 38) 62),(R u62 (R u38 Z2767 38) 62)⟩⟩,⟨⟨(R u15 Z630 15),Z3842,Z7256,(R u15 Z630 15)⟩,⟨Z1399,Z4827,(R Z7835 u108 108),Z1399⟩,⟨Z2170,(R Z5639 u48 48),Z2170,Z2170⟩,⟨(R u62 Z2976 62),(R Z6816 u68 68),(R u62 Z2976 62),(R u62 Z2976 62)⟩⟩,⟨⟨(R u79 Z786 79),Z4164,(R Z7470 u104 104),(R u79 Z786 79)⟩,⟨(R (R Z1551 u90 90) u126 126),(R (R Z5111 u48 48) u90 90),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R (R Z2398 u102 102) u126 126),Z5829,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u127 Z3164 127),Z6944,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3456,(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R Z165 u12 12)⟩,⟨Z1049,Z4448,(R Z7581 u104 104),Z1049⟩,⟨Z1836,Z5310,Z1836,Z1836⟩,⟨Z2665,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3665,Z7185,(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R Z1282 u90 90),Z4684,Z7740,(R Z1282 u90 90)⟩,⟨(R u38 Z2043 38),(R Z5518 u90 90),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z2815 63),(R (R Z6739 u68 68) u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z691,Z3874,(R Z7284 u108 108),Z691⟩,⟨(R Z1442 u90 90),Z4866,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2235,Z5710,Z2235,Z2235⟩,⟨Z3018,(R (R Z6849 u68 68) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4208,(R (R (R Z7507 u24 24) u88 88) u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1644,Z5165,Z1644,Z1644⟩,⟨(R (R Z2505 u104 104) u108 108),Z5855,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3234 63),Z6960,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3261 127),Z6997,(R u65 Z21 65)⟩,⟨Z934,(R Z4298 u48 48),(R (R Z7527 u24 24) u88 88),Z934⟩,⟨Z1753,Z5206,Z1753,Z1753⟩,⟨(R u113 Z2540 113),(R Z6007 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z258,Z3522,(R Z7119 u74 74),Z258⟩,⟨Z1093,Z4522,Z7646,Z1093⟩,⟨(R Z1920 u102 102),(R Z5378 u48 48),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2692,Z6519,Z2692,Z2692⟩⟩,⟨⟨(R Z483 u12 12),Z3729,Z7218,(R Z483 u12 12)⟩,⟨Z1308,(R Z4764 u48 48),Z7768,Z1308⟩,⟨Z2131,(R (R Z5562 u48 48) u90 90),Z2131,Z2131⟩,⟨(R Z2884 u24 24),(R Z6762 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z728 15),(R Z3994 u90 90),(R (R Z7317 u24 24) u88 88),(R u15 Z728 15)⟩,⟨Z1499,Z5057,Z1499,Z1499⟩,⟨Z2319,Z5750,Z2319,Z2319⟩,⟨Z3091,(R Z6884 u74 74),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3317,(R Z7027 u108 108),(R u1 Z38 1)⟩,⟨Z973,(R Z4354 u48 48),(R (R Z7545 u24 24) u88 88),Z973⟩,⟨Z1797,Z5237,Z1797,Z1797⟩,⟨(R u113 Z2572 113),(R Z6103 u74 74),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z300,Z3574,(R Z7143 u74 74),Z300⟩,⟨Z1122,Z4568,Z7694,Z1122⟩,⟨(R u38 Z1938 38),(R Z5428 u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2732 113),(R Z6655 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3797,(R Z7243 u108 108),(R u79 Z557 79)⟩,⟨Z1376,Z4810,(R Z7808 u108 108),Z1376⟩,⟨Z2148,Z5598,Z2148,Z2148⟩,⟨(R u113 Z2940 113),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z750 79),Z4128,Z7397,(R u79 Z750 79)⟩,⟨(R u62 Z1516 62),(R Z5084 u48 48),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u38 Z2357 38),(R Z5784 u48 48),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3121 u108 108),(R Z6910 u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3393,(R Z7051 u74 74),(R u1 Z104 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4404 u90 90),(R (R Z7561 u24 24) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1824,Z5274,Z1824,Z1824⟩,⟨(R u113 Z2632 113),Z6219,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z357,Z3619,(R (R Z7166 u74 74) u108 108),Z357⟩,⟨(R Z1179 u88 88),Z4644,Z7722,(R Z1179 u88 88)⟩,⟨Z2022,(R Z5495 u48 48),Z2022,Z2022⟩,⟨Z2783,(R Z6727 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R u79 Z646 79),Z3849,Z7263,(R u79 Z646 79)⟩,⟨Z1409,Z4842,Z7842,Z1409⟩,⟨(R (R Z2185 u74 74) u108 108),Z5653,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2981,(R Z6829 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4174 u48 48),(R (R Z7490 u24 24) u88 88),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5128,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5835,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u62 Z3194 62),(R (R Z6948 u24 24) u88 88),(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3465,(R (R (R Z7092 u24 24) u74 74) u88 88),(R u1 Z200 1)⟩,⟨Z1057,(R Z4456 u48 48),Z7588,Z1057⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5329 u90 90),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2670,(R (R Z6391 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z415 1),Z3682,Z7190,(R u1 Z415 1)⟩,⟨Z1287,(R Z4696 u48 48),Z7746,Z1287⟩,⟨Z2083,(R Z5524 u90 90),Z2083,Z2083⟩,⟨(R u127 Z2834 127),(R (R Z6744 u68 68) u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z696,Z3878,Z7290,Z696⟩,⟨Z1465,(R Z4879 u48 48),Z1465,Z1465⟩,⟨(R Z2240 u108 108),Z5714,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3035 63),(R Z6853 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z882,Z4234,(R (R Z7511 u24 24) u88 88),Z882⟩,⟨Z1655,Z5172,Z1655,Z1655⟩,⟨(R u49 Z2524 49),(R Z5863 u48 48),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3239 63),Z6973,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R u62 Z3266 62) 63),Z7006,(R u65 Z25 65)⟩,⟨Z941,Z4304,(R (R (R Z7532 u24 24) u88 88) u104 104),Z941⟩,⟨(R Z1760 u102 102),(R Z5218 u48 48),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2544 49),(R Z6023 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3531,(R Z7126 u74 74),(R u38 Z267 38)⟩,⟨(R Z1097 u24 24),Z4534,Z7661,(R Z1097 u24 24)⟩,⟨(R u38 Z1926 38),(R Z5399 u48 48),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2696,(R Z6551 u108 108),Z2696,Z2696⟩⟩,⟨⟨(R u15 Z524 15),Z3739,Z7224,(R u15 Z524 15)⟩,⟨Z1343,Z4774,(R Z7778 u104 104),Z1343⟩,⟨Z2136,(R (R Z5568 u48 48) u90 90),Z2136,Z2136⟩,⟨(R Z2906 u104 104),(R (R Z6772 u68 68) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u15 Z734 15),Z4008,Z7330,(R u15 Z734 15)⟩,⟨Z1503,Z5065,Z1503,Z1503⟩,⟨Z2330,Z5768,Z2330,Z2330⟩,⟨Z3095,(R (R Z6896 u74 74) u108 108),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,Z7031,(R u1 Z43 1)⟩,⟨Z980,(R Z4372 u90 90),(R (R (R Z7549 u24 24) u88 88) u104 104),Z980⟩,⟨Z1808,Z5248,Z1808,Z1808⟩,⟨(R u113 Z2576 113),(R Z6139 u74 74),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3589,(R Z7150 u74 74),(R u15 Z317 15)⟩,⟨(R Z1126 u88 88),(R Z4576 u48 48),(R Z7698 u104 104),(R Z1126 u88 88)⟩,⟨(R u38 Z1942 38),Z5440,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2743 113),(R Z6675 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108),Z3826,Z7248,(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108)⟩,⟨Z1389,(R Z4816 u90 90),(R (R Z7823 u104 104) u108 108),Z1389⟩,⟨Z2152,Z5606,Z2152,Z2152⟩,⟨(R u113 Z2952 113),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z754 79),Z4138,(R (R Z7403 u24 24) u88 88),(R u79 Z754 79)⟩,⟨(R u62 Z1520 62),Z5099,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2367 62),(R Z5819 u48 48),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u63 (R u62 Z3125 62) 63),Z6915,(R u63 (R u62 Z3125 62) 63),(R u63 (R u62 Z3125 62) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,(R (R (R Z7068 u24 24) u74 74) u88 88),(R u65 Z128 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4412 u90 90),(R (R Z7565 u24 24) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1828,(R Z5294 u48 48),Z1828,Z1828⟩,⟨(R u113 Z2636 113),Z6287,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3637,(R Z7171 u74 74),(R Z376 u24 24)⟩,⟨Z1236,(R Z4658 u48 48),Z7728,Z1236⟩,⟨(R Z2028 u104 104),(R Z5503 u48 48),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2802 u102 102),(R (R Z6731 u68 68) u74 74),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 Z657 79),Z3860,Z7270,(R u79 Z657 79)⟩,⟨Z1427,Z4851,(R Z7846 u108 108),Z1427⟩,⟨Z2189,Z5660,Z2189,Z2189⟩,⟨Z2994,(R Z6835 u68 68),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z794 79),Z4180,(R (R (R Z7496 u24 24) u88 88) u108 108),(R u79 Z794 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5138,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5841,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u62 Z3198 62),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3493,(R (R Z7100 u74 74) u104 104),(R u65 Z225 65)⟩,⟨Z1064,Z4470,Z7606,Z1064⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z5336 u48 48) u90 90),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2678,Z6411,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z446 65),Z3697,(R (R Z7203 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1295,(R Z4712 u48 48),(R Z7751 u104 104),Z1295⟩,⟨Z2107,(R Z5530 u90 90),Z2107,Z2107⟩,⟨(R u127 Z2846 127),(R Z6748 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z707,Z3882,Z7296,Z707⟩,⟨Z1478,Z4886,Z1478,Z1478⟩,⟨Z2250,(R Z5728 u48 48),Z2250,Z2250⟩,⟨(R u127 Z3050 127),(R (R Z6866 u68 68) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z888,Z4246,(R (R (R Z7515 u24 24) u88 88) u104 104),Z888⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5179 u48 48),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),Z5903,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),Z6982,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3252 127),Z6990,(R u1 Z5 1)⟩,⟨Z913,Z4264,(R (R Z7520 u24 24) u88 88),Z913⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5197,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),(R (R Z5957 u68 68) u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3505,(R Z7106 u74 74),(R u65 Z237 65)⟩,⟨Z1076,Z4496,Z7628,Z1076⟩,⟨(R u38 Z1879 38),Z5356,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2684,(R Z6475 u108 108),Z2684,Z2684⟩⟩,⟨⟨(R Z455 u74 74),Z3710,(R (R (R Z7208 u24 24) u88 88) u104 104),(R Z455 u74 74)⟩,⟨Z1301,Z4752,Z7758,Z1301⟩,⟨Z2113,(R Z5540 u90 90),Z2113,Z2113⟩,⟨Z2855,(R Z6753 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R Z718 u74 74),(R Z3919 u90 90),(R (R Z7310 u24 24) u88 88),(R Z718 u74 74)⟩,⟨Z1483,Z4892,Z1483,Z1483⟩,⟨(R Z2266 u12 12),Z5736,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3062 127),(R (R Z6874 u68 68) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3295 127),Z7012,(R u65 Z30 65)⟩,⟨Z964,Z4326,(R (R Z7537 u24 24) u88 88),Z964⟩,⟨Z1770,(R Z5228 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2549 49),Z6067,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z290,Z3557,(R (R Z7132 u74 74) u108 108),Z290⟩,⟨Z1109,Z4542,Z7687,Z1109⟩,⟨(R u38 Z1931 38),(R Z5412 u48 48),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2701 49),Z6579,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3767,Z7230,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1363,(R Z4785 u90 90),Z7792,Z1363⟩,⟨Z2141,(R Z5575 u90 90),Z2141,Z2141⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6785 u68 68),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4034 u48 48),Z7349,(R u79 Z743 79)⟩,⟨(R u62 Z1509 62),Z5076,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2344,Z5774,Z2344,Z2344⟩,⟨Z3106,(R (R Z6903 u24 24) u88 88),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3342,(R Z7040 u74 74),(R u65 Z71 65)⟩,⟨(R Z992 u24 24),(R Z4384 u90 90),(R (R Z7554 u24 24) u88 88),(R Z992 u24 24)⟩,⟨Z1817,(R Z5264 u48 48),Z1817,Z1817⟩,⟨(R u49 Z2598 49),(R Z6163 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3596,(R (R Z7157 u74 74) u104 104),(R u79 Z340 79)⟩,⟨(R Z1153 u24 24),Z4622,Z7710,(R Z1153 u24 24)⟩,⟨Z1977,Z5461,Z1977,Z1977⟩,⟨(R u62 Z2755 62),Z6703,(R u62 Z2755 62),(R u62 Z2755 62)⟩⟩,⟨⟨(R u15 Z620 15),Z3832,Z7253,(R u15 Z620 15)⟩,⟨Z1395,(R (R Z4822 u48 48) u90 90),(R Z7829 u104 104),Z1395⟩,⟨Z2161,Z5635,Z2161,Z2161⟩,⟨Z2961,(R (R (R Z6804 u24 24) u68 68) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z761 15),Z4150,(R (R Z7409 u24 24) u88 88),(R u15 Z761 15)⟩,⟨(R (R Z1548 u90 90) u126 126),(R Z5107 u90 90),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨Z2387,Z5825,Z2387,Z2387⟩,⟨(R u63 Z3140 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3451,(R (R (R Z7085 u24 24) u74 74) u88 88),(R Z162 u12 12)⟩,⟨Z1045,Z4424,Z7570,Z1045⟩,⟨Z1833,Z5304,Z1833,Z1833⟩,⟨Z2657,(R (R Z6371 u24 24) u88 88),Z2657,Z2657⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3645,Z7177,(R (R Z401 u68 68) u104 104)⟩,⟨Z1273,(R Z4678 u48 48),(R Z7736 u108 108),Z1273⟩,⟨Z2037,(R Z5514 u90 90),Z2037,Z2037⟩,⟨(R u63 Z2808 63),(R (R Z6736 u68 68) u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z688,Z3866,(R Z7277 u104 104),Z688⟩,⟨Z1438,Z4863,Z1438,Z1438⟩,⟨Z2229,Z5693,Z2229,Z2229⟩,⟨(R Z3015 u90 90),(R (R Z6841 u68 68) u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4202,(R (R Z7501 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1629,Z5152,Z1629,Z1629⟩,⟨(R (R Z2502 u104 104) u108 108),Z5850,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u62 Z3203 62),(R (R Z6957 u24 24) u88 88),(R u62 Z3203 62),(R u62 Z3203 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3257 127),(R Z6994 u104 104),(R u1 Z18 1)⟩,⟨Z922,Z4286,(R (R (R Z7524 u24 24) u88 88) u104 104),Z922⟩,⟨(R u38 Z1723 38),Z5203,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2537 113),(R (R (R Z5975 u24 24) u68 68) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z247,Z3514,(R Z7116 u74 74),Z247⟩,⟨Z1084,Z4504,Z7634,Z1084⟩,⟨Z1917,Z5370,Z1917,Z1917⟩,⟨Z2689,Z6511,Z2689,Z2689⟩⟩,⟨⟨(R Z480 u12 12),Z3722,(R (R Z7212 u24 24) u88 88),(R Z480 u12 12)⟩,⟨Z1305,Z4758,Z7764,Z1305⟩,⟨Z2121,(R Z5548 u90 90),Z2121,Z2121⟩,⟨(R Z2881 u24 24),(R (R Z6757 u68 68) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z723 u74 74),Z3982,(R (R Z7314 u24 24) u88 88),(R Z723 u74 74)⟩,⟨Z1495,(R Z4898 u48 48),Z1495,Z1495⟩,⟨Z2304,(R Z5743 u48 48),Z2304,Z2304⟩,⟨Z3085,(R Z6881 u68 68),Z3085,Z3085⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3299 127),(R Z7020 u104 104),Z35⟩,⟨Z969,Z4346,(R (R Z7542 u24 24) u88 88),Z969⟩,⟨Z1788,(R Z5232 u90 90),Z1788,Z1788⟩,⟨(R u113 Z2569 113),Z6087,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3563,(R Z7136 u74 74),(R Z297 u102 102)⟩,⟨Z1119,Z4548,Z7691,Z1119⟩,⟨(R u38 Z1935 38),(R Z5421 u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u49 Z2719 49),(R Z6611 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3774,Z7238,(R u79 Z551 79)⟩,⟨Z1370,(R Z4799 u90 90),(R Z7799 u104 104),Z1370⟩,⟨Z2145,(R (R Z5581 u48 48) u90 90),Z2145,Z2145⟩,⟨(R u49 Z2921 49),(R Z6791 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z747 79),Z4122,Z7375,(R u79 Z747 79)⟩,⟨(R u62 Z1513 62),Z5081,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u38 Z2353 38),Z5780,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3115,Z6907,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3357,(R (R Z7046 u74 74) u104 104),(R u1 Z90 1)⟩,⟨Z1000,(R Z4398 u90 90),(R (R (R Z7558 u24 24) u88 88) u108 108),Z1000⟩,⟨Z1821,Z5271,Z1821,Z1821⟩,⟨(R u113 Z2622 113),Z6203,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3616,(R (R Z7163 u74 74) u108 108),(R u79 Z346 79)⟩,⟨Z1174,(R Z4634 u48 48),(R Z7715 u104 104),Z1174⟩,⟨Z2015,(R Z5490 u48 48),Z2015,Z2015⟩,⟨(R u62 Z2768 62),(R Z6720 u68 68),(R u62 Z2768 62),(R u62 Z2768 62)⟩⟩,⟨⟨(R u15 Z632 15),Z3843,Z7257,(R u15 Z632 15)⟩,⟨Z1401,(R Z4834 u48 48),(R Z7836 u108 108),Z1401⟩,⟨Z2179,(R Z5643 u48 48),Z2179,Z2179⟩,⟨(R u62 Z2977 62),(R Z6817 u68 68),(R u62 Z2977 62),(R u62 Z2977 62)⟩⟩,⟨⟨(R u79 Z787 79),Z4168,(R Z7472 u104 104),(R u79 Z787 79)⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z5112 u90 90),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R (R Z2399 u102 102) u126 126),Z5830,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u127 Z3165 127),Z6945,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3458,(R (R (R Z7089 u24 24) u74 74) u88 88),(R Z166 u12 12)⟩,⟨Z1051,Z4450,(R Z7583 u108 108),Z1051⟩,⟨Z1837,Z5320,Z1837,Z1837⟩,⟨Z2666,(R (R Z6379 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3672,Z7186,(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R Z1283 u90 90),Z4686,(R Z7741 u104 104),(R Z1283 u90 90)⟩,⟨(R u38 Z2046 38),(R Z5519 u90 90),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z2823 63),(R (R Z6740 u68 68) u74 74),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z692,Z3875,(R Z7285 u108 108),Z692⟩,⟨Z1447,Z4876,Z1447,Z1447⟩,⟨(R Z2236 u108 108),Z5711,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3023 63),(R Z6850 u68 68),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4210,(R (R Z7508 u24 24) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1645,Z5167,Z1645,Z1645⟩,⟨(R u49 Z2509 49),(R Z5857 u48 48),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),Z6962,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3263 127),Z6999,(R u65 Z22 65)⟩,⟨Z935,(R Z4299 u48 48),(R (R Z7528 u24 24) u88 88),Z935⟩,⟨Z1754,(R Z5208 u90 90),Z1754,Z1754⟩,⟨Z2541,(R (R Z6011 u68 68) u108 108),Z2541,Z2541⟩⟩,⟨⟨Z261,Z3524,(R (R Z7121 u74 74) u104 104),Z261⟩,⟨Z1094,Z4524,Z7651,Z1094⟩,⟨(R Z1922 u102 102),Z5379,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2693,Z6535,Z2693,Z2693⟩⟩,⟨⟨Z484,Z3732,(R Z7220 u104 104),Z484⟩,⟨Z1310,Z4768,Z7774,Z1310⟩,⟨Z2133,(R Z5563 u90 90),Z2133,Z2133⟩,⟨(R Z2885 u24 24),(R (R (R Z6765 u24 24) u68 68) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z730 15),Z3998,(R (R Z7318 u24 24) u88 88),(R u15 Z730 15)⟩,⟨Z1500,(R Z5059 u90 90),Z1500,Z1500⟩,⟨Z2326,Z5763,Z2326,Z2326⟩,⟨Z3092,(R (R (R Z6887 u24 24) u74 74) u88 88),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3318,(R Z7028 u108 108),(R u1 Z39 1)⟩,⟨Z974,Z4358,(R (R (R Z7546 u24 24) u88 88) u104 104),Z974⟩,⟨Z1798,(R Z5243 u48 48),Z1798,Z1798⟩,⟨(R u113 Z2573 113),(R Z6127 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3575,(R Z7146 u74 74),(R u15 Z305 15)⟩,⟨(R Z1123 u88 88),Z4570,Z7695,(R Z1123 u88 88)⟩,⟨(R u38 Z1939 38),(R Z5429 u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2733 113),Z6659,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u76 (R (R Z612 u68 68) u74 74) 76),Z3799,Z7244,(R u76 (R (R Z612 u68 68) u74 74) 76)⟩,⟨Z1377,(R Z4813 u90 90),(R Z7811 u108 108),Z1377⟩,⟨Z2149,Z5601,Z2149,Z2149⟩,⟨(R u113 Z2943 113),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z751 79),Z4130,(R (R Z7400 u24 24) u88 88),(R u79 Z751 79)⟩,⟨Z1517,Z5085,Z1517,Z1517⟩,⟨(R u62 Z2358 62),Z5786,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R Z3122 u108 108),Z6911,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨Z113,Z3395,(R Z7052 u74 74),Z113⟩,⟨(R Z1018 u88 88),(R (R Z4406 u48 48) u90 90),(R (R Z7562 u24 24) u88 88),(R Z1018 u88 88)⟩,⟨Z1825,Z5275,Z1825,Z1825⟩,⟨(R u113 Z2633 113),Z6227,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z360,Z3620,(R Z7168 u74 74),Z360⟩,⟨(R Z1180 u88 88),Z4652,(R Z7724 u108 108),(R Z1180 u88 88)⟩,⟨(R Z2024 u104 104),Z5496,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2792,(R Z6728 u68 68),Z2792,Z2792⟩⟩,⟨⟨(R u79 Z647 79),Z3854,Z7266,(R u79 Z647 79)⟩,⟨Z1412,(R Z4845 u48 48),(R Z7843 u108 108),Z1412⟩,⟨(R (R Z2186 u74 74) u108 108),Z5656,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u62 Z2983 62),(R Z6830 u68 68),(R u62 Z2983 62),(R u62 Z2983 62)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4175 u48 48),(R (R Z7491 u24 24) u88 88),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5131,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5838,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u62 Z3195 62),(R (R Z6949 u24 24) u88 88),(R u62 Z3195 62),(R u62 Z3195 62)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3467,(R (R (R Z7093 u24 24) u74 74) u88 88),(R u1 Z201 1)⟩,⟨Z1058,Z4458,Z7591,Z1058⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z5330 u90 90),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2671,(R (R Z6395 u24 24) u88 88),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z420 1),Z3684,(R Z7195 u104 104),(R u1 Z420 1)⟩,⟨Z1291,Z4698,Z7747,Z1291⟩,⟨Z2084,(R Z5525 u90 90),Z2084,Z2084⟩,⟨(R u127 Z2837 127),(R (R Z6745 u68 68) u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z697,Z3879,Z7291,Z697⟩,⟨Z1469,Z4883,Z1469,Z1469⟩,⟨Z2241,Z5715,Z2241,Z2241⟩,⟨(R u63 Z3037 63),(R Z6854 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z885,(R Z4237 u48 48),(R (R Z7512 u24 24) u88 88),Z885⟩,⟨(R Z1656 u88 88),(R Z5174 u48 48),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2525 113),(R Z5864 u48 48),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3241 63),(R Z6975 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 (R u62 Z3268 62) 63),Z7007,(R u65 Z26 65)⟩,⟨Z948,Z4306,(R (R Z7533 u24 24) u88 88),Z948⟩,⟨(R Z1761 u102 102),(R Z5222 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2545 49),(R Z6031 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z276,Z3536,(R Z7127 u74 74),Z276⟩,⟨(R Z1100 u24 24),Z4536,(R Z7667 u104 104),(R Z1100 u24 24)⟩,⟨(R u38 Z1927 38),Z5400,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2697,Z6555,Z2697,Z2697⟩⟩,⟨⟨(R u15 Z529 15),Z3741,Z7225,(R u15 Z529 15)⟩,⟨Z1355,Z4776,(R Z7779 u104 104),Z1355⟩,⟨Z2137,(R Z5569 u90 90),Z2137,Z2137⟩,⟨(R Z2907 u88 88),(R Z6776 u68 68),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z735 15),Z4018,Z7331,(R u15 Z735 15)⟩,⟨(R u62 Z1504 62),(R Z5069 u48 48),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2338,Z5769,Z2338,Z2338⟩,⟨Z3096,(R Z6898 u74 74),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,Z7032,(R u1 Z44 1)⟩,⟨Z984,(R Z4374 u90 90),(R (R (R Z7550 u24 24) u88 88) u104 104),Z984⟩,⟨Z1812,(R Z5254 u48 48),Z1812,Z1812⟩,⟨(R u113 Z2577 113),(R Z6147 u74 74),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3591,(R Z7151 u74 74),(R u15 Z320 15)⟩,⟨Z1127,Z4577,Z7702,Z1127⟩,⟨(R u38 Z1943 38),(R Z5450 u48 48),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2744 113),(R Z6679 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z3827,Z7249,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1390,(R Z4818 u90 90),(R (R Z7824 u104 104) u108 108),Z1390⟩,⟨Z2153,Z5610,Z2153,Z2153⟩,⟨(R u113 Z2953 113),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z755 79),Z4140,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u79 Z755 79)⟩,⟨Z1528,(R Z5102 u90 90),Z1528,Z1528⟩,⟨(R u62 (R u38 Z2368 38) 62),Z5820,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨(R u63 (R u62 Z3126 62) 63),Z6916,(R u63 (R u62 Z3126 62) 63),(R u63 (R u62 Z3126 62) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3413,(R Z7080 u74 74),(R u65 Z129 65)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4413 u90 90),(R (R Z7566 u24 24) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z1829,Z5295,Z1829,Z1829⟩,⟨Z2647,(R Z6331 u108 108),Z2647,Z2647⟩⟩,⟨⟨(R Z377 u24 24),Z3639,(R Z7172 u74 74),(R Z377 u24 24)⟩,⟨Z1248,(R Z4660 u48 48),Z7729,Z1248⟩,⟨Z2029,(R Z5504 u48 48),Z2029,Z2029⟩,⟨(R (R Z2803 u102 102) u126 126),(R (R Z6732 u68 68) u74 74),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z658 79),Z3861,(R (R Z7273 u104 104) u108 108),(R u79 Z658 79)⟩,⟨(R u76 Z1428 76),(R Z4855 u48 48),(R Z7847 u108 108),(R u76 Z1428 76)⟩,⟨Z2191,Z5665,Z2191,Z2191⟩,⟨Z3005,(R Z6836 u68 68),Z3005,Z3005⟩⟩,⟨⟨Z811,Z4182,(R (R Z7497 u24 24) u88 88),Z811⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5141,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5843 u48 48),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u62 Z3199 62),(R (R Z6953 u24 24) u88 88),(R u62 Z3199 62),(R u62 Z3199 62)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3495,(R Z7101 u74 74),(R u65 Z226 65)⟩,⟨Z1070,Z4472,(R Z7614 u104 104),Z1070⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z5337 u90 90),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2679,Z6435,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z447 65),Z3699,(R (R Z7204 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1296,(R Z4714 u48 48),(R Z7752 u104 104),Z1296⟩,⟨Z2108,(R Z5532 u90 90),Z2108,Z2108⟩,⟨(R u127 Z2847 127),(R Z6749 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z711,Z3884,Z7305,Z711⟩,⟨Z1479,Z4887,Z1479,Z1479⟩,⟨Z2256,Z5730,Z2256,Z2256⟩,⟨(R u127 Z3051 127),(R (R Z6867 u68 68) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z889,Z4254,(R (R Z7516 u24 24) u88 88),Z889⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5183 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),Z5911,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3248 127),Z6983,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3253 127),Z6991,(R u1 Z8 1)⟩,⟨(R Z914 u90 90),Z4266,(R (R Z7521 u24 24) u88 88),(R Z914 u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5198,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z5959 u68 68) u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3506,(R Z7108 u74 74),(R u65 Z238 65)⟩,⟨Z1081,(R Z4498 u48 48),Z7631,Z1081⟩,⟨Z1897,Z5363,Z1897,Z1897⟩,⟨Z2685,Z6483,Z2685,Z2685⟩⟩,⟨⟨Z465,Z3716,(R (R Z7209 u24 24) u88 88),Z465⟩,⟨Z1302,(R Z4754 u90 90),(R Z7760 u108 108),Z1302⟩,⟨Z2115,(R Z5544 u90 90),Z2115,Z2115⟩,⟨Z2859,(R Z6754 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R Z719 u74 74),Z3934,(R (R Z7311 u24 24) u88 88),(R Z719 u74 74)⟩,⟨Z1490,(R Z4894 u48 48),Z1490,Z1490⟩,⟨(R (R Z2268 u12 12) u48 48),Z5738,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨(R u127 Z3063 127),(R (R Z6875 u68 68) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3296 127),Z7014,(R u65 Z31 65)⟩,⟨Z965,Z4328,(R (R Z7538 u24 24) u88 88),Z965⟩,⟨Z1785,(R Z5229 u90 90),Z1785,Z1785⟩,⟨(R u49 Z2550 49),Z6071,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z294,Z3559,(R Z7133 u74 74),Z294⟩,⟨Z1110,Z4543,Z7688,Z1110⟩,⟨(R u38 Z1932 38),(R Z5413 u48 48),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2705 49),(R Z6583 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3769,(R Z7231 u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1364,Z4789,Z7794,Z1364⟩,⟨Z2142,(R (R Z5577 u48 48) u90 90),Z2142,Z2142⟩,⟨(R u49 Z2914 49),(R (R Z6788 u68 68) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4036 u48 48),Z7350,(R u79 Z744 79)⟩,⟨(R u62 Z1510 62),Z5077,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2345,(R Z5775 u48 48),Z2345,Z2345⟩,⟨Z3108,Z6904,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3345,(R Z7043 u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R Z995 u24 24),(R Z4392 u90 90),(R (R Z7555 u24 24) u88 88),(R Z995 u24 24)⟩,⟨Z1818,Z5265,Z1818,Z1818⟩,⟨(R u49 Z2609 49),(R (R Z6177 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3613,(R (R Z7158 u74 74) u108 108),(R u79 Z341 79)⟩,⟨(R Z1154 u24 24),Z4624,Z7711,(R Z1154 u24 24)⟩,⟨Z1978,Z5466,Z1978,Z1978⟩,⟨(R u38 Z2756 38),(R (R Z6713 u68 68) u74 74),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u15 Z621 15),Z3837,Z7254,(R u15 Z621 15)⟩,⟨Z1396,(R Z4823 u90 90),(R Z7833 u108 108),Z1396⟩,⟨Z2167,Z5636,Z2167,Z2167⟩,⟨Z2965,(R (R (R Z6805 u24 24) u68 68) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z766 15),Z4152,(R (R Z7410 u24 24) u88 88),(R u15 Z766 15)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5108 u90 90),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R (R Z2395 u102 102) u126 126),Z5826,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3162 127),(R Z6939 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3452,(R (R (R Z7086 u24 24) u74 74) u88 88),(R Z163 u12 12)⟩,⟨Z1046,Z4426,Z7572,Z1046⟩,⟨Z1834,(R Z5307 u48 48),Z1834,Z1834⟩,⟨Z2660,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2660,Z2660⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3647,Z7180,(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1274,(R Z4680 u48 48),Z7738,Z1274⟩,⟨Z2040,(R Z5515 u90 90),Z2040,Z2040⟩,⟨(R u63 Z2811 63),(R (R Z6737 u68 68) u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z689,Z3868,Z7281,Z689⟩,⟨(R u76 Z1439 76),(R Z4864 u48 48),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2230,(R Z5694 u48 48),Z2230,Z2230⟩,⟨(R (R Z3016 u90 90) u126 126),(R (R Z6843 u68 68) u108 108),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4204,(R (R Z7502 u24 24) u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1630 u24 24),(R Z5153 u48 48),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2503 u108 108),(R Z5853 u48 48),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3232 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3259 127),Z6995,(R u65 Z19 65)⟩,⟨Z924,Z4288,(R (R Z7525 u24 24) u88 88),Z924⟩,⟨Z1736,(R Z5204 u48 48),Z1736,Z1736⟩,⟨(R u113 Z2538 113),(R Z5991 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z249,Z3517,(R Z7117 u74 74),Z249⟩,⟨Z1085,Z4508,Z7637,Z1085⟩,⟨(R Z1918 u102 102),Z5371,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2690,(R Z6515 u108 108),Z2690,Z2690⟩⟩,⟨⟨(R Z481 u12 12),Z3725,(R (R Z7213 u24 24) u88 88),(R Z481 u12 12)⟩,⟨Z1306,Z4761,Z7765,Z1306⟩,⟨Z2128,(R Z5549 u90 90),Z2128,Z2128⟩,⟨(R Z2882 u24 24),(R (R Z6759 u68 68) u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z726 15),Z3986,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u15 Z726 15)⟩,⟨Z1496,(R Z4899 u48 48),Z1496,Z1496⟩,⟨Z2316,(R Z5747 u48 48),Z2316,Z2316⟩,⟨Z3086,(R Z6882 u68 68),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3300 127),(R Z7021 u104 104),(R u1 Z36 1)⟩,⟨Z970,Z4348,(R (R Z7543 u24 24) u88 88),Z970⟩,⟨Z1789,(R Z5233 u90 90),Z1789,Z1789⟩,⟨(R u113 Z2570 113),Z6091,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3566,(R Z7137 u74 74),(R Z298 u102 102)⟩,⟨Z1120,Z4561,(R Z7692 u108 108),Z1120⟩,⟨(R u38 Z1936 38),(R Z5424 u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u113 Z2727 113),Z6619,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3793,Z7239,(R u79 Z555 79)⟩,⟨Z1371,Z4802,(R Z7801 u104 104),Z1371⟩,⟨Z2146,(R (R Z5582 u48 48) u90 90),Z2146,Z2146⟩,⟨(R u49 Z2932 49),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z748 79),Z4124,(R (R Z7378 u104 104) u108 108),(R u79 Z748 79)⟩,⟨Z1514,Z5082,Z1514,Z1514⟩,⟨(R u62 Z2354 62),Z5781,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R Z3118 u108 108),Z6908,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3359,(R (R Z7048 u74 74) u108 108),(R u1 Z91 1)⟩,⟨Z1005,(R Z4400 u90 90),(R (R (R Z7559 u24 24) u88 88) u108 108),Z1005⟩,⟨Z1822,Z5272,Z1822,Z1822⟩,⟨(R u113 Z2623 113),Z6211,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z349,Z3617,(R (R Z7164 u74 74) u108 108),Z349⟩,⟨(R Z1176 u88 88),(R Z4636 u48 48),(R Z7716 u104 104),(R Z1176 u88 88)⟩,⟨Z2016,Z5491,Z2016,Z2016⟩,⟨(R u38 Z2769 38),(R Z6722 u68 68),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u15 Z634 15),Z3847,(R Z7260 u108 108),(R u15 Z634 15)⟩,⟨Z1405,Z4836,Z7839,Z1405⟩,⟨(R Z2183 u108 108),(R Z5648 u48 48),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u62 Z2978 62),(R (R Z6822 u68 68) u104 104),(R u62 Z2978 62),(R u62 Z2978 62)⟩⟩,⟨⟨(R u79 Z788 79),Z4170,Z7488,(R u79 Z788 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5113 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z5832 u48 48),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u127 Z3166 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3460,(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),(R Z167 u12 12)⟩,⟨Z1052,Z4452,Z7586,Z1052⟩,⟨Z1838,(R Z5327 u90 90),Z1838,Z1838⟩,⟨Z2667,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2667,Z2667⟩⟩,⟨⟨Z406,Z3677,Z7187,Z406⟩,⟨(R Z1285 u90 90),Z4688,Z7742,(R Z1285 u90 90)⟩,⟨Z2049,(R Z5521 u90 90),Z2049,Z2049⟩,⟨(R u63 Z2824 63),(R (R (R Z6741 u68 68) u74 74) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z694,Z3876,(R Z7286 u108 108),Z694⟩,⟨Z1452,Z4877,Z1452,Z1452⟩,⟨(R Z2237 u108 108),Z5712,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z6851 u68 68) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z864,Z4216,(R (R Z7509 u24 24) u88 88),Z864⟩,⟨(R Z1653 u88 88),(R Z5168 u48 48),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2511 49),(R Z5858 u48 48),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3237 63),Z6965,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3264,Z7000,(R u65 Z23 65)⟩,⟨Z936,(R Z4300 u48 48),(R (R Z7529 u24 24) u88 88),Z936⟩,⟨Z1758,Z5212,Z1758,Z1758⟩,⟨(R u49 Z2542 49),(R Z6015 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3525,(R Z7122 u74 74),(R u38 Z262 38)⟩,⟨Z1095,Z4528,Z7652,Z1095⟩,⟨Z1923,Z5380,Z1923,Z1923⟩,⟨Z2694,Z6539,Z2694,Z2694⟩⟩,⟨⟨(R Z485 u12 12),Z3735,Z7221,(R Z485 u12 12)⟩,⟨Z1311,(R Z4770 u90 90),Z7775,Z1311⟩,⟨Z2134,(R Z5564 u90 90),Z2134,Z2134⟩,⟨Z2886,(R Z6767 u68 68),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z731 15),Z4002,(R (R Z7319 u24 24) u88 88),(R u15 Z731 15)⟩,⟨Z1501,Z5062,Z1501,Z1501⟩,⟨Z2327,(R Z5764 u48 48),Z2327,Z2327⟩,⟨Z3093,(R Z6892 u74 74),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3319,(R Z7029 u108 108),(R u1 Z40 1)⟩,⟨Z978,Z4362,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),Z978⟩,⟨Z1799,Z5244,Z1799,Z1799⟩,⟨(R u113 Z2574 113),(R Z6131 u74 74),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3577,(R (R Z7147 u74 74) u108 108),(R u15 Z308 15)⟩,⟨(R Z1124 u88 88),Z4572,Z7696,(R Z1124 u88 88)⟩,⟨(R u38 Z1940 38),Z5436,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2738 113),Z6663,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108),Z3800,Z7245,(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108)⟩,⟨Z1382,(R Z4814 u90 90),Z7813,Z1382⟩,⟨Z2150,(R Z5604 u48 48),Z2150,Z2150⟩,⟨(R u113 Z2946 113),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4134 u90 90),(R (R Z7401 u24 24) u88 88),(R u79 Z752 79)⟩,⟨(R u62 Z1518 62),Z5086,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z5817,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨(R Z3123 u108 108),(R Z6912 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,(R (R (R Z7054 u24 24) u74 74) u88 88),(R u65 Z126 65)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z4408 u48 48) u90 90),(R (R Z7563 u24 24) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z1826,Z5287,Z1826,Z1826⟩,⟨(R u113 Z2634 113),(R (R Z6239 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z366,Z3632,(R Z7169 u74 74),Z366⟩,⟨Z1181,Z4654,(R Z7726 u108 108),Z1181⟩,⟨(R Z2025 u104 104),(R Z5499 u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6729 u68 68),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z648 79),Z3858,(R Z7267 u108 108),(R u79 Z648 79)⟩,⟨Z1425,Z4847,(R Z7844 u108 108),Z1425⟩,⟨(R Z2187 u74 74),Z5658,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u62 Z2984 62),(R (R Z6832 u68 68) u104 104),(R u62 Z2984 62),(R u62 Z2984 62)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4176 u48 48),(R (R Z7492 u24 24) u88 88),(R u79 Z792 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5134 u48 48),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5839 u48 48),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u62 Z3196 62),(R (R Z6950 u24 24) u88 88),(R u62 Z3196 62),(R u62 Z3196 62)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3488,(R (R (R Z7094 u24 24) u74 74) u88 88),(R u1 Z213 1)⟩,⟨Z1059,Z4462,Z7597,Z1059⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5333 u90 90),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2672,(R (R Z6399 u24 24) u88 88),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z424 1),Z3686,Z7198,(R u1 Z424 1)⟩,⟨Z1293,Z4704,(R (R Z7749 u104 104) u108 108),Z1293⟩,⟨Z2104,(R (R Z5528 u48 48) u90 90),Z2104,Z2104⟩,⟨(R u127 Z2840 127),(R (R Z6746 u68 68) u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z705,Z3880,Z7292,Z705⟩,⟨Z1470,Z4884,Z1470,Z1470⟩,⟨Z2244,Z5725,Z2244,Z2244⟩,⟨(R u127 Z3045 127),(R (R (R Z6864 u68 68) u104 104) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z886,(R Z4238 u48 48),(R (R Z7513 u24 24) u88 88),Z886⟩,⟨(R Z1657 u88 88),Z5175,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2526 113),Z5866,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3242 63),Z6976,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3269 63),Z7008,(R u65 Z27 65)⟩,⟨Z950,(R Z4314 u90 90),(R (R (R Z7534 u24 24) u88 88) u108 108),Z950⟩,⟨Z1762,(R Z5223 u90 90),Z1762,Z1762⟩,⟨(R u49 Z2546 49),Z6035,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z281,Z3538,(R Z7128 u74 74),Z281⟩,⟨(R Z1102 u24 24),(R Z4538 u48 48),(R Z7670 u104 104),(R Z1102 u24 24)⟩,⟨(R u38 Z1928 38),(R Z5404 u48 48),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2698,Z6559,Z2698,Z2698⟩⟩,⟨⟨(R u15 Z530 15),Z3756,Z7226,(R u15 Z530 15)⟩,⟨Z1356,(R Z4780 u48 48),(R Z7782 u108 108),Z1356⟩,⟨Z2138,(R Z5570 u90 90),Z2138,Z2138⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R Z6779 u24 24) u68 68) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z737 15),Z4024,Z7332,(R u15 Z737 15)⟩,⟨Z1505,Z5070,Z1505,Z1505⟩,⟨Z2339,(R Z5770 u48 48),Z2339,Z2339⟩,⟨Z3097,(R Z6900 u74 74),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,Z7035,(R u1 Z45 1)⟩,⟨Z985,(R Z4376 u90 90),(R (R (R Z7551 u24 24) u88 88) u104 104),Z985⟩,⟨Z1813,Z5255,Z1813,Z1813⟩,⟨Z2593,(R (R Z6151 u74 74) u108 108),Z2593,Z2593⟩⟩,⟨⟨(R u79 Z331 79),Z3593,(R (R (R Z7153 u74 74) u104 104) u108 108),(R u79 Z331 79)⟩,⟨(R Z1128 u88 88),Z4579,(R Z7705 u104 104),(R Z1128 u88 88)⟩,⟨(R u38 Z1944 38),Z5451,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2745 113),(R Z6683 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108),Z3829,(R Z7250 u104 104),(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108)⟩,⟨Z1392,(R Z4819 u90 90),(R (R Z7825 u104 104) u108 108),Z1392⟩,⟨Z2154,(R Z5613 u48 48),Z2154,Z2154⟩,⟨(R u113 Z2955 113),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z757 79),Z4146,(R (R (R Z7406 u24 24) u88 88) u108 108),(R u79 Z757 79)⟩,⟨Z1529,(R Z5103 u90 90),Z1529,Z1529⟩,⟨Z2375,Z5821,Z2375,Z2375⟩,⟨(R u63 (R u62 Z3127 62) 63),(R (R Z6918 u24 24) u88 88),(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3417,(R (R (R Z7082 u24 24) u74 74) u88 88),(R u65 Z130 65)⟩,⟨Z1023,(R Z4414 u90 90),Z7567,Z1023⟩,⟨Z1830,(R Z5299 u48 48),Z1830,Z1830⟩,⟨Z2654,(R (R Z6358 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R Z378 u24 24),Z3641,Z7173,(R Z378 u24 24)⟩,⟨Z1256,Z4664,Z7732,Z1256⟩,⟨(R u38 Z2031 38),Z5506,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R Z6733 u68 68) u74 74),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z659 79),Z3862,(R Z7274 u104 104),(R u79 Z659 79)⟩,⟨Z1429,Z4857,(R Z7848 u108 108),Z1429⟩,⟨Z2212,(R Z5668 u48 48),Z2212,Z2212⟩,⟨(R Z3012 u126 126),(R Z6837 u68 68),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4190,(R (R Z7498 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1606,(R Z5144 u48 48),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5844,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u62 Z3200 62),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u62 Z3200 62),(R u62 Z3200 62)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3496,(R (R Z7102 u74 74) u108 108),(R u65 Z227 65)⟩,⟨Z1072,Z4484,(R Z7617 u104 104),Z1072⟩,⟨Z1871,(R Z5338 u90 90),Z1871,Z1871⟩,⟨Z2680,Z6439,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z449 65),Z3703,(R (R Z7205 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1297,(R Z4716 u48 48),(R Z7754 u108 108),Z1297⟩,⟨Z2109,(R Z5535 u90 90),Z2109,Z2109⟩,⟨(R u127 Z2849 127),(R (R (R Z6750 u24 24) u68 68) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z712,Z3885,(R (R Z7307 u24 24) u88 88),Z712⟩,⟨Z1480,Z4889,Z1480,Z1480⟩,⟨(R Z2263 u48 48),Z5732,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3056 127),(R (R Z6868 u68 68) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z902,(R Z4258 u90 90),(R (R (R Z7517 u24 24) u88 88) u108 108),Z902⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5193,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z5915,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3249 127),(R Z6985 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36198 ok36198)
