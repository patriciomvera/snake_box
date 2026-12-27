import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s15638 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864791189650931766) (lf 155653) (lf 155653)) (node (lf 66524279136281) (lf 7453367404769078444074) (lf 66524279136281) (lf 66524279136281)) (lf 16846266603) (lf 3219847)) (node (node (lf 10134659219) (lf 105015709335608) (lf 10134659219) (lf 10134659219)) (node (lf 12953526433) (lf 1099008059235991656) (lf 12953526433) (lf 12953526433)) (lf 1135043461982863588) (lf 100059182366744)) (node (node (lf 270359) (lf 891787497708158984) (lf 270359) (lf 270359)) (lf 133605361377491) (lf 9445872513900345131228) (lf 7084360458003596869660)) (node (node (lf 59927477723149) (lf 120953259130892) (lf 59927477723149) (lf 59927477723149)) (lf 138003542139083) (lf 3260715) (lf 138554572242984))) (node (node (node (lf 10000343173) (lf 963875879145603136) (lf 10000343173) (lf 10000343173)) (node (lf 1116998273120780468) (lf 990893079265771576) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 139104127639757) (lf 85771571003420)) (node (node (lf 85771907383428) (lf 122610042863704) (lf 85771907383428) (lf 85771907383428)) (lf 127008023109831) (lf 2039929) (lf 1116991671687872536)) (node (node (lf 1318945) (lf 8707754990291166740488) (lf 1318945) (lf 1318945)) (lf 64327403610181) (lf 2056431) (lf 981896879422521372)) (node (node (lf 92487031301390908245950482) (lf 828743702276407316) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 121510733389981) (lf 3408193) (lf 102260219002924))) (node (node (node (lf 13356032135) (lf 882810539452432392) (lf 13356032135) (lf 13356032135)) (node (lf 35738222026797) (lf 1098993765584617532) (lf 35738222026797) (lf 35738222026797)) (lf 16040911055) (lf 113261778436148)) (node (node (lf 48932092846089) (lf 1062924286097981448) (lf 48932092846089) (lf 48932092846089)) (lf 565257) (lf 1153058410315284664) (lf 13826097176)) (node (node (lf 1867908) (lf 945837291111350284) (lf 1867908) (lf 1867908)) (lf 9076798002144061571222) (lf 17249050865) (lf 136347495268392)) (node (node (lf 64325255864341) (lf 909808495569223700) (lf 64325255864341) (lf 64325255864341)) (lf 1876163) (lf 3408215) (lf 138552156323884))) (node (node (node (lf 9887652997285959254020) (lf 122605479460884) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 68723570810925) (lf 972885278631592004) (lf 68723570810925) (lf 68723570810925)) (lf 16846315699) (lf 113260166873112)) (node (node (lf 14698111115) (lf 8707610875103090622472) (lf 14698111115) (lf 14698111115)) (lf 8634058124478159274122) (lf 16846119099) (lf 837755296490520604)) (node (node (lf 57727112241161) (lf 101162049536012) (lf 57727112241161) (lf 57727112241161)) (lf 5973385241) (lf 3326229) (lf 1116992771199516712)) (node (node (lf 135801968418983) (lf 7969822193439333613606) (lf 135801968418983) (lf 135801968418983)) (lf 7047274567) (lf 3244397) (lf 131953072963630)))) (node (node (node (node (lf 1138821) (lf 1117004869988712502) (lf 1138821) (lf 1138821)) (node (lf 31339638497305) (lf 882798992432857130) (lf 31339638497305) (lf 31339638497305)) (lf 16040943787) (lf 3359103)) (node (node (lf 14161207443) (lf 1004411581708681284) (lf 14161207443) (lf 14161207443)) (lf 581699) (lf 8121147447) (lf 13824786456)) (node (node (lf 1319063) (lf 1062924286098374664) (lf 1319063) (lf 1319063)) (lf 1089990970752647314) (lf 1139548161054703836) (lf 9297969746852769595420)) (node (node (lf 16040452267) (lf 7748380189865518874644) (lf 16040452267) (lf 16040452267)) (lf 9224371956933029609626) (lf 3309875) (lf 113261777682476))) (node (node (node (lf 13221666949) (lf 16107815116) (lf 13221666949) (lf 13221666949)) (node (lf 33539064487979) (lf 7969876246530466807864) (lf 33539064487979) (lf 33539064487979)) (lf 139104127590605) (lf 13825605672)) (node (node (lf 3691192343) (lf 134155384815720) (lf 3691192343) (lf 3691192343)) (lf 1035945575395639430) (lf 66528306077753) (lf 963870381587218456)) (node (node (lf 4362346521) (lf 9002956938666584981512) (lf 4362346521) (lf 4362346521)) (lf 51132995510293) (lf 2023647) (lf 963856087936303132)) (node (node (lf 133603213615283) (lf 81370840268820) (lf 133603213615283) (lf 133603213615283)) (lf 138553297944732) (lf 3547567) (lf 112163071459372))) (node (node (node (lf 9195012228) (lf 105014500835340) (lf 9195012228) (lf 9195012228)) (node (lf 33539064504349) (lf 1099008059235991612) (lf 33539064504349) (lf 33539064504349)) (lf 17248952557) (lf 131954281414720)) (node (node (lf 84628054252200188107210760) (lf 6789068426640514777096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 860249) (lf 1153058410180837560) (lf 117661569302552)) (node (node (lf 30239724216359) (lf 828753594659684364) (lf 30239724216359) (lf 30239724216359)) (lf 5973401685) (lf 17248952513) (lf 131953072652328)) (node (node (lf 12148170901) (lf 9002956945263654748180) (lf 12148170901) (lf 12148170901)) (lf 1089999768121016514) (lf 3490139) (lf 138552290541612))) (node (node (node (lf 11745239183) (lf 105014501015590) (lf 11745239183) (lf 11745239183)) (node (lf 532543) (lf 9003002007648207601732) (lf 532543) (lf 532543)) (lf 66528305913909) (lf 2953117720)) (node (node (lf 51129237020685) (lf 7305676339897124077576) (lf 51129237020685) (lf 51129237020685)) (lf 130306960629957) (lf 70926889558125) (lf 837755296490553372)) (node (node (lf 32438747504683) (lf 891820483057057804) (lf 32438747504683) (lf 32438747504683)) (lf 8120901657) (lf 3522841) (lf 113262583087144)) (node (node (lf 9076653869361651826838) (lf 7453367402570055188518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16040911015) (lf 3285391) (lf 9297996781644673400884)))) (node (node (node (node (lf 1204359) (lf 9150449853951027707962) (lf 1204359) (lf 1204359)) (node (lf 66524816023593) (lf 1062942977796407338) (lf 66524816023593) (lf 66524816023593)) (lf 1941613) (lf 4496654376)) (node (node (lf 29139004497941) (lf 107764958167108) (lf 29139004497941) (lf 29139004497941)) (lf 1630403) (lf 16712130791) (lf 16106487832)) (node (node (lf 1269911) (lf 7748515291257270468616) (lf 1269911) (lf 1269911)) (lf 48933972369429) (lf 1007735) (lf 1080966175619760156)) (node (node (lf 16174817455) (lf 7231925398996240449556) (lf 16174817455) (lf 16174817455)) (lf 8389369947) (lf 3359035) (lf 1135006070465789996))) (node (node (node (lf 9597689991) (lf 16107814996) (lf 9597689991) (lf 9597689991)) (node (lf 94905178124558541550600218) (lf 1062950674377801784) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1135037413930598604) (lf 138548129792040)) (node (node (lf 14429642899) (lf 74770817318920) (lf 14429642899) (lf 14429642899)) (lf 4765294601) (lf 113643749955257345633878072) (lf 102260219002904)) (node (node (lf 12953329821) (lf 1062924286098735112) (lf 12953329821) (lf 12953329821)) (lf 102762974726248130400632852) (lf 9445859000902036996286) (lf 98959536521256)) (node (node (lf 1089973376486105234) (lf 7453367392674450538516) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 1827023) (lf 3293509) (lf 981890277923356716))) (node (node (node (lf 1006739467) (lf 118760074313740) (lf 1006739467) (lf 1006739467)) (node (lf 68723570860061) (lf 9002902928456405270596) (lf 68723570860061) (lf 68723570860061)) (lf 7852679219) (lf 16107815056)) (node (node (lf 6107144219) (lf 7748299118475156291592) (lf 6107144219) (lf 6107144219)) (lf 1663051) (lf 8255135803) (lf 119852807913496)) (node (node (lf 100617059360903) (lf 91266444738572) (lf 100617059360903) (lf 100617059360903)) (lf 8120901719) (lf 3350935) (lf 131953475354664)) (node (node (lf 16443187381) (lf 990873288862040084) (lf 16443187381) (lf 16443187381)) (lf 7852630117) (lf 3440993) (lf 131955757334572))) (node (node (node (lf 13892968591) (lf 1098983323579875366) (lf 13892968591) (lf 13892968591)) (node (lf 1564859) (lf 972886378143219782) (lf 1564859) (lf 1564859)) (lf 112434676543674628493180980) (lf 13690535960)) (node (node (lf 85837127663781805736280076) (lf 801715507442368520) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 129757137707204) (lf 68726792364093) (lf 85767544471580)) (node (node (lf 102266259726474) (lf 990899676335603724) (lf 102266259726474) (lf 102266259726474)) (lf 16644776150) (lf 3490077) (lf 1135012667535654952)) (node (node (lf 31339772813353) (lf 972868785957175334) (lf 31339772813353) (lf 31339772813353)) (lf 1108016365720617126) (lf 3309941) (lf 1117004869854494772)))) (node (node (node (node (lf 1409359877) (lf 113263389442112) (lf 1409359877) (lf 1409359877)) (node (lf 136901614297269) (lf 882803390479368242) (lf 136901614297269) (lf 136901614297269)) (lf 13429788191944845590572) (lf 9664364568)) (node (node (lf 83418980840614172431630340) (lf 972888583004946506) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 11953940565910645915652) (lf 16577880247) (lf 864790088797028376)) (node (node (lf 1237135) (lf 8707745983091911983112) (lf 1237135) (lf 1237135)) (lf 64327135158293) (lf 2105583) (lf 1080969474154692636)) (node (node (lf 16107700398) (lf 8117369114535909539860) (lf 16107700398) (lf 16107700398)) (lf 6241820701) (lf 3178813) (lf 1116992771199516716))) (node (node (node (lf 11208351879) (lf 131956025802836) (lf 11208351879) (lf 11208351879)) (node (lf 1126004372998078634) (lf 107759119401020) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16175194319) (lf 13825605676)) (node (node (lf 963870385950048390) (lf 945830694041518088) (lf 963870385950048390) (lf 963870385950048390)) (lf 7047159879) (lf 141303956283609) (lf 963875879145439256)) (node (node (lf 352291) (lf 801722100888010764) (lf 352291) (lf 352291)) (lf 135804250415303) (lf 1056889) (lf 13824786472)) (node (node (lf 64325255864371) (lf 882786897804951572) (lf 64325255864371) (lf 64325255864371)) (lf 106994141370981130044981282) (lf 3375445) (lf 13826097196))) (node (node (node (lf 11476885643) (lf 860278798225293332) (lf 11476885643) (lf 11476885643)) (node (lf 35738221912093) (lf 8117513256112264724548) (lf 35738221912093) (lf 35738221912093)) (lf 16443662515) (lf 138554572406908)) (node (node (lf 12550643867) (lf 9002677715489687502856) (lf 12550643867) (lf 12550643867)) (lf 129207314784459) (lf 16980598971) (lf 1117010363385823256)) (node (node (lf 126455515504774) (lf 882803388063301644) (lf 126455515504774) (lf 126455515504774)) (lf 729173) (lf 3326221) (lf 112162400288808)) (node (node (lf 31339772796967) (lf 6789167522324991524902) (lf 31339772796967) (lf 31339772796967)) (lf 15906676933) (lf 3162467) (lf 1135026961187029036))) (node (node (node (lf 1204243) (lf 972882534818578482) (lf 1204243) (lf 1204243)) (node (lf 11806492703664705601592) (lf 9002984000946279481426) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 139104933028069) (lf 16106455064)) (node (node (lf 990879889489084564) (lf 7969822176946659196936) (lf 990879889489084564) (lf 990879889489084564)) (lf 8781650092016033906830) (lf 139105067180253) (lf 1116978477548273692)) (node (node (lf 1053944579064422538) (lf 108858631045132) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 12765696388745191374874) (lf 3326247) (lf 16107814952)) (node (node (lf 35737953558553) (lf 828755796904312874) (lf 35737953558553) (lf 35737953558553)) (lf 8255283307) (lf 3449251) (lf 9150566944242804670516))))) (node (node (node (node (node (lf 155659) (lf 1080969475899523126) (lf 155659) (lf 155659)) (node (lf 35737953542185) (lf 7748515309948968140842) (lf 35737953542185) (lf 35737953542185)) (lf 15906726091) (lf 3391869)) (node (node (lf 10403094675) (lf 107764957872188) (lf 10403094675) (lf 10403094675)) (lf 17248559289) (lf 1117027414004498612) (lf 102258474057752)) (node (node (lf 221207) (lf 972852292208787464) (lf 221207) (lf 221207)) (lf 1089990970954113218) (lf 1153060609606975724) (lf 810733700471226396)) (node (node (lf 1433647) (lf 129749620686860) (lf 1433647) (lf 1433647)) (lf 121510733373595) (lf 3309867) (lf 864786790262095916))) (node (node (node (lf 1122437) (lf 131954280923200) (lf 1122437) (lf 1122437)) (node (lf 136352328261814) (lf 101162049568824) (lf 136352328261814) (lf 136352328261814)) (lf 139104396091621) (lf 131951865495580)) (node (node (lf 98966516703378) (lf 1062968272133914712) (lf 98966516703378) (lf 98966516703378)) (lf 1035945575865442498) (lf 66528440393833) (lf 864791188308672536)) (node (node (lf 2214830105) (lf 9002902895471056437256) (lf 2214830105) (lf 2214830105)) (lf 48933972254741) (lf 2056415) (lf 1135019266753396764)) (node (node (lf 92487031319405306755432466) (lf 8707691946493453205524) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 139103053766813) (lf 3440961) (lf 131953878057004))) (node (node (node (lf 1122313) (lf 1004410478170505224) (lf 1122313) (lf 1122313)) (node (lf 35738222026781) (lf 118754235842620) (lf 35738222026781) (lf 35738222026781)) (lf 16040911023) (lf 131953476108340)) (node (node (lf 84628054144109948558278664) (lf 1098953083653816328) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 7047159877) (lf 9445854497302812229816) (lf 13690896408)) (node (node (lf 15302295684) (lf 972858889278226444) (lf 15302295684) (lf 15302295684)) (lf 9076798002144061472918) (lf 17249050817) (lf 138546786959400)) (node (node (lf 64325524299797) (lf 7969939277134040809492) (lf 64325524299797) (lf 64325524299797)) (lf 1925351) (lf 3424599) (lf 13825114156))) (node (node (node (lf 1206988891270258692) (lf 860280998456541222) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 68723570810909) (lf 8707836088069808390212) (lf 68723570810909) (lf 68723570810909)) (lf 16309182643) (lf 85767544340504)) (node (node (lf 14698373275) (lf 6789167505832317108232) (lf 14698373275) (lf 14698373275)) (lf 121509793849541) (lf 9298289549712696230074) (lf 131951864643612)) (node (node (lf 57728185999369) (lf 1062950674377408524) (lf 57728185999369) (lf 57728185999369)) (lf 66526426865689) (lf 3375385) (lf 1135007169977434152)) (node (node (lf 7010591510958326464662) (lf 8707691956389057855526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7047274535) (lf 3260781) (lf 7084369478396991160372)))) (node (node (node (node (lf 1204357) (lf 131955221250102) (lf 1204357) (lf 1204357)) (node (lf 66524279119913) (lf 8707746001783609655338) (lf 66524279119913) (lf 66524279119913)) (lf 16846250187) (lf 3383707)) (node (node (lf 14161240211) (lf 909834889686761540) (lf 14161240211) (lf 14161240211)) (lf 614467) (lf 7986798647) (lf 5637505048)) (node (node (lf 1319055) (lf 1098953083654209544) (lf 1319055) (lf 1319055)) (lf 51133264076883) (lf 1153060609204256988) (lf 6863008536317934354460)) (node (node (lf 16040452263) (lf 9002758786880050085908) (lf 16040452263) (lf 16040452263)) (lf 9224371956382669815962) (lf 3326259) (lf 98961684070444))) (node (node (node (lf 1613957) (lf 119860458373204) (lf 1613957) (lf 1613957)) (node (lf 32439015923739) (lf 882806689014251576) (lf 32439015923739) (lf 32439015923739)) (lf 1135039063399416036) (lf 9664364584)) (node (node (lf 5838675991) (lf 666607512983797768) (lf 5838675991) (lf 5838675991)) (lf 8486466157489704943750) (lf 113643749955258445950812216) (lf 131953609588760)) (node (node (lf 270361) (lf 972852293282758664) (lf 270361) (lf 270361)) (lf 64327672045589) (lf 2023615) (lf 131951865004060)) (node (node (lf 837769598330101906) (lf 1062930883168141332) (lf 837769598330101906) (lf 837769598330101906)) (lf 138553297830044) (lf 3178821) (lf 113262583087148))) (node (node (node (lf 9664798854) (lf 105015708942348) (lf 9664798854) (lf 9664798854)) (node (lf 68723570860085) (lf 7969885260326791331908) (lf 68723570860085) (lf 68723570860085)) (lf 140753663541484) (lf 13826097296)) (node (node (lf 84628054252200188107194376) (lf 666607515668217864) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 729097) (lf 2056315) (lf 119860592590872)) (node (node (lf 56628003266567) (lf 91263491948556) (lf 56628003266567) (lf 56628003266567)) (lf 66526426882133) (lf 3162371) (lf 819754091852234792)) (node (node (lf 16443154611) (lf 8117540251321749930004) (lf 16443154611) (lf 16443154611)) (lf 7315726437) (lf 3318163) (lf 117653516222508))) (node (node (node (lf 13892722831) (lf 882810541465698342) (lf 13892722831) (lf 13892722831)) (node (lf 516155) (lf 1062957271447568452) (lf 516155) (lf 516155)) (lf 68727329169461) (lf 98959536488472)) (node (node (lf 51131384569877) (lf 765686710423339016) (lf 51131384569877) (lf 51131384569877)) (lf 120960038027460) (lf 68727329366109) (lf 864776894657429532)) (node (node (lf 90068884478223274941366282) (lf 909834881834975244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8120901657) (lf 3375389) (lf 105558753935400)) (node (node (lf 9076653868811560468630) (lf 7748515307749944885286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16577781959) (lf 3178869) (lf 918839889179967540)))) (node (node (node (node (lf 1204363) (lf 9298023806540972556346) (lf 1204363) (lf 1204363)) (node (lf 66524816023577) (lf 882803388063383602) (lf 66524816023577) (lf 66524816023577)) (lf 1639378441399517284) (lf 9664004120)) (node (node (lf 46731190542357) (lf 122608700686404) (lf 46731190542357) (lf 46731190542357)) (lf 1663171) (lf 16712130775) (lf 136347495268376)) (node (node (lf 1269903) (lf 7969876220142187741192) (lf 1269903) (lf 1269903)) (lf 51132995624981) (lf 14093889000144529899582) (lf 9150422815860589019164)) (node (node (lf 16174669969) (lf 7305712375291212873748) (lf 16174669969) (lf 16174669969)) (lf 6241869853) (lf 3391803) (lf 837769590141796396))) (node (node (node (lf 10134560903) (lf 136353267253332) (lf 10134560903) (lf 10134560903)) (node (lf 138001260109979) (lf 891820483057057852) (lf 138001260109979) (lf 138001260109979)) (lf 1135039063399366860) (lf 100065222246444)) (node (node (lf 12282159239) (lf 882780298318807048) (lf 12282159239) (lf 12282159239)) (lf 729159) (lf 136905775554777) (lf 1135009369000722456)) (node (node (lf 12953329809) (lf 1098953083654569992) (lf 12953329809) (lf 12953329809)) (lf 12618104419557713788950) (lf 8658067577) (lf 100059182366760)) (node (node (lf 1089973376620322962) (lf 7748515297854340235284) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1585337443753328672) (lf 3342661) (lf 131954280759340))) (node (node (node (lf 2885787659) (lf 12818645004) (lf 2885787659) (lf 2885787659)) (node (lf 35738221977645) (lf 7969903274725300846660) (lf 35738221977645) (lf 35738221977645)) (lf 16577896691) (lf 138552290705532)) (node (node (lf 6107389979) (lf 8117233999950018412552) (lf 6107389979) (lf 6107389979)) (lf 1486246156182241290) (lf 16980599027) (lf 16106815512)) (node (node (lf 127005875364007) (lf 828755793682972684) (lf 127005875364007) (lf 127005875364007)) (lf 5973401625) (lf 3178765) (lf 1116991671687872552)) (node (node (lf 134702591025301) (lf 9003001981259928535060) (lf 134702591025301) (lf 134702591025301)) (lf 7315693637) (lf 3490145) (lf 1117010363385823276))) (node (node (node (lf 9731956873) (lf 882810541734133802) (lf 9731956873) (lf 9731956873)) (node (lf 1564855) (lf 1062958370959196230) (lf 1564855) (lf 1564855)) (lf 139104933028083) (lf 13824753688)) (node (node (lf 121506572230805) (lf 8707664918298619166728) (lf 121506572230805) (lf 121506572230805)) (lf 999912930287337614) (lf 114852675792889672658419804) (lf 963856087935975452)) (node (node (lf 128655344124075) (lf 107759119400972) (lf 128655344124075) (lf 128655344124075)) (lf 16644776150) (lf 3522845) (lf 13826097192)) (node (node (lf 31339772813337) (lf 1062940778773151782) (lf 31339772813337) (lf 31339772813337)) (lf 8121032745) (lf 3252619) (lf 1117005969366122548)))) (node (node (node (node (lf 1409392645) (lf 1117004870659801152) (lf 1409392645) (lf 1409392645)) (node (lf 136902151184567) (lf 8707746006181656166450) (lf 136902151184567) (lf 136902151184567)) (lf 1639378441399468076) (lf 117657408552984)) (node (node (lf 83418980840616371454885892) (lf 972892981051457618) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 125357547602052) (lf 16577781975) (lf 112162266054680)) (node (node (lf 1564823) (lf 9002893888271801679880) (lf 1564823) (lf 1564823)) (lf 51133264076869) (lf 2105567) (lf 9150449837458353291292)) (node (node (lf 16107552912) (lf 828743699323617300) (lf 16107552912) (lf 16107552912)) (lf 8389369885) (lf 3277117) (lf 1135007169977434156))) (node (node (node (lf 13355835527) (lf 136355548954708) (lf 13355835527) (lf 13355835527)) (node (lf 1126004372998078618) (lf 1062957271447273532) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16175194287) (lf 9664364588)) (node (node (lf 31337759285257) (lf 972852292208394248) (lf 31337759285257) (lf 31337759285257)) (lf 7047012361) (lf 136905641107641) (lf 131954280759320)) (node (node (lf 417827) (lf 828743699054886924) (lf 417827) (lf 417827)) (lf 119311441649815) (lf 8658034753) (lf 5637505064)) (node (node (lf 33538661834773) (lf 8707745989688981749780) (lf 33538661834773) (lf 33538661834773)) (lf 1892581) (lf 3490133) (lf 117661435084844))) (node (node (node (lf 13624500363) (lf 882786895388991508) (lf 13624500363) (lf 13624500363)) (node (lf 68723839311917) (lf 945863680867319876) (lf 68723839311917) (lf 68723839311917)) (lf 16577880275) (lf 85764859985944)) (node (node (lf 14698127515) (lf 6272640657369000624136) (lf 14698127515) (lf 14698127515)) (lf 120410282221707) (lf 16846315739) (lf 1135026961187029016)) (node (node (lf 126456052375686) (lf 101159096745996) (lf 126456052375686) (lf 126456052375686)) (lf 8120901717) (lf 3178773) (lf 113261911916584)) (node (node (lf 93696104730989123407855638) (lf 765703200144965670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1941733) (lf 3195235) (lf 136355548954668))) (node (node (node (lf 3422724115) (lf 882810542673657912) (lf 3422724115) (lf 3422724115)) (node (lf 96718788228421268288241696) (lf 1098993765584797778) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 139104933028021) (lf 136347495235608)) (node (node (lf 120957017759898) (lf 828737105206640648) (lf 120957017759898) (lf 120957017759898)) (lf 1728595) (lf 141304224719085) (lf 1134992876326191132)) (node (node (lf 33538124898317) (lf 1062958370958917644) (lf 33538124898317) (lf 33538124898317)) (lf 12765696388745191309338) (lf 3424553) (lf 117653516222504)) (node (node (lf 66524816023607) (lf 8707691958588081111082) (lf 66524816023607) (lf 66524816023607)) (lf 7315742795) (lf 3506553) (lf 1117024661063794740))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150449851752004452406) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737953542169) (lf 7969876238833885413418) (lf 35737953542169) (lf 35737953542169)) (lf 15906726059) (lf 3416479)) (node (node (lf 12013707411) (lf 118760074313788) (lf 12013707411) (lf 12013707411)) (lf 1153027620231119008) (lf 1135041812513980596) (lf 105557411594264)) (node (node (lf 10551816850932691550222) (lf 990866690986704904) (lf 10551816850932691550222) (lf 10551816850932691550222)) (lf 981902380672499858) (lf 1153060609606975708) (lf 1080962877084827676)) (node (node (lf 11745452199) (lf 6789149498030877360148) (lf 11745452199) (lf 11745452199)) (lf 120410684874907) (lf 3162419) (lf 837768490630152236))) (node (node (node (lf 13221568645) (lf 1117024661869101120) (lf 13221568645) (lf 13221568645)) (node (lf 136352328261812) (lf 1062950674377441336) (lf 136352328261812) (lf 136352328261812)) (lf 132507057823949) (lf 9664036904)) (node (node (lf 98966046916740) (lf 1098997069152944216) (lf 98966046916740) (lf 98966046916740)) (lf 963883583311200390) (lf 70926621122665) (lf 112162400288792)) (node (node (lf 4362346525) (lf 9002920909869565952008) (lf 4362346525) (lf 4362346525)) (lf 64327403610133) (lf 2056383) (lf 131955221037084)) (node (node (lf 102816619602099) (lf 882786895388966932) (lf 102816619602099) (lf 102816619602099)) (lf 139103053652125) (lf 3506497) (lf 1116994970222805036))) (node (node (node (lf 2751668233) (lf 972882532000006152) (lf 2751668233) (lf 2751668233)) (node (lf 68723839311931) (lf 1062970465587003452) (lf 68723839311931) (lf 68723839311931)) (lf 16040714415) (lf 1116991673299042356)) (node (node (lf 84628054252200188107210772) (lf 6272559592575707807752) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 5973254153) (lf 1121531563521802424) (lf 119860458373144)) (node (node (lf 15302295684) (lf 81370839941132) (lf 15302295684) (lf 15302295684)) (lf 9076798001593970114710) (lf 17249018097) (lf 837765192095219752)) (node (node (lf 12416622771) (lf 8117513229723985657876) (lf 12416622771) (lf 12416622771)) (lf 1990887) (lf 3359067) (lf 117661569302572))) (node (node (node (lf 9731956875) (lf 860285396503117862) (lf 9731956875) (lf 9731956875)) (node (lf 68723570745373) (lf 9002983993249698086980) (lf 68723570745373) (lf 68723570745373)) (lf 2007157) (lf 981870486713761816)) (node (node (lf 15944730714125) (lf 765686707470549000) (lf 15944730714125) (lf 15944730714125)) (lf 130305886871749) (lf 2072701) (lf 810733698323677212)) (node (node (lf 1333122668064743432) (lf 6979813388) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 991321) (lf 3424537) (lf 131953878057000)) (node (node (lf 9076653869361651925158) (lf 91266444918822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449927719) (lf 3309933) (lf 7084387492795500675124)))) (node (node (node (node (lf 1597573) (lf 918839889582620730) (lf 1597573) (lf 1597573)) (node (lf 66524279119897) (lf 891806191687614506) (lf 66524279119897) (lf 66524279119897)) (lf 16846250155) (lf 3408255)) (node (node (lf 14161436819) (lf 945863686705791044) (lf 14161436819) (lf 14161436819)) (lf 680003) (lf 7986667575) (lf 117653515894808)) (node (node (lf 1564833) (lf 7305793433487435923464) (lf 1564833) (lf 1564833)) (lf 48933972369477) (lf 1056891) (lf 7084387479601361141788)) (node (node (lf 8781505959233624260750) (lf 765693304540315668) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1810525) (lf 3359031) (lf 131953475354668))) (node (node (node (lf 1105927) (lf 16107798612) (lf 1105927) (lf 1105927)) (node (lf 67623924949035) (lf 891813888269008952) (lf 67623924949035) (lf 67623924949035)) (lf 1080994218402152652) (lf 16107307048)) (node (node (lf 5838921751) (lf 747672307484426248) (lf 5838921751) (lf 5838921751)) (lf 581701) (lf 113643491687329514818043960) (lf 1116992771199516696)) (node (node (lf 532513) (lf 8707836055084459556872) (lf 532513) (lf 532513)) (lf 64327135043605) (lf 1958111) (lf 1135039057962696732)) (node (node (lf 1089973376620331187) (lf 1098959680723976212) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 1827035) (lf 3227973) (lf 105558753935404))) (node (node (node (lf 9664798852) (lf 12818284556) (lf 9664798852) (lf 9664798852)) (node (lf 33539064438813) (lf 891820485338775620) (lf 33539064438813) (lf 33539064438813)) (lf 1990771) (lf 13691387988)) (node (node (lf 1269787) (lf 7231790284410349322248) (lf 1269787) (lf 1269787)) (lf 860169) (lf 8389615707) (lf 16107814936)) (node (node (lf 56628540137479) (lf 882796790993436684) (lf 56628540137479) (lf 56628540137479)) (lf 48934106603545) (lf 3195139) (lf 864790088797028392)) (node (node (lf 134702322573461) (lf 8707836061681529323540) (lf 134702322573461) (lf 134702322573461)) (lf 7852597349) (lf 3375457) (lf 16106815532))) (node (node (node (lf 11745222795) (lf 105014501376038) (lf 11745222795) (lf 11745222795)) (node (lf 516151) (lf 1098986069003403332) (lf 516151) (lf 516151)) (lf 112434676557187077582389300) (lf 100059182333976)) (node (node (lf 51131384569869) (lf 9002776794681489833992) (lf 51131384569869) (lf 51131384569869)) (lf 129756131049668) (lf 68727329366077) (lf 112160655376412)) (node (node (lf 90068884532266470469812234) (lf 945863679390810124) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1777878) (lf 3391773) (lf 131954280759336)) (node (node (lf 1515577) (lf 9002893904764476096550) (lf 1515577) (lf 1515577)) (lf 16577781927) (lf 3228021) (lf 9150449850652492824628)))) (node (node (node (node (lf 873778601320824964) (lf 1135019268766662714) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 66524279021593) (lf 1062947375842558002) (lf 66524279021593) (lf 66524279021593)) (lf 1639370194860933164) (lf 9664036888)) (node (node (lf 46732801155093) (lf 1062957277017636932) (lf 46732801155093) (lf 46732801155093)) (lf 1728707) (lf 16712130743) (lf 138546786959384)) (node (node (lf 1564827) (lf 8117450172732132589576) (lf 1564827) (lf 1564827)) (lf 64327135158341) (lf 2105595) (lf 9297996768450533867548)) (node (node (lf 16174817425) (lf 7748434233061047418900) (lf 16174817425) (lf 16174817425)) (lf 51133398294557) (lf 3440955) (lf 864791188308672556))) (node (node (node (lf 11208302727) (lf 131955758317654) (lf 11208302727) (lf 11208302727)) (node (lf 138001260044443) (lf 945863679390810172) (lf 138001260044443) (lf 138001260044443)) (lf 16175194347) (lf 102264245534764)) (node (node (lf 14429642887) (lf 891787497707765768) (lf 14429642887) (lf 14429642887)) (lf 860231) (lf 136905775554745) (lf 112163071459352)) (node (node (lf 105563922071696) (lf 747678904554258444) (lf 105563922071696) (lf 105563922071696)) (lf 12618104419557713690646) (lf 1056893) (lf 102258474057768)) (node (node (lf 1482805) (lf 7969876226739257507860) (lf 1482805) (lf 1482805)) (lf 876645) (lf 3162443) (lf 1116998268757737516))) (node (node (node (lf 5033271307) (lf 14966128652) (lf 5033271307) (lf 5033271307)) (node (lf 35738221977629) (lf 909834883848290372) (lf 35738221977629) (lf 35738221977629)) (lf 16846332147) (lf 16107307092)) (node (node (lf 10537361555) (lf 666607518621007880) (lf 10537361555) (lf 10537361555)) (lf 120410416455883) (lf 16980599019) (lf 136347495596056)) (node (node (lf 100067236438150) (lf 882798990016725004) (lf 100067236438150) (lf 100067236438150)) (lf 5973401625) (lf 3260685) (lf 837769590141796392)) (node (node (lf 16443154581) (lf 1062930883168501780) (lf 16443154581) (lf 16443154581)) (lf 7852564549) (lf 3514795) (lf 1135024762163740716))) (node (node (node (lf 10805715081) (lf 972882534281707562) (lf 10805715081) (lf 10805715081)) (node (lf 1564847) (lf 1098987168515031110) (lf 1564847) (lf 1564847)) (lf 136905641320629) (lf 5637472280)) (node (node (lf 121506840682645) (lf 828737102253850632) (lf 121506840682645) (lf 121506840682645)) (lf 1071978770998050958) (lf 114852675792889672658288700) (lf 981870486713892892)) (node (node (lf 128654538793098) (lf 1062957271447273484) (lf 128654538793098) (lf 128654538793098)) (lf 2031833) (lf 3490079) (lf 16107798568)) (node (node (lf 66524279136309) (lf 7231925411090868355114) (lf 66524279136309) (lf 66524279136309)) (lf 1925227) (lf 3375481) (lf 131953475616820)))) (node (node (node (node (lf 4630618117) (lf 1135019269169315904) (lf 4630618117) (lf 4630618117)) (node (lf 136902151184565) (lf 9002893911361545863218) (lf 136902151184565) (lf 136902151184565)) (lf 139104396091627) (lf 136349106503704)) (node (node (lf 99516339626131) (lf 122609640210514) (lf 99516339626131) (lf 99516339626131)) (lf 1026932878448541828) (lf 16577781943) (lf 98961684070424)) (node (node (lf 1564815) (lf 7969885227341442498568) (lf 1564815) (lf 1564815)) (lf 64327672078421) (lf 2105535) (lf 9298023790048298139676)) (node (node (lf 16107700368) (lf 7231952420594004721684) (lf 16107700368) (lf 16107700368)) (lf 68725718556701) (lf 3350935) (lf 864793387331960876))) (node (node (node (lf 11208417415) (lf 138554572243028) (lf 11208417415) (lf 11208417415)) (node (lf 1126004372998013082) (lf 1098986069003108412) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16040943823) (lf 16107307052)) (node (node (lf 48929945329673) (lf 990866690986311688) (lf 48929945329673) (lf 48929945329673)) (lf 729157) (lf 141303956054201) (lf 1116998268757737496)) (node (node (lf 1474692) (lf 81367887151116) (lf 1474692) (lf 1474692)) (lf 135804250415255) (lf 1056833) (lf 117653515894824)) (node (node (lf 64325524299827) (lf 9002893894868871446548) (lf 64325524299827) (lf 64325524299827)) (lf 1925349) (lf 3539285) (lf 16107798572))) (node (node (node (lf 909820593553129611) (lf 882810540257738772) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 68723839311901) (lf 9002956971651933814852) (lf 68723839311901) (lf 68723839311901)) (lf 16577880243) (lf 864776894657298456)) (node (node (lf 12550627475) (lf 747672308961034248) (lf 12550627475) (lf 12550627475)) (lf 8043708269824413548682) (lf 16846315707) (lf 136355548954648)) (node (node (lf 31338833174537) (lf 972878680487821324) (lf 31338833174537) (lf 31338833174537)) (lf 5973385241) (lf 3277077) (lf 100061195714600)) (node (node (lf 93696104730989123407757334) (lf 765703203097755686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 2007269) (lf 3342691) (lf 138554572242988))) (node (node (node (lf 5570207763) (lf 972882535221231672) (lf 5570207763) (lf 5570207763)) (node (lf 11806492703664705601568) (lf 9003002018643323879512) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 136905641205941) (lf 138546786926616)) (node (node (lf 120956816408724) (lf 8707691939896383438856) (lf 120956816408724) (lf 120956816408724)) (lf 50033618231379) (lf 141304224653533) (lf 6862972507520915324956)) (node (node (lf 59927477723179) (lf 1098993765584617484) (lf 59927477723179) (lf 59927477723179)) (lf 121510733439179) (lf 3162411) (lf 16106815528)) (node (node (lf 31339772715033) (lf 93465468174378) (lf 31339772715033) (lf 31339772715033)) (lf 7315742763) (lf 3539321) (lf 9298276004821570879540))))) (node (node (node (node (node (lf 1106053) (lf 9298023804341949300790) (lf 1106053) (lf 1106053)) (node (lf 66524816023605) (lf 8117450191423830261802) (lf 66524816023605) (lf 66524816023605)) (lf 16040943819) (lf 3539325)) (node (node (lf 14161191059) (lf 14966128700) (lf 14161191059) (lf 14161191059)) (lf 565315) (lf 8121147479) (lf 13690568728)) (node (node (lf 1319067) (lf 74773770502152) (lf 1319067) (lf 1319067)) (lf 1089988771729391762) (lf 1153060609606910172) (lf 9150395794262824747036)) (node (node (lf 11745452175) (lf 7231871355800711905300) (lf 11745452175) (lf 11745452175)) (lf 9224371956933029675162) (lf 3227955) (lf 864790088797028396))) (node (node (node (lf 1220741) (lf 1135039060378615872) (lf 1220741) (lf 1220741)) (node (lf 1531963) (lf 7305793459875714990136) (lf 1531963) (lf 1531963)) (lf 139104396091597) (lf 98965710602280)) (node (node (lf 98966516703364) (lf 122610311299164) (lf 98966516703364) (lf 98966516703364)) (lf 1035941177349128326) (lf 66528306077785) (lf 100061195714584)) (node (node (lf 270365) (lf 8117513223126915891208) (lf 270365) (lf 270365)) (lf 64327672045637) (lf 2023663) (lf 1135020366265024540)) (node (node (lf 133602945179827) (lf 891794094777925652) (lf 133602945179827) (lf 133602945179827)) (lf 138553297944780) (lf 3522881) (lf 1135009369000722476))) (node (node (node (lf 79174032212100) (lf 1004421473286946824) (lf 79174032212100) (lf 79174032212100)) (node (lf 33539064504365) (lf 129749620686908) (lf 33539064504365) (lf 33539064504365)) (lf 16175194349) (lf 105562780631104)) (node (node (lf 84628054252196339615170568) (lf 6567707497755597504520) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 7046995977) (lf 1153058410315055288) (lf 136353133035544)) (node (node (lf 1368103) (lf 1098959680723648524) (lf 1368103) (lf 1368103)) (lf 1777753) (lf 17249018049) (lf 864786790262095912)) (node (node (lf 134702591025331) (lf 945837292588253204) (lf 134702591025331) (lf 134702591025331)) (lf 1990891) (lf 3391835) (lf 16107814956))) (node (node (node (lf 9731956871) (lf 860288695038050342) (lf 9731956871) (lf 9731956871)) (node (lf 95509714816837451367415836) (lf 990899677141106756) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 68727597867093) (lf 1134992876326060056)) (node (node (lf 33537050976269) (lf 7231889363602151653384) (lf 33537050976269) (lf 33537050976269)) (lf 130306960629963) (lf 68727732084845) (lf 819740897712635932)) (node (node (lf 1400875) (lf 129749620326412) (lf 1400875) (lf 1400875)) (lf 729113) (lf 3490073) (lf 112163071459368)) (node (node (lf 9076653869361651925142) (lf 1062940778772791334) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16040911047) (lf 3342701) (lf 9150422829054728552500)))) (node (node (node (node (lf 1138823) (lf 1080969476167958586) (lf 1138823) (lf 1138823)) (node (lf 35737953443865) (lf 8707755008982864412714) (lf 35737953443865) (lf 35737953443865)) (lf 15772246187) (lf 3506559)) (node (node (lf 1220629) (lf 1004421477313478724) (lf 1220629) (lf 1220629)) (lf 1614019) (lf 16712130803) (lf 119852807585816)) (node (node (lf 1826977) (lf 7453367386077380771848) (lf 1826977) (lf 1826977)) (lf 64327403610195) (lf 1056887) (lf 918836589034422300)) (node (node (lf 12953444497) (lf 7231889370199221420052) (lf 12953444497) (lf 12953444497)) (lf 6241869909) (lf 3424567) (lf 1116991671687872556))) (node (node (node (lf 2617319431) (lf 117661569302612) (lf 2617319431) (lf 2617319431)) (node (lf 94905178124558541550665754) (lf 972878681561825336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1135039063399416012) (lf 136349106503720)) (node (node (lf 12282159251) (lf 828737101985054728) (lf 12282159251) (lf 12282159251)) (lf 7047012421) (lf 113643749955258445145505848) (lf 1135007169977434136)) (node (node (lf 10805813393) (lf 9003001974662858768392) (lf 10805813393) (lf 10805813393)) (lf 102762089264516544363790356) (lf 1958079) (lf 95660598984744)) (node (node (lf 1089971177462849682) (lf 7305793440084505690132) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1827031) (lf 3260741) (lf 963875879145439276))) (node (node (node (lf 1138699) (lf 107764957872140) (lf 1138699) (lf 1138699)) (node (lf 68723570860077) (lf 8707755023276515573828) (lf 68723570860077) (lf 68723570860077)) (lf 7852679251) (lf 16107798672)) (node (node (lf 3959660571) (lf 7305577260705321746440) (lf 3959660571) (lf 3959660571)) (lf 7047159817) (lf 8389615675) (lf 138552290541592)) (node (node (lf 88859811084653856798556166) (lf 990883183660941324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 729175) (lf 3285391) (lf 112162266054696)) (node (node (lf 12416622741) (lf 9002983966861419020308) (lf 12416622741) (lf 12416622741)) (lf 7047258181) (lf 3408225) (lf 136347495596076))) (node (node (node (lf 11745222791) (lf 1062954526560845862) (lf 11745222791) (lf 11745222791)) (node (lf 1581247) (lf 9003074065242245660740) (lf 1581247) (lf 1581247)) (lf 112434528969722038816768052) (lf 105557411561496)) (node (node (lf 85837127663781805736280084) (lf 7231925392399170682888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 129757137707210) (lf 68727329235005) (lf 113260167004188)) (node (node (lf 102816082649227) (lf 972885277557686284) (lf 102816082649227) (lf 102816082649227)) (lf 16644776150) (lf 3440925) (lf 1116998268757737512)) (node (node (lf 35737953558581) (lf 9002956955159259398182) (lf 35737953558581) (lf 35737953558581)) (lf 15503777959) (lf 3277173) (lf 9298023803242437673012)))) (node (node (node (node (lf 872488965) (lf 131953878270010) (lf 872488965) (lf 872488965)) (node (lf 106115288719541) (lf 7453367409167124955186) (lf 106115288719541) (lf 106115288719541)) (lf 1639378441399517228) (lf 98965710602264)) (node (node (lf 46732801187861) (lf 1098986074036666436) (lf 46732801187861) (lf 46732801187861)) (lf 1613893) (lf 16577880279) (lf 819754091852234776)) (node (node (lf 1826971) (lf 882780300735184904) (lf 1826971) (lf 1826971)) (lf 46734814781461) (lf 2105591) (lf 918839887569354780)) (node (node (lf 12886327440) (lf 7969795161945964691476) (lf 12886327440) (lf 12886327440)) (lf 8389369941) (lf 3506491) (lf 131953609588780))) (node (node (node (lf 13355786375) (lf 136355549659256) (lf 13355786375) (lf 13355786375)) (node (lf 855786745484361882) (lf 972885277557686332) (lf 855786745484361882) (lf 855786745484361882)) (lf 16175194343) (lf 105562780467244)) (node (node (lf 14429905047) (lf 909801896485683208) (lf 14429905047) (lf 14429905047)) (lf 581641) (lf 136905775325369) (lf 105558753935384)) (node (node (lf 319523) (lf 765693303332175884) (lf 319523) (lf 319523)) (lf 119311441748167) (lf 8658067521) (lf 105557411594280)) (node (node (lf 31339638579221) (lf 8117450179329202356244) (lf 31339638579221) (lf 31339638579221)) (lf 942187) (lf 3162451) (lf 1135012667535654956))) (node (node (node (lf 11476787339) (lf 134153237331980) (lf 11476787339) (lf 11476787339)) (node (lf 68723839311925) (lf 7969939303522319876164) (lf 68723839311925) (lf 68723839311925)) (lf 16443662547) (lf 136355549151352)) (node (node (lf 10537361547) (lf 8707529810309797806088) (lf 10537361547) (lf 10537361547)) (lf 113813212455051) (lf 16980599003) (lf 138546787287064)) (node (node (lf 126456052433063) (lf 93465468026892) (lf 126456052433063) (lf 126456052433063)) (lf 66526426882073) (lf 3293453) (lf 864791188308672552)) (node (node (lf 1098979476296319124) (lf 1098959680724336660) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16443613413) (lf 3539297) (lf 131956025802796))) (node (node (node (lf 87970662170760) (lf 882810542271004722) (lf 87970662170760) (lf 87970662170760)) (node (lf 1581121) (lf 8117540285406610391122) (lf 1581121) (lf 1581121)) (lf 139104664576181) (lf 117653515862040)) (node (node (lf 87971467575444) (lf 7231952413996934955016) (lf 87971467575444) (lf 87971467575444)) (lf 1071978770998018190) (lf 139105067245805) (lf 131951864676380)) (node (node (lf 128655344099466) (lf 1098986069003108364) (lf 128655344099466) (lf 128655344099466)) (lf 1794139) (lf 3211559) (lf 136353133035560)) (node (node (lf 35737953558569) (lf 828755793951522858) (lf 35737953558569) (lf 35737953558569)) (lf 7449976939) (lf 3424633) (lf 1116991671688134708)))) (node (node (node (node (lf 4630683653) (lf 131955221332032) (lf 4630683653) (lf 4630683653)) (node (lf 105565532897460) (lf 1098976173398753330) (lf 105565532897460) (lf 105565532897460)) (lf 132507057873101) (lf 85771570970652)) (node (node (lf 99516339626117) (lf 118760074444888) (lf 99516339626117) (lf 99516339626117)) (lf 1630279) (lf 16577650871) (lf 981883680853491736)) (node (node (lf 8191210140627507527822) (lf 891787499989942280) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 51133264076821) (lf 2056439) (lf 112160655704092)) (node (node (lf 1466419) (lf 8117396136133673811988) (lf 1466419) (lf 1466419)) (lf 139103053766861) (lf 3375425) (lf 112162668757036))) (node (node (node (lf 13355901063) (lf 74771019038728) (lf 13355901063) (lf 13355901063)) (node (lf 35738222026805) (lf 108858631045180) (lf 35738222026805) (lf 35738222026805)) (lf 16040943791) (lf 136349106503724)) (node (node (lf 48932092846101) (lf 74773770108936) (lf 48932092846101) (lf 48932092846101)) (lf 860229) (lf 1153058410315284696) (lf 1135012667535654936)) (node (node (lf 1867956) (lf 882786895388639244) (lf 1867956) (lf 1867956)) (lf 9076798002144061571270) (lf 17249050873) (lf 16106487848)) (node (node (lf 64324987412501) (lf 891794097059708948) (lf 64324987412501) (lf 64324987412501)) (lf 1990885) (lf 3359063) (lf 136353133035564))) (node (node (node (lf 1206988890263601156) (lf 972882532805312532) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 33538661785629) (lf 8117540277710028996676) (lf 33538661785629) (lf 33538661785629)) (lf 16846315731) (lf 112160655245336)) (node (node (lf 12550627467) (lf 7969741112153366380552) (lf 12550627467) (lf 12550627467)) (lf 8634058123378647646346) (lf 16846250171) (lf 85764860084252)) (node (node (lf 57728185999399) (lf 990893079265738764) (lf 57728185999399) (lf 57728185999399)) (lf 8120901717) (lf 3293461) (lf 131953609588776)) (node (node (lf 135802102669479) (lf 828753594928267302) (lf 135802102669479) (lf 135802102669479)) (lf 1876165) (lf 3178861) (lf 1135043453861691436))) (node (node (node (lf 5570453523) (lf 1004421476508172344) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705568800) (lf 1098999263142936668) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 139104664461493) (lf 98959536521240)) (node (node (lf 120957017759892) (lf 882780298319200264) (lf 120957017759892) (lf 120957017759892)) (lf 102158438020455122562727954) (lf 139104664527069) (lf 6862999529118679597084)) (node (node (lf 59926403964941) (lf 118754235842572) (lf 59926403964941) (lf 59926403964941)) (lf 121510733439131) (lf 3244331) (lf 136355548954664)) (node (node (lf 66524279136297) (lf 7305793452179133595690) (lf 66524279136297) (lf 66524279136297)) (lf 16040960235) (lf 3187075) (lf 918839889314185270))))))
set_option maxRecDepth 524288 in
private def p15638 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b2a059c2730165105e1ab84168b97270c38d45c98a722b1a20dc01b0835028e10080a2853b0f44554429385260a7213dc9ad0e2509a6134827a8b530a1c569427f803e2b3a02fc17f00bd09b600f8ab082db09a413f4139827205b20b5c13902d5077613681dc829f04dc0a742d385160b4a0d1c13b034509e6134827885330a1c14c45a78b52169a2b4c5a90ad104162ea81048b7717542dd45718baa15c22cec5d50b91159e2ea85668ab316742ac458b8b3a162a2abc5cb0aad170e2fc85c28bbb181430145c78c0a171a2c9c6050b2515d630585748b8b182c2e245918c1616422c6c60b0b19176e2f485ee8b3717a42cd454d8bfe1532135c5ff04d516de2ff85b68a27183428945d98c1e144a2bac6090a250ee62ed83b88a9b17641dc454b8bba0ee2082c575020900162a6800484d7152c002422f84d608ba118c26b04610bfe14682fe94af0c8c5414a41825a295a14dc27114810a3e147829a95cf09bc5734af3851e2bca574c27115d12c2629e84de85bb0a4c16e45fb850e17ea041c27101052a5e1d18a969537009c54d418d84ea0632170c29305c10bce1d882f285ef0ec417b41e584e607920f4c27303d107ae13981ea86070a54181423984e208e211bc271046d0c1614a830485530a441544345875e0d121a1c3af06850d061d7834083c709cc0f141e784e6079a155c29105550a9e14882a685470a4415142a585220a9216fc29305bd0c2614a8308867f0ebc19f428584de0a12549c43915250e2e1d6838a870f0eb41c34389875a0e22544c29315112bd61488af495df0a545774ac587ba2b122aec3af0ab92a861398aa0960f0314582c5d10acb17e42b2457b8bf215ea2c7c5f90b1d2c0e06c80f6828705540ab80070776050a580c25b0f1d262e2d885f0930f261c4c54aff830e2bf602b817495f7157c2f84af9883a108c1e44af580820fbc155406f89b2134c0d9406d80de01b400a4ab7956e27b21e0c00d0782050252bc53d076527ae29e835d0732024c4f68ab715e9270e4e1830f064a0c844d949c393860c6418a89b49387270c1968a569313135c1d18504860f0a541834987930e262419689ea930f0c6418a898695ef09641cc87a495eb04941218af1819e03ba52dc32d0632296a565c53915960bf42e285c70c1618142e685c1158e040419945738b5215ca3d2c12d0f492b2e06984d114bb0bf41bc4a4189b208e214dc025053528f621b8435079127be2e885f78bf217da4f6c12707320eca4d6c9ad13da19bc0fd866c93db084c1008756935b08540ff82110d45241648388bf01ce2352469c90511a603ac07688aa91a7234c07388bc920b232c45880e9120920161ef8aca8e3726f4532831114b90c1e23183068e27201457842e385c61c6c38982410df1262e4c589ef062e27b2408c9ad14820c5c51e4307811a0c1a3d2c53d07662acc13e42e390221ed412187a4847709c411d429d85c60a72402c805041e07e43b048058ede07f44024af380560a72578c6ad0cf607dc35e40478022011a577c3ad075e0c0a576c3ed07d214c20d0c13b03412046126825910212bae14a8087060d2ba626c823a95cf150c1424ae5852a0c1a571c3db028102ce0f480b300912b8609783a515b908f6138823c95bf09c426c823c95bb036407d4adb881e016c0bb4ad98272014c0b6495d92ba298415d8a4a92bb0b1c1588a709287250c06080bd1275250e4ae80bb12852b5e28f8515098d2b5600e8ad387a60a622d8c5cb0b612b461ef802b0285157e2e5855e959f0a1c07485fb15622b362d985618b3a1582565c02b0281249e493892f062a2452189cacb06560c4c4944acb924e0c644974a9587de2a52564c09701dd2b1e1ad83b284f714dc13d4ac583aa2af202fc05300bd2b0e1e884ed08312b0655a853f0a6116162ff8584957f073c55ec02702852aee035807683b709b40ed44df84d2137a16ec0db01ae0b7255cc10d023a01da55bc5cf0adb18142b64ab589aa134c1e442f5876201c417a4ab38b4a174e2ea85d289bf04b413f40ff84e2137c21a853081fb03f408380fe8be70ee42f98418956306fc196807b01352abe10781fd0ffd132626c8530898b132428b84c4955b150428045bf8b7e182c2b14aab82c22782514c2c714512aa6275841880bf005c02f4aa787be2a3e5478a288be7177c2ff85d8882b0ff40bf84148bc317cc2f04aa5877a05d2551c4ed08e1153e2a785ef08e12a8624f80b703cd2a3e15f8a2e8bf70f5400f832d053117d618c807d0135157624f80b70681142e2f4855c883703a403144178156121c06484af014f159c2ea85fa814709b4054848903ba12bc2c6860b0be90136053800b0145012e026800700950ed620d83b5082d020e26f82388103020c040811e85eb111417a42f98762111417c45098a121454285457f839a2a3a2bcc3b105e915462a885788afb15fc2be45b58bfe16d254fc28f07be0a7254ec5ff0af92a6e0e7813c8c030a3c14d4587883216d42bfc5ff0bbd15de30085768867161c2f9857e816302c405a8014885f10cc1de842e953302cc0578014952f135c06d8386952b01040ad4a93875a0b5417a427d84d209f2548c35d06b60d2436c4a8f810a2a3622c81ae9517042408880fa9513035c06d82de950f042c08980fa950b147428a80d904752a0e186831b1389) (ReplayFast.packedGroup 6 0x21c36182fd1139197e43086630cbd1b3e1a886d48cbf221c430810f022e215407b80e70cbd198e2dc82e91126215434f83a5157a221c07386628d3f0ec43674085810a0292332cafb08e116e6291851b0b7214144538ad9114e0eb457245b9914e0eb4332869f15962c042dc839307361b6a580c3af075a11ec23b8aef06de2274450830b0da20e4c3314ae58db60e5c3684ad987220e3c36b469f914e0eb434f838f0d391a3e34783910d2919964538acb036a0eb442a804d10c203a4332838f0cc52b2e087811701f52af6196831711521b26551889c899b0ebc1d886c888c304b429e84cd0722095c2308acb09e9021e1d783ad010d2a8e22b8aee810f021c18249ad80462b8a4d1c3db1579222e01b82a490e31384071823c90df01044d645c9872e119c2e489ef095516e62dc866490db151426344c98a82132238dc1070e35218e11381768867068c219886290d7151425f88698a4e112a014c02911a5219e202842c90cb103c16f45f5801205d22c1c37509260db2169c05507f60b4a2afc1c30b06039c2f8855f0be9218e1fe817f15b1215e26c8502800b15dc00240998ac2026223fc47f0a05161e02a83fb0b0e0b4a429c3d7090921361fd8418909703ac37840038006068a385c2450f0d17f62d385fc8b17068c2c5854a8b3316142cc46e18e1605243704481878e12023f3c5f10b6217ea254c1ad0952215a0d6c27104e611640e581ac89530dec254884b028b07140a2437b84e209cc0e4837a8953043408a884d01ee07b423282710a3a14ac1378853098212a417145838632113c55140798fce01e20dcc1b70b06155c0dc485988ae2b923fec05300aa21cc3f8888a8fcf09cc13a87e70ff921261e184308ffb09cc13a81550ff7001c0a047f987760f0c21647f7814e03123f9c37d06051f663ec874a844309cc13782208fe309c413a87ed881e016c0bc47e78776055a3ccc03700911e3e25083748ea700dc1544707889606622c4c27104e6156e04684630365142e1ee814083ab05cc0b883bd0012050203cc8490a16219c03c8271021a0454139826f10d216242ad81d510b203dc07386e70dd21bac0fd824505c611ec37d455b90d221c442485890a16219c28e852b10da1304254855b0d2516260c0817b0b11156e139826f0f6a07e43cc450b80f207440e281cf10d221c443288591092142c402886a8a17039c228807b00f206d4143832d04da156c28585850b5e068c56a82290b1321bc431846f84e209d456741b980a601820dbc22907fa2b6203ccb19028a2194568886b0fce06dc139826f10e206e442c8079003e0cb43a987e308a206842c485850abe17ac04c846f04261c1a3a9c145037e21920dcc87104e209cc137837b0f1e21940dc886704431d4c11047e790da0f3c568886a836f09cc137821f036d06ae228846e80f309c4139807900f606ac43241b7836e09bc43387d98fb207dc0fe86988fb319ac0fc874c8f1f21c4139826f10da1d4c06682210952219a3a9c51d04e614ac137821f098106de0a2886504e609bc0db887103721c1a0dbc14510ca09cc1378ac510b206dc383c21f10cd05161388273035a06ac1df800b02891bd601a81548c170d5c305446184ae09a222ec46108b91b66135855b0131199e09780fa8c8b038c270838685a314d4168460f80ca019c00a422f819e133c117460d893a07aa0b4c26502d22c2a305c0ab090e0cca05ec8fd017a268a304c36506b21b522dec5bd0fb20e4c37d45bd87220e6c37a408b86ce022a2dcc3910ccd15a609580c8869f04ac558408b86ca0d3c36c40898116022408f40d781f62b7406b817686631a2c1cc865a81870cc42dc85bd0b8a15a41bc81030185181e13880d9023d167606c823c89a30e5c1ae87a48463111403882f681a704b40b4824109a2034c30782310b26168226fc40502e90e2606c8ae881c30384071860704790b5e1cb812b05ad0dee04281aa85b702dc1a142d786ba0b461d9860b09e9038616d80e10711033626f82d70ff60334322812f032a1fb43c7824115ba1f9a066c7fb0fe603343fe87f10a822c72066c7f10c8a1fcc03587fb087215e416884df05ae06543f6812d0c1e16942ce812f152603ec30487f9019a0dea16bc7f109be0e943fe82d70c8a1fec0ca8b010fd90b5e3fb838d163e0b5a26fc7070c1a2c7c3f6853d09bd0b5e3f682d70f491a862b285a302d9137e3fb8707163e1fb409282d70766175c2d384df0d421d4a58ac541084e2c5258fc645032a1fea58ec4391637109c2254b1987ba04fa303c17502e2103c3034b17827a04fc0048aa4962b141c290844a95a7033c56940d581aa035c00a4ad384a22b4a350c20f0d412c4e06d80fa95d7262407c845715d52c4628b851f0a0d2c3e2ac85e6961b125c298445d88ba14c2304c38d0722182407d4aa984ba2aa2585c0cf15a7133c1184acf880a05ca565c5dd0b412a6654c81e8815b02b419a41af877e06ba303c0e3071115ce2b98606958f00d40ac4ab181560322554c53704f92a0e1ed813e935b0fbc154471b822601da1bdc4cd06f50b5e1ae86a080bb0b5c02e47138876112a307c53d04f918361cc87f68acf159c2d2460b8bba173a304c0db0ff100c60188033023d181621c82f68c0710e422545ff804604f22fcc5350bdf0e6c1d945e9811a118c0d845d5890e)) (q (ReplayFast.packedGroup 6 0x2d265a488e7057e23aa5a4c2cd16912d065a08907057e23fa5a0c2cd058228e2231c5190a4e2d02046c463011920ae1c9882a944f0afc15a8a26969b090c12c879e895b14ec256816c967f09344064711967e1bdc12087108a5b149c1f3829509610226297852d01112d2e158897896930b045044b478e36199a3b5c0930ed52d1628c8527168711ec2604b4188f6130a59fc25904861e8a06fc29b01be2ba22fec109023201da148c347052117be233835b072e0b42256c5fd095914ce29983690bdd2cf6106836916650a46148808a96771774279408d811a0c2259bc1a5166e08ea59cc3e70555290e03582f2923b290c16682b51239290e49582b714e1197609681270256197251bca3705860b3c47f4a3794720b144834903948628dc163890289630f9c1514291852212c201dc03b054d10262048174966f04440f34363858e22ea081c21306c6040a595c40902e51fde055848706c608343fb457f87322caa13cc5350afd09a61cb82788207024c094825d073a09a42d185a50aca15c408146e9840a03322ccc59904cd08fe11f86e504861e1211fc255047e1ba259ac2390b93172411d40df81be05d2599c53501220e6c59540ef873a03ba564c0cf04922b222bfc12b06ba02541cb857e960b2c141d94b318256157a597c3ff08552cb60d2823a93df27bc2564b2b82460ecc2e885cf0aca15b4081c10301892ca629085190a052c9e1ff842c8e53110439447cf835208ea1b5c6f704ba1f721b0c2630dd50d7e1af869306c21f3a1afc36b06be1a2a3fbc09508d21fda19fc1d10a050a561a0833f016a0a9a148c29505220cfa592c1a703cd2c1e1ae812b01262c1c4f64b2387e61cfa2b9c78b0cfe1a2c04b865a896302c41a144ad8962143c25644db8152136a077c4f50ae603ba13cc25704f11fde3fb84aa9553069455047f5816e07aa382c7f515521c123fac09101261fd2554c0950e551e2e3c58aa90dc91e2e04880930f152c8610d84c0963f14d41cb83b2963b0bf419945bf8b7e0322585c1a515d10cd62438334960302a40624afb810202e2257c489040212ba507c2ad14d5037607180dd0611029e1b485390192029c2554a0b816e07a24bdca1114160abc507447f930625d4157897a81470dac051410186d21f4a044c0890611032e290851908fd031e0658101018d040e08180ee95e7085435d45e98bd207aa019c03306892bbe33c835d0ef92b6656c86dd06ba20ea572c04102b12b661b4835b0da5248e4918933055e246a304c3670c112b564dc885513ad2b2e0ba8abf80122af60078048956700d401981ea9483081439b435186a21a323e9c69306a61f4a13cca41156609e2554c0950de12a8e1b386848f4f2a8c12b823f0f4d2a8e3ce824b0f6d2a5e09780f68d3b060c34e4a91806e0a9a51ecadb05d9068e228807b0345274603d81a0938b05644aec00f02e9172602c8174837306040dc44db86ce136a2afc5330b91018e1e8855e802f005c03142d78a6a0b5a070c4e101c117561a885d4899309c4264491f803a0a62426c3d3109906de0be81b682d705fc0b54221839e0882117c251045d24360928aa891530a1c56a42798a7a09e2302c06b0c090eb61d68a96801b003451e416b80a60ff40b548a786fa0b7a16dc49f05b5120e22c81c7090517261ad85c8870f036c1c344db808a07f42b4430189b60c02450c03f054922764ae891d055a244a180c0db06020e841c34407880e0b82449c3a10611221e1f382a68daf0d641b386d690c704bc033811e90ab0c9c19689d0909321544318849056a245a431c86310ab0b0442a486390922432430c3e3029d215616682b71499212615f82ad123d08865628220906711740d8482f825203123b5c35d0732272a3aec2fd072a2712394c43d07911b6e28c85210a011b5629f84be8da304bc55d46cf82620a12365c3df15e5068622881a08a370f7428d46c987ba1b1233bc677069219d2362c02302811b0e01180488d63161409d854d03460fd443142b985720abc447469f804e04f234ec3e3005e05840a74663880a05da330c02715c5197e096853d02da2acc52045b980122b8a294c2b5010d0f661ed8abe874f00d402442e987b21802087c4050855021e0438ac510aa0e9c4508887010e2a8c44e82e9075e043c08b886101ee039c18883530e51146e0e8813e861f1dac0fc875c810f021c1d388a10a52146c25f82e9075e0ec44198357105d021e45483af010e218419285b8810f22a41d78087113a0c3c2dcc36d114115fe58383b28a9f0ebc1d8888a8a47153c2d744cd8776212204cc0990b65118602d840f05c10ba617488a1074f0ebc1b642e9874e1b2417483ad0b7213941d4810f022e03dc29483470a36198c26384cd0a460e9c1748461110d148e1d683490da111860e981ed08ca148c08b82fd0d3a118412586b70d62086c2bf823a874f0d1c28d8529097e198a174c65f05d216e426685230a360eb41d386c50d860bf444e8aef08ae140a32fc5b90762197c430869f074a215433080e7110d197e17484cd075a021c44e865f0db60bf436b465f8cc616e41d2804d08f6197a331c4cd075e0dbc4508a910d9d197e291851b0a050ba62dc865f0cc60ba434f889310aa0e9427f801d010e0134454889d036a0f54227831508e2262c14c4663875a0ec4365865f099a) (ReplayFast.packedGroup 6 0x1840738879035a162445289c303861c0a030c01d1146221423788750452014c42f885104e2043408a888501ee1b62029c01d1146268c428801d114611bc43a888502f60dec43c822900f2046c138811d021a045413981cf10fa07643c9402d864e247a00ec053114a00740d68878803b214400e802d10ea014c4528061110a039c562885e80c306e4442402d805a0074428402d80a62294562888504ea09c43f6889910be01ec1438079026e21440c0805501ce01842a9826b005a00bc361884480a72144029831511362214276858910f20f4c0c0816b11321fc443a85c10afa06da0b5c885030213b41e9858680a709c413a805310ea1fb444c8851115216ac0a6c5b505a5052e2c2813708a201ec2a6826b029a068203ec3c70611014e029887908a201f4454885080fb0ff41e9828700f204dc2d5854d07c6227a029c3fd07a60a1c03c813706f61624254885f1136007402988a900fa113c2d5826b153a15340a5816a90bb0ebc586484f842e056a0d9c45d036503e609780f89083044411d41a7893207a40f581a704491f3e26e87ce904b151c40ac13305091ff60ab8155078625723e0c5ff0da11e162a386ce8c3318640ca86d28eab2c642844747874a1422383c21b092a131a350ca750e0d028e0a480a2818f031c09486a08e8b100c16f472f825212aa383ca39056a28ca2e3cafb023d156e175878505e1149629287c1048a1e7a292c25b048220521e7c3d3079e0f54540428d84222bca110c6dd041e20920e0c2db0116062a0a7c49503cd0016002814e828b09bc0a2887700f2070443d81d904e209cc14687550eae171c39941c1828a21dc110885d0382074444b88830ab61494138851d021a045442780f701ce1b84114887308de2b6c44a850305da13b40c087c08dc301e413882730dc11b660dd80e70dfd070613a826f032e17fc55c41458382051443d455b8a5e147413a826f0ab621044d687068ab701e413882750db2156c3a246d980f209d4137889102c21d1c39785c78482220a2adc16111210a3603c815f1121070603c827104e6156c25481ad06f622343fe889710ba0a3403e83190036070436c8841135a22542e388828db304dc01780bb0db12d9e00d80e700c1171e13882730ab606b41bd888d112e018c42e45c187fa1062286c2bf010d0de603e831905ff113c17f42d18736049c16843338a1e143417e833306f2171c2e04b6584ea110c2984b6381c6138411d4b61821203da229c44105420bda1a0c45508ae114c08d834096bf10e42bc4b5d89ae14125acc06b05ed229e19b837d114e0f1c18141c9888e14c2042c1c901092d4e2a2844a969b151424984be968b008c3cc487f84e61254298486580b62192020c04110fd2c9624984c095cb27fc50482bb11cd21fe1f782a68c2f011430b445b88be116c298445588aa114c298427d84b609f243ec87f10fa047a247c491091e0f22547c547043a1b3a417c54515f2123c23984c08acf159c58444ab8156121c29d816d0b4615942e185f7105e182c18c84aa866b02ac1ab8334945b084c5844a27825e01da505c4390a82112c097806b125326b403b481b8a82112a1a1c493068520261ea826d08a219923ffc09f01f91e1620182e08e170a8c25885e987d614c2177c2ef05d20baa240c3d7090210aa2eac4570605032e0658a6c8b170eec1e1842a8abb1e14385879081470fcc05144638a4214542254407816e0b6c2ae808b0bd107ee0fd8a2714560ab451640638036018a1a8c38f0ba90a4624c8b248317127c505408b87de2b9201ac13b0b1500ce01b8032801b062c1a8846307d200342938abf011600940248035006e02cc13d8291154e0a3a045c00d0316022c1f487ff157e0bc4176839f0fa6101a3ffc18b06a2118c1f486c70c122a3a3e9c445087206620fdc1fb0ffe1f4c40d47ff83ee084440447d383fe1ffa1fac3f502ed0d460c58b4482031f4c08083508d8f24a45a686c710352d3610882150d692aae29c83b28d8f083c3634a7b80160044024468b86ce1a2a3e5c68b06a61f2a346c34906ba1a32376c7a9169a1bb20c5c08b0315272601b8886861b172c4e18323061a272253ac2ad057e28fa511c31912d9032e53d831713ad022e4d6800d8116148422385190196140c23b800d028127ce2ac85e70769200e55588f88d77200c0fe86ba91b7069414d48ad91d6057c46d4777917e057c45647598ce21d9c0fc875883f71ddc3b381fb0eb1238639b866904261d0219fc33f1262057c470433f82c605744f9418b8a42146419f408b81160fa42938a7516a6062c5ac860911f20b3451749df91ea277c0b08a228117149c53a8b5316ba04cc53a85270bfa01dc55d8067110e0d0c045891c920728dc4814b5d8a4e17f40c5822316b707140f54b598bfa2d625abc77f0eda084c33c4a7594ea2d165a2837494eb29d45a8c21d06e929d60cc844503da0d1c290851916ae14141c6865f103d22d645a82af117d261616382b114e91e8638887b28de31eb437882430f410fa60998ae683170fa45a8818b02660662494c6710eee084c3b348d982c22612468c929119a234418a88d892532d6c196831712512d6e48d831912212d660f4827a96af11ec1ba49e193c228bc0b088f896ab0d941b3867a96a711ec36a4b51831606640ab821715cd2d3e4dc82c111a9))) (q (q (ReplayFast.packedGroup 6 0x6040bd89fa938b28940bf89f6903b0ef44e2480d84e602dc24f811f046a14a2103c66b0cde081c33d47158482096c38a45258a4a2034127881c93a70964132824d10252726129825f04c21c7245dc8bb13910266196809891af0c8c4e940ff84e214a407f88d6914b229416582bd123128ce24784be939f15044e7852889c70ffc27149d18852108424c49cf810e0aa424b85589013151c4044039807205524a1c4990a5122d64a188b5058e2d2a3a9c753081a247c10f49cd892a086443c49cb8a7e19da4bec43b04ea151424785288ec707e43b1415b8a9e056a4a1c96912e60aec459492d8802235e26e83c89043217424d83c88b070dd4592836c8a1b143409c8353104114361ae850c828b160c0a2830c817702ec46b80bf125922ee4a188ab017e22ea4a3c9d513760b1c46b4317862e0cb44be4941927e251c18a89409393250c457497f865a0cac52f432386460c9418f8a68919f021c15342af855e26e446a82b1137d0abe4bf82c7055e233a4bfc8cd057626ba24cc49d09320f22475c405079112de25b84bd0a510ce619c852891d3021c2ac480f8e32093440746658cca026a43bcae511d621dc47448eb855e0ac447548f5859a23d24b7c545123e220e24784c090c7220c4318a3286c725fc1b1896e938715e40208848911f223c28f88789203003c20443ed87b6043a0efc3ed03bd1176423842a8177030405d89cc83c3051c03c845d03c20ffc1e4488f88f6222629f850290ff147c28a84c090c728fc1638900908f123c298457f89f61152230c86d098a0f5c247443d86ca0332084c0b10689038e03a8461009200c40718ada812b0d7404a82050a7a09542bf406d834a042201ec06d031900e601e8039023d0b7608982dd151210f417b484380ea047a419c1bf13a120ae26c85049013125459042d1899e094416843e782622c0a043c08707cd072604381c88973021c25c43ff810e0ffa0a2c08702891b6604386d88b8f021c2e341b3810e06ca3bdc08716c91c2e043883288ab021c22a46b9810e1c2a33bc08710fd181e04388628993021c264445d810e11722aac0870c0d00c604380308a9f021c5764531810e155207fc08701fd020604380808a53021c298411f810e047a286c3490d710ebe33b835d06a61dea15cc08709ee13ec2108aed0791021e2868805010e153c2948888810f021c40483af100a0db415c4809875e0b1c1b682c3108d0ec6003815885730ae41d783b1111e2224167888b10851c860df8808813317ec00f8098814b002400980a48e3f1c7c1cc882a8e3f1c841c7871e93670d6c4f64109842e11ac59b81e70a2a04220a7c5470212053a0e4c4490391268e20f84250791257610e83e8923f11f423a83c88f97065413d452381160b6a193c3d5064e13ac29185a88d1b0aa442446459396295c4db44e190a612fa183c68d0f9508ee07184e10c8a0c1c11d43ad8262150c06d83ad07462baa04bc4cf012d229649682c114c517a626b85028817149c28c84c087cf0f9c2f443c18782102a06ac3c101a920be1e0882e891f0f04247472987822a62307c3c10e51179e1e0860e8ab30f0457c455587822b0220dc3c1156902c61e080b0802b0f0400a43c987820f2214ec41b09d615542ac85db0bce11c41db829c85ab0b5444d403580f6114401a48a3801a225a08bc115022d21ee093887a8d6f01ac35b4341875e0d0237ec2190df900b61ea802c80db0f04036489f84c62cca299c1230a65104e1e98412913701ac2bc489986ba197a04bc0cf012d029e0558535042a121c053856909de2c1244bc541163522561d08b12887f10fc0c6446b8a3e145c235823a912306140cc44b9896612e429847538a4e146425f45cb89220fc2186c9c30b960c343a9488d82c2261a442c1950445220e44188ff057628e2441c2b1055e241a43ec71b01ed21ee1cc8ac890f314fc5a1410982120a1243bc2c714190ece29a83b290e7122443948758a3e1412439c2011661217e10482150199215e2a486ce90a309445784845820e08f2420c2370472041c28a82848feb2cec2e7431186222962185c30b13651fc61648a4c822f045c29847ed892a07923f4c0d9046d1d5e15682bf14e1078e0d281e503c6147c4204753939e0c5c53c474d958a03f2383c51f0a050c361a3830c83bf077c0ad446b820e0a12077c13115cd025e04b846b01dd1c0e085818c85f301c417c46fd834a053a370c21915511b6627e84f90a611ade17385788c2b11f426245bf834a08922dac36d098d16261f584930ea515f621c89c8898708140f9875687ff0ffc200853089530da405482010ad11236106874c88b7098c59e40ad891a02ac2df80ac881f115c184440d8a4e1464263440b88e611e41e443818a8e1c1a1bdc54310ad0c764de831d136d0d5e0ba8171081a08ea09cc6190d6d000e114800302710b7e1ab80ab0b7e0cd2169c439167109ae0358b5e83b3189402286148373127c3fa41ad83a2072c55041a188160e0416f416b80b6103c0ba414588b60c2208ec37d061101863f487ef04821e4200ec01d100a0512029c53d018d0076030887900a6217c428801d114611bc43a8271021a045413a888501ee039c11486e10df90186030811b023a1474086811504e614ac13781ad038a21f4261827a80c3014c42f8851052e043408a888501ee) (ReplayFast.packedGroup 6 0x1094147855b01c21e9c3c482190dea1f0c23f8399072e268c18086fa815b010c0f68b090b46159432f838d0a7a00dc3808331018e136c075878b04321b9a044c36d015e07b4044891d03da02bc00e8545032a017414f827f02361a1416f87af025602b43ca82191505046e2a2801d04fe07b404481a7023509fe231827e834f12d40f68b090b4a174c32f812d0a7a00742a281a100ba0654223871508aa109c0d341c984ae095437d41a7896a0e34270851d03a603e208dc54510d612fc24881a7055102260ca805d0086022430287ab01872c242d185650d120d3c3e24089957e01cc03a8043003a15140ca805d0b1200dc2be888b097e112c294808908ca1c5426584f70e022a4c2de865f018502be0f6805d032a2a8c58485a10bba1c3c1a38307157202bc2fe8342815f0d1c02e8307169a124c2a281950326046c23186030896021c14a88cf086a1a4c22b8011123e101c18480af10e1046e02e8195154614f41a38307169a1194249841109e60722050cb4d06860b6c08d80a089e7132c27b868b0dae0e5c27940a18dea1a4c23f80a08c0302ac07586f28a3b0e342de823b0de227b458f86fa8143151410f86930142112a119c2330e150d961b2890702ba27921b2c16302be237218cc05d06bd06860d0870885df0cb418c8a34834f001c571411984d606541118273044a04640d3851f10d214744d1840307b610c20d0cb45100a1a82044c26b06ca0682012c025009200c4012836d0c0200cc1df8089070a0dfc177470f868e151402e870f0e5e09cc24a82190e3a151438f84be8e5f112c2be82db060d1c7e223842708aa214a38ec545097e017438a86030f711c560e483ff07ae13dc218470f868e15140ca8693135a112a349c435086e1d4a343c2130d0d084610887b5041e1a4a108c211042a1a12343c7370e8219a439e872f0e75153e39b866903f21cca061c7af0d0a1eb437587b10246024c17e80c28a4720bc2488878828f10d421b891f081501e60a3815700f2153a28ec5410c0a23a4301436588721adc30142df8d0a011439b423d8a4606e2080c05d020101be34387a90f761efc09482de80bb01741ed813f15c6009c0058009000e26b422388050326065422484df0e362ae411e841d084e2a5c56f870f10922d2404589cf02f613dc26b84f90e8a09ac15289e700de075c0f6871505c60d9428e471594660d1c28ec71f129e22f44c081610a3908f602e89ad0e362b8c004819309be11240ca83db027e009c402870f152e1c5411b823d038a072c0d2840101c6220c13d470f80ba26b4384c805168108ce119811e8e0303ec07e802101a91bfe4e4870104b61c222e3c0d50b8d1b0612687008d7b090412c870e814312d405046b98482096437f45c988461074224848f110613dc0e445bf8ee207f4403452f8542181207cc71b01f102861ff891e81030204050451d8cbe1d9a159c2b30eae292c15a8a6085670af415987f08813217c204820304161af2204c4090199126e012879888ff126c1f84409842a084434c42ab968205f45a4427f8c061ae20b5c51d0a5e112a08ccb5b1109038e38e82cd058228aa02ec0e300ba1514225857d00ba15142258437086a180c434819301c6065405783dd0982221c402871b0bfa14bc0038607027a07140068237120102be204800f110d017623f88690326038c0458195100a05ac2df8a9b110a08940e281d113ce07ac08881190bfa00fc0578a97046e1b1401182d3002a0eec22582ab0a82017438a83ab12ce28ec52489ab142a09fc52245bf82d611fc434819301c6022c0ca895304f607a42fe803f0d8505ae402847f10d2064c071808b032a05ac0ea85bf04d60bb42fe86c70a4a088c47e89e3146205843b9447f81c606542e486c108fe1514301844b086e148438d8ab90bfa201415380070c0e04f4006823d12031c545a043dd87ba247c09f447f8b9217f4434819301c6022c0ca890108fd21a628b8868920307a40f581c5044911fe360819508fd1f2e003800f154a05022fac3bb078617d40a046c1900a064c0b582ed04d62c5c2e48ab901c6022c0ca82a513ce1b042a284630896240446746c18d8e088c3b986c1008a1c7647b82bf11f517265a280e288ff088c3e589c508fd16fe36283bb01c6064c0b5826b152114960f485bf03d5140e0b089da83f7260c508817b148d038e490880501c607ec53982bf149d07ee07182b5141d038e4028503032607ec22584350a5e14842938605032a1b242ff800d01c6102c0e285c90e39140e402819303f6112c21a8acb0a490e9e1e0850281670e9c05941fb8326065430285170a2a14742a0854503f5254e4e28962876304fc09e83bb076117262e481d488ff254c0be895a87070b841c182f083f72014071c0e3056e11fc36283bb077a2b1c0fd816b12f605ec35040e381c62486402884881c72014362802307760ef456381fb01c6149438ec71d057e27fc0bf89688e3b25e40bf8a0c8a4b0ad41568a0902fe25ca0fdc0230bfe0bb40fd81c50d422cd429241fb816607ea15bc2b714e60b3449042b7856a0adc498471593a61c54386824f0e3927de0be89548b6b125410c85b493cf127c05b89e6903b075454d802703c605041dd881c93cf07a40e281b892af06040be8956854b0a8c15287fb87761fea484c9e71212058452349c5938a)) (q (ReplayFast.packedGroup 6 0xcac14e425d86fa0c1212bca410cd1092e15689be840f1024103824b04261ba2125c48d0edd09164e5821e82b719dc0ad424384ca09643f741ff83fe1a5a11fc273092a0ffa11ecad510aa0ca453f42338a7e220a110c2731285084610781f70d5d078e00686d883a70e8c07e40a7814e02b2037c06f0a9d0726107873e81b30364057413996ae0a3411040d98a1a0ebc10781f706921aa2037c06f0f2a07f4342405981b20162070c6730eb607e43b440af81c202bc40081fd0271036e06d87588373197c323410d821a03da0d4c3bf0855069e30782f683431b0c1b9849f15650656536832b14cd011e0058046832710a415c40978496025a0aac12902a905ae0b5823e810b2724042416b84a61ae20b2c32512fd0566196872081f3137407c4127824e17e20abc5431055053e29c89b2826f086c0a74005826e00120aac34b0955052617a808a825b084447041198636046208dc11b06460c7208dca5f14ca0cac4da41198642235a08bc38305d9036e55780da82030f0c007815881f306a411c40e1861e19d206dc6b503ee1a92057c20f03ee1a9a056c5bf0d7d029e3b1867c80b301640bc40a3904214a2035c79100d61e1a050c7a70ab902160e483610f6d009e01380848113055c3fd81548053036c014406f841e07dc340405d86b21a2a00ac06f00ba065400a8737034219a405087430a82022436f824304aa1cd439888db09b22c2c00681070226272c406874102021a1a044c01500ba02840448742814301bc02e8195002a1cdc0c981a104ae097412287310dbe1cd409780d9034a08dc40e8b0280df005402e87330cd202a40ca873703f214f403780a10dbe2c1c39d40a180ba0054044ca0b0e7101be02e80150e6619a40ca873703f2017400a81950e6e1d0c58485a50ba604a41b38b1f0e7501ae12e86e4802b01740ca806f0d0a005455180890dd602843db811900d6084405680f90f550286095819300ba06540d085f904c609442e887870f3a1eac2b2860509b6022c0f187948113065402e806f0112282c3d54089832a0174037868502562a8c16f81930f0600540d087b70a6a1eac302808901161ed405180a70f2a062c3d740898a8a0054135812d023501be00a819500ba022410883190142038403780af01f315040d08195087214bc30185590846134c24b80ff10ba0b8c1f9888080df0384044831900ba0654108806f0c0a02ba070c19501421974044831900ba08440d080f900ba065410880150187201407140a181120c6402e81950422028450580af8cbe0e3458a87b88143022418c805d032a0844057865f071a0382037c01500ba0654044821106320dcc5178193011601bc4014089802a068402e85450232045c044820f0a7a0284249812d098e0d1c32f8045018e03ac37740a18112083c0618355008a028208cc545004a046458c84c0823314ac2e48868822f15140d0805d0232083c10181f7022e19fc34086e10b69046608c805d0cbe0e3429e80e1968e199c545811501c104b62a28b2504d614bc301840307b9046e301840306da118208cc01500ba0d1c05bc86d09260c1a035c38d00d502b60ca805d0f5e1a1409587b506d22aac2e887ab0b86181414f833480d72c543d440258a46223a00ac195004a017405687b507e61a140228319044609cc11281ed0a7204ac20b87af093e02dc00a86eb00d61edc45187a8802b065402e87b503da005408c87b71146282c40c4015825e047c03980148233011409583f301b61ec41c883b30ba215ec0b2406b832601740ca81a104a21e74292808b00d5045e34a82450d0503e604480af0086031c32f80eb0df21bec1f984ef095902b60128195044602b4112819306ea071411e40e1825e010c039811f01b6197c1c6868f01fa023c06340c38de609743ea40158bfa1c6c03b80f70c0e019404e809f002902be29d85370fbd02b6012810103da02b41b9891d004a064c04582a50bfa065411281c50446183408c40ad82020174021806f0c0a030a050cb090b46159432f853d014101be0d0803700ea040432f838d0e022c242d285d3025a14f4169829f0086065402e806f112e1472050c0c70c0215a2044c69504ba196a014c115022e03642714025832a0174012802900d718143d5402980ba065401282df011202bc2a28029014212ec19b87ab032a01743d686030f5210e4135806b00ba289c44b86b715260b942de8926814324ac15f8805122500a60c9808b00ba06540128783011202bc2a2807500e62afc53d80370afa126c00a8021005212ec19d83370f5a261c0a4879504e6086433b8233037100a62a2844b092600745a683410e2a268c15087aa804b02bc2a281ed0342017432f838d004a0284302891d09762d1c1988029088e1b6c15b84f10f9100a61c6844b1092011417480290ddd028601281ed015e022405084bb066e197c1c681a100ba2d1c32f838d0a7a0cc402280c70626212a050c089169a02bc00e802503da197c1c684930a8a01740ca81930142118c301844b010e233c3dc84350d2614b448f801108ae0c24070840681432d341c684930a8a0174223871507ae225c1a084851346074c15087c301f20e641cb8726804b07b4057865f071a02242498545034201740ca819300ea01cc55f80ad0c0a02843dc811b02d6112c01282f082371ee41c68447084e) (ReplayFast.packedGroup 6 0x223406542478782123c3bd4119868e04620aac21302a9084610887a6828f11040a342418a6e09f20a2c5170289052e0df814a806b06fc01a42398a7e0e9a11bc0e901da03ac49d422184be05ac123870c8423094c1238261102503a64cd8a2101d2256a105caa106dd02be05786ec81bf101406f8ace83ff002426f41f382d61f9436087868243145c09041f18af20bcc22082a883df17ec15f824a836709c449684b682bb057415f82c1126506b604f85c682f315540bc41738442088a0b1c4a708d9057e089810b01ed03d607a824082bb246c1668a6c82a3145c43a4147854211fa07ac2cb057a0b2448b40f381ea03cc08f414188361412046c871011a08e411b845f01b9048628f85270a56028a071c231152a0362065c0cb14b6271c18a89b881c3248c4c28a51057629b2060c941062e288c4bb40af8d7a2cfc38b40ad8732197a045c363011622fc16188b281170b141678972804b0094541808b0a8a112c21a843707ba102a012c02501161fb42a2849503961302012c199004900a6150836c804b009401440a784b61342014c08b0a8a160c262402582ba022c2a280a702a2022c2a28147004a02b423a815d01c600a420f89a308c2172c1b682a101c1029e38a84b3003900a6208846502be029c0578661097212cc265839701820484014865c818314d43fa83b2815b022c0a3854502ba02b443f8ae307b6198400588830366075a056c15d01162a3c00e8191004a051c1eb84b9080225bc06080ad011600540a383d7003a12e4200896f0b960db41508628815b072c2fa88410159030604583d7080225bc2658465151e064401280c102821ccc33486df0e761d0c0548535160d05060458a8f002a00940b18612818300544ef86610bea0304175817b0c42039c0a0415d8116051c5a940ad86ca0574056817303fa1b9c128879282e7196c128868282c718c430f862b04ca0b5a0aec0bf06ca05ec0ae408b86ea022a0aec8ad02c605744ee40ff87e203fa0adc285032d04b609681f103fd05461a3801c8283268446c88c8825b07cc0ff4101841607bc3ec40ad8d2a1d0c0fe879a814f02b410880a6819b01040b940bb931a24f40bf89aa816f09fc294405d82a2065a00ec0bb01161cfc05b80cd098a185456b840d00ba007405d815f100a0504003815b0a8e040403781ad10de227205bc08b01761cfc02e808b017620140808691042a1f6a02ec0bb00b9022e05d80b7025a15142068ad70cee0a34045806e851b0054146412d816e005405d808b025a0a360ec88f8811702dc00a80bb032218940af88050116227205bc0bb016e02ec1af417383160a8c45083eb03d1057e4f0815f02e6237a06cc44501b102ee40280bb0483090449582bf1225090616682c114c1057e0af815d125505ce0b1815d13e1040647c8a29145d0366038818c81830a5405fc77702c605744a840bb8176182205ec1850616065c0368173020205c205dc0bb019a151414684c508f611f44028141158a072c005886d15ae124c24a848f10b20364547828508d6064408381d5017a186417283ab07520b641c540bb95b20bdc0618aef019a2b5c23d880501760e0424a81ad166e143410780bf146d02ee06180bb0926030426340bb8332030c2068ad705ee142c0038241019a11ec18780d9104a0c1c18283ed017509060ad80c18a8e0c0205fc25b04821aca05dc0c1017e02ec45d818111950c3e56282f6861706143fe43078c320d2430d4305847e151c41282850e06066a180c359015d08fe0cb819d00d2063205ec0c1017e02f445d41b3880a151c142823f108a06ca17bc4c50c110bae4fc88e302c2276214ac961115e05844a440bd918a05ec46540bb817602f20a4c14915e909ce0cb81f5825e01a403b41f383e619ec0fa866c83e708340f94257831a066a0f7c29503dd082e139820b0d3207dc34b420b841e07f43f141c18c1e226a066c0cd03820c143a841c18602033410581c1002a0bac30941c1819a19e418080cd16aa082c103820d05d607cc402813d027e063c44e800707760704154420b860203345aa82f6819b0c04105843d05ee03341f98207087a24ac12b861684170c04183820b05ed0c1e1808608860b00543134301963213120ccc26f03310bde553813e851b0a3416782c5100a28aa146c8fb100a0b0c47b420b851a217c105861c85d70834317428d90be005410586dc84af05740c783b113e1080e146820304ad07c642f820b03e106860d082b3900a1b0c01b82b283430bac11185ff038a0682175cb45135a12f417581970e2608c441442eb897a2d140cb82750d8a0ef440289ad05a608c403a8abf0d860ba608b8030833309d40cbc199032d0b9652b82e5063e0c2a172ca570622191208cc11902350b8e56d82f485c30dfc1c282ea83530f1c0d442df884e0672169c1970e2606720ccc015033100a601480f685730adc4b880eb127d0ade07680e7136d088627d84f704410a960888b6083ff03340ff80cd0e960804335429f8e22203c3d0429d802a078c21741ef8cda07bc33741ff842a07fa14ac209098509fe1eb83ff09ee10aa135c26b04fd0a363c3867f041e1cc213fc69b041e1faa0f8c1f10d5907ce42f81f30ec1080e10482030d0909ce104820303e21a8a11ec53f0981065656a823d032909ae10482030d6901f603e82e084c7)))) (q (q (q (ReplayFast.packedGroup 6 0x7840e28451002220144c84011876e00040e881cf03c20f4403984ed038a114449c84190bca16c42278995089a02ec01683211332265c3f9811d066e00444c986c30562231a05dc1cf0176033406d40dd8bc20ed206dc2bf1381033605d81cf100a033406bc2c104fd03360e881cf03c201cc2768001109a17942d88b4503dd02ee0e781d103c201cc276880500020f4449f8587136102c64c8898f000713b41e883fd0b82177c54e858508a2000a039c1cf00e6008c40289a5009200dc15689a680e7073c0398805134901ce0e788cb058e26a2000c1cf0002011e40282108003073c0c08805127e06040e881cf03c207140008451127100060e78181038a24e400082c7039e06044a24001830200040e78944800302ec01f880503a2073c0f084ed030207140da88ab126a008c36283e3077a0efc55e819902ee2d8c00080c101ba0c0c18480b100e6011a000c28707a211c42f585f10d6216c400085a88177073c05d40c98546066a05dc411017605f40c0893680cb019400a87c680cb00ec0c7880500ca1b0c5a287cb0d420a340bf40658076063c0998065100a2d241558b4102f607ec16688c080cb2c5c03b871b038a01941ab40b7843a0dd407a403b806620140998077002a02dc2c5803b109102de49080b7026601dc0328067050609bc46784f909ae20142ad40b7802a20a205ac86301c2070c15740a5872a06e2038c071040901661cb80588147146c0d94083879a058a010c0150042020c14d842a81031b445ac849b05e10166095835d076500864d68021005300a45714021803a00842dc86628043028c052827503120fb426c8021080a12dc1ed8232804302940c783ed135a1c6c08a84d9030a062413a8021080a0f6c5418661165a1f3c13d83c900b21b640408373028e1c92052c26b080a2b2a040c23701d2257c073899e80b30484247837280431014097802108de02d402c8175159e2bf454b811f0012003c570838915ba029414e81a5067a020205ac0b5025e101406b40b5814600840c784fd03ea06842c14021816a04bc202842f0352162c06b8069025e01dc17382f5157e29ec1ba836d1522198c44981070042088205ac12f016a101457f8076816b07fc202836d009204bc0078067016a05e2051c0a307ae101457f846f021e13dc27d80b711d6021c0d38032816f11bc2bf84590312037a051c3d7080a043c05b80a3019206240c781728193028c1eb810f016e120c12140a381920f5c08780b709f613dc237840501460dc400e40c987ae043c27d88150312065a05bc47b07ae14fc20284f7048e090c0ba8013151a09241f4819680fb044c36389cd01b500ce00a882900660a640d04033854a066401980b50d8500ce0648805054a005441480730926005453d8abf00fa0d1401982a7110e0f0c08b858b0a7e02dc11e407d85c20c24207807d078a0f1c1df840b08ba0bb2064c2a5019203341ba82da8193005441480430532005441b86cd103e09ec29c812902da168c2b2880b0152182406442a5802a0aa440f80150d9a0a9410780150ef10a9600a82a9103e010c3668129106a0a942b38ab08553005414c8828854b1b341aa8834853304cc13786c5135a1b0c55f8805077a0ba213fc8d5057e2332108c9a5057e26a20f0c9d7057e20144de418d954207840c540eb833a065c21d818c814303ac194809b803e026c566829880c3084403084e50142093c12d87e4835b0f542384081835a020213ec35d156e21ea0b7c4ed036d00f6009800902de00f2135c40515fa01dc099819684cf125411e42498436065a11aca1f100a0afc50e4223900a00920a4c337029100a6004802909bd01ce0398842836f06dc11485810b36099a10cc5170e0d04561128b0b0445043608a810c840b09fc17c40d985f20364222833910dd07c643f8500837f146436741b981a229720d9c6c90039068e00a804a828b114403d8664826b1bdc00a8620822709ac3b38671040a1d3a084c4d70ab5041e249810881ff012c00e40cb88ce27bc58f40bd837e068a01fc185017a2c5a014c1ed04ea0f6c20283d91506201457189ad03a200240058663020e005421d81130a8a087410c8a33091e06cc4be830b099203fc11a8aff086200fc08f83c5068e002c09a87ff071a224c01481b9019618a201fc33b007d044e0838185032220144d68a83049203d2083cae30012002c0038a83038a074440283d907b605145418ae30012198c0e283db021e2ba4089810712510516331810f15d2044c26c886716c6101413a819d03120a0c0ab852901460b9c0a281f11061092e1d280fc8493088c4f38372815f02bc481417f92ae07ea079c909049605fc13e89fc813f14e43ed409d825e03ec04e809f01e506be00581ae817304bc43e403f807e02e2110c2a50aa907ce1b587b282d705ac110824903e503ce2f380f285470b8c07142a190c621dc0bd88b481f30f3c07c8a6d07a229aa07cc3cb079a29ba042c08301f101ae042806a852b0a5447882bf11dd0a5616682c11431090e06f810e80d7090c035428d856a0afc4b48a4f02fe27fa142cb230fb509263ce82490dd509fe437818d01b212c213ec50311c909c628f851504fd088611081f281f303e41e4426380ee01a40cb425f87a2098a128c9f712e9092e12589648487090c37f424b916205844a540cb91a2) (ReplayFast.packedGroup 6 0x604276805f01ce0334113815908a2007c00c807b0276005c0e2802d007e07540c1805b005e0f8c0b088610c2215dc00283b9009e0fd202dc0b713d100d602880550012074401580f900be1144000801f0276005c0e781b500b60cac19680c112e2036c4b5828b07f601fc2a580350aa2089c00f803f03aa1a744a6407f87c20f8c4b481491299016e2768451003201ec0a28471058e0ae42f585ed0b0a178405e824d00fe25b406d805a80ff16dc17f837710ca016e4b583fb1585015600b86cb03a202ea028c0170d96035a00fc00100be005c008800903a206d40f686cb01c20154485883f00fe23fc046816711620cb400f828708a201ec02d88a90132026c27484e70b5616bc09180e50b0a176c41980bd035602a456984890b2a165c2c9858f020a144c0ee805107ee052a046c011002e1b2c02a88ff01c207444858001003e06d402f8451064e0cb4143800900fe20fc03d813b03da23941fe85fb0132026c2d585af0b5a048c2c2854d0bb6178441980bd08e202a4116822b09d2023420a80f0811b122c2b7856b0b1e15d41f281dc80ab00440e881cf0002005c02f80e100aa02840da86cb123601ec47680b1045205f41e9809b11a202343cf40b18142039c46140a18d9606d422884ed01420cb43f381ac8143114403d88e7045210cc459405581c2005c365800100be01ec00881c503a2073c0da805501420f4427688d302b202c448a40a1923624bc1e980a080ab038400b86cb0002017c03d801103a2073c0da80df12360f4c46180e70136234406d8925030201545b3814d0aa5037e07080170d96017c008800103a2073c0da845107a213b406f85eb08e20cb446880db121e02dc45940df81c2005c365805f002200040da85850b6e02f407188b300c6037c48840e389da114419681ad00b605642f6824d0bc2213445b886501b60ddc1bc88b881c3002400880170d96246415f893081bf036c05b890e8037006c073814481b70df4432405f838a005c00480db00be1b2c50d405f81b607140e88235002e004400086cb11de284c02f8a17016e256202fc6cb142600b44fa817d07fa2b0c2f2855700be256206ecb29103500ae0158017153d036e0e28011052e0a5206cc25d0026229a066c599017902de0c083fb00aa2b0c5878b66802f00440e880cd002e02dc402891a816f0b34066801703a220145364017802e02dc0668011001200040e2880511fe23bc27680d90bbe161405e8227045228f45a440d9876a060445940b7900a033400480111232005e16680cd0012005c4028a6a802f03340088017100a245a00bc0cd016e201451c897309da06044f98016819b02dc0088001038a03342fd85b30ac209b406c82c111e103660e28001019a02dc2fd85b30ac209b4004801101b20b1c47940d981b2000406685fb0b5a17842d785db065a00240e883cf036a13b423883b70825036614b80d780222d02066c1d1052e02ee008815c816f00440e78805016e0afc1608904816f02dc4b980b7059a004445940b7802200040738b4081630cac05881b509d6051450989590302097a058c01b0032007c45940af85de2042042c13101ed01fe1e883d5147500a652789ff02de25a2010c11b02ca04641948a7c80230acc5a881a0801300241ed81c5039e26b40148805002200845a08b4900fe05ec09a87e9052a08a431a407f91660afc45f4021839e000400489ad100a24145a080e7057e22ca008c021017200540424009839e0f6c00880af15c60024058815f00fe02dc2178b5f0c9502de0e783db002202bc57180070052043407e815f00fe02dc59386d903be095a05bc011039e03f427e84f907b602bc57180090162001c086815f100a010c5af88cf109102c6201874503a610c2057c1cf002201fc40283db00522b8c003824b02be02bc22380fd05ce057c02180b1138603aa058c043016d02be2c5842b03360674427843e80ff004402181cf0171004601488050086004400a80b080232b8c00381c507b600a4008807f100a010c05d87f9085e2c9c0cc8065047e077c2988375015d02ee1ed8011085a100c20087f915c6001c0148805008603d4424819b033a066414180d9054d00460088015100a00a402180b196922d040ec817b059a020e1608972802320141ed8011038a00a40418043010b02c414f8b40802320140148ae30012001c021819b033a066410b828301c6076415082a7119e162c27c8108800320140008085039e00444a340b185022aec01d4085839e0044571802b00e5020e14d858b010901961408abb00c901fe14d84cd010901ce5a782cd04fd004640281cf0002008c57189d5057e26ea000c1d1039e0784008807309da00041da85e50b620a5c0f78b4501ad016e1e88471131622a2008c1cf0022201449f4011900a020c1a38011017607440e781e100e613b40008411038a06d44c889b90162016c066838d00fe26bc5a282cd119901fe1e883b50bc6176c23684a3094a11c42ef813b10b60a241f085f307ee0fe42ec85bb065e01fc35840cd85e203f428482b70e45020e0e788051372073c0e8807303c213b440289b5002200040da808301ba17b2016c86516c62b6a008c0bb03a2073c0f0807309da00041e881c5076e114449c84190bca155c2d880111152264401583df051e0a4c463899901da005a008c1d1039e)) (q (ReplayFast.packedGroup 6 0x15bc43d87cc81071f6c01481350d22020c3c6827d0f99020e3ed807d0fba028400d4081871a0e4c28284d70fad01f63ed8029026a006c2a3807d0f1a087440a863c80fb00643e8869106a6025444f402980362a3c3c6878500521f741d280c0805307b400c87d10d2202ac13c87cc80371ecc348801b0392035a00dc07d00521f5c041801b0fb901f609a807d07321f3203ec7b300321f4434883530f4a02fc06b401980321a4200dc3970f99006631e80810fb604ac00c801b0f66019407787dd0e7e0a1410a807d0f99006e13b801b0031020600c863d0126006e3d9873f0046035c3e387bd00360e343e989ad0101024e54780650f1a03bc04c87dc80530e3c3e6401b8da21f1a00cc13500521f7400d87b300321e5c0fc839b01ad006604987db00521f7409a801b0f6624342d085dd0b3e16442d2857103e61f3400c86e1016d024e01487dd026a006c3d981030f99006e3e6813500521f741cd812300b20d7404985d10b9e15942b688510f46006c04c878c803704d4049806d0f2e006c0fe873e805304d4014878d013a027c3d980a192ba18f204fc78d0f9a0d7405689eb03da07e43d18aa90f2d02763ed80290f1a04d41b487cd0126053c2e885d70aca169c51687b3013a1e5c10b83e90c790276100801a812f1f6c10080a9013e2c1c3e6402980520256104873e805304d43e680950f660d740da804d0122028404b821b0f2e02a400d8b070ac602dc287858d03b6146c0144097836a02843e687db08d2146c04e4019826a1f741ce87b30a6e07cc09287a3099e214404b822f09ea023c00c878c81af197c3e6835d0d2102fe3d980bf0f1a0a7c0f980d702221a4410981f90fb61bf43cb40d796161e5c0fb873e814b2b442ff83b10049026e05285110059021e046809a80ab015404340d58416022205fc25504a604d2033c53f017d00b61a6802c80af015c03340cd80ca012a065c54300ca2052063c0c70efd00be0c4817709aa00ba063c0150c5d03065418754817f11e412340bd80ca068205dcb590065026605d80bd06ce227c09a8099017e04ac31280c1043618fc1f9807d0c75030642b863c817f06d400a87c10f8d026605e80bf002a1e5c0548279013102fe05e8633015209e431d40bd817607b410682090e82209431240bb836a080c1b380bb0f66005431b40bb84d2026604c863a813b15cc04e407b962e050c54180f280cb00042ff8064807b00cc328403b8ca200ec1f44013802600f40d8405d807213fc02e808501fd0176213819d007313f427f858309fe131401c840308420f1c1de81c1003d00e61ed803907d201ec1f4803909fe017203dc49904f5017603d805c807313fc05d8039002d02ee27e84ff0b0502862b9804d0141005e00b88f9154e1b1205bc705009a011a02ec05d040d02ce1228224816314541c340a1814220144ce40a1857e268204ec04d03c101f61ad80ca80bb099c080402d81562c72007c1ed001e03bc03e400f805a10a4210800f011a07b4119402d874a003c046853f03da07c2007c1ed01de027402e8207074a03bc3ff8055001e03543338a8b01fa0a440f3802d039a06744d1874680bb07b407786c680ab2c4402a8150801f001c007805d0e5102760f680ef04f500d62478034810b0dd42a3858280f3130443f849500f10186035859d00c1020e29f808d131101be0e38b1880cf061c0b8402d805a07a202ac4ff0e9901460c48b2a8093192c213865080730d1c17b403787ae13ec2108055079100c659780510901008e01c8067025e008c024803700620b74521801e80cf07b401c806705322d140df8b5880cf019c00a813880cf00e40f6809d092a008c0594039814200e405f8085067e019c037818106c9019e402812f03da01dc2fe871b00ce020c0968b19027e151c59283bb0d19021633080b8807302840978263031e1c6c01c408381060212050c273031e04bc03b80670bfa07b400e88050142062c0f4849d0d1902861d88a8f06e9027600a86bb002a083c0fb86aa8137118c5564045802a01143be4087811a1b52022c015010e1b4c3f0820f0a7a0d9c022865f018e023c418882d088a0b5441c8391072620f4125872a813300543e6408d88f62c62043c087031e00543f04087802a208a041c199013901fe0cc827080f706640f140638332233a01cc1990071017e0cc884680b706640c940558332021a028c1990971013e0cc83fe806b066436c4031833200c2017c1990a5100b60a9819680570a54014c1bb037a0782010ca8916bd007e41480150c95006e0918b008033067c232800103ad005e021801c80230004541400980022b42002c0010bfd000e00a86788003002400181b50002017c00f805100aa00ac0e880f9000a0b345354005800a039c03d832d013500164c182c712e9000e00481d1005603e402f805500a2005c0088001039e06d4001808b09da039c0c0801b036e02dc0ac832500420c3452980db1409000e028805509da00240e8802b01f2007c02f80170002073c0da80030106039c0c0801b036e02dc0ac8a5b032a282406d8a548007014402a800903a200ac07c805f003e005c00081b5000a0064163895504a2000a00cc4ed01ce0604031801b036e05641958a03140e006405b8a008033006415d802880330cdc06c40058012074401580f9006a06d4000805500a2) (ReplayFast.packedGroup 5 0xf64d684390022112401e83ef10de2a541ed818c807b0044111403b935a008201ac0af008d00c600a80190e5a0964413402780fe0f5c018401780020892006c655004e00340328825001a019401d86d310760dd400b821500050036006812f112a00d2006c0190da6208c094872b001a20f412085a50ba600ec093400d904600643958259006a1b4c41882d5001a02da01dc3670da500d600c88230da620e401d872b04b20e4c01a403b90720064411812f007600f456e8816807b034c022403b8032208c369838d074a20f412d803586ce1e92010c0110039007e29f819d0336007c202804f0806124c038803a803f06740cd801f010a131200fc4f700cd003e046853f001e03bc140821b007a03742138447083a012401a80fb150e0082007c19d001e007c21c8043010e108c20e8055150e017c229836c8087007c21c881b006b108c20e8034807b194432783a510560322013c82d002a1932007c427011a1d1a001c62d004e1b8c01e8781001e1db4001801904ca14d40298825018e063c22d83690a661d243a885d10b9a15942fb859102d21d94036875f095212bc100804311e9009e01e8781001e1db40018053104a205406380190256009c3b284cf049e17bc3be402787ce009c5424053801e01943b6403d801e032c3b6400f8efa000c1ae800f00a61b8a007c003007a003c3c080a70e7d00f602c839707321dd43c0803d0dc5016644c800280a72bdc39f403d8006003c09783a5150e032c03b80fd0eda010c0478aef00a500e601c804b109100e600a8849017a00f44248b590a3208c403a815a805b151c59240298a32205200dc1510072086200cc7bd0d2200643e8812b06a6006c243853900521f743e6805902aa119c43987f70abe17443d987970f1a07b42e1806d0c1600b43d182fb0fae0b4409a86cf074202c2014c7cd0052006c29c84a10d2204ac00c87d1015605543fb836f0f661e342a1807d075a135c09a80970a0a141c583876b0f2e11dc02d89d103da07340f2407d8d22006c00c87d102aa1ecc250836f00520d4c3eb835105fa0e3c3d18a770baa055a014c0190fa2006c243869106a604ac1c6839f15561f343eb85d10b8600b200dc0190fa21a441a980ab0fb6006c2a38029026a01f43ee80810f46020c1c6839f0f9a1f5c068833313da17442e685c30b8a026a041c4d9026a1a4400c87d10a0a11ec23987cd0f16013411d83030eba1f5a040c07d0fba1f6c01481350036151c00c87d10d220d4c05580cf010602443c6847b01021f3419987d7073e2d72048c7db005204d400c87d10d220d4c09580ab0122024c2b280950189024e3ed8029026a))) (q (q (ReplayFast.packedGroup 4 0xba00fc03d0022007a028c03d00a1009e01e802680b300f401440038006194a00fc003003d003e001800e80af000c320405580060b4a029c00301fd0146001864e808b000c314403580060b7a018c0030c7100be00186508053000c0ce40238006066a00dc0030c91005600186428027000c311400b8006195a004c6590007000c54d80290172000c000800900aa00bc03540098006146c00a853f0026008c00d8003002217a444484d300122a6c09e83b100ca002c0c1816b061200d402240158046004c0018225031e0ec2009c0230036004c00a802f80ca000a00ac003002200540cb8225047e01a421f8521088608e2009c0290bfa000c00a805700a201dc09981971122087c059851f0a2a134c0f58013005d008e0008002803700a438d80030022136400d837b1112045200dc0290e36000c0378ae880070054001801b004600a4061401b80a6005400d882500aa0064018826504b61c6202ac0290e11014e014801d86ea0072025c0290095013e01e84628067010c0198191100a029436480a3004a11ec0e580d48067146c021401b811a006c11e4029817a00cc5a28029017500ce0198197168a08c201ccb41168a00e2023c545008d012601e8602808f005401e82d28087037401ec03d0083201401c403d802200f402089ad0445) (ReplayFast.packedGroup 3 0x6442a28049019a086c10e803300ae0114001801d006100460238191034615144028025002201e200ec26100f500460448023039604da007c00f00420044007853f043a0152007c805011a003c00f804d002a012c00e401f811a007c06e4023814a008a010c00d111d00760ae807303862d0200dc02b0e110036402803b004226b401b802f004e05741a3801d007a0044009800d00122bdc233801b005a002a01bc03d003100d61ba8052803b2a0c02c8a8f135a004400e402f80a200d45418051005e13dc01b402f80222b9c08580510a8610a402e80210282114c0174021935a0db4010403788ee00dc020402f807a)) (q (ReplayFast.packedGroup 2 0x240c0c088a48013004c13280088007000c00c40138006004a008c0030029002e001800a8013000c00440078052000e0018001000d000e0018034800f013c568804b163204f434f800700221524024805700c602d2008c0110006005a008c04f15a2012c012803f1632008c021819100c22d02001c0470022) (q (ReplayFast.packedGroup 1 0x14402800c800f014c000c78f0016012c0048001100a146c54d8007002204f409f8809035e006a004c8050016001c3c2800f001200e2006c00d0116) (ReplayFast.packedGroup 0 0x18001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15638 : (runProg 6 (evenMask 217) (s15638,get4 s15638 0) p15638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h48 h70 h76 h82 h84 h86 h88 h94 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u39 := (R u48 (R u40 (R u36 Z2035 36) 40) 48)
  have u38 := (R u48 (R u40 (R u36 Z2041 36) 40) 48)
  have u56 := (R u48 (R u40 (R u36 Z2047 36) 40) 48)
  have u8 := (R u48 (R u40 (R u36 Z2048 36) 40) 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s15638 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5601 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1404,Z7445,Z1404,Z1404⟩,(R u113 Z2731 113),Z3868⟩,⟨⟨(R u65 Z434 65),(R Z6482 u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1649 88),(R Z7852 u116 116),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R Z3012 u106 106),(R (R Z4939 u76 76) u86 86)⟩,⟨⟨(R u15 Z727 15),(R Z6830 u94 94),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2121,Z3224,Z5104⟩,⟨⟨Z1096,(R (R Z7031 u70 70) u116 116),Z1096,Z1096⟩,Z2329,Z3522,(R (R Z5311 u56 56) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5732 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1442 u84 84),(R Z7639 u94 94),(R Z1442 u84 84),(R Z1442 u84 84)⟩,Z2787,(R (R Z4752 u8 8) u86 86)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6680 u116 116),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1808,Z3071,(R Z4977 u76 76)⟩,⟨⟨Z758,Z6854,Z758,Z758⟩,Z2150,(R u127 Z3254 127),(R Z5160 u38 38)⟩,⟨⟨Z1259,(R Z7115 u116 116),Z1259,Z1259⟩,Z2383,Z3615,(R (R Z5356 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5990,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1502,(R Z7722 u94 94),Z1502,Z1502⟩,(R u127 Z2849 127),(R (R Z4818 u8 8) u39 39)⟩,⟨⟨Z585,(R Z6729 u70 70),Z585,Z585⟩,(R u40 (R u36 Z1831 36) 40),(R Z3119 u116 116),(R (R (R Z5021 u38 38) u39 39) u76 76)⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z6895 u70 70),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,Z2238,(R u127 Z3292 127),(R (R Z5206 u84 84) u86 86)⟩,⟨⟨Z1304,(R Z7149 u116 116),Z1304,Z1304⟩,(R u113 Z2528 113),Z3718,(R (R Z5389 u38 38) u86 86)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6160 u116 116),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1518,(R Z7760 u116 116),Z1518,Z1518⟩,(R u113 Z2956 113),(R (R Z4913 u39 39) u76 76)⟩,⟨⟨(R u79 Z659 79),Z6777,(R u79 Z659 79),(R u79 Z659 79)⟩,Z1923,(R u127 Z3166 127),(R Z5061 u84 84)⟩,⟨⟨Z980,(R (R Z6979 u70 70) u116 116),Z980,Z980⟩,(R u36 Z2257 36),Z3420,(R Z5245 u84 84)⟩,⟨⟨Z1382,Z7338,Z1382,Z1382⟩,(R u49 Z2597 49),Z3813,(R (R Z5491 u56 56) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5623 u38 38),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1408,(R Z7450 u116 116),Z1408,Z1408⟩,(R u113 Z2739 113),Z3880⟩,⟨⟨(R u65 Z447 65),Z6536,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u49 (R u1 Z1675 1) 49),(R u63 Z3025 63),(R (R (R Z4944 u39 39) u76 76) u86 86)⟩,⟨⟨(R u79 Z743 79),(R Z6837 u94 94),(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2134 u106 106),(R Z3228 u94 94),Z5114⟩,⟨⟨(R u88 Z1159 88),Z7062,(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2345,Z3560,(R (R Z5332 u39 39) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5793 u38 38) u39 39) u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1452,Z7647,Z1452,Z1452⟩,Z2796,(R (R (R Z4776 u8 8) u39 39) u84 84)⟩,⟨⟨(R u15 Z518 15),(R Z6708 u116 116),(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1815 u100 100),Z3086,(R Z4985 u76 76)⟩,⟨⟨(R u15 Z764 15),Z6873,(R u15 Z764 15),(R u15 Z764 15)⟩,Z2154,(R u127 Z3258 127),(R Z5172 u106 106)⟩,⟨⟨Z1268,(R (R Z7125 u94 94) u116 116),Z1268,Z1268⟩,(R (R Z2397 u106 106) u112 112),Z3620,(R (R Z5364 u38 38) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z6038 u70 70),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1506,(R Z7732 u94 94),Z1506,Z1506⟩,(R u88 Z2900 88),(R (R Z4856 u8 8) u56 56)⟩,⟨⟨Z590,Z6736,Z590,Z590⟩,(R u40 (R u36 Z1835 36) 40),(R Z3123 u116 116),(R (R Z5030 u39 39) u76 76)⟩,⟨⟨Z922,(R Z6920 u70 70),Z922,Z922⟩,(R u48 Z2243 48),(R u127 Z3299 127),(R (R Z5219 u56 56) u84 84)⟩,⟨⟨(R u82 Z1322 82),Z7162,(R u82 Z1322 82),(R u82 Z1322 82)⟩,(R u113 (R Z2540 u81 81) 113),Z3739,(R (R Z5396 u39 39) u86 86)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z6250 u94 94),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z7765,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2981,(R (R (R Z4921 u76 76) u84 84) u86 86)⟩,⟨⟨Z689,Z6784,Z689,Z689⟩,Z1967,Z3188,(R Z5076 u86 86)⟩,⟨⟨Z1025,(R Z6992 u70 70),Z1025,Z1025⟩,(R u48 Z2261 48),Z3439,(R (R Z5260 u39 39) u84 84)⟩,⟨⟨Z1392,Z7354,Z1392,Z1392⟩,(R u113 Z2633 113),Z3823,Z5531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1412,(R Z7486 u116 116),Z1412,Z1412⟩,Z2753,(R (R Z4191 u84 84) u86 86)⟩,⟨⟨Z471,(R Z6558 u116 116),Z471,Z471⟩,(R u113 (R u65 Z1701 65) 113),(R u127 Z3049 127),(R (R (R Z4949 u56 56) u76 76) u86 86)⟩,⟨⟨(R u79 Z747 79),Z6842,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2140,(R u63 Z3237 63),(R Z5135 u56 56)⟩,⟨⟨(R u88 Z1217 88),Z7097,(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R u48 Z2351 48),Z3589,(R Z5339 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5820 u39 39) u56 56) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1471,(R Z7685 u116 116),Z1471,Z1471⟩,(R Z2804 u86 86),(R (R Z4783 u8 8) u84 84)⟩,⟨⟨(R u79 Z551 79),(R (R Z6720 u70 70) u94 94),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u36 Z1822 36),Z3097,(R (R Z4995 u76 76) u106 106)⟩,⟨⟨(R u79 Z787 79),(R Z6881 u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,Z2159,(R u127 Z3263 127),(R (R Z5194 u84 84) u86 86)⟩,⟨⟨(R Z1286 u81 81),Z7129,(R Z1286 u81 81),(R Z1286 u81 81)⟩,(R u127 (R u79 Z2447 79) 127),Z3639,(R Z5368 u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6082 u70 70),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1510,Z7740,Z1510,Z1510⟩,(R u49 Z2921 49),(R (R (R Z4880 u8 8) u39 39) u56 56)⟩,⟨⟨(R u15 Z622 15),Z6742,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1871,(R u63 Z3140 63),(R (R Z5037 u76 76) u106 106)⟩,⟨⟨Z960,(R (R Z6929 u70 70) u116 116),Z960,Z960⟩,(R u48 Z2248 48),Z3328,(R (R Z5232 u56 56) u84 84)⟩,⟨⟨(R u82 Z1329 82),(R Z7167 u116 116),(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R u49 Z2546 49),Z3760,(R (R Z5405 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z6290,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7788 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2990,(R (R (R Z4928 u38 38) u76 76) u84 84)⟩,⟨⟨Z695,(R Z6815 u116 116),Z695,Z695⟩,(R (R Z1976 u70 70) u104 104),Z3197,(R (R Z5081 u86 86) u106 106)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z6997 u70 70),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R (R (R Z2292 u76 76) u100 100) u106 106),Z3456,(R Z5267 u84 84)⟩,⟨⟨Z1396,(R Z7389 u116 116),Z1396,Z1396⟩,(R Z2645 u116 116),Z3848,(R Z5557 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5717 u38 38) u39 39),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1424,(R Z7594 u116 116),Z1424,Z1424⟩,(R Z2778 u38 38),(R (R (R Z4744 u8 8) u76 76) u106 106)⟩,⟨⟨Z483,Z6610,Z483,Z483⟩,(R Z1737 u38 38),(R u127 Z3057 127),(R Z4968 u76 76)⟩,⟨⟨(R u79 Z751 79),Z6846,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2146,(R u127 Z3250 127),(R Z5145 u56 56)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z7103,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R u48 Z2361 48),Z3598,(R Z5350 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5844 u56 56) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1495 u94 94),(R (R Z7694 u94 94) u116 116),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u127 Z2840 127),(R (R (R Z4791 u8 8) u39 39) u86 86)⟩,⟨⟨(R Z562 u76 76),(R Z6725 u70 70),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u36 Z1826 36),Z3109,(R Z5006 u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6888 u70 70),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2223,(R u63 (R u48 Z3270 48) 63),(R (R (R Z5200 u39 39) u84 84) u86 86)⟩,⟨⟨Z1292,(R Z7134 u116 116),Z1292,Z1292⟩,(R u49 Z2524 49),Z3707,(R (R (R Z5382 u38 38) u39 39) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6106,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1514,Z7755,Z1514,Z1514⟩,(R u113 Z2947 113),(R (R Z4902 u8 8) u56 56)⟩,⟨⟨(R u79 Z647 79),Z6747,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1905,(R u127 Z3154 127),(R Z5045 u76 76)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6961 u70 70),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R u48 (R u36 Z2253 36) 48),Z3380,(R (R Z5238 u38 38) u84 84)⟩,⟨⟨Z1343,Z7295,Z1343,Z1343⟩,(R u113 Z2573 113),Z3765,(R Z5411 u86 86)⟩⟩,⟨⟨⟨Z406,Z6430,Z406,Z406⟩,⟨(R Z1628 u24 24),Z7836,(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z3002,(R (R (R Z4934 u56 56) u76 76) u84 84)⟩,⟨⟨(R Z720 u94 94),Z6824,(R Z720 u94 94),(R Z720 u94 94)⟩,Z2029,Z3211,(R Z5086 u86 86)⟩,⟨⟨(R Z1075 u81 81),(R (R Z7006 u70 70) u116 116),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R Z2318 u47 47),Z3506,(R (R (R Z5289 u39 39) u56 56) u84 84)⟩,⟨⟨Z1400,(R Z7431 u116 116),Z1400,Z1400⟩,(R u49 Z2705 49),Z3861,Z5579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5605 u56 56),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1405,Z7447,Z1405,Z1405⟩,(R u113 Z2732 113),Z3874⟩,⟨⟨(R u65 Z437 65),(R Z6494 u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u88 Z1650 88),(R Z3015 u106 106),(R (R Z4940 u76 76) u86 86)⟩,⟨⟨(R u15 Z731 15),(R Z6834 u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z2130 u106 106),(R Z3225 u94 94),(R Z5108 u106 106)⟩,⟨⟨Z1129,(R (R Z7034 u70 70) u116 116),Z1129,Z1129⟩,Z2330,Z3524,(R Z5316 u86 86)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5735 u56 56) u106 106),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z7640 u94 94) u116 116),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2790,(R (R Z4765 u8 8) u56 56)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z6682,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R Z1812 u100 100),Z3073,(R Z4980 u76 76)⟩,⟨⟨(R u15 Z759 15),Z6855,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2151,(R u127 Z3255 127),(R Z5164 u38 38)⟩,⟨⟨Z1260,Z7116,Z1260,Z1260⟩,Z2384,Z3616,(R (R Z5360 u56 56) u86 86)⟩⟩,⟨⟨⟨Z141,Z5992,Z141,Z141⟩,⟨Z1503,(R (R Z7724 u94 94) u116 116),Z1503,Z1503⟩,(R u127 Z2850 127),(R (R Z4823 u8 8) u56 56)⟩,⟨⟨Z587,(R Z6730 u70 70),Z587,Z587⟩,(R u36 Z1832 36),Z3120,(R (R (R Z5022 u38 38) u76 76) u106 106)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z6896 u70 70),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,Z2240,(R u127 Z3294 127),(R (R Z5207 u84 84) u86 86)⟩,⟨⟨Z1307,Z7158,Z1307,Z1307⟩,(R u113 Z2530 113),Z3719,(R (R (R Z5390 u39 39) u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u38 38),Z6234,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1519,Z7761,Z1519,Z1519⟩,(R u113 Z2958 113),(R (R Z4914 u76 76) u106 106)⟩,⟨⟨(R u79 Z660 79),Z6781,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1955,Z3175,(R (R Z5070 u56 56) u84 84)⟩,⟨⟨Z990,(R Z6980 u70 70),Z990,Z990⟩,Z2258,Z3432,(R Z5246 u84 84)⟩,⟨⟨Z1388,Z7341,Z1388,Z1388⟩,(R u49 Z2598 49),Z3814,Z5510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5629 u39 39) u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1409,Z7451,Z1409,Z1409⟩,(R u113 Z2743 113),Z3881⟩,⟨⟨(R u65 Z450 65),Z6538,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u49 (R u1 Z1678 1) 49),(R u63 Z3036 63),(R (R (R Z4945 u76 76) u86 86) u106 106)⟩,⟨⟨(R u79 Z744 79),(R Z6838 u94 94),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2137,(R Z3229 u94 94),Z5115⟩,⟨⟨(R u88 Z1162 88),Z7067,(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2347,Z3561,(R (R Z5333 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5797 u38 38) u106 106),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1464,(R Z7649 u116 116),Z1464,Z1464⟩,(R Z2801 u86 86),(R (R (R Z4777 u8 8) u84 84) u106 106)⟩,⟨⟨(R u15 Z519 15),(R Z6713 u70 70),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1817,Z3094,(R (R Z4988 u56 56) u76 76)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z6875 u116 116),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,Z2155,(R u127 Z3259 127),(R (R Z5175 u56 56) u106 106)⟩,⟨⟨(R Z1282 u81 81),(R Z7126 u94 94),(R Z1282 u81 81),(R Z1282 u81 81)⟩,(R (R Z2400 u106 106) u112 112),Z3632,(R (R Z5365 u39 39) u86 86)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z6054 u70 70),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1507,Z7736,Z1507,Z1507⟩,(R (R Z2906 u104 104) u116 116),(R (R (R Z4868 u8 8) u38 38) u39 39)⟩,⟨⟨Z591,(R Z6737 u94 94),Z591,Z591⟩,(R u40 (R u36 Z1836 36) 40),Z3124,(R (R Z5031 u39 39) u76 76)⟩,⟨⟨Z936,(R (R Z6921 u70 70) u94 94),Z936,Z936⟩,Z2245,Z3317,(R Z5222 u84 84)⟩,⟨⟨(R u82 Z1323 82),Z7163,(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R u49 Z2542 49),Z3756,(R (R Z5397 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u79 Z335 79),Z6254,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7766 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2984,(R (R Z4923 u76 76) u84 84)⟩,⟨⟨Z690,(R Z6790 u116 116),Z690,Z690⟩,(R (R Z1972 u70 70) u104 104),Z3194,(R Z5077 u86 86)⟩,⟨⟨Z1046,(R Z6993 u70 70),Z1046,Z1046⟩,(R u36 Z2262 36),Z3451,(R (R Z5261 u84 84) u106 106)⟩,⟨⟨Z1393,Z7356,Z1393,Z1393⟩,(R u113 Z2634 113),Z3842,(R Z5533 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5662,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1413,(R Z7578 u94 94),Z1413,Z1413⟩,(R (R Z2774 u38 38) u56 56),(R (R (R Z4734 u8 8) u76 76) u84 84)⟩,⟨⟨Z472,(R Z6560 u116 116),Z472,Z472⟩,(R u113 (R u65 Z1704 65) 113),(R u127 Z3050 127),(R (R Z4950 u76 76) u86 86)⟩,⟨⟨(R u79 Z748 79),Z6843,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2143,(R u63 (R Z3247 u47 47) 63),Z5136⟩,⟨⟨(R u88 Z1218 88),Z7098,(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u48 Z2352 48),Z3591,(R Z5340 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5821 u39 39) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1492,(R Z7688 u94 94),Z1492,Z1492⟩,(R Z2805 u86 86),(R (R Z4786 u8 8) u86 86)⟩,⟨⟨(R u79 Z555 79),(R Z6721 u70 70),(R u79 Z555 79),(R u79 Z555 79)⟩,(R u40 (R u36 Z1823 36) 40),Z3100,(R Z5001 u76 76)⟩,⟨⟨(R u79 Z792 79),(R Z6882 u116 116),(R u79 Z792 79),(R u79 Z792 79)⟩,(R Z2212 u47 47),(R u63 Z3265 63),(R (R Z5195 u84 84) u86 86)⟩,⟨⟨(R Z1287 u81 81),Z7131,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u48 (R Z2477 u47 47) 48),Z3641,(R (R Z5370 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z6090 u70 70) u116 116),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1511,Z7743,Z1511,Z1511⟩,(R u113 Z2940 113),(R (R Z4882 u8 8) u39 39)⟩,⟨⟨(R u15 Z634 15),Z6744,(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R Z1894 u38 38) u39 39),(R u127 Z3151 127),(R (R (R Z5039 u56 56) u76 76) u106 106)⟩,⟨⟨Z961,(R Z6934 u70 70),Z961,Z961⟩,(R u48 Z2249 48),Z3372,(R Z5233 u84 84)⟩,⟨⟨Z1330,Z7169,Z1330,Z1330⟩,(R u49 Z2547 49),Z3762,(R Z5406 u86 86)⟩⟩,⟨⟨⟨(R u88 Z385 88),Z6310,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7794 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2992,(R (R (R Z4929 u39 39) u76 76) u84 84)⟩,⟨⟨Z704,Z6816,Z704,Z704⟩,(R Z2025 u104 104),Z3198,(R Z5082 u86 86)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R (R Z6998 u70 70) u116 116),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R (R (R Z2293 u76 76) u100 100) u112 112),Z3458,(R (R (R Z5277 u38 38) u39 39) u84 84)⟩,⟨⟨Z1397,(R Z7395 u116 116),Z1397,Z1397⟩,(R u36 Z2667 36),Z3854,(R Z5564 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5723 u38 38),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1427,Z7595,Z1427,Z1427⟩,(R (R Z2779 u38 38) u56 56),(R (R Z4745 u8 8) u76 76)⟩,⟨⟨Z484,Z6654,Z484,Z484⟩,(R (R Z1762 u100 100) u106 106),(R u127 Z3061 127),(R (R Z4970 u38 38) u76 76)⟩,⟨⟨(R u79 Z752 79),Z6847,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2147,(R u127 Z3251 127),Z5146⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z7107 u94 94),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u48 Z2364 48),Z3602,(R Z5351 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5850 u56 56) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1496 u94 94),(R Z7695 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u127 Z2841 127),(R (R (R Z4792 u8 8) u86 86) u106 106)⟩,⟨⟨Z579,(R Z6726 u70 70),Z579,Z579⟩,(R u36 Z1828 36),Z3113,(R (R Z5009 u56 56) u76 76)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6889 u70 70),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2224,(R u63 Z3271 63),(R (R (R Z5201 u84 84) u86 86) u106 106)⟩,⟨⟨Z1294,Z7135,Z1294,Z1294⟩,(R u113 Z2525 113),Z3713,(R (R Z5384 u38 38) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6129,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1515,(R Z7756 u116 116),Z1515,Z1515⟩,(R u113 Z2952 113),(R (R Z4905 u76 76) u86 86)⟩,⟨⟨(R u79 Z648 79),Z6764,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1906,(R u127 Z3162 127),(R Z5050 u76 76)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z6971 u70 70) u94 94),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R u48 Z2254 48),Z3412,(R (R Z5239 u39 39) u84 84)⟩,⟨⟨Z1364,(R Z7296 u94 94),Z1364,Z1364⟩,(R u113 (R u82 Z2574 82) 113),Z3767,(R (R Z5415 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z6454,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1629,(R Z7841 u116 116),Z1629,Z1629⟩,Z3004,(R (R Z4935 u76 76) u84 84)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z6826 u116 116),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,Z2083,Z3214,(R Z5087 u86 86)⟩,⟨⟨Z1084,(R Z7007 u70 70),Z1084,Z1084⟩,(R Z2319 u47 47),Z3510,(R (R Z5292 u84 84) u106 106)⟩,⟨⟨Z1401,Z7432,Z1401,Z1401⟩,(R u49 Z2706 49),Z3863,(R Z5584 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5606,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1406,Z7448,Z1406,Z1406⟩,(R u113 Z2733 113),Z3875⟩,⟨⟨(R u65 Z440 65),(R Z6514 u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1655 u94 94),(R Z3016 u106 106),(R (R Z4941 u76 76) u86 86)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z6835 u94 94),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,(R Z2131 u106 106),(R Z3226 u94 94),(R Z5112 u56 56)⟩,⟨⟨(R u88 Z1156 88),Z7056,(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2339,Z3553,(R Z5328 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5750 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z7641 u94 94),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,Z2791,(R (R (R Z4768 u8 8) u84 84) u86 86)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6686,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R Z1813 u100 100),Z3082,(R (R Z4982 u38 38) u76 76)⟩,⟨⟨(R u15 Z761 15),Z6862,(R u15 Z761 15),(R u15 Z761 15)⟩,Z2152,(R u127 Z3256 127),(R (R Z5169 u39 39) u56 56)⟩,⟨⟨Z1262,(R Z7118 u94 94),Z1262,Z1262⟩,Z2394,Z3618,(R Z5361 u86 86)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z6010,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1504,(R Z7728 u94 94),Z1504,Z1504⟩,(R u127 Z2852 127),(R Z4824 u8 8)⟩,⟨⟨Z588,Z6733,Z588,Z588⟩,(R u36 Z1833 36),(R Z3121 u116 116),(R (R Z5024 u38 38) u76 76)⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z6898 u70 70) u116 116),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,Z2241,(R u127 Z3295 127),(R Z5210 u84 84)⟩,⟨⟨(R u82 Z1316 82),Z7159,(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R u113 Z2531 113),Z3733,(R (R Z5391 u39 39) u86 86)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z6242,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1520,Z7762,Z1520,Z1520⟩,Z2965,(R Z4916 u76 76)⟩,⟨⟨Z676,(R Z6782 u94 94),Z676,Z676⟩,Z1956,Z3177,(R Z5074 u86 86)⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R (R (R Z6989 u70 70) u94 94) u116 116),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,(R u48 (R u36 Z2259 36) 48),Z3434,(R (R Z5255 u56 56) u84 84)⟩,⟨⟨Z1389,(R (R Z7350 u94 94) u116 116),Z1389,Z1389⟩,(R u49 Z2607 49),Z3816,Z5521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5654 u38 38),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1410,(R Z7458 u116 116),Z1410,Z1410⟩,(R u113 Z2744 113),Z3882⟩,⟨⟨(R u65 Z452 65),Z6546,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u49 (R u1 Z1679 1) 49),(R u63 Z3037 63),(R (R Z4946 u76 76) u86 86)⟩,⟨⟨(R u79 Z745 79),Z6839,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2138,(R u63 Z3232 63),Z5127⟩,⟨⟨Z1181,(R Z7071 u94 94),Z1181,Z1181⟩,Z2348,Z3572,(R (R Z5337 u56 56) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5799 u38 38) u56 56) u106 106),Z88,Z88⟩,⟨Z1465,(R Z7657 u116 116),Z1465,Z1465⟩,(R Z2802 u86 86),(R (R (R Z4781 u8 8) u56 56) u84 84)⟩,⟨⟨(R u15 Z531 15),(R Z6715 u70 70),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u40 (R u36 Z1819 36) 40),Z3095,(R Z4989 u76 76)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z6876,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,Z2156,(R u127 Z3260 127),(R Z5191 u56 56)⟩,⟨⟨(R Z1283 u81 81),(R Z7127 u94 94),(R Z1283 u81 81),(R Z1283 u81 81)⟩,(R u127 (R u79 Z2443 79) 127),Z3635,(R (R Z5366 u86 86) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R Z6058 u70 70) u94 94),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1508,(R Z7738 u116 116),Z1508,Z1508⟩,Z2912,(R (R (R Z4869 u8 8) u38 38) u106 106)⟩,⟨⟨Z618,Z6738,Z618,Z618⟩,(R u40 (R u36 Z1837 36) 40),(R u63 Z3127 63),(R (R (R Z5033 u39 39) u56 56) u76 76)⟩,⟨⟨Z937,(R Z6922 u70 70),Z937,Z937⟩,Z2246,Z3319,(R Z5224 u84 84)⟩,⟨⟨Z1324,Z7165,Z1324,Z1324⟩,(R u49 Z2543 49),Z3758,(R (R (R Z5400 u56 56) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z6282 u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7767 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2987,(R (R Z4924 u76 76) u84 84)⟩,⟨⟨Z691,Z6792,Z691,Z691⟩,(R (R Z1973 u70 70) u104 104),Z3195,(R (R Z5079 u38 38) u86 86)⟩,⟨⟨Z1048,(R Z6995 u70 70),Z1048,Z1048⟩,(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),Z3452,(R (R Z5265 u56 56) u84 84)⟩,⟨⟨Z1394,Z7361,Z1394,Z1394⟩,(R u113 Z2635 113),Z3845,Z5540⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z5679 u38 38),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1414,(R Z7586 u94 94),Z1414,Z1414⟩,(R (R Z2776 u38 38) u56 56),(R (R (R Z4735 u8 8) u76 76) u86 86)⟩,⟨⟨Z475,Z6562,Z475,Z475⟩,(R u113 (R u65 Z1705 65) 113),(R u127 Z3051 127),(R (R Z4951 u76 76) u86 86)⟩,⟨⟨(R u79 Z749 79),Z6844,(R u79 Z749 79),(R u79 Z749 79)⟩,Z2144,(R u127 Z3248 127),Z5137⟩,⟨⟨(R u88 Z1228 88),Z7101,(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2355,Z3593,(R Z5341 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5825 u39 39) u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1493,(R Z7691 u94 94),Z1493,Z1493⟩,(R u127 Z2834 127),(R (R Z4787 u8 8) u86 86)⟩,⟨⟨(R u79 Z556 79),(R Z6722 u70 70),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u40 (R u36 Z1824 36) 40),Z3101,(R (R Z5003 u38 38) u76 76)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6885 u70 70),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R Z2214 u47 47),(R u63 (R u48 Z3267 48) 63),(R (R Z5196 u84 84) u86 86)⟩,⟨⟨Z1288,Z7132,Z1288,Z1288⟩,(R u49 Z2510 49),Z3661,(R Z5371 u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6092 u70 70) u116 116),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1512,(R Z7745 u116 116),Z1512,Z1512⟩,(R u113 Z2943 113),(R (R (R Z4886 u8 8) u56 56) u106 106)⟩,⟨⟨(R u79 Z645 79),(R Z6745 u116 116),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1899,(R u127 Z3152 127),(R (R Z5040 u76 76) u106 106)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6936 u70 70),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R u36 Z2251 36),Z3376,(R Z5235 u84 84)⟩,⟨⟨(R u82 Z1334 82),(R Z7170 u116 116),(R u82 Z1334 82),(R u82 Z1334 82)⟩,(R u49 Z2549 49),Z3763,(R Z5407 u86 86)⟩⟩,⟨⟨⟨(R u88 Z396 88),Z6330,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7795 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2995,(R (R (R Z4930 u76 76) u84 84) u106 106)⟩,⟨⟨Z710,(R Z6818 u94 94),Z710,Z710⟩,(R Z2027 u104 104),Z3200,(R Z5083 u86 86)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z6999 u70 70),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),Z3465,(R (R (R Z5282 u38 38) u56 56) u84 84)⟩,⟨⟨Z1398,Z7413,Z1398,Z1398⟩,Z2700,Z3858,(R (R Z5569 u56 56) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z5724 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1433,Z7596,Z1433,Z1433⟩,Z2781,(R (R Z4749 u8 8) u76 76)⟩,⟨⟨Z491,(R Z6664 u116 116),Z491,Z491⟩,(R Z1763 u106 106),(R u127 Z3062 127),(R (R Z4972 u76 76) u106 106)⟩,⟨⟨(R u79 Z754 79),Z6851,(R u79 Z754 79),(R u79 Z754 79)⟩,Z2148,(R u127 Z3252 127),Z5147⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z7108,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,Z2367,Z3613,(R Z5352 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5851 u56 56) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1497 u94 94),(R Z7696 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u127 Z2846 127),(R (R (R Z4796 u8 8) u56 56) u86 86)⟩,⟨⟨Z580,(R Z6727 u70 70),Z580,Z580⟩,(R u40 (R u36 Z1829 36) 40),Z3116,(R Z5010 u76 76)⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R Z6890 u70 70) u94 94),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,Z2225,(R u63 (R u48 Z3274 48) 63),(R (R Z5202 u84 84) u86 86)⟩,⟨⟨Z1295,Z7136,Z1295,Z1295⟩,(R u113 Z2526 113),Z3715,(R (R (R Z5387 u38 38) u56 56) u86 86)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z6130,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1516,Z7758,Z1516,Z1516⟩,(R u113 Z2953 113),(R Z4910 u76 76)⟩,⟨⟨(R u79 Z656 79),(R Z6768 u94 94),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1919,(R u127 Z3163 127),(R (R Z5054 u56 56) u76 76)⟩,⟨⟨Z978,(R Z6977 u70 70),Z978,Z978⟩,(R u48 Z2255 48),Z3417,(R (R Z5240 u84 84) u106 106)⟩,⟨⟨Z1366,(R Z7304 u116 116),Z1366,Z1366⟩,(R u113 (R u82 Z2576 82) 113),Z3774,(R (R Z5416 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z6474,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1630 u24 24),Z7845,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z3006,(R (R Z4936 u76 76) u84 84)⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z6827,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,Z2084,Z3217,Z5090⟩,⟨⟨Z1085,(R Z7026 u70 70),Z1085,Z1085⟩,Z2326,Z3517,(R (R (R Z5295 u56 56) u84 84) u106 106)⟩,⟨⟨Z1402,(R (R Z7441 u94 94) u116 116),Z1402,Z1402⟩,(R u49 Z2707 49),Z3864,Z5586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5607,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1407,Z7449,Z1407,Z1407⟩,(R u113 Z2738 113),Z3879⟩,⟨⟨(R u65 Z441 65),(R (R Z6524 u94 94) u116 116),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u49 (R u1 Z1669 1) 49),(R u63 Z3024 63),(R (R (R Z4943 u38 38) u76 76) u86 86)⟩,⟨⟨(R u79 Z742 79),(R (R Z6836 u94 94) u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,(R Z2133 u106 106),(R Z3227 u94 94),Z5113⟩,⟨⟨(R u88 Z1158 88),Z7058,(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2344,Z3557,(R Z5329 u86 86)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z5751 u56 56),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1447,Z7643,Z1447,Z1447⟩,Z2793,(R (R Z4770 u8 8) u84 84)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z6692 u116 116),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R Z1814 u100 100),Z3085,(R (R Z4984 u76 76) u106 106)⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z6870,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,Z2153,(R u127 Z3257 127),(R Z5171 u39 39)⟩,⟨⟨Z1265,(R Z7119 u94 94),Z1265,Z1265⟩,(R (R Z2395 u106 106) u112 112),Z3619,(R Z5362 u86 86)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z6012,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1505,(R (R Z7730 u94 94) u116 116),Z1505,Z1505⟩,(R u88 Z2889 88),(R (R Z4852 u8 8) u106 106)⟩,⟨⟨Z589,Z6735,Z589,Z589⟩,(R u36 Z1834 36),(R Z3122 u116 116),(R (R Z5027 u38 38) u76 76)⟩,⟨⟨Z917,(R Z6900 u70 70),Z917,Z917⟩,Z2242,(R u127 Z3297 127),(R Z5211 u84 84)⟩,⟨⟨Z1318,(R Z7160 u116 116),Z1318,Z1318⟩,(R u113 Z2534 113),Z3735,(R (R (R Z5394 u39 39) u56 56) u86 86)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z6246,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1525,(R Z7763 u116 116),Z1525,Z1525⟩,Z2977,(R Z4920 u76 76)⟩,⟨⟨Z688,Z6783,Z688,Z688⟩,Z1958,Z3182,(R Z5075 u86 86)⟩,⟨⟨Z1023,(R (R Z6990 u70 70) u94 94),Z1023,Z1023⟩,(R u48 (R u36 Z2260 36) 48),Z3437,(R (R Z5259 u38 38) u84 84)⟩,⟨⟨Z1390,(R Z7351 u94 94),Z1390,Z1390⟩,(R u113 Z2632 113),Z3817,Z5530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5660 u56 56),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1411,Z7459,Z1411,Z1411⟩,(R u113 Z2745 113),Z3885⟩,⟨⟨Z459,Z6552,Z459,Z459⟩,(R u113 (R u65 Z1695 65) 113),(R u127 Z3045 127),(R (R Z4947 u76 76) u86 86)⟩,⟨⟨(R u79 Z746 79),Z6840,(R u79 Z746 79),(R u79 Z746 79)⟩,Z2139,(R u63 Z3233 63),(R Z5129 u38 38)⟩,⟨⟨(R u88 Z1216 88),Z7072,(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u48 Z2349 48),Z3575,(R Z5338 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5817 u39 39) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1470,(R Z7679 u116 116),Z1470,Z1470⟩,(R Z2803 u86 86),(R (R Z4782 u8 8) u84 84)⟩,⟨⟨(R u79 Z550 79),(R Z6719 u70 70),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u36 Z1821 36),Z3096,(R Z4990 u76 76)⟩,⟨⟨(R u79 Z786 79),Z6880,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2158,(R u127 Z3261 127),(R (R Z5193 u84 84) u86 86)⟩,⟨⟨(R Z1285 u81 81),Z7128,(R Z1285 u81 81),(R Z1285 u81 81)⟩,(R u127 (R u79 Z2446 79) 127),Z3637,(R Z5367 u86 86)⟩⟩,⟨⟨⟨Z194,(R Z6062 u70 70),Z194,Z194⟩,⟨Z1509,Z7739,Z1509,Z1509⟩,(R u49 Z2920 49),(R (R (R Z4873 u8 8) u38 38) u56 56)⟩,⟨⟨(R u15 Z621 15),Z6739,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u36 Z1838 36),(R u63 Z3128 63),(R (R Z5035 u39 39) u76 76)⟩,⟨⟨Z940,(R Z6928 u70 70),Z940,Z940⟩,(R u48 (R u36 Z2247 36) 48),Z3324,(R (R Z5226 u38 38) u84 84)⟩,⟨⟨(R u82 Z1328 82),Z7166,(R u82 Z1328 82),(R u82 Z1328 82)⟩,(R u49 Z2544 49),Z3759,(R (R Z5401 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z6286,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7768,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2989,(R (R Z4926 u76 76) u84 84)⟩,⟨⟨Z694,Z6808,Z694,Z694⟩,(R (R Z1974 u70 70) u104 104),Z3196,(R (R Z5080 u39 39) u86 86)⟩,⟨⟨Z1063,(R Z6996 u70 70),Z1063,Z1063⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3454,(R Z5266 u84 84)⟩,⟨⟨Z1395,Z7387,Z1395,Z1395⟩,(R u113 Z2636 113),Z3847,Z5541⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5690 u56 56) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1421,Z7589,Z1421,Z1421⟩,(R (R Z2777 u38 38) u56 56),(R (R Z4737 u8 8) u76 76)⟩,⟨⟨Z478,Z6566,Z478,Z478⟩,Z1712,(R u127 Z3056 127),(R Z4966 u76 76)⟩,⟨⟨(R u79 Z750 79),(R Z6845 u116 116),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2145,(R u127 Z3249 127),(R Z5139 u38 38)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z7102,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R u48 Z2360 48),Z3595,(R (R Z5349 u56 56) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5835 u39 39) u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1494 u94 94),(R Z7692 u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u127 Z2837 127),(R (R Z4788 u8 8) u86 86)⟩,⟨⟨(R u79 Z557 79),(R Z6723 u70 70),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u40 (R u36 Z1825 36) 40),Z3107,(R (R Z5005 u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6886 u70 70),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2217,(R u63 Z3268 63),(R (R Z5197 u84 84) u86 86)⟩,⟨⟨Z1291,Z7133,Z1291,Z1291⟩,(R u49 Z2518 49),Z3697,(R Z5372 u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6098 u70 70),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1513,Z7754,Z1513,Z1513⟩,(R u113 Z2946 113),(R (R Z4901 u8 8) u56 56)⟩,⟨⟨(R u79 Z646 79),Z6746,(R u79 Z646 79),(R u79 Z646 79)⟩,Z1901,(R u127 Z3153 127),(R (R Z5041 u76 76) u106 106)⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z6943 u70 70) u116 116),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,Z2252,Z3378,(R Z5236 u84 84)⟩,⟨⟨(R Z1337 u94 94),(R Z7171 u116 116),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u113 Z2572 113),Z3764,(R (R Z5409 u56 56) u86 86)⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u104 104),Z6410,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1606,Z7833,Z1606,Z1606⟩,Z2998,(R (R Z4931 u76 76) u84 84)⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z6819,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,(R Z2028 u104 104),Z3208,(R (R Z5085 u56 56) u86 86)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z7000 u70 70),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,Z2295,Z3500,(R (R Z5283 u38 38) u84 84)⟩,⟨⟨Z1399,(R Z7423 u94 94),Z1399,Z1399⟩,(R u49 Z2701 49),Z3860,(R Z5570 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5729 u39 39) u56 56),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z7631 u116 116),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,Z2782,(R (R Z4751 u8 8) u84 84)⟩,⟨⟨Z502,(R Z6678 u116 116),Z502,Z502⟩,Z1765,(R u127 Z3063 127),(R Z4974 u76 76)⟩,⟨⟨(R u79 Z757 79),(R Z6853 u116 116),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2149,(R u127 Z3253 127),(R (R Z5158 u38 38) u106 106)⟩,⟨⟨Z1235,Z7114,Z1235,Z1235⟩,Z2382,Z3614,(R (R Z5354 u38 38) u86 86)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5985 u94 94),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1501,(R (R Z7702 u94 94) u116 116),Z1501,Z1501⟩,(R u127 Z2847 127),(R (R Z4797 u8 8) u86 86)⟩,⟨⟨Z581,(R (R Z6728 u70 70) u116 116),Z581,Z581⟩,(R u40 (R u36 Z1830 36) 40),(R Z3118 u116 116),(R Z5011 u76 76)⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z6891 u70 70),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,Z2236,(R u127 Z3291 127),(R (R (R Z5205 u56 56) u84 84) u86 86)⟩,⟨⟨Z1298,(R Z7142 u116 116),Z1298,Z1298⟩,(R u113 Z2527 113),Z3716,(R (R Z5388 u38 38) u86 86)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6150,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1517,Z7759,Z1517,Z1517⟩,(R u113 Z2955 113),(R (R Z4912 u38 38) u76 76)⟩,⟨⟨(R u79 Z658 79),Z6774,(R u79 Z658 79),(R u79 Z658 79)⟩,Z1922,(R u127 Z3165 127),(R (R Z5057 u84 84) u86 86)⟩,⟨⟨Z979,(R Z6978 u70 70),Z979,Z979⟩,(R u36 Z2256 36),Z3418,(R (R Z5244 u56 56) u84 84)⟩,⟨⟨Z1376,(R Z7332 u94 94),Z1376,Z1376⟩,(R u113 (R u82 Z2577 82) 113),Z3810,(R Z5417 u86 86)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z6476,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1631 u24 24),(R Z7850 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z3009,(R (R Z4938 u76 76) u86 86)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z6829 u94 94),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,Z2108,Z3220,Z5103⟩,⟨⟨Z1086,(R (R Z7028 u70 70) u116 116),Z1086,Z1086⟩,Z2328,Z3521,(R (R Z5310 u56 56) u84 84)⟩,⟨⟨Z1403,Z7444,Z1403,Z1403⟩,(R u113 Z2727 113),Z3866,(R Z5599 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15638 ok15638)
