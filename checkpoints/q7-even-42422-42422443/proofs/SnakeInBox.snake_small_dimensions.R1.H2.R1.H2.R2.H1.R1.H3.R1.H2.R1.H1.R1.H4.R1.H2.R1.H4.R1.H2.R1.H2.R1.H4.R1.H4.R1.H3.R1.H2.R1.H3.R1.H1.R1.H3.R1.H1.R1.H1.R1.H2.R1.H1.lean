import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211601) (lf 972888576092618812) (lf 90117)) (node (lf 160535408967717) (lf 9297996781644673400884) (lf 160535408967717) (lf 160535408967717)) (node (lf 14698504331) (lf 105014769451050) (lf 14698504331) (lf 14698504331)) (node (lf 8855513644349823500462) (lf 6789203536828359393292) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5033287691) (lf 3506553) (lf 5033287691) (lf 5033287691)) (node (lf 11289920813158069854226) (lf 9298086864632337252424) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14430134423) (lf 107758515519556) (lf 14430134423) (lf 14430134423)) (node (lf 13872528069060857757752) (lf 945837291111677972) (lf 13872528069060857757752) (lf 13872528069060857757752))) (node (node (lf 12013707411) (lf 138548129792016) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 945830694914506760) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843297) (lf 1098997064119607384) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 120952453726244) (lf 2023663) (lf 2023663))) (node (node (lf 8043618171440365453450) (lf 102266661453876) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 1004413777510744084) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584161865) (lf 7231952413996934955016) (lf 7584161865) (lf 7584161865)) (node (lf 3440927) (lf 97861904072754) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 1099005860212703292) (lf 4630585349)) (node (lf 126456052433063) (lf 131953475846196) (lf 126456052433063) (lf 126456052433063)) (node (lf 129757137682572) (lf 1004410480989077554) (lf 129757137682572) (lf 129757137682572)) (node (lf 7852679251) (lf 1044912086343712780) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206980094371930122) (lf 6715317483540607893520) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 31339638579237) (lf 131955220676686) (lf 31339638579237) (lf 31339638579237)) (node (lf 15034163400) (lf 1098986074036666436) (lf 15034163400) (lf 15034163400)) (node (lf 16846250171) (lf 1098959680724140052) (lf 16846250171) (lf 16846250171))) (node (node (lf 98966516703378) (lf 138548935098396) (lf 98966516703378) (lf 98966516703378)) (node (lf 105565532897460) (lf 76972189581324) (lf 105565532897460) (lf 105565532897460)) (node (lf 876647) (lf 6789032397843495747592) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 7231952430489609371686) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506840682645) (lf 105565599039546) (lf 121506840682645) (lf 121506840682645)) (node (lf 125357748953220) (lf 1098983322371915796) (lf 125357748953220) (lf 125357748953220)) (node (lf 7449960491) (lf 1062924286098374664) (lf 7449960491) (lf 7449960491)) (node (lf 3244331) (lf 8117540267814424346674) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543577607) (lf 3539297) (lf 8707908145663846449220) (lf 1543577607)) (node (lf 1400973) (lf 7379562422871689527354) (lf 1400973) (lf 1400973)) (node (lf 62127843434513) (lf 972882535221231672) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566579) (lf 8560280119092047478796) (lf 8389566579) (lf 8389566579))) (node (node (lf 3154255887) (lf 117657408552976) (lf 3154255887) (lf 3154255887)) (node (lf 64325524299813) (lf 138553498501216) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956933029675162) (lf 115455096930384) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 97861903990820) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 963870385950048390) (lf 7379562406379015110684) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855786745484361882) (lf 945832893937762316) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852630117) (lf 801715503818375176) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 9002812842170206535722) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 119860189937736) (lf 1319063) (lf 1319063)) (node (lf 57729796874309) (lf 107758515421220) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429788193594314408036) (lf 1062924286098538504) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440955) (lf 7969876246530466807864) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4899086345) (lf 3375473) (lf 1062968266563715152) (lf 4899086345)) (node (lf 96218744414351) (lf 9298059838636526469184) (lf 96218744414351) (lf 96218744414351)) (node (lf 12470512453668972421138) (lf 118753631862844) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7986667575) (lf 9002776801278559600660) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035172900632860393480) (lf 7084387473004291375120) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 666607518017028104) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 990907373118521426) (lf 14832853149) (lf 14832853149)) (node (lf 1056887) (lf 5369200676) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 119857237147676) (lf 1269787) (lf 1269787)) (node (lf 11658900736126696767516) (lf 122605478903828) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7047274535) (lf 7453250292487068925960) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 8560172049193664806954) (lf 3522833) (lf 3522833))) (node (node (lf 2214830097) (lf 131956428636256) (lf 2214830097) (lf 2214830097)) (node (lf 128107668906181) (lf 122610311200804) (lf 128107668906181) (lf 128107668906181)) (node (lf 2072813) (lf 765688905285795852) (lf 2072813) (lf 2072813)) (node (lf 3260741) (lf 8707836081472738623544) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1161938600137375748) (lf 3342673) (lf 120952453726268) (lf 1161938600137375748)) (node (lf 1368103) (lf 8855301945472603127860) (lf 1368103) (lf 1368103)) (node (lf 15906463941) (lf 1004410480452206634) (lf 15906463941) (lf 15906463941)) (node (lf 62129722695761) (lf 828739301277106188) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403029131) (lf 3375485) (lf 10403029131) (lf 10403029131)) (node (lf 133602945179827) (lf 131954818023496) (lf 133602945179827) (lf 133602945179827)) (node (lf 6510288983) (lf 1004418178778546244) (lf 6510288983) (lf 6510288983)) (node (lf 13872528067960540692536) (lf 1062930883168141332) (lf 13872528067960540692536) (lf 13872528067960540692536))) (node (node (lf 12013756563) (lf 9298167898639304491024) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 990866691188293640) (lf 1515577) (lf 1515577)) (node (lf 106390194929471083827036192) (lf 1062972122370768988) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1958079) (lf 972892974139195428) (lf 1958079) (lf 1958079))) (node (node (lf 33537319477269) (lf 1474612) (lf 33537319477269) (lf 33537319477269)) (node (lf 17248559289) (lf 945860935041040404) (lf 17248559289) (lf 17248559289)) (node (lf 1080992019110461640) (lf 7969822176946659196936) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3178789) (lf 7453367409167124955186) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3178845) (lf 9002920942854914785348) (lf 2483200005)) (node (lf 1400875) (lf 8855446060660679245876) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1004421476105519154) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 8560172032700990390284) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940491) (lf 85771570872336) (lf 9731940491) (lf 9731940491)) (node (lf 33538661834773) (lf 8265123242996786741326) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033349713947) (lf 122609103142986) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084845) (lf 9003056024455457079316) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 7379508363183486566428) (lf 1237015) (lf 1237015)) (node (lf 12886417590) (lf 860285394758287372) (lf 12886417590) (lf 12886417590)) (node (lf 1892581) (lf 7969624018563054534664) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 8707691956389057855526) (lf 17248952545) (lf 17248952545))) (node (node (lf 990879889489084564) (lf 131953878499386) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503909065) (lf 105014769303588) (lf 15503909065) (lf 15503909065)) (node (lf 16040960235) (lf 7969876220142187741192) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 9003074055346641010738) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3342691) (lf 972888576092667978) (lf 10134560903)) (node (lf 15839084684) (lf 9298023806540972556346) (lf 15839084684) (lf 15839084684)) (node (lf 62128917192721) (lf 1062954527768805432) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664461493) (lf 81367887282196) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956871) (lf 6641611572038928285712) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 8855446081551400173658) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057755) (lf 122610042732624) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 101159096746020) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5972877321) (lf 9298023790048298139676) (lf 5972877321) (lf 5972877321)) (node (lf 35738222026805) (lf 990896930777956364) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564517) (lf 909801896485879816) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 828755795293700138) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 1687630) (lf 1269911) (lf 1269911)) (node (lf 57729259970569) (lf 122609103093796) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639378441399517284) (lf 8560262102494514708488) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3326269) (lf 909828285167910968) (lf 3326269) (lf 3326269)))) (node (node (node (lf 79174032212100) (lf 3506545) (lf 1098999263142838352) (lf 79174032212100)) (node (lf 1433745) (lf 117660629778496) (lf 1433745) (lf 1433745)) (node (lf 133055538446547) (lf 127556167467068) (lf 133055538446547) (lf 133055538446547)) (node (lf 16577781943) (lf 828743699323617300) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520417976457) (lf 109960827043856) (lf 88520417976457) (lf 88520417976457)) (node (lf 30239992635415) (lf 122604673597448) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103322218653) (lf 1062972121699680338) (lf 139103322218653) (lf 139103322218653)) (node (lf 974943) (lf 127550328635428) (lf 974943) (lf 974943))) (node (node (lf 6107144219) (lf 8855419025868775440412) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 860285395295158292) (lf 532543) (lf 532543)) (node (lf 1908967) (lf 8560054936911655288840) (lf 1908967) (lf 1908967)) (node (lf 3326229) (lf 9002920928561263624234) (lf 3326229) (lf 3326229))) (node (node (lf 532513) (lf 9297969756748374245422) (lf 532513) (lf 532513)) (node (lf 1044953874296242312) (lf 129749620613156) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584210991) (lf 882782497342259212) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 9003002001051137835064) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 1044950569250865212) (lf 1138823)) (node (lf 1324114368627269638) (lf 8265042163909842763828) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 15906463885) (lf 1044928579018416170) (lf 15906463885) (lf 15906463885)) (node (lf 13577380161132323209296) (lf 8117396131735627300876) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 8265123239698251857992) (lf 133603213598867) (lf 133603213598867)) (node (lf 794713) (lf 990899682979577924) (lf 794713) (lf 794713)) (node (lf 8389615675) (lf 9002893894868871446548) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 100066027552796) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 1062924286098661384) (lf 4362543159) (lf 4362543159)) (node (lf 1153045214564942040) (lf 1062977068226936936) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067569) (lf 1098999263142838308) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 138550545711156) (lf 51129237020685) (lf 51129237020685)) (node (lf 178125716103172) (lf 972858889748545556) (lf 178125716103172) (lf 178125716103172)) (node (lf 131957033582792) (lf 9002839845076273135624) (lf 131957033582792) (lf 131957033582792)) (node (lf 3309861) (lf 9002893911361545863218) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3342685) (lf 1044942872669454404) (lf 10000343173)) (node (lf 1342130966965370923) (lf 7379562420672666271798) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 13893197967) (lf 1099000916571226162) (lf 13893197967) (lf 13893197967)) (node (lf 16443662515) (lf 990868890010124300) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537279629) (lf 95667175669776) (lf 10537279629) (lf 10537279629)) (node (lf 64324987412501) (lf 9298239990318203011150) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139091) (lf 1004421477716131914) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889492541) (lf 91264834125860) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 712727) (lf 8855247889082935050268) (lf 712727) (lf 712727)) (node (lf 67624059232299) (lf 76972189777932) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990887) (lf 6789068426640514777096) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 1098969576328626214) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 1572928) (lf 270359) (lf 270359)) (node (lf 14430101639) (lf 101159298072612) (lf 14430101639) (lf 14430101639)) (node (lf 16040943819) (lf 909801896888844296) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 945857082320977976) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1171591) (lf 3342697) (lf 1098989367538090058) (lf 1171591)) (node (lf 11142328850567594852390) (lf 123157785346106) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12396716473473078771728) (lf 107758515421244) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 134706416615604) (lf 1098959680723779604) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 11745222791) (lf 7600869285471334072336) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 122605479125012) (lf 134702591025301) (lf 134702591025301)) (node (lf 1567320846489067610) (lf 127550328922192) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304224653533) (lf 945857082320945188) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5973155861) (lf 8265042150715703230492) (lf 5973155861) (lf 5973155861)) (node (lf 68723570860085) (lf 1044912086343999500) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638241477) (lf 1062924286098178056) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 882798990016872490) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 1753174) (lf 1237135) (lf 1237135)) (node (lf 57730333745161) (lf 115461539381284) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941739) (lf 8707908112678497615880) (lf 1941739) (lf 1941739)) (node (lf 3440961) (lf 972878680488017976) (lf 3440961) (lf 3440961)))) (node (node (node (lf 109960827576454) (lf 3277173) (lf 9003002018643323879512) (lf 109960827576454)) (node (lf 1974417) (lf 138551351017536) (lf 1974417) (lf 1974417)) (node (lf 1089990970954113170) (lf 129757338239036) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 7986913337) (lf 7969822183543728963604) (lf 7986913337) (lf 7986913337))) (node (node (lf 1204243) (lf 113259361976336) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 74773166522376) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 990910678095855704) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 972885277557686308) (lf 2105591) (lf 2105591))) (node (node (lf 10537361547) (lf 98967723868206) (lf 10537361547) (lf 10537361547)) (node (lf 1581247) (lf 1004403881905946644) (lf 1581247) (lf 1581247)) (node (lf 2023655) (lf 801715505831755784) (lf 2023655) (lf 2023655)) (node (lf 3490073) (lf 1062942977796210730) (lf 3490073) (lf 3490073))) (node (node (lf 6510092321) (lf 7084369478396991160372) (lf 6510092321) (lf 6510092321)) (node (lf 1486237360290619402) (lf 134155384815652) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16175194343) (lf 1044912086343516172) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 909834881834975292) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1089541) (lf 3424599) (lf 1098997064119550012) (lf 1089541)) (node (lf 127005875364007) (lf 8265069185507607035956) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906611341) (lf 1004403883919212594) (lf 15906611341) (lf 15906611341)) (node (lf 17248952553) (lf 76971183144972) (lf 17248952553) (lf 17248952553))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 1089973376486105234) (lf 9298239987019668127816) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 123159866687688) (lf 1044942872669577284) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980598971) (lf 972858889278717972) (lf 16980598971) (lf 16980598971))) (node (node (lf 99516339626131) (lf 113260167282716) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 860268902083624972) (lf 4362543157) (lf 4362543157)) (node (lf 1153045214564909216) (lf 1099008059235991647) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1056865) (lf 6789167522324991524902) (lf 1056865) (lf 1056865))) (node (node (lf 85837127663781805736280076) (lf 113261912113206) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15369576645) (lf 1044916484390510612) (lf 15369576645) (lf 15369576645)) (node (lf 8255283307) (lf 945830694041911304) (lf 8255283307) (lf 8255283307)) (node (lf 3227943) (lf 990889780731052082) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 8117540277710028996676) (lf 13221666949)) (node (lf 15772016811) (lf 7896107283534492270646) (lf 15772016811) (lf 15772016811)) (node (lf 62127843434569) (lf 909832140437930040) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315699) (lf 8117540246923703418892) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246853) (lf 105562780467216) (lf 10537246853) (lf 10537246853)) (node (lf 31339638464533) (lf 123159932829786) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855819) (lf 1062960569982378058) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 93463857414180) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642899) (lf 102265050841116) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 909832137485139980) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315726437) (lf 8117233999950018412552) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 909818389563260966) (lf 3252619) (lf 3252619))) (node (node (lf 188431) (lf 138551351017536) (lf 188431) (lf 188431)) (node (lf 126458200129670) (lf 12818284580) (lf 126458200129670) (lf 126458200129670)) (node (lf 15772246187) (lf 945830694042075144) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 1062950674377441336) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3260781) (lf 1062964968028782672) (lf 1122313)) (node (lf 11745452175) (lf 7600959383852160712768) (lf 11745452175) (lf 11745452175)) (node (lf 1522279352254513235) (lf 6375997500) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 974951) (lf 6789167512429386874900) (lf 974951) (lf 974951))) (node (node (lf 1187857) (lf 9297969740255699828752) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 134153237332063) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101305051) (lf 134155384815696) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606910172) (lf 1062950674377408548) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10330573028833030750228) (lf 7896134290838605381660) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 68723839311901) (lf 1098955282677751820) (lf 68723839311901) (lf 68723839311901)) (node (lf 1099008067021611204) (lf 8560036922513145774088) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375377) (lf 1044928579018129450) (lf 3375377) (lf 3375377))) (node (node (lf 1826959) (lf 2064508) (lf 1826959) (lf 1826959)) (node (lf 13490495625) (lf 118753631862820) (lf 13490495625) (lf 13490495625)) (node (lf 1974509) (lf 666609714691473420) (lf 1974509) (lf 1974509)) (node (lf 3547567) (lf 1098979471933440056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1812045835) (lf 3375481) (lf 1812045835) (lf 1812045835)) (node (lf 32439284424723) (lf 9298239982621621616704) (lf 32439284424723) (lf 32439284424723)) (node (lf 14564384979) (lf 909834883244310596) (lf 14564384979) (lf 14564384979)) (node (lf 7852597337) (lf 9002839851673342902292) (lf 7852597337) (lf 7852597337))) (node (node (lf 5570256915) (lf 117657408552976) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669479) (lf 909801897895477256) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 1062968272133914712) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 111056043720740) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 1425454) (lf 14698111123) (lf 14698111123)) (node (lf 1581121) (lf 882810540257738772) (lf 1581121) (lf 1581121)) (node (lf 7584161895) (lf 8560090965708674318344) (lf 7584161895) (lf 7584161895)) (node (lf 3391773) (lf 828760193340211250) (lf 3391773) (lf 3391773))) (node (node (lf 15100813457) (lf 9297978767246163886132) (lf 15100813457) (lf 15100813457)) (node (lf 14698537163) (lf 1004423674323501094) (lf 14698537163) (lf 14698537163)) (node (lf 16040943791) (lf 747674509326467084) (lf 16040943791) (lf 16040943791)) (node (lf 3457359) (lf 990899676335603772) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 1044946171204288572) (lf 155653)) (node (lf 160535408844804) (lf 7379562419573154644020) (lf 160535408844804) (lf 160535408844804)) (node (lf 129206509461643) (lf 122606955495466) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974385) (lf 7231925394598193938444) (lf 1974385) (lf 1974385))) (node (node (lf 2885902347) (lf 3539321) (lf 2885902347) (lf 2885902347)) (node (lf 11289920815357093109778) (lf 117661166649416) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 9076798002144061571222) (lf 122608700489796) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872528069060857626680) (lf 972858889278554132) (lf 13872528069060857626680) (lf 13872528069060857626680))) (node (node (lf 14161191059) (lf 8265123208911926280208) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 1004418174752014344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555800657) (lf 1099000919121363032) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023647) (lf 127550328799268) (lf 2023647) (lf 2023647))) (node (node (lf 1286173) (lf 105565196386356) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601568) (lf 105013293219860) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282160193960349040712) (lf 7453313342881852227592) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473695) (lf 990889780730888242) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 909834882237677636) (lf 1409392645)) (node (lf 126455515504774) (lf 138550545711156) (lf 126455515504774) (lf 126455515504774)) (node (lf 1062970471896088716) (lf 97862910869554) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7852679219) (lf 882782498147827724) (lf 7852679219) (lf 7852679219))) (node (node (lf 1206980094170578948) (lf 6862891436130552741904) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339638579221) (lf 138552290541646) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 1098986069003329604) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 8117540251321749930004) (lf 16846119099) (lf 16846119099))) (node (node (lf 98966046916740) (lf 6715425576528734748700) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565532897460) (lf 122604942032908) (lf 105565532897460) (lf 105565532897460)) (node (lf 942183) (lf 630578718649188360) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 7453313359374526644262) (lf 17249050865) (lf 17249050865))) (node (node (lf 121506572181645) (lf 109963645616186) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430101705) (lf 1098959680724262932) (lf 14430101705) (lf 14430101705)) (node (lf 8255266891) (lf 1098953083654209544) (lf 8255266891) (lf 8255266891)) (node (lf 3309867) (lf 9002983983354093436978) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3162467) (lf 9003056050843736145988) (lf 2617319431)) (node (lf 1941675) (lf 105565599039546) (lf 1941675) (lf 1941675)) (node (lf 62128917192777) (lf 1004421476508172344) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389566517) (lf 8707908114877520871436) (lf 8389566517) (lf 8389566517))) (node (node (lf 5301739535) (lf 123154966773776) (lf 5301739535) (lf 5301739535)) (node (lf 64325524299797) (lf 138554572243056) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029609626) (lf 122609640030288) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852565098911132447113276) (lf 972875381952888868) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1543675913) (lf 105563585773596) (lf 1543675913) (lf 1543675913)) (node (lf 1126004372998078634) (lf 972882532268441612) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315693637) (lf 828737101985251336) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 828755793951522858) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 123158724870216) (lf 1319055) (lf 1319055)) (node (lf 44535120437257) (lf 122608700391460) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788193594314408036) (lf 1098953083654373384) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522875) (lf 8560172056890246201400) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 1098997064119550032) (lf 9740205138888510980100)) (node (lf 131403384971431) (lf 113262583201856) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361377491) (lf 122610042732604) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 6789203541226405904404) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389081661512728588) (lf 105562780467216) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424767508531) (lf 1004384089891045384) (lf 65424767508531) (lf 65424767508531)) (node (lf 139103053766813) (lf 1004423677276291154) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 115454224334884) (lf 1056863) (lf 1056863))) (node (node (lf 1946378259) (lf 123155772080156) (lf 1946378259) (lf 1946378259)) (node (lf 11658900734477227950108) (lf 1004393986301149204) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7449927719) (lf 765686708812726280) (lf 7449927719) (lf 7449927719)) (node (lf 3178773) (lf 909820588586516522) (lf 3178773) (lf 3178773))) (node (node (lf 4362346525) (lf 138553498501216) (lf 4362346525) (lf 4362346525)) (node (lf 119310502109321) (lf 127556167467044) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211051) (lf 801717702841630732) (lf 7584211051) (lf 7584211051)) (node (lf 3293509) (lf 9002983986652628320312) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 127550328799292) (lf 1106053)) (node (lf 30239724199943) (lf 9298023803242437673012) (lf 30239724199943) (lf 30239724199943)) (node (lf 13624713357) (lf 93464864358442) (lf 13624713357) (lf 13624713357)) (node (lf 70926084153425) (lf 7231952416195958210572) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 11476770955) (lf 3391869) (lf 11476770955) (lf 11476770955)) (node (lf 102816485367955) (lf 138551887888456) (lf 102816485367955) (lf 102816485367955)) (node (lf 729175) (lf 972885284470063172) (lf 729175) (lf 729175)) (node (lf 2056315) (lf 1098959680723976212) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 9298239956233342550032) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558581) (lf 1004423672310235144) (lf 35737953558581) (lf 35737953558581)) (node (lf 141302345474265) (lf 1098999268176199772) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445859000902036996286) (lf 990910671452045348) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537319477261) (lf 117659824472116) (lf 33537319477261) (lf 33537319477261)) (node (lf 1153027620231119008) (lf 945837291984273428) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131957033582820) (lf 8117396129536604045320) (lf 131957033582820) (lf 131957033582820)) (node (lf 3195173) (lf 882803388868755506) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3244381) (lf 945863679390908484) (lf 4630683653)) (node (lf 32438747488267) (lf 9298239976024551850036) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879407095822) (lf 1004423675128807474) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 16577896691) (lf 909804095912099852) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537246859) (lf 8264843985735028801552) (lf 10537246859) (lf 10537246859)) (node (lf 64325524299827) (lf 8855419053356566134862) (lf 64325524299827) (lf 64325524299827)) (node (lf 104576584825608357357961242) (lf 945866978798223434) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084829) (lf 9003074038853966594068) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 188435) (lf 98966515908636) (lf 188435) (lf 188435)) (node (lf 12886417588) (lf 801717705861644300) (lf 12886417588) (lf 12886417588)) (node (lf 1925349) (lf 8117197971152999383048) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 91264834306086) (lf 17248952513) (lf 17248952513))) (node (node (lf 990879889489084556) (lf 138550948364346) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14430052487) (lf 122606955348004) (lf 14430052487) (lf 14430052487)) (node (lf 16846266603) (lf 8560172030501967134728) (lf 16846266603) (lf 16846266603)) (node (lf 3522863) (lf 882806686598266936) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208302727) (lf 3178857) (lf 990902974870585418) (lf 11208302727)) (node (lf 1433647) (lf 9298059835337991585850) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078771784) (lf 1062972119954849848) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 138554908754148) (lf 882786895388770324) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892722831) (lf 6715425569931664982032) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740181) (lf 9298239996915272777818) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332555816989) (lf 120952453726271) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 882806686598234148) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5972959253) (lf 7600959364060951412764) (lf 5972959253) (lf 5972959253)) (node (lf 35738222026781) (lf 990868890211549196) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 74772159692808) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 7969822195638356869162) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 123159127523406) (lf 1269903) (lf 1269903)) (node (lf 57730333810761) (lf 5369225252) (lf 57730333810761) (lf 57730333810761)) (node (lf 1639378441600868452) (lf 8707836055084459556872) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3350935) (lf 7969903268128231079992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900799099506311300) (lf 3539313) (lf 1062977062656868432) (lf 900799099506311300)) (node (lf 1974447) (lf 119859653066816) (lf 1974447) (lf 1974447)) (node (lf 119861130453138) (lf 127550328922172) (lf 119861130453138) (lf 119861130453138)) (node (lf 16577650871) (lf 7231952420594004721684) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 8043681215233716191248) (lf 9731940489) (lf 9731940489)) (node (lf 65424633258023) (lf 801715506838388744) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353181) (lf 1098993770618060882) (lf 16980353181) (lf 16980353181)) (node (lf 909407) (lf 129749620326436) (lf 909407) (lf 909407))) (node (node (lf 3959644179) (lf 8855446047466539712540) (lf 3959644179) (lf 3959644179)) (node (lf 516155) (lf 1004400583371014164) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 6789203534629336137736) (lf 15638257831) (lf 15638257831)) (node (lf 3375385) (lf 972870983906623530) (lf 3375385) (lf 3375385))) (node (node (lf 794657) (lf 9297978763947629002798) (lf 794657) (lf 794657)) (node (lf 1663051) (lf 129757338239012) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 909804095509135372) (lf 7449960495) (lf 7449960495)) (node (lf 3195211) (lf 8707908139066776682552) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 990910671452045372) (lf 1204359)) (node (lf 1324114369164140550) (lf 8855337974269622157364) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15906611397) (lf 1062942977796333610) (lf 15906611397) (lf 15906611397)) (node (lf 132507192107241) (lf 8560117989505461846028) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 837769598330101906) (lf 8855419050058031251528) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 729161) (lf 990899676537126980) (lf 729161) (lf 729161)) (node (lf 16980599027) (lf 909808493958610964) (lf 16980599027) (lf 16980599027))) (node (node (lf 3556941843) (lf 102265050841116) (lf 3556941843) (lf 3556941843)) (node (lf 4362543159) (lf 1062972116733624328) (lf 4362543159) (lf 4362543159)) (node (lf 1013431976714764448) (lf 1062977062656868447) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658067553) (lf 1062977062656868388) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569877) (lf 102266795671606) (lf 51131384569877) (lf 51131384569877)) (node (lf 1459221259681832964) (lf 1004421474092253204) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 131957033566408) (lf 882780298319200264) (lf 131957033566408) (lf 131957033566408)) (node (lf 3326245) (lf 909824986633027634) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 1062957271447371844) (lf 13221568645)) (node (lf 1342130966160039946) (lf 105565330604086) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 16040714383) (lf 105015708975160) (lf 16040714383) (lf 16040714383)) (node (lf 16577880275) (lf 1044912086343876620) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537279629) (lf 98965710602256) (lf 10537279629) (lf 10537279629)) (node (lf 33538930286629) (lf 119861129461846) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510733439131) (lf 990902975072010314) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366109) (lf 828755793682972708) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175955) (lf 9297969746852769595420) (lf 3691175955) (lf 3691175955)) (node (lf 67623924883483) (lf 122604942229516) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990891) (lf 666607515668217864) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 882796791798988838) (lf 3187075) (lf 3187075))) (node (node (lf 778273) (lf 117660629778496) (lf 778273) (lf 778273)) (node (lf 126458200178888) (lf 105015708942372) (lf 126458200178888) (lf 126458200178888)) (node (lf 16040943787) (lf 7969903241739952013320) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 972878680487854136) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208417415) (lf 3178861) (lf 972892974139195472) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 138550948364346) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716473473078722576) (lf 122608700391484) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1135041812513980596) (lf 6789149498030877360148) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892706439) (lf 98965710602256) (lf 13892706439) (lf 13892706439)) (node (lf 101167217918100) (lf 105015709261880) (lf 101167217918100) (lf 101167217918100)) (node (lf 1567305453124927516) (lf 129749620490303) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139104664527069) (lf 972878680487821348) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5973155849) (lf 8855337961075482624028) (lf 5973155849) (lf 5973155849)) (node (lf 68723570860061) (lf 1062954524816015372) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443613413) (lf 1098953083654012936) (lf 16443613413) (lf 16443613413)) (node (lf 3260685) (lf 93463857561642) (lf 3260685) (lf 3260685))) (node (node (lf 1564823) (lf 1785946) (lf 1564823) (lf 1564823)) (node (lf 99135754527527676485861384) (lf 115455096930340) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175177957) (lf 9003056017858387312648) (lf 16175177957) (lf 16175177957)) (node (lf 3473729) (lf 990893079265935416) (lf 3473729) (lf 3473729)))) (node (node (node (lf 109960827576452) (lf 3309941) (lf 9003056061838852423768) (lf 109960827576452)) (node (lf 131954281660560) (lf 8265123235300205346880) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 134148203995196) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 8117396136133673811988) (lf 7986815033) (lf 7986815033))) (node (node (lf 3422724115) (lf 8265069165716397735952) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 122604673794056) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 990910671653404760) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 1044942872669356068) (lf 2105583) (lf 2105583))) (node (node (lf 12550643867) (lf 100067235512366) (lf 12550643867) (lf 12550643867)) (node (lf 1564859) (lf 105013293056020) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 7748434226463977652232) (lf 16577781927) (lf 16577781927)) (node (lf 3522841) (lf 8117540263416377835562) (lf 3522841) (lf 3522841))) (node (node (lf 10805813393) (lf 7379517383576880857140) (lf 10805813393) (lf 10805813393)) (node (lf 1486246156383641610) (lf 860288695038050342) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16175194319) (lf 1062926485121433612) (lf 16175194319) (lf 16175194319)) (node (lf 3342667) (lf 107757508788284) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 872488965) (lf 3473751) (lf 1044956066809086012) (lf 872488965)) (node (lf 127005338427527) (lf 8855364995867386429492) (lf 127005338427527) (lf 127005338427527)) (node (lf 129757137682628) (lf 105015306321970) (lf 129757137682628) (lf 129757137682628)) (node (lf 1153054011731837160) (lf 945832893065166860) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089973376620322962) (lf 117661569302606) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 15034163414) (lf 1062957277017636932) (lf 15034163414) (lf 15034163414)) (node (lf 16846315739) (lf 990873288056635412) (lf 16846315739) (lf 16846315739))) (node (node (lf 99516339626117) (lf 1277980) (lf 99516339626117) (lf 99516339626117)) (node (lf 466997) (lf 666609717040283660) (lf 466997) (lf 466997)) (node (lf 843877) (lf 1099008066416705644) (lf 843877) (lf 843877)) (node (lf 1056833) (lf 7453250308979743342630) (lf 1056833) (lf 1056833))) (node (node (lf 86322065875085) (lf 1490998) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495621) (lf 1062954525352886292) (lf 13490495621) (lf 13490495621)) (node (lf 7315742795) (lf 972852292208787464) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 1044932977064804402) (lf 3309863) (lf 3309863)))) (node (node (node (lf 882786900221427845) (lf 3473761) (lf 8560262135479863541828) (lf 882786900221427845)) (node (lf 12550758539) (lf 119858981978166) (lf 12550758539) (lf 12550758539)) (node (lf 44535523123217) (lf 105015709139000) (lf 44535523123217) (lf 44535523123217)) (node (lf 16309182643) (lf 8560262104693537964044) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155205) (lf 109960827043856) (lf 1155205) (lf 1155205)) (node (lf 64325255864357) (lf 131956025983066) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 1062972121162809418) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 972870983906312228) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 8264979100320919928860) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 909804096918732812) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852597349) (lf 8559955857719852957704) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 972868784883367974) (lf 3285391) (lf 3285391))) (node (node (lf 778263) (lf 113263120072776) (lf 778263) (lf 778263)) (node (lf 126458200178822) (lf 6375833636) (lf 126458200178822) (lf 126458200178822)) (node (lf 9224444023324234301610) (lf 972852292208951304) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522871) (lf 1098979471933276216) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1140924423) (lf 3309933) (lf 1098993765584617552) (lf 1140924423)) (node (lf 16040452267) (lf 109964048269376) (lf 16040452267) (lf 16040452267)) (node (lf 1522266157846519826) (lf 14965932092) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 974935) (lf 765693304540315668) (lf 974935) (lf 974935))) (node (node (lf 9346855575561) (lf 7084369458605781860368) (lf 9346855575561) (lf 9346855575561)) (node (lf 134152566751380) (lf 860264503768612872) (lf 134152566751380) (lf 134152566751380)) (node (lf 139103322218715) (lf 972892981051457618) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054703836) (lf 1098979471933243428) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10330573028832359645192) (lf 8265069172313467502620) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 68723570810909) (lf 1099000914021089292) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 6789167505832317108232) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 7453367404769078444074) (lf 3440913) (lf 3440913))) (node (node (lf 8191210140627507527822) (lf 123159664394326) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638143177) (lf 122610042732580) (lf 15638143177) (lf 15638143177)) (node (lf 16980484325) (lf 7231790286609372577804) (lf 16980484325) (lf 16980484325)) (node (lf 3178821) (lf 7969939296925250109496) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885787659) (lf 3424633) (lf 2885787659) (lf 2885787659)) (node (lf 63225878470707) (lf 113263120072776) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577667287) (lf 1004413780731969604) (lf 16577667287) (lf 16577667287)) (node (lf 7852597305) (lf 882786895388966932) (lf 7852597305) (lf 7852597305))) (node (node (lf 5570453523) (lf 119856431841296) (lf 5570453523) (lf 5570453523)) (node (lf 100617327796375) (lf 1004413776705437704) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 1062968266563772504) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 972888576092618788) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 123156980039726) (lf 12550627467) (lf 12550627467)) (node (lf 70922862567481) (lf 882786897200971796) (lf 70922862567481) (lf 70922862567481)) (node (lf 62129454243913) (lf 8707664918298619166728) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490077) (lf 7969822200036403380274) (lf 3490077) (lf 3490077))) (node (node (lf 15101075617) (lf 7379535397975390371892) (lf 15101075617) (lf 15101075617)) (node (lf 15772278987) (lf 1062972118746890278) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 7969741114352389636108) (lf 16040911055) (lf 16040911055)) (node (lf 3490127) (lf 1044942872669356092) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90119) (lf 3260753) (lf 115454224498748) (lf 90119)) (node (lf 1315106070263537668) (lf 105565196386356) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1053962173398212746) (lf 882810541734133802) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856946281) (lf 801717704855011340) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 3187075) (lf 5033517067) (lf 5033517067)) (node (lf 102816619602099) (lf 119860189937736) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777753) (lf 945863686705791044) (lf 1777753) (lf 1777753)) (node (lf 13872483031964266987576) (lf 990873288056471572) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 12013723795) (lf 8855419019271705673744) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 972852292678778888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106390194929471084095537184) (lf 1044956066809110620) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 129749620490276) (lf 2023615) (lf 2023615))) (node (node (lf 33537051025421) (lf 109963242962996) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705568800) (lf 81370236452884) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789404873) (lf 828737103596027912) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490079) (lf 1044932977064640562) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 7748542345840383574084) (lf 2483134469)) (node (lf 126456052375686) (lf 8265105214304626065460) (lf 126456052375686) (lf 126456052375686)) (node (lf 129757137633420) (lf 972882534818578482) (lf 129757137633420) (lf 129757137633420)) (node (lf 7986896947) (lf 7748515293456293724172) (lf 7986896947) (lf 7986896947))) (node (node (lf 1206980094371930116) (lf 7084252365015470014480) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 64325255864371) (lf 8043744299713359953998) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278219) (lf 1099000917779185732) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 9002983966861419020308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 810733704834072708) (lf 6862999529118679597084) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 860280996711710732) (lf 105565532897460) (lf 105565532897460)) (node (lf 942187) (lf 7231754255613330292744) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 828753596270444582) (lf 17249050849) (lf 17249050849))) (node (node (lf 720662262378037388) (lf 1523770) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503843529) (lf 1099000914557960212) (lf 15503843529) (lf 15503843529)) (node (lf 8255266859) (lf 882780299124572168) (lf 8255266859) (lf 8255266859)) (node (lf 3359023) (lf 9003001997752602951730) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 9003074065242245660740) (lf 2617368583)) (node (lf 15906201741) (lf 8265006138411358617658) (lf 15906201741) (lf 15906201741)) (node (lf 53331750363153) (lf 990896933730746424) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936101522781798452) (lf 801722100888141844) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5301985295) (lf 131951059927056) (lf 5301985295) (lf 5301985295)) (node (lf 64324987297813) (lf 8265123247394833252438) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956382669815962) (lf 118760074313808) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 990889780730806308) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3825393685) (lf 8265006121918684200988) (lf 3825393685) (lf 3825393685)) (node (lf 1126004372998078618) (lf 972854491702034444) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693605) (lf 74770817515528) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 7231952432688632627242) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 131954818023496) (lf 1564833) (lf 1564833)) (node (lf 57730333745221) (lf 111063492804644) (lf 57730333745221) (lf 57730333745221)) (node (lf 1639371844329750628) (lf 8117513223126915891208) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3244349) (lf 8707746009480191049784) (lf 3244349) (lf 3244349)))) (node (node (node (lf 110510650499207) (lf 3457393) (lf 1044956066809086032) (lf 110510650499207)) (node (lf 8781505959233624260750) (lf 8265069192104676802624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410953375891) (lf 120952655151164) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 801722101559345172) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389081661512728584) (lf 9298023783451228373008) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772698647) (lf 105012487553032) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980386013) (lf 1044950569250971730) (lf 16980386013) (lf 16980386013)) (node (lf 1007735) (lf 118753161871396) (lf 1007735) (lf 1007735))) (node (node (lf 1946378251) (lf 131951865233436) (lf 1946378251) (lf 1946378251)) (node (lf 11658900736126696718364) (lf 860280997248581652) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16040927463) (lf 7969759126551875895304) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 7969903260431649685546) (lf 3277077) (lf 3277077))) (node (node (lf 6509830173) (lf 138554572243056) (lf 6509830173) (lf 6509830173)) (node (lf 128106595131529) (lf 127550328922148) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211047) (lf 828739301008506892) (lf 7584211047) (lf 7584211047)) (node (lf 3342661) (lf 8560280143281303289912) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 129749620490300) (lf 1138821)) (node (lf 56628540203047) (lf 7600959377255090946100) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906611403) (lf 972882534281707562) (lf 15906611403) (lf 15906611403)) (node (lf 13577380161132323242088) (lf 828739302619283468) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624254603) (lf 3416479) (lf 13624254603) (lf 13624254603)) (node (lf 133603213615283) (lf 8043744296414825070664) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510288969) (lf 972885278027612228) (lf 6510288969) (lf 6510288969)) (node (lf 8389615731) (lf 882786896194338836) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161436819) (lf 95667980976156) (lf 14161436819) (lf 14161436819)) (node (lf 3825655861) (lf 1044940126038065160) (lf 3825655861) (lf 3825655861)) (node (lf 123709890961569) (lf 1098999263142862940) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105473) (lf 1044953867785797668) (lf 2105473) (lf 2105473))) (node (node (lf 51129505521677) (lf 123157382692916) (lf 51129505521677) (lf 51129505521677)) (node (lf 1613893) (lf 1004418175557320724) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 8560117987306438590472) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227941) (lf 7969876243231931924530) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3277149) (lf 972885277557784644) (lf 4630814725)) (node (lf 58827831894059) (lf 7084387493895012302902) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339945998) (lf 1062947375842844722) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846332147) (lf 945832893065330700) (lf 16846332147) (lf 16846332147))) (node (node (lf 1155211) (lf 8855139796094808195088) (lf 1155211) (lf 1155211)) (node (lf 29140480991253) (lf 8855446074954330406990) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 972888583004946506) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019261) (lf 828753594659684388) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 188423) (lf 8043591149838238384156) (lf 188423) (lf 188423)) (node (lf 1531963) (lf 860288693293219852) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 8559919828922833928200) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 1044926379994873894) (lf 17248821441) (lf 17248821441))) (node (node (lf 990878240020267148) (lf 109964048269376) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503794311) (lf 105015306240036) (lf 15503794311) (lf 15503794311)) (node (lf 15906726091) (lf 8707745983091911983112) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 909828284765143096) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122439) (lf 3211625) (lf 1044946171204337738) (lf 1122439)) (node (lf 25841409253391) (lf 113262180548666) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396644407632502259728) (lf 1098983324787834936) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1135041812513980596) (lf 81369229459476) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745222795) (lf 7084360451406527102992) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025331) (lf 9298240000213807661152) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718605853) (lf 120952655151184) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719085) (lf 909828284765110308) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825377289) (lf 109961632350236) (lf 3825377289) (lf 3825377289)) (node (lf 68723839311931) (lf 1004423672578670604) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906709733) (lf 972852292208590856) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 8560118005998136262698) (lf 3178765) (lf 3178765))) (node (node (lf 1564827) (lf 131955220676686) (lf 1564827) (lf 1564827)) (node (lf 48933703852041) (lf 6375997476) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104396091627) (lf 9002983960264349253640) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375425) (lf 8560199078488010473528) (lf 3375425) (lf 3375425)))) (node (node (node (lf 900799099506311300) (lf 3178869) (lf 1099005860212703312) (lf 900799099506311300)) (node (lf 1581201) (lf 123158187999296) (lf 1581201) (lf 1581201)) (node (lf 133055269986450) (lf 129755190755388) (lf 133055269986450) (lf 133055269986450)) (node (lf 1112522164304265398) (lf 7453313349478921994260) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10805715081) (lf 8265042144118633463824) (lf 10805715081) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 860288693024784392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520860) (lf 1098993765584724050) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 134148203708452) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85232590957988797898440714) (lf 9298167905236374257692) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 516151) (lf 828743699524943892) (lf 516151) (lf 516151)) (node (lf 1958119) (lf 801715504489578504) (lf 1958119) (lf 1958119)) (node (lf 3408153) (lf 990885382684540970) (lf 3408153) (lf 3408153))) (node (node (lf 4362346513) (lf 9298023799943902789678) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 134153237332004) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 76971182948364) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 9003056044246666379320) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204363) (lf 3342675) (lf 1044953867785797692) (lf 1204363)) (node (lf 10847144912193109417990) (lf 9298059832039456702516) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14832672909) (lf 1062972119015325738) (lf 14832672909) (lf 14832672909)) (node (lf 16175194345) (lf 8707691942095406694412) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624500363) (lf 3441023) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376620331187) (lf 8855446071655795523656) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 123709622509769) (lf 1004423676336767044) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980599019) (lf 9002920916466635718676) (lf 16980599019) (lf 16980599019))) (node (node (lf 3557007381) (lf 105563585773596) (lf 3557007381) (lf 3557007381)) (node (lf 466999) (lf 1098953083654496264) (lf 466999) (lf 466999)) (node (lf 9445746397716005191840) (lf 1099005865245966440) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067521) (lf 1099005860212703268) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569869) (lf 105565330604086) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221259681832964) (lf 1004423673115541524) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 1925227) (lf 909801896486076424) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 9002920932959310135346) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 1098986069003206724) (lf 10000375941)) (node (lf 1342130966965346314) (lf 8265006136212335362102) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1071978770998050958) (lf 122607895019576) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 1062926485121794060) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187981) (lf 100065222246416) (lf 1187981) (lf 1187981)) (node (lf 33538930286613) (lf 123159664394326) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733373595) (lf 1004423676739420234) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 93462515236900) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838921751) (lf 6863008536317934354460) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 882810539720867852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 133056612319460) (lf 7231790284410349322248) (lf 133056612319460) (lf 133056612319460)) (node (lf 3219847) (lf 7969876236634862157862) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 123158187999296) (lf 221207) (lf 221207)) (node (lf 117661570236550) (lf 101161445556260) (lf 117661570236550) (lf 117661570236550)) (node (lf 16846250187) (lf 8117477194329896861704) (lf 16846250187) (lf 16846250187)) (node (lf 3375413) (lf 990893079265771576) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1237127) (lf 3195245) (lf 990907372917112912) (lf 1237127)) (node (lf 11142328850567594819598) (lf 9298167921729048674362) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 50033618214931) (lf 5369225276) (lf 50033618214931) (lf 50033618214931)) (node (lf 138554908639412) (lf 747678906030800916) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13892968591) (lf 8264952072126085890064) (lf 13892968591) (lf 13892968591)) (node (lf 134152768102578) (lf 107764958093380) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839492374438441861148) (lf 129749620613200) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606975724) (lf 990893079265738788) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330428900450144256008) (lf 9298059818845317169180) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 35738221977629) (lf 1062926485121916940) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906676933) (lf 6789149491433807593480) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 972870983906459690) (lf 3293453) (lf 3293453))) (node (node (lf 1826967) (lf 1835104) (lf 1826967) (lf 1826967)) (node (lf 14564270277) (lf 122609640030244) (lf 14564270277) (lf 14564270277)) (node (lf 16980517101) (lf 666609713080860684) (lf 16980517101) (lf 16980517101)) (node (lf 3506497) (lf 1044936275599687736) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 3342709) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 8855446067257749012544) (lf 1466419) (lf 1466419)) (node (lf 12618104422856315822162) (lf 134155384815676) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 8658002025) (lf 8560117993903508357140) (lf 8658002025) (lf 8658002025))) (node (node (lf 5570207763) (lf 8855364976076177129488) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669491) (lf 882810539452432392) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 1044953867785855064) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 1062957271447273508) (lf 2105567) (lf 2105567))) (node (node (lf 14698127515) (lf 105564793733166) (lf 14698127515) (lf 14698127515)) (node (lf 1564855) (lf 81370236289044) (lf 1564855) (lf 1564855)) (node (lf 1892519) (lf 7969795155348894924808) (lf 1892519) (lf 1892519)) (node (lf 3277083) (lf 828760191998033970) (lf 3277083) (lf 3277083))) (node (node (lf 12953329821) (lf 100067638165556) (lf 12953329821) (lf 12953329821)) (node (lf 1486246157188947978) (lf 1004410480183771174) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16175194287) (lf 1098955282677268492) (lf 16175194287) (lf 16175194287)) (node (lf 3359055) (lf 945863679390810172) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1409359877) (lf 3490135) (lf 1098999263142838332) (lf 1409359877)) (node (lf 127005875298439) (lf 119858847760436) (lf 127005875298439) (lf 127005875298439)) (node (lf 120959836651660) (lf 122607492366386) (lf 120959836651660) (lf 120959836651660)) (node (lf 1990771) (lf 972854491232043020) (lf 1990771) (lf 1990771))) (node (node (lf 9887580933094851559428) (lf 85771570872336) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1482805) (lf 119860592590926) (lf 1482805) (lf 1482805)) (node (lf 14564376776) (lf 1062957271447494724) (lf 14564376776) (lf 14564376776)) (node (lf 16846315707) (lf 1044916484390387732) (lf 16846315707) (lf 16846315707))) (node (node (lf 810733704834072708) (lf 123155772080156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 532537) (lf 1004384090159480844) (lf 532537) (lf 532537)) (node (lf 876645) (lf 5460866824533992112136) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 9002812839971183280166) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506572230805) (lf 117659958689846) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907571875973) (lf 1062930883168428052) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742763) (lf 990866690986704904) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 1062947375842721842) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3490145) (lf 8707836088069808390212) (lf 1105927)) (node (lf 15772115115) (lf 8855401025763917086774) (lf 15772115115) (lf 15772115115)) (node (lf 62128917192783) (lf 101161445752888) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 8707836057283482812428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1286285) (lf 113259361976336) (lf 1286285) (lf 1286285)) (node (lf 64325255864341) (lf 138553095848026) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675210) (lf 1098989372571549770) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 828760191729549348) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642887) (lf 8855274910680699322396) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 76972189941772) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 9002677715489687502856) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 1044926379995037734) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 1638472) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1646665) (lf 14965768228) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 990866690986868744) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 882806687403638840) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133315338247) (lf 3342701) (lf 990910671452045392) (lf 40133315338247)) (node (lf 11745419407) (lf 8265042170506912530496) (lf 11745419407) (lf 11745419407)) (node (lf 1522279351986053138) (lf 115455096930364) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 974903) (lf 7453250299084138692628) (lf 974903) (lf 974903))) (node (node (lf 18143082815497) (lf 100065222246416) (lf 18143082815497) (lf 18143082815497)) (node (lf 134152768102548) (lf 630578720997998600) (lf 134152768102548) (lf 134152768102548)) (node (lf 123709890977949) (lf 972892974609006674) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609204256988) (lf 107756703416356) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10330573028833030750216) (lf 8855364982673246896156) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 11658630518499585720348) (lf 105013292859412) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7449944167) (lf 765686707470549000) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 882798990822244394) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 123159932829786) (lf 1318945) (lf 1318945)) (node (lf 14564270217) (lf 120959097602084) (lf 14564270217) (lf 14564270217)) (node (lf 16980484325) (lf 666609716033650700) (lf 16980484325) (lf 16980484325)) (node (lf 3195205) (lf 8117540271112959230008) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033271307) (lf 3449251) (lf 5033271307) (lf 5033271307)) (node (lf 11289668611578937106450) (lf 8265069196502723313736) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 14564384919) (lf 107757508788287) (lf 14564384919) (lf 14564384919)) (node (lf 7852466233) (lf 909808493555843092) (lf 7852466233) (lf 7852466233))) (node (node (lf 10134659219) (lf 123154966773776) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418983) (lf 74773166686216) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 1062972122102333528) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 115454224498724) (lf 2056415) (lf 2056415))) (node (node (lf 14698111115) (lf 138550143057966) (lf 14698111115) (lf 14698111115)) (node (lf 11806208975238779568160) (lf 1004410478975811604) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274569) (lf 9002812823478508863496) (lf 7047274569) (lf 7047274569)) (node (lf 3522845) (lf 9002839868166017318962) (lf 3522845) (lf 3522845))) (node (node (lf 1008911880453062800) (lf 102266661453876) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13893197963) (lf 828755794152849450) (lf 13893197963) (lf 13893197963)) (node (lf 16040911023) (lf 7231889365801174908940) (lf 16040911023) (lf 16040911023)) (node (lf 3539279) (lf 1098986069003108412) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155659) (lf 3293521) (lf 118753162035260) (lf 155659)) (node (lf 1315106070263537668) (lf 8265006135112823734324) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 14832722117) (lf 882798991828877354) (lf 14832722117) (lf 14832722117)) (node (lf 70926084186217) (lf 9002812825677532119052) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9597722763) (lf 3219847) (lf 9597722763) (lf 9597722763)) (node (lf 100617462112403) (lf 123158724870216) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510288983) (lf 945863680263340100) (lf 6510288983) (lf 6510288983)) (node (lf 13872528069060052320312) (lf 1044916484390223892) (lf 13872528069060052320312) (lf 13872528069060052320312))) (node (node (lf 14161207443) (lf 8855446040869469945872) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 1004421473286946824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095471648) (lf 1062970465587028060) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1958111) (lf 134148203872292) (lf 1958111) (lf 1958111))) (node (node (lf 51129237069837) (lf 113261777895476) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953526433) (lf 122605479264276) (lf 12953526433) (lf 12953526433)) (node (lf 132506789388489) (lf 7748461248061741924360) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522847) (lf 1098976173398392882) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 7969903274725300846660) (lf 4630618117)) (node (lf 1035927981531652230) (lf 8855419039062914973748) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 972875382422962226) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 7969876222341210996748) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731940491) (lf 7600761199080276983824) (lf 9731940491) (lf 9731940491)) (node (lf 33538661834789) (lf 8265105228598277226574) (lf 33538661834789) (lf 33538661834789)) (node (lf 67626206978123) (lf 111057050402890) (lf 67626206978123) (lf 67626206978123)) (node (lf 2072701) (lf 9003001981259928535060) (lf 2072701) (lf 2072701))) (node (node (lf 98966516703364) (lf 7084360458003596869660) (lf 98966516703364) (lf 98966516703364)) (node (lf 12416630964) (lf 765688908842614796) (lf 12416630964) (lf 12416630964)) (node (lf 1594336947366314084) (lf 630578719991365640) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 17249050817) (lf 7969822193439333613606) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117288054694580748428) (lf 123157785346106) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13893181575) (lf 122606686879780) (lf 13893181575) (lf 13893181575)) (node (lf 7181262891) (lf 7748515291257270468616) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 9003056040948131495986) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 945866977925791818) (lf 9597689991)) (node (lf 1941645) (lf 8855301948771138011194) (lf 1941645) (lf 1941645)) (node (lf 62127843385361) (lf 1044936275599810616) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104664576181) (lf 828743699055018004) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731956875) (lf 138548129792016) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337380) (lf 8855419057754612645974) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810525) (lf 118753631862864) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 1098976173398310948) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5972877333) (lf 8855301932278463594524) (lf 5972877333) (lf 5972877333)) (node (lf 1126004372998013082) (lf 1004421473555382284) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852564549) (lf 882780298319003656) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 7453313361573549899818) (lf 3227913) (lf 3227913))) (node (node (lf 1826977) (lf 138551887888456) (lf 1826977) (lf 1826977)) (node (lf 48933166948361) (lf 111057050353700) (lf 48933166948361) (lf 48933166948361)) (node (lf 1639378441600868458) (lf 9002956938666584981512) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3277117) (lf 9002893914660080746552) (lf 3277117) (lf 3277117)))) (node (node (node (lf 110510650499205) (lf 3482023) (lf 1062970465587003472) (lf 110510650499205)) (node (lf 1581231) (lf 8855365002464456196160) (lf 1581231) (lf 1581231)) (node (lf 133605092909203) (lf 127550328660028) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 9002812830075578630164) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956873) (lf 7600959357463881646096) (lf 9731956873) (lf 9731956873)) (node (lf 65424767508519) (lf 74773166325768) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101304989) (lf 1062964968028889170) (lf 15101304989) (lf 15101304989)) (node (lf 1007711) (lf 120952453562404) (lf 1007711) (lf 1007711))) (node (node (lf 3959660571) (lf 138548935098396) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 1004396185324437524) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 8117333079141820743688) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 8560199070791429079082) (lf 3293461) (lf 3293461))) (node (node (lf 270353) (lf 98967723868206) (lf 270353) (lf 270353)) (node (lf 128107668906121) (lf 129755190755364) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211023) (lf 76969840771084) (lf 7584211023) (lf 7584211023)) (node (lf 3539273) (lf 8707854095871248138296) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 134148203872316) (lf 1204357)) (node (lf 1324087980348203014) (lf 109963242962996) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14832722061) (lf 1004423674591936554) (lf 14832722061) (lf 14832722061)) (node (lf 13577380161132323242064) (lf 7969822179145682452492) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 133603213631667) (lf 8265105225299742343240) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288969) (lf 1004421477313478724) (lf 6510288969) (lf 6510288969)) (node (lf 8389615707) (lf 8560172037099036901396) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 1044909887320743944) (lf 3825655861) (lf 3825655861)) (node (lf 141302345441441) (lf 1099000919389798492) (lf 141302345441441) (lf 141302345441441)) (node (lf 1056893) (lf 1098997064119549988) (lf 1056893) (lf 1056893))) (node (node (lf 33537050976269) (lf 131953475846196) (lf 33537050976269) (lf 33537050976269)) (node (lf 178127595176005) (lf 972882532805312532) (lf 178127595176005) (lf 178127595176005)) (node (lf 128108541542600) (lf 8707691939896383438856) (lf 128108541542600) (lf 128108541542600)) (node (lf 3260709) (lf 8560172053591711318066) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3293533) (lf 990899676335702084) (lf 9463472261)) (node (lf 1342104577880973322) (lf 9297996782744185028662) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 16040714443) (lf 1062972119552196658) (lf 16040714443) (lf 16040714443)) (node (lf 16443662547) (lf 972854491232206860) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940485) (lf 9297861653864642740240) (lf 9731940485) (lf 9731940485)) (node (lf 64324987412517) (lf 9298167932724164952142) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733439179) (lf 972888576562495562) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889558077) (lf 91263491948580) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 450583) (lf 8264952078723155656732) (lf 450583) (lf 450583)) (node (lf 33539064487979) (lf 105012756185100) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 666607514057605128) (lf 1925351) (lf 1925351)) (node (lf 1157563658807279808) (lf 1062940778772791334) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 990879889489035404) (lf 113262583201856) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15503909071) (lf 122607492284452) (lf 15503909071) (lf 15503909071)) (node (lf 15906726059) (lf 9002893888271801679880) (lf 15906726059) (lf 15906726059)) (node (lf 3227955) (lf 101160438956088) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208351879) (lf 3309929) (lf 1062960569982255178) (lf 11208351879)) (node (lf 61026049810471) (lf 119859250413626) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716465226540187664) (lf 107764957872188) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 138554908754100) (lf 972858889278357524) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 13892706443) (lf 7379508356586416799760) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 105012756471820) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057693) (lf 122610311200848) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 101160438923300) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 5972860937) (lf 8043681221830785957916) (lf 5972860937) (lf 5972860937)) (node (lf 33539064504349) (lf 1044940126306500620) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 1044909887320260616) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 8707691958588081111082) (lf 3195149) (lf 3195149))) (node (node (lf 1826971) (lf 138552290541646) (lf 1826971) (lf 1826971)) (node (lf 57729796874249) (lf 14965932068) (lf 57729796874249) (lf 57729796874249)) (node (lf 16980484331) (lf 8560280116893024223240) (lf 16980484331) (lf 16980484331)) (node (lf 3408193) (lf 945857082321141816) (lf 3408193) (lf 3408193)))) (node (node (node (lf 109960357789828) (lf 3228021) (lf 1099008059235991632) (lf 109960357789828)) (node (lf 1974465) (lf 131954281152576) (lf 1974465) (lf 1974465)) (node (lf 133055538421906) (lf 129749620613180) (lf 133055538421906) (lf 133055538421906)) (node (lf 7986913385) (lf 828743700665794580) (lf 7986913385) (lf 7986913385))) (node (node (lf 720655664502898824) (lf 8855337954478412857360) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 105012487749640) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 1099000918718709842) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 107757508788260) (lf 2105595) (lf 2105595))) (node (node (lf 10537361555) (lf 9298239962830412316700) (lf 10537361555) (lf 10537361555)) (node (lf 516143) (lf 860288693830090772) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 7231925392399170682888) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 1044928579018293290) (lf 3424537) (lf 3424537))) (node (node (lf 6509830161) (lf 6863008549512073887796) (lf 6509830161) (lf 6509830161)) (node (lf 1486246157188972619) (lf 134148203995172) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16175194347) (lf 972854491231846412) (lf 16175194347) (lf 16175194347)) (node (lf 3260747) (lf 9003074058645175894072) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 80273610948740) (lf 3359063) (lf 1062968266563715132) (lf 80273610948740)) (node (lf 100617059360903) (lf 113261777895476) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906414733) (lf 1098983323848310826) (lf 15906414733) (lf 15906414733)) (node (lf 16175177961) (lf 882782497342455820) (lf 16175177961) (lf 16175177961))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089971177462849682) (lf 9298167929425630068808) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 123159866687688) (lf 1044942878508122180) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980599003) (lf 945837291111841812) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836931262867980292) (lf 109961632350236) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362543157) (lf 1099000913752653832) (lf 4362543157) (lf 4362543157)) (node (lf 1153045214564941984) (lf 1099005860212703327) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056881) (lf 1099008059235991588) (lf 1056881) (lf 1056881))) (node (node (lf 85837127663781805736280084) (lf 109963377180726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178127595151364) (lf 1044940126843371540) (lf 178127595151364) (lf 178127595151364)) (node (lf 7449976939) (lf 74772159889416) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 972875381953134642) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 7969939303522319876164) (lf 13221601413)) (node (lf 12550791339) (lf 9298023804341949300790) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412361) (lf 882810542673657912) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315731) (lf 1098955282677628940) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537246853) (lf 102264245534736) (lf 10537246853) (lf 10537246853)) (node (lf 64325524332597) (lf 138552827412566) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139035) (lf 1044946171204460618) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329235005) (lf 909820588183601188) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159251) (lf 7084387479601361141788) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 882782499154460684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 666607517010395144) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 8560172046994641551398) (lf 3227907) (lf 3227907))) (node (node (lf 778267) (lf 131954281152576) (lf 778267) (lf 778267)) (node (lf 126457663258758) (lf 122607894986788) (lf 126457663258758) (lf 126457663258758)) (node (lf 16846250155) (lf 8560199052099731406856) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 1044936275599523896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 3244397) (lf 1044950569250865232) (lf 1368199)) (node (lf 11745452199) (lf 9298239979323086733370) (lf 11745452199) (lf 11745452199)) (node (lf 63228026183699) (lf 12818448444) (lf 63228026183699) (lf 63228026183699)) (node (lf 974963) (lf 747678907372978196) (lf 974963) (lf 974963))) (node (node (lf 7600842263877932630150) (lf 8855247882485865283600) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098979476296319124) (lf 127556167467103) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1567320846489067548) (lf 134148203995216) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1153060609606975708) (lf 1044936275599491108) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10330573015638220111880) (lf 113260167282716) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 68723839311925) (lf 1098983321835044876) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547845) (lf 7969741112153366380552) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 990885382684377130) (lf 3326221) (lf 3326221))) (node (node (lf 1564815) (lf 1966192) (lf 1564815) (lf 1564815)) (node (lf 15638012101) (lf 118760074313764) (lf 15638012101) (lf 15638012101)) (node (lf 16980517101) (lf 6789068428839538032652) (lf 16980517101) (lf 16980517101)) (node (lf 3522881) (lf 1062950674377605176) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006739467) (lf 3252619) (lf 1006739467) (lf 1006739467)) (node (lf 32439284441139) (lf 9298167925027583557696) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856315822102) (lf 909834889686761540) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 8658001977) (lf 8707691946493453205524) (lf 8658001977) (lf 8658001977))) (node (node (lf 3422773267) (lf 9298086833846011674640) (lf 3422773267) (lf 3422773267)) (node (lf 101717107859607) (lf 882780300131205128) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 1044957723592818776) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 1098986069003108388) (lf 2105535) (lf 2105535))) (node (node (lf 12550627475) (lf 109962840309806) (lf 12550627475) (lf 12550627475)) (node (lf 1564847) (lf 122605479100436) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 8117369107938839773192) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 7231952437086679138354) (lf 3375389) (lf 3375389))) (node (node (lf 15100813469) (lf 8264961099116549947444) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519692063694858) (lf 1004413778718703654) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16040943823) (lf 6789149493632830849036) (lf 16040943823) (lf 16040943823)) (node (lf 3408207) (lf 972885277557686332) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 2483101701) (lf 3539287) (lf 1062977062656868412) (lf 2483101701)) (node (lf 100067236438150) (lf 123157382692916) (lf 100067236438150) (lf 100067236438150)) (node (lf 129755929673868) (lf 882810542271004722) (lf 129755929673868) (lf 129755929673868)) (node (lf 8255348851) (lf 990868890009960460) (lf 8255348851) (lf 8255348851))) (node (node (lf 1206973497100812292) (lf 6641530507245635469328) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 33538930286643) (lf 123159127523406) (lf 33538930286643) (lf 33538930286643)) (node (lf 123159866687688) (lf 1062972120760156228) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846250203) (lf 1062930883168305172) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771907383428) (lf 131951865233436) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115288719541) (lf 105012755988492) (lf 106115288719541) (lf 106115288719541)) (node (lf 942181) (lf 630578717038575624) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 828753594928267302) (lf 8657969217) (lf 8657969217))) (node (node (lf 88521223348365) (lf 123157516910646) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369543813) (lf 1062972117538930708) (lf 15369543813) (lf 15369543813)) (node (lf 7449960523) (lf 1044909887320457224) (lf 7449960523) (lf 7449960523)) (node (lf 3195179) (lf 1098976173398556722) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 9002983993249698086980) (lf 1006706695)) (node (lf 1053944579064422538) (lf 9298239977124063477814) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 53331750412305) (lf 945860937456959544) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 9002983962463372509196) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 1179664) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 131956428636256) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191345281055680184474) (lf 1098989367538212938) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 97860561813540) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429905047) (lf 9297996768450533867548) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 945860934504169484) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047258149) (lf 765686706262540296) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 1062940778772955174) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 117661166649416) (lf 1319067) (lf 1319067)) (node (lf 48933703852101) (lf 107764957872164) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727060930667) (lf 1044909887320621064) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391803) (lf 7748515317645549535288) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1140924421) (lf 3285391) (lf 1044953867785797712) (lf 1140924421)) (node (lf 16040452263) (lf 8855337980866691924032) (lf 16040452263) (lf 16040452263)) (node (lf 1522279352254488594) (lf 118760074313788) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 7986896951) (lf 765693305882492948) (lf 7986896951) (lf 7986896951))) (node (node (lf 44531361882121) (lf 9297978747454954586128) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 860268901815189512) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 1004421478253002834) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 111055640952868) (lf 1056891) (lf 1056891))) (node (node (lf 10330573028833030733832) (lf 117658213859356) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 11658900736126696767540) (lf 81370236092436) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7986815079) (lf 7231889363602151653384) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 7969876238833885413418) (lf 3490065) (lf 3490065))) (node (node (lf 270365) (lf 138553095848026) (lf 270365) (lf 270365)) (node (lf 15638012041) (lf 120952655151140) (lf 15638012041) (lf 15638012041)) (node (lf 1941733) (lf 9002677717688710758412) (lf 1941733) (lf 1941733)) (node (lf 3227973) (lf 8560262128882793775160) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2885804043) (lf 3473785) (lf 2885804043) (lf 2885804043)) (node (lf 11289920815357227335731) (lf 8855365006862502707272) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16577650899) (lf 107764957970500) (lf 16577650899) (lf 16577650899)) (node (lf 7047159865) (lf 81369229656084) (lf 7047159865) (lf 7047159865))) (node (node (lf 10403094675) (lf 131951059927056) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 122604673957896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 1098997069152944216) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 118753162035236) (lf 2056383) (lf 2056383))) (node (node (lf 14698373275) (lf 100067638165556) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705601592) (lf 909808494965243924) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584161893) (lf 828737102253850632) (lf 7584161893) (lf 7584161893)) (node (lf 3359007) (lf 882803388063383602) (lf 3359007) (lf 3359007))) (node (node (lf 160532187619332) (lf 8264979113515059462196) (lf 160532187619332) (lf 160532187619332)) (node (lf 15772377291) (lf 860288695306485802) (lf 15772377291) (lf 15772377291)) (node (lf 16040714415) (lf 765688907835981836) (lf 16040714415) (lf 16040714415)) (node (lf 3178833) (lf 111056043720764) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p32573 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb417651458e721f72882c3692209450e0108392a283014406a83baa27f015c12f8222a27b0bc4848513b88ca2a7289ac8930f4944ce0e281d701dd430e44687788feb430c3fa46938d2a1a4c29a45b18b621802893c3710715443e2a7858a8dbb13fc06a86dca21b13c40f891050a0e441e3ea883d907e20f2882c1f1070943fe1b986a10bde1c2a87bc63b021a0a5a0d7c62b0ca106b60d681bf035d215e15880f3022d081629f82048e8b080c39fc0630f161ce6443874488ff14dc23f8fdf0aa23b4c7e0802d0e7e1ce4103473f8f221cfc3f1847f1fbe15447e08ed3005a441a39cc47f1fbe153c39aced321fe3f8a23fc47f1b121ce439a484d8f221cfc3f183928e771a643854739803e3b4a39ac5370e763f042aa8ed31fc2080c7e8860908fe36241e785370f161e3439a8739109a215c85bc5830a4217127edc5c70fd3446c3c6473b88fe36241e4873b0fc61cfc3c8910d1fc614dc8828ed28f3b05643b5c81711261daa39dc53707251cce35985c88903006c06f809e88ff44347f1852d0a52310439d8011002a01d487b85250c42188c7ed8f7b0fd23f042aa8ed31fc242dc7e58095011a3d2c7078025221e1e24399879d046a44cc196829b07b20ee4240847f060942de39d87e91f8215547f0910d1fc643dc3108fdb0a4a01d400a85370a5a11bc7e884a30c120fd485685c48fd343dc292873b0a6e1fa47e5808d1c1e3f441e090b7071e3f8487ac7df0c121ce442b85c48fd31cec8868fe321ee18847ed852500ea005429b852d21ea0e3c3ed87330fd20fd4251846ea243091c70750f7a1ee3f842aa8fc10e7601d400a80110a6e14a462190f5071e1f6c39987e9108642dc707808d01163f2c7a585a70a4e0fd41f985610946109c79383bb0a5a14a4112846f21d542de29b910d1fc61cec2aa8fc121ea0e3c3f1873f0f221f7c39c87511da6448403a8015001a028c8768207030642dc73850f78b7a1cec88685770ab2449c1ec859b21ed449e8938fcaa2671cec7e580951e96167403a80110a5244b6119824b0445449e39d85770b7a44342ac80110a520f641fe83b68e7744347f1804d224e3f0401980170e7618843118fdb021a3dea39dced3226a39c4014910d1fc601348968537040a1e3c39d88710f1a1ce442b91271f8215547f0913922663f7289cc6b30c8944d68868fe3009a3b4c89691271f8200cc00b81011ef6188c29b85551fc244d41005137804a081a89ac78f0e7621c488c8fb2a267101c7e88fcb22631824897c59b0b8944b616282af1ce23dec018912b8202005a893ced3005a44347f19127006239c487987e30e7e1e4487651279da600b4026910d1fc614dc00b83970fc61cfc3c8802d040e43b415791271ce144a61608206a24f04047bd51258b3a1712891c6b50b8d44862aa8ed3005a3f0288fc3930b9244763ef911b90ee215a88cc2c1222f1ad4322510da21a3b4c2ab8fc1005a14dc10150fba1f61e7288ac8530b8943d61de90f4a2271f8c39f8791040544363c8873f0fc63b4c2ab8fc1005a14dc1c985571f82153c88651118e7621c4322510f8a6e441610390ff85823eca87cc66b027e0c0a87ad0f51f9644143ef87390ea20234707910f00ea43e404f50f5a21e14a403a8011220e1f6c39987e921fe3f7c2a68fe10b3643d41f9510f805a3b4a886cfd122170f047ef51098f12080a883c537072d441629b808d1c1e440e0138396a20312bc23750ff87823f4287ec7e921f722143ed50f99fa20364008800d078601b46c450f78aaa3f842a88fdf0a6e14a403a8fd10c1243dc2e290ad07e543de00890f5884e0eda879c54721e300ac1cb50ef81ea045a876c549058a081a875c66b027e120a874c1170f1e1d9642f8764a1cf1fa4442874ca1cb064405250e38262196c870c15d21bf1a1c86ec771107e2202093c3e700e104863db889310f101ce093800f024101c6039800b00e1436e27c85188b9715ac17b80530449171e2e5851d0b8d4366867811ca1af166c2e450d587c20e82869c5210b05434600190cca19f03fc07e81da8dbb17fc21a46db8db61bbc36e5089859e4222866c6230501432e27f8434a1931714863c6030b19431637686111122430e4498860a18322143f450bf8202048a85ec4171e0942ee2ce859b1d6d42e6442879ca16f0a7409250b58002167411948118e762042859c73510991ec639d87b0a1630fcc3f887a2a15f1724856c7e9110a214a855c7110c211e5e4438796a153007c00d8deca14f040409247f18e7e1fc2852c797110e1e7a851c7170d051e564428794a1431ebc84fc8770f4142760818124a13720ec84cc8670eb9425e09c813d002d425609d8137002d424e34b81750981424602b8224a11f13ec1fc843487070da41c1508d811e096411f508b8596195608082968c9f1954296864ea1130404843c631052d42160e081c9035542060e181cb035541fe1e58ffaa0fb41fc840907ca0f341e4842829f05663b02842cf8105423b82840d0811dda0a847c350838dee1bbc11d8346a0ff41fc15b829f05663b1a840c2a505763afa83ed07d20ff41fc15582c11d7941fe76d82a71ef941f67648f75055e3eea83dcfb70c123ee283ccf791d9e0a9c7d75077806a04926ead07720f2006c00f8dd4a0f341dc69780251a3941de00e80230052347a83ac1f10701) (ReplayFast.packedGroup 6 0x1fec423520380c203928e9d1d30c1d4806859885488530fac21451ff8e4a13948ea51fd8f261f928fdd0950609223e330813508ed1df63be888ea3f3012c11151f78bea186a8fac56b044547ce38a8382a3e315d41dc51ef839603ba8f6c54523d743548f4c7e90b91479e1fe8096a3cb0fe436e51e383ee139c28b51e182fe1a8c26151df83c6477638f8382a3a31d7c3ea44e989d247423d4c83d0f51476e2a7858ea3b3219430851d78bc202d4212486b8fae21aa8eac1f90a2d474e8e58508a3a307dc28b51cf8ee21f528e6c507239720f4434489b913603928bfc26d00e1457e2b4858ea29b20443f051398d1e12aa894c85f106d44668ae910da1360392876c1f721b54396212841f07f213b2871c0470092076a858c54d0b1541d60de884691371d8443548998be6186a44bc10d0c760a6244ac00b0026049232fc3730cbd1d1600f87449127122c871489180464392446c5412271222e2a491188e671504399488786d24432442c085216121f61b7917e8ebb13e43ae487786d2457a433c5a72299215e01490ec907f152489448338056215a1c2c3690709094e1b782528a0f13c428342ef86da0bba12ac36f04a909461b78250904b0da483a438186d20e021bfc36906fd0df61b4837c8fb300ac1c844ad89e612b2214c4f708511dfe3ec877e8faf1f643eb47c38fb21f0a3ddc7d90f751eae3ec87aa8ee71f643b947618fb21d820dec83f03791dee41f877a8ff720fc3fd47cb907e20923afc83f0ebd1dc641f877080131f2c00447c98f961f223c9c7cb0f251d5e3e587568e971f2c3a547b38f961eca39ec8330e7920be419882e900f20cc403475590661d52409c8331025219643388648ff3219c3fc47a790ce1e9a40cc87d1031217e446888a9043223441047bf911a1efa421c89310851d064498740902f224c40b47bd91261ef23dbc8930f6d05b642f816c90e3217c438482d90be20b23e3c85f0f8d20ae43b882a900721dc40147ed90ee1fb23e2c8770f891d4643b87509003221c4004787910a1e1a398c8850e61202e442880a8ddb225c376484991361bb2423c8990dd9211644a86ec908722443764527908a149a3c3c8430a4d1e1642485268f07211c29341bd8f0a06f23c0c78303791dfe3c381bc8eeb1e040de47418efe06f20b6c77502d900263a080088e7b1cf400447378e6e0022398c73100111de60f284f10a0e20dc446877902ce065c44586910d7e20d444987bd05620cd28d9c54122510cd61b58334866f0dac19b44ab89e612aa23ac4f508e911de27a8476885b13dc216442b89ee10aa282c4f10a0946ae0f891b2a30f0dcc8d5451989f214628b4c373230d44f62ba913ca2bb07bc8ae51058e42441210dc5a722d10346068821a88e318ec23850d58a8a44da849c55121a9138e271909284cb0ddc13244bd89f612f2180c37506010c161ba8304860f0dd4183434386e60d0a1a0c3730681120e27e848285ff0dd417f430386ea0c0a28ac4f90a2947262f9908e898b13ec26244c189f6130225fc4fb097d130e27d84c28a2713e4289451189f2144228bc4f90a2d43ae27e90eaa1f30dd487c51c78062464408e51c582b2470e41c876f90fa1dba8e0c6091d9d44fe2ba913ea37f045c8488394a37b14c4326481d907e20723dcc87d0f7146ee0b981a4a3731d9c43951b780ae15d41dd51b581a2033400b51b389e21c84282508382f6420a8d8c9ad0622265a8d7c167032d46b62a6858e8efb1f643be51ab8d320d0a284c4f10a1146a601983a0a34f15ac2c751a38be217bc29a4d39907221ee43e887a9a570c7418a89949a3b468c6958193032a3472695cd39031e34aa8d2c56b0b15468e6998d23032236728d0c03100d1467e3d687daa33318ec8cc519d82e202ac0d2519b8e46175c36a5199821a11b28cbc5b90a690d161b98344a32b040c23751938062047c8c8c01300d1463e27e84f90935463627d84fd08d1462e2b9856f0e154626081846ca30f1a641a2484f909e1d264198748a30b00c403751838ad20eda8c0c56b044145fe0608254868f0dcc1a3517d86e61a641a3517b82e606aa8bcc70f0c861afa8b9d17322ed17e62fe85f90a6945de03d82348a331ca428c517589262a3a8b9d0b90e9945c618d8315063a27c28b7c7110d7d42c62d390b122d145b60139166a2d70dcc3168631068545a60428234a2cf150c1cb51658a86167403d8027046a43ec1cb47e390661f8a3b3c8330ecd458e30c86150e1542463f287698f961da23d2c52f0a621a923d0c57521211e6637f86fb0df2086418381d104c9086e37f86fb0436099221ac4f9019610d21c5c3710e5a07ec1c5475d8e5a145a32fc44903de1c7427885e906de030419688351076224c433877f0f4a22443ae886522c2095407180e50c1e18441148561008601ec00d859d0a7208d43d187a1106621dc39e88450f32002429382130266197c0de86ed02c21a2c1a351618bd20dbc0608252a2bf1c541c0515d89e21c742248506a2b7150c1c951598a82007c894515780f612028aac5410d6a17228a9c5450b3a01ec89b823322a342e43c4514f89fe13f41dd514b8e5a452a8a6c08504651eb644287aca29713e40fd8518a293032c0775045a29215242a29044a2933bd42a08ef6a28f451c819854720dd451e2a08543206911c6086847085db)) (q (ReplayFast.packedGroup 6 0x1d6c1b9837521124cd4930861d053a344459a82010f1e21c46278ca1048e222c64d422d841a08b43c34d1584e21632688c37506e6498414e802d255e00b41ba837324c20a7499a852d0a6234449b08b4e9a230dd41b9926105960a7499a852d0a62422468a837506e234446958c329a231874016883f11161e443f18395077a14b429882470b1e344268ac02d1a2a4d8610387910fc64d841ca408b86e60ddc0455361877a163a9afc24717351d6e3ad9359805a4bae10192eb0f211d6e13a837306ea1d6c14e926125a20b145bc475b84022cd41bb83710f1e1e2c43890b30eb62bd412393590c0603ac139535999362fcc2b0837306ea160c1de9359194218c414d801326bb00bc075806a8eb72cd43ad824719354d6e1b983770b5e022a3adcbf30ac21e243ca80430422084c00f82750eb60f3c63f5359a5c63214310888b189d4d5e1bb837104e51d6e3c590b30f221d2403185830182079c09783150c12197407182ed0f721d6a9aac59d0e654d4e25283f4a6a30f241c9534f8fd21712427c063109e160a9a6c32f25b12ce6592931d16714d2e3a690c107e54d261bb83712266186c139534780160e829a2c37726870dc48998272a68318bc236533f8d66435a99ec6b9260d33ae07a837306ea4b8c14d863119d54cee03d807d180a4c7463b514580420e548a280629a17342c29f853d177d342e64b854b17c52fce6858bf2a67303ec398533786520b4a99ac37306ea4cce080829aa66343740ac532f8aa64cb6369864aa6570dd41b88d2b06522eca994c4af08d10c961ba837122e20c9461b532794fe2eca992c01302454b461b9837519424b4460f408b811608fa991c07b013d4c868598582a63f1e4c101531d86e60ddc98dc5b9012a08fa955d2ab11194c669128582a62f16743c353158ece045a989c37506e234aa988c5a707e54c3e2488ac4a61b204c3c8530b8e7a1e42685c37506ee15d41104c4599e2342c33e8c44a6130f648d453078a8a081c3f490d6a55b0e5c95687e4a60b013403753038b8a4c0642e92ff8f26080297ec7890f221e34860875522360fcc04f84410b894bee03e92f98f221d54051484d8a7e00b41e2884d040d4bde30485c4a5eb11e4979c04d07714bc604285a707e94bbe03e80a2a5db0d2c1ac8a52a5d71f8c1cb52e9831e24525f9d2e506ea0dc46958bf2a5cf18bc32552e586ea0dc419452e386e60dd4970c10d0c760a6a849c03921254b7e19789a0a5bb446c2e152dba5ae07fa96cc001000608d48508282a5af1e4496ac755013d4b4e86a878d223615142e252d18c620a52967c34b14014b3691780a2a59701ec05152c98d4e194a963c32f258b16748bb52c38ea21e32960c1a320ed249e369864e924b249c492834d12654afe2ab91a8a57b11e48c452bb88f20f6c95cc56907714ade31480fb08b94ad60818122a567155c958c3e323514aae438878e87cb0f9495552af90ea4ab63c98206a55715448d452658c5e465254ad09b251529fe1ba8371064129f6025821e948317a430749fb86d61a4442148ef8386072c93248ed91da280c1a689fa91db0d441ab8a4091cf23bc4738a7d088223b2473c449087a239a477c8ef14fe10fc54a52a9805a4a9e889838ea45318e491452a58d221b02951ce6f1fb20b1476752a1805207fa94fc72923a94a760fc8518a53707242625299816607cc0d551298e2644a294bc0c70192005a91ec725247947468e88384a52b059c3488334a5271394949475d83f61d72949c7252523178436c528f8cd20c1a946c1f921b54a2e0f784450a114a263c98784a50f09d431f82daa50b133c4ec5283899a2b02940c443086e25724a9c43d12a50bbe18a812f0cba0bba93fc48b156949f680d8e2103223a1a8bac48b22e949ee32d86828217042c08381da862f07a41ab8715062e0e0293cc173068d49de0ba83ff098548ee030923aa3cf033c8f35275853a498483e52738072048a3dfc7bf0f9d48de0b99168a46b18c43284593908648d22c8c5910a52164a3bad23701c505563ba876f02a919362a9864ca4e3010c109526f80c20572936c68f0d8149ae37c86650cd646242605269806201aa933c13705fd499605e81a4a4c3040414951298a0a44a435f466187f2498209ac1350cc241d2931c2990605498637786f30986072c86541998efa066292fc76f0ee91de62678778a4bb009c1c9925b813e49663ab87e48f4708d4021873d0f45495e85987dca4ab1bfc36c525383ee483a8bdc0bd22f549460269184a49f00c4091524d8d4208f41a3524ba1c601a2924d1290a09491e3b787d107094916867812289bb05d426e81aaa48714ac2998650a483206441c523f8a9e194291ec4e50a2d1dee0fb84e7241d0e0e1c181990ef61f52274c72509d105be0b78171002d48ee097815c8fcf05d40d547618ec21f9a91cc62f231148de84c8780a46b218430752338aae1942918c6f10df21b62917c75710b948b611f8248a457198c38552298c6a1c2a2f6c5ed04a5489e0fa917aa44b42cc3c552238faa20f428447f18fe21e0a910c0270145487e026806aa43b16dc11f521b8df2120a90cc69709b61b6290bc789040d47ce1ac91f2a42b085c18292138e020992908c4cf0e26141a19bc1670d220cda907c7290a2d48362ab83a0a4171c54904c3830d82481e42f87cea40b) (ReplayFast.packedGroup 6 0x95c1114b9b81be02925cbc00501352e0e03e809e81f303e403c873096d305d426243f380fa166c1f94b6585e208925aec6990da92d5e2b0927096a70f3c3048582969f188407a88570f12202c5a4c45d08e6127259fd30d10ad2ce637c86f1165f192436a4b2980fa166c85783f28f8b081c1b187c50f192c96012801f1a4928de11d817b06811ec607d82a705061e14103451f8f62147c100878921721eb451b47b184fe4b643d8878f03fd2c7e16792349633152c016820295cb084c3cb878a95bf0b4453f4acf8c5e12bc8ca4a3784fe09f42928007046927f6016854b072d27d6390850693db0d4c32249e78a9600b410348938a92188c10382810f0b1eb43c44625a3e61d043e6438387ba01aa116c1e3070505b607d862908bd022e02280810116306c6278b73165e00b42a582ad040e1e443f1816d22ce31b20b6c02d0a96306c5b982ad040e1e249ad8c0102da08b21f3c6d30c9908b65f9837306ea0ddc4fa89fd13ce09ec116416d86ea0dc499b408b808a02040e281cd01162cd45948b19034a00b42a582a701e6081c3c487910f1e1e343c987ad0ece1f8c3e3911b07ce0b4c16d8625050618740b68b530aa64cbc3258b490d4e064c1b1416d8f5a03cc141861d0a4a42e4567816d1672435c1c985c50d4e192c2a78581169d18960798117065e2ce459280f306ea0ddc1b8819306a60d2c5a490d716a61b4c51b89ed04f608365f9837306ee08321f3cbf311260b8453f8b2c841b083410587850e621654174c075047d022e022808101160ba40408c1f054e0dcc12083e718090ba65bc8029183e0a9c56a82d3048e326c2a282070f121e3c3c690b90f5a446c9b1816d8f8e0c240798bf306ce0cbc2ce8adf050609f411882350d621ab431282e9049e09340418847037a077c0b64adf81e62fcc1b3832f0b3a08c411a828306be0d8c13e85c3049e093404186250c4e1c7c0c482e920e9022e519808a95b7001c141416d865e1f1c1ae81e90e2a0e143ea87cd037a210c07b80830d1e05b2519c29d1273152c01692ac81170dcc49c8b69054e27f4197808a92730dcc1b882bf13fa28141a580bd125521be2ce85c88117152c0168b6526b6022c5cd85950a5614cc103878d223645542e492c917411ebe3eb888287cf0cbc4c0404581022efc58f83e7264e2ee45d98bad053a01145ae82d117da151c31187af17524d6c0458be70b2a21ba3d7cbb305a22fb42a38035053a2ee437f83730dee0cbc3d780f11272047c0d186d714a524e61b983710d6e2f740d1893906b2290a3d7c32f0c460a0c3d787ad213e21b432286b517ce086c2088bc4808b01145d64a2f85061ecc3c24a2d88f212724f8c71b0d06220c3eb838493df1c6c1c2404581e60a7402285250a3e2b6c56f8bb8808b2ee414e80f313de2ea4197802b05061ecc02249efa6b6022c5f385950a862b7a022c7e522ce2b6a004c07f008a002249ac52b0a66192a491c37306ea0dc45168a2f06b224d2449c37306ea0dc44f789f10696248a3adc4a508bd0f9e5d68bf305c20dd41b88a32810302041f38bbf163e224c14e875b17da0b3c5ae8ad3048e2d745dc824117522f9c2ce8adf80560dcc1b883970fca1f7c3b4911b022e17241ac8a0b86a6290a3adc081163e2b6c04092e317a20f9c58f8893053a2efc505933516ba1d6c88b8bb894172b6c299808b175216749718bd10c420a745dc886f8d6a1914437911b22a9224e971837306ea0a4c930829501e218c45f68bd1177e2d745dc8a0b11262b6e1238be694171bfc37b82470da9224e015837306e20b0c35a91171402282c439834b26291d6e61f8872895b1e5410843e781020f9c2a38bbe87cf0204971837306ea2efc5f6863105360a5416780f117a22d74015853d0a8614dc28f8bf306e60dd4318829b052a004c14e8bb917c62c7c5f3935b17520f9c3b1880b08ba11cc2088bc5010a1cc40218ae50ad20f7c1dc43e7822e064c9968bdc81034b8c13a80810a3e342c2a58549190a4b44650829d059a0b3c61b8b7915a64a843c4880b08ba11cc0a8814d19162bd41f3849c81030dcc1ba875b1a2212b4016889315be2c640408b570c621f2c14d8b2d1706003c00982070f221f8c1ca814d077a01ac56d4081895a34443ad8adf16324b8c59f8acf005a4c4c0404adf95be00b49728b97058a081c3c88c3f8fc643ca5cbc02d17064ab25c4c5310a5a163a5c1c37306ea0a7415c82950c6231325b7c3bd00e12b7e5cb8adf25ca2dba56fd2e3171200b45b982b3040e1e3c4388adf17421884445935e95bf2dcc1598631005a081c1238b9b04822d942ce854f0f1a446c2e486a70c95224e989889295a703c46754a33863a28ca449c4ad005a34443ad92e311262b3c59f8b19165a02043e58b569127224c01692e306e60dd49728ad3187e02046268631052a0a749564081858a0202449c0d917e603ac56f8b8300860f0c8a247cb86e60dd431882cd052912b66888275166a2de49b08c908103081c31080f517e60d9c3c487910f1e202c3b3887108ba117c87786450916196c098868f099a05a40ef870f0d0e224c44080430f9606f4398808109594d8614e82c525a132461238c9b189e00a49718c85040e1e243c8878d21721d9c88d90ef032632442078c7726c24d8e1208c04a6c316742e483530435445e31091169a23))) (q (q (ReplayFast.packedGroup 6 0x327a4acccbb006219d49928337006201f403480d9013e1d5c3f292d1193e241629e88f88ceb01f48748ce9066e0a7433a82cb17d630bc012927f01f61e243c887310eaa00f44258b13006201a406c809e909713f427f8043236e2fea33ac29d21d233a419b81d50e06312c33a82cf18e22fac1818c2f0a7e009493f80fb0c521ec43c48731065e1eb401e8c1505020b8499b8bfa8ceb312c19b867b1a3511d60c6809d08260cdc23a88270cea14f45e14827804e2f0a33ac18d013a11d441387e5066e1d5c425841321d2090c33a484b89f213ec36984ed0306028c03e8bc8904f11d4209833711f22f0a23ac827082643a419b84f909f614fc01284750da613b40c1884b0fca23e463d8c2118a601f415380a3258649fa47cc39307920f141e08aff24123322425c0250a7e4c7a23ac025066e14fc209884b194a444c23a484b804a0cdc29f88270826212c23a87e50f2649fc1608cc290970cdc29f8827082631ec6448bf5184218a4157927f0f121e1c2d382431811209e209833724ae0f9c12186750a7e009441387890f221f8c23a8c7b194a32245fa8c090c42169c3c3447588ea0cda413c0250ee714fc101467589fa13fc5e18bf117aa2f245d5853d004e18841cb85a70fb61e1c2b091b7174d0f9e31882cf07cd11d62d1839317f211d22d1c3c50725129e0f88721070a441c8d54475872e323a062d259072502765c0818d066e031404e8b7d08ea104c5cf447589fe13f48db8b6325a22b8c021801b229e2e3403e935b0a72166c23a884b16a62e1a23ac73108ae1e1a04ec18d170201f419b809d08ea2e7a04ec0270a7a0fb41c987dd21661f943ab84ff26b613e427d8583094e13b40c1809d170e167e2248441153d129e3698ba50cf2463c5c94475871a026422ac5bd083d0fb627e84ff077a0f241da804d15c503160e381cf013206940628b7d25a22b8c04c83370e0e076437a81c709f6104c5c380ef173e186c06f86091209031619b80c5172601f429e8027078a0e4c3ed90c107ea166c5cf8b93066e13e427d84ed0da619e45d240c589fe13f48db8b6300fa4d6c56884f909de13ec9048ae3003623e45be83c9018a14f41c98ba50fb6430427683f50da6337a062c53b0086006c03e83c907261f6c3f287dd0f2a43043a590b3042608441fa83f100c6160c32e80c50bd2168c06f8675240a10aa0c6c099066e13f40e381cf09de13fc4138455172a2e0456881a7174a01f429d8cef16fa009c1cb87db0fca1e54860875726a612149ad83ed07ea167c2d191b724122d8c5718043031a1cc410981330cde19ec33a877302b10fb69ad853b004e0e5c3ed8ad109fa13bc27d84a5094e2e342388b6b0c4619bc33a87870b3e0fb4423881d08ea13e427e84ff154e132c4ac535b89fa13fc2b091b716c54d4e5d29353066d33be5d2833719de4d4e33c8b9299df453c5c684a511f1337e2cd8b9e91f302640ec81c709f62e1c1ea92d115c603bc1e78cee88ab115441388f926a643a48c78cde99df037c4754cdf89f213f427d8cdf19de340a66fc3370cf24d6c66f535389f213f49a9849b19614d4e242935297ef13f427f8561236e2fda0c6c027031a037404e47738ee62122904c4fd09fe48225fac4fd09fe15848db8bf4a66f095c10f530f8062012c0374cef99de1294987531582020a62661c2af18392fe627c84fd077a127a22ac099084243a46718cb517f2325401c855507420ef422a4bf981320e3420e4b03a36e2fe2413d315104e23e604c841c904f155c01c83a1077a434499b93531606338c22ac07d104e333c04c81d909fa071c27d84ff236e4b445fc80ef1616010c47c801b01be018c47d874308aa1cc2413cccf0132076427c81c725a203bc4138b0a9607434404c81d909f2071c9ad8cdf1986140c96880ef104e2c0a9adc4a509f6274a9a9c09903b213e40e38cb1196a32a428192d101de209c57d53378aae00e4996c3d50741089e12b8226a62b434404c81c7039e2e545c081a7171a129498a9327832a2dda98ac4fb12c149fe29f9136a3730cbc10d4cf78c6204041678298989b21ec422483389f213f4177482781be23f2411c621237243ba255c4f909fa0f8c24c433789f213f48c78cf705df124493f40098c461da42a382b1106603cc32281df02d231341418281099a12ac1a9812f1046209c3dc87c30efe0bbc0048336a61f122c98751c5826207ac2448713238a141297ec59b101e20443f687e107ea00048b352d189fa13fc96852d9a2221f82968c04d07b20ed2964c4f909f6259c55e84cb15814ab627d84ff250302542dc8404a31b1a9c276514f89f6463427e846b0a62004c8a7525789fa13ec23851b9a372191291ac6310ca517b606285eca4130f7468848f989fa13fc54d843f11f147c63a88746a3b347641c251ef8e3a11248ae91cba39618428ecd1d90fa528962458a24a1d313f427d90c8a1a318bc8c650c9820611aa688c04d0769342e4b38ceb89922582648c6a302fe0d1a439c54710da21cc3d687e321a20e52636c7150d1e4822626c6270d220a0a61fc05723e1254e940895312951cee391873a9837495c2c14c01837e47ba409c813091611725f6c07d26a52f9e292845e97c701f42cd92fc97bb21642e34bd1a182214c8644bc58e02186a5dcc2c3031e43ba5d6c2bf031e2ea687482069743) (ReplayFast.packedGroup 6 0x4dae2488abea6d3015423e83b8a6cf07ac248865d025e1c6428488390ede1ee443d82ed02b20ac434153658e1e190c3415363801a0044037536180960124183535f8e3207ac2488508a6b744748b350a5a14a08429aac1f126a946ae00e8d46904b46ac8838824a6ab1c849118824814b197434340a1814a00040505353859606929a8c3df009a460a99bc17306893136626868690c721ec43153278f6e4a5258ecb1d00c54c960f981a4a63f01341db531798360e4a981c19312414bde08b80070145433607990cca52b21e43414b658a5a14a41788b6500260a6a949c54526051ec631487b0a23f150c88f51318a8a44c2941c07b1755168e01385a296a714e45a951178586445a449c2af11252eb60128bac9737006c5cd52778a724bda91dc1e724751de61a88778a4b300941014bcf80522f3a39dc3730e752ee60118bb8a423150c86b52098a7244c2902c4cb2505444e2a59112964b00b459251f386a64a528c6c699252545962709276a2a3078c8f944dd83ee13728a7c1e524212096390882489c713ec2715113805a0e4a87ac547078e0e52874c3ab002d342e018855707b20e82677c04d07ba4612674c5650ace1c2a5d0c631059a1942479c56b17410bb632e82ec91cf23cc4734cdf82ea1302556c1f70a2523d634d88f4920f01541da48f582ea118c27084c091e723d4479843b088e2ab2479c8f511e610e448348f5888a110c21b88f4998713842374cbb80a2076a654c5610421327e9148298991313fc06581da990707a40ac4c7b9056203a638c943022a2812497c349069624ba164c2770591316e74d8f01058a41a2625c5f70a69308626c83f90cc2145c0df81c309861bec86548878e42221a215c0c30882179c2154c1983f61cb428a4c098c62192a601c1f3016645225f6c1f5224d2fae42087d72209208e01482c510451d6e07a875a975300a45d44be79392275421e89d697ab342c4b14817902e21e25e7c2b9040d2e060178b8091ff2a8455f843f11fd2f262528be717d92f0e42b915110cd2e7e00f877297270ef41d04b8d8b3645525c3c3bd00dd2c7e2ab8b1e9703012c3c14b7d81e60a025b5c1a300e52d9e16590be963b1e543a14ae985962b2e0808a2f806a048a512c4fd09fe34423c1c0eb00d1149e29382a105663072293cc35054e3062238c49114490fb604e8337163a2d8423883ed173d12ae178829487db14fc1f6841725522df21f6c3ed082e2df2238c4ab174a11c4565833716c214fc9ad809d163a149c88d878307da2df420a8b95170e1acc30485c08f072d8425583370a7e027458e8b8715964d6c5d284710a4e446c30485c10f061acc5be8415172912ae04e8b1d066e12ac1f68a2f0aae2df2255c4ab1597166c2ce8b81255a2d9a517c3bd07da2df4482c037074112ae25585bd16c2027458e83370e0e1bd427c84fb120a2df420a8b9508162e04252861b170e18245498ac90a060f545c949058a7e00b45c390f507251e0e3c187e3071d11c627e84fb0c42188c5c6847116d5229e29c9316904f2b2c4b7418d81f618a4517409d866e13ec27f809d255a2f240c6840d0b5a10242028075104e229c6078c09120a300c3f287571755229e45384fb09fe16b42028011001a102419b8bc3120a1f943ab932301b201a457448a78812103404c833703b213e40e381cf09fe01640778bcf0eae1f944828c951906037c62981ab032a22ac45385d9087a22b25e7c4fb09fe16b42028075081a4c8c06f8ccf18b62eae0ca80a2831b06345e48b60895743445c6418d97d62f2404e83370e0e1bd427c818d17c212ac5ed861b179e18242818abe89570cdc9568bab031a2f845ea8bc30b3a14e45e792f710b61d548ab84aa97ab167403d8539004e30845f890e917aa45b48b287db0fca1f7c196880b0eae446c67b80a30b922ebc266816c985f13342678ab8831b4ab45d58407031a2f0a47cc34719ed0636013853911f2167403d8027031930869aa911d22d92fae5e48bea982b010c3a24acb9596132c5664bc9813a4ab45e48bfb813209225fcc29d00e52f2601283370a7e2fe43f288f917912fe627d809d09fe16b4202801500ea00342068025066e1d5c3c980a324fe0a740c1811d264e2e525e4c4fb013a13fc2d68405002a01d40068409081a0cdc5be8c9517921d543c8927f17eb0a740914bc9804a028c0ca8c5296274c641014afb858249fa255c4ab15d12b4607d828293db0d3c4f6484b872e19d692c80a288eb1eb413f418d89f213ec5fa409d831a027423a867515f6166c03e884b066e14e404c87070dea2c4c5e48bf90d4e172442d875517062f3c30d841f01be4b445684bf9831a027423a8675066e14e44258afb00fa166c5898bc909f213ec276818301461d5c42e9131179d2c4e27c84fb0f221e343aa8b1297ef00c48c88122979319d419b85391096080a57dc84b066e19d429c8bc904060cdc3c887e317ee2bec5fc92d118f52fe629c88f897ef1e2c8598bf70a722d4c6544bf58fca1f7c3ab8b13a236028c2e48aff83064632571c56100860842568c53909f22bec57f86092262214c42d90c10eaa0fcc5c18959887e2afa425c0250036009c5e192d115d119d633a802517d519d619b86750fca1e4c3b98bea8ceb25645898cbb0cea0cdc5f5853f2212212c03e853f0e6203c4091803926a2)) (q (ReplayFast.packedGroup 6 0x1ba9e9d3d321d5523e80a83c11fed52367fb91fd1dc9522e77f8e2f1ed650ec82f48738a8e21ca300c5650c0152268ea84a0a90f15548d4437d82ba473c1be54858ada10bc98f548380965172a40c82b0fbd12ee25d8180a8ff3d447f88bc31cf551f6015802d1c9921ce4398644a8f74e9c1df83cd1b0151e60fc9148a8ef15bc11051cd8e3a4734307486b863a26b20afc0b50bc2057c12445b390d650e20afc5b30de61bec36a864702be51caa3ac285230d51ce2b68534a8e312444ea546f9fa236241e78fdea7ef26ec4e1843d13894fd69fb93f4a8db21ac8ee546b863a26daa1ac4390886272a435c86b28694c460429310a8d30cbc3d84b1d80862c72a30d4610651519e2a38f14a3fb279c8fe9112a8cb0b74a1882d4a8c70b74a30c2f105b5517e20a86d89e27150c29e8f12a08314fc2a2854b208151762b78222a8b7137c0c04d738c42188c6b954598c461912a2bc3051a5551563108644a8a715342c654518a7e3052a27c307065108b61a5822c934f26d448e834b134d4e9e7de8d8507923f527b0cf611abe35a41e08d629ec34e9c1e78f60a89b51346cf8d930782365aa26d44d079e0f247f9544d9ff60f0c805473f80861cfaa25c5390a8640eaa24c0430a8a1cfaa23ce4f029a3b4a39fc01f0e7e081a2d8c42f0b61503631d940ca5b701ec96d4d35805234d2a22c54b2705510e2a19044a88319242ac543f89264fca52fc1e914bd50f637d86f30db14f8e38e91ca845b059c1164a75a0f63eba532c1e9063a50e252fc1eb27c51ebe38d87af070929762c08610827b1c042b6813d27d129665328a5d14b2297a532ca7508862992a1dc53f270550e638f8384a86f152c95454358e3e183aa19d223220950c6080811e9ec30f0c7b04a59887a29628e9c71d23a550be6009298a85b1c7c306886b23b94e469ff863c92db07040e880ee91cb23941a683591275239652a834b12d9228e05a841e8f87154c91a47bb8ada4e421b5c8a311c90bb61b5865d061e09dc42487bb0f8606d617681b506690c5e32187af062d50ae4688437119d50a627284248f5f1ebc342542791ca0d6c46648e18df61bcc27592909147228c452835311c150961d48534a847191c16d4949869e0d444a448a3869a0d644515421878214f4954541f8f5e49eaa0ec2bf1d41506e0f481df114950667ea86791fb1505e7e890630cf6417aa0ace691eea0ab47645413823e0b4aa08c1f10a11503e2ee85348e0f1c1c00b53e58df64f942eb815f23455036086846ea6f70c6c18e88cc91974dec18c831311954f5614293d50689236e017806a91b30c7418a88da915f22bc1ab8359113d22be457835511b1502e37d86f30da950262488493150d4fb66dd93ed1fa1501e144863c95a3188c568540582320692924c4cf24914e3e1428a36a6a705cc9a983448e0f1c243838105271d08ee11d809694ef2514522835314ed500e7cf82a71e0d50067708f81055e403a9ffc103023d4ff62b683baa7f70e8c24d43818e360e029fcc01f0e7e07fa51ec65b0cba28f29fbd3f7078a0f446c953f79ff60f1c6cf53f5a02a3fdc1e48d9aa7e7122c54153f18b6608fa9f7cdbb205a0f2482f53ed829a3a629f5c31b14114fa62b683b294f307e428a4a4785523df24a3ca79128e0d4c52353e79f7639a41588f74a2eb12448ba4a39826204bc51c53e58c8e466a49fc34906aa0d5c49f53e383be25129f0c011047d4efe2a693bea7bf150c8a253dd8112021c0ed53db918610dc45e53d980a20eda9ebc28522d24f560e48302a7a704fc9db8306a7a30f2469453cf802a047a8bcc6430e3245e29e6c1c10605218e4318684a66f0a3499b53cb82024b029e4c4630c794f1e29885330c014f1618183010276088a9e1c173050a0d128bcd1790a094f062b2858aa77f15942c453bd803e1cfc5cf4c4b8bf6312a9ddc28d06894ee601a811e827b120c09e83b6a76f18ec29a53b585120c0a9d9d0eb06511b861618f0e8d130eec02a83068d0b1a243708684a763035c0ed53af8c8627628bcc839106e21ec42f86830dca45e23bec68f02d21afc3be8196a54b190c4c45249a4924a929d6c0f517514cc69988682a7571c6428453a9850a43e29d3cf6f07923d7291ec13f060d07ee0fd923c933b04bc098899ca74b07ac0f388c2a747349c71983c91c454e8614282daa73f06fc260476b8ed6057286ec4cf06b22092052c12f062a4374052539d850a45a40e48306a73704bc17653998cb611da9cbc71d0a114e566a58eef07923c0a532c43914c94e4e32e83150d0d4e461d18600a4bf497c0ac538f8212076a86ed0dd02b93fa635c86b51fd14e363548842a71705fc0bb846ea713057486e8682a70f04fc18244ad895a1e229c2c8d70876286a945c48f25154b7696e878ca16b214c42e90b90f2642d4101487783c60d6443b5383804a49b49915381804a0284936d2c3040506660b4819924d92cbe0bb8c88836300a4101415f8df61bcc597415b82be06c40ad537f858a24e23bcc7130ef14df650d88d7087e28a29bdc8db061e23329bcc4c708494dde46288bd26eb10f446153739d96350c1e18ecea6e3225c1834ef19de24dc41e683bf1a8d4dc677783c71a953bc66a68eff07863bc291dc057044529d6533843714e9437e32e90df24754dbe021914487030e049b6c7af0d0d) (q (ReplayFast.packedGroup 6 0x459c3f2879310ae46145c54b15809a14dc27984ef09ea188422c881125fa1f841cb90f322da00640168b5f164201145e3808d086201ac56cc01701d2433a475c54d0a6e14a427984f517d22c4467d92f3005a11e46738621072e1f668a684588c1b021c04690ca88a3183465188eb174613dc27987d9162a11443ff880921821d5c56c8b5901be31cca5b8cbe98e7101c4488d0c95b3105c68c887f081632fa43fc4f709e6166c1f7445190fe345c3ec8b150c1a328c22884f709e2112c226860901be2b625f7c603151b0f5c2c8487f8c1a328c1eb860d194615448af47d9809a183465180330dd70f64037460d88a223ac5d184f709e2431c5468d010fb21f943ee87931002112c226814f0c1a345c5f78c731099183658a804d01b21bac37486e30aee1a04034887f005e21945ac8bef277e1832546c45119da2a343f2879329fe0f6c68b54ff97de53fc1ee8b14a9ff23ac5d1949718e70afc63950c791d62e8c015845102a234048638d170a7a0e4c3f28793179e2fba863c3db151933b68898bee951b33b45468d0099db11444758ba309ee13c43ec87dd100211340a780d900e22c52546c8eb1746114401584f309e22a3468683910fc220b4269819318e52a0e23c8a82951b23ac5d18451218e33b427984f509e211e454784d9151952de03e83f0a18f00ac1c8914d172511464758ba3077a1144651802b07860f041df8b151a2e34042b492f308f233b45c988110fc20e5c2a58bee88a30ef44758ba3296e2c541e783cd1a2e34042a885690742002c01b83b916b211e406f8ced1726154427b84f1101a20048638450a9f31144a79c0d9243d52de4758ba3077a00cca598d1907ca0e8468b852907961824680804d25e611e4676939f10222e4a9cfc4f709e2201422880d900d94cc60c884d2972713cc27a80f508b52b1e1f88829a18220a2475d4f3194623ac68b8aab8aa200e41eb83a091d753cc65188eb197e2e4c3ff84f709e24cc468c860915562b1c2255331a9e6328c4758cbf17261ffc27b84f10aaa105c5638b59089a037c9848b14972713dc27990c107de0fc42cd807d15b3346420b8b58958f53cc651803917252aae4758cbf29e6328c27b84f30aaa34642cd83ef14cf4304429920891d753cc651840729f213dc27888eb07f2299c54f4aa587325092533cd1929e6328c01c8aa52126345c3048aa5090a1d7408886e909ee06cc0dd86e31556494c533831d26612aae9ff811f01fe130437786fb0c362a82552c511155a144c37793ff273d23aea798ca3007213cc27a94f111d6144455685130de24ffc0e08483156523aea7894f31946102ca7c8d19007213dc27984f52126345c30488eb154a2aac24a877b279e52da475d4f91a3253cc65190931a2e1824a78840b09e613d41fe88eb29fa2b1a475d4f91a3253cc65190931a2e18245ac803915b213bc24a88eb162a10c41d8801700d603b486754f189e613c455c529f8e521442475c4f309e253c406f8a9115264a7c47554fd8e522262a7cd4f30812328aa7ac4f709e253e2a79cbef29ea53cc58a54f5a9ea00c45f784f709e2444c3ee8801089a0364a7dc04d00d153e68898803089953de3148460a9eb0efc6778d00a9e750dca78c3cf07860f3468b8ca3212634020b5d0b9010608d40b58730850318a414054ef89d6528aa76c59b07e953ae00d8062a9d31e4c5cf4477a72e490423b54e78d6a15042e1447585c207fc28f87890a4a11d2a72c4490882286286fc49321bd538e2499392a9bf015ca6f54e180c222caa6fc575076d5376297852b0b1d536e9148294941f2a2c3218a0ea9b318dc319870a8227044c95054d78ad60892401c8030fbd5356316862b0e15507e0f6871b283e0e12350c6a10b720d1a621c119023646d2620cc431882076aa69c31d0e4207c41c294d18fa2533e40c9398a8671c7c0f88443286553361c281b90fa21dbc937540f8b9e503aa65c5e70882183a8e8c1ed23a1532632d848b0d0d439e5c190e707e547468e880e4a73304c42459398a4df079c93754c7a39e50e2a62c71d03de112428454c38b8e48bc05054c1806e52fe2a883a08173046c05c81aca97b16b420254bb8ae21c2aa5ccce90b1152dea5a84050a5616b41d08424949723b452554b588421074a59c555074152c62c0898ea95f06ac0b88404a70b4e14a5788cf08722342a57c447088228329c2d3851425218e2c0886314b9484e9098306a95b139c55654ab80a20ed2521c35106ae290a525ca610692292a52ec71714b952a68e880e2a94f15a42c454a587720144865536da6da0e12a51c5e10db550160e181cb01624c94a02811b252d528637d86ef0c35527e2c285870d254dc609f90eb24764dc2a4ec37904e5488e38d81f1220a1234911549b8ad20f7c2c6530b80864c2c0ff4a77869a244a505c915141626e24b7c34d12dd23964728a7684c7098ca4149dd93ba278c266891ca9333ef41e28fd49047152441145a38a7a168a88bc541222d3c4e2a58f12a88716f4a21541b83ce506a9dac66527694e6e18a939aa1eb008487a5497803e08129dfc54524b14cde34e9336a70f19ac9c3523b8aea48ea8b2c69f22c92f462a28bd0902703d440945658df61bcc2b293bf0daa19242c753e3a7c64e5a9dfc613277d525638c8504a92744741c752db804a4b6aa48c00f0026) (ReplayFast.packedGroup 6 0x2cae009811e96370f8c0384a9389e613c42694a918aaa14dc5488a930c122fa458d8c6516aa060c683925909e613c43c8882f09a52c6e2aa8a930c122d545f480251522060c1ec8b1101be13dc278844d10121d2c3ab8b9729d52a4e54881830aaa13dc27984f10732112c6328805105a2c6c54984d31a0d2a4e27984f119722a4c5a54b1b89e613c45f48bdf15271acc26a4a918aaa13dc2788a9117d22c84304844b0ffe2014860882d07e22f1c2038b1517bd2a462aa85510a522e741cf8b550c1213dc27984f116362cac22587ff101243043c9887f292e2cec56e931f290a0fe45488a930e52186a595c67907aa2d1258dc2c516360a74157812502022caa5cec555197213dc2788b9d0f22201c22680d901be2c44635c033185b0f6490f4b9d9972155429b9137053a0b141578b9d18d630b2686c43127b132e627b84f10c12112c40488010f26215486a8c518c86171a5bac0e908a22dd46284c6b8072429a628c55117ca2d442aa8d130a6e13cc2788399073e31440c18c651a0a1acc26a88310eae2e6c05094f3161d319627984f109c2139c5484c5196a200946898c51080e32dc5f190d510ae0a740398b9898a32d4468984f709e634142108b5919ca31444a583f9129d31460c893ff17312dd607485510aaa344c29b8451082a102c6828cb70d6632e257dc85321ad0916860885322aa31aa074cb75048a11440748c6518a22f042a68c9915f61e2486083f1081a31e2074cb75048a114464e80e91a1a214c2078c790b3645546284d0da18221fc63dc40f18f103a612280e9166d31be8918c5081d3091464e845101d213dc2788c6f089a20243c98c7b178131be1228d0d0ab1301e006806896eb09142288c9318de32646038b370a9a327407484f709e234345ba844c9a1b036406f8af719db0f7c0384cb990fe166c8574c07848a11446498c6f1932153464e8b59190e1acc5e0853709e613c465c8af7005e0904603859d0b92216c42e882f0f26135442b818327fe2dea65cc24508a231bc64c854d193a2f0429b801f19261acc1208c51180e46cc2ce91e898df09142288c6f0cf23232637cc9309e613d42788c6f190e188422c880f1056134435b8c5098df31bc29684f709ea11e45dd846898df10740748c931826091c64e4c65848e2cda630c52d2579304e27b84f10c12112c5bac805105a2c52475c8eb16e9304627b84f508362eee1fc8a9a96eb13dc278860908952b665ec8afb18c11f6623c84688ed3136455a4245848a15dc2ef855887e313dc27994b6848b1144074852d0ed209142a68bbb0fb61f945ba90c10f260fc45888ae710fe00b43ec8af9160212bc8ca885715c10fc626387dd10021f6c86084f709e20fc443f844d01be2b64590840f178d2b6629b92a887e313dc2798ad929ea037c5aa8cb907e202141208c12977714dc8a18b1115ce00b48ad4b758fc220b45ba8b11162a2c225bac0210fc220b43f2879316ea2c545ef91b318c92dd627984f11a0e134435b8c6e848b03a429b8b0f048a34148a18ad70fc2037c4168b51162a091c68942458a6e03a40108ced19ca2d7c27b84f3095e32dc8a187db218221fc1f88d1300fa02145a8824518211da622880e90ed12d7e27b84f309ea2a1454e83a315651da60268d171a1a1da43ed915b003201a23b4cd0d2342345c860887f16ea2f1c5af90f300561f943f087690eae20b458a8bdf081e2c845dd818f05864bda5bacd17005a444c3f287932366444c3f2879310ae2dd268bcd0d15b2444c3f287931a2e153402691a110ae2e7268bcad922261f943c988571732013429b802d19da339401891130fc220b43ed90c109e613c468b8d0509a6060c9ff4d178a5a13dc27980310206465400b84af00ea0fc465b4ad995b22f92686c0d90a6e2b5a676c395229a328a65ccd0716aa103c65c4ca389e613d4310845895b315345f44ad789ee13c422688eb90060e3a074c5370a5213cc27784f5077a23ac65183c307820efc5878ad719ea4c7c9b4804d25e611e4672862108b220443f08ced01960e5c8798019004e2e645a880e915b133b60358019072d328e1de88eb19320f3c57b83cb191a328c29492f308f2321c59b8bc1004a188427984f508b220543c98ced1a0333bc5bd4ced858a0812651c52925e611e46438ca319262d642ef8c9c994700bc29492f308f2321c310804d0a6e10642078c9d18f21824651859b222931ee01291b318a12d6627984f50c422c5463d8458967f524408f4b1589e613c45ac48eb91d62f0458a8c8719da2dec59f8b9299db23ac58a8c8717820ef429b925115ee007c884862109e613d44058458997f01349ae4ca389e613d4860880b10fe118463c80f118e7023400b4b1591d60ef458a8c8d079a2bdc0268c7311b746145bd40e9a7ba03a446d4c7391d62f0442b88eb0a9a327427984f10f2231cc4178b59192531ce4758bc1058a153464e85370f121e3c860887110fe31e42078b3718e61ad46284c738c8a14948f54b158a5a14a463948eb877a14dc1e183bf11d62c545828bd926a200b43ec8cdd072e01343ed87e521821e4c43f8caf10ae2e44018810307fa005a58ac52d0a522c54573802d0fb22c04639c47907722e8e009846c8fb313cc27a86210fb2459a5acc6b309a12c56294935125e611e458a8bd3005a14a49798479009a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc55c4121a72604849cd40af870213dc2788a9f01d2055c26887ed0be61bec38080e902ae0e0426888db0dce1b8c2788a87157e312c223846311fa12f45b484c50c7a032c1d884c712c606fc0be817f04ea1c1c52891f3015e0d4c3de9149111246a422a86c091b713dc27883a3153d13464078381870213441c08c21111b13dc27a8a9a8fdb432c23c83af03961db622884c487030e04279869f89b2274a34dc8fb088e2aea228c69b0d3e14d21c0c06b090a12543ae845102ae1fb48f086e909ee06cc6108a63149a0c743b6838100c20d3447891ff154520be2f990ca88a31ba40d986e308a2296a415c5490d6e0b04a2a480f89ea13c44ed480d89ee13c454f415782ae0fe427b89c882af03a426894f1092a457c0ab47ed890a1ba427981b30dc629ac228c31d26d9055e0ab84d100d63414228847919c91146035845116b2328c6898811081210443f08c9916a2151c88147eb80720e820abc4f309ea055c55984f709ea13c426c83f9154d055e0ab806b080e32641ed815700d6101c64c80e922bd1db637481b303761b8c870415788f21fb43f5806b0222131c24286e909e606dc0d981bb0dc613c455c849509ce1394542807312c22af41e181570eda1dc48618881032e538c343835314760c249d48a4e8fdb1fac3f680e909e613c455c849522bd1fb6035845119ca2e6465188110fc243ca3f5c4f709e213641fc8a9e8ed300349e7438f8ace198c29a406b8ed21fac228806b071e1fb459b888d18f51fb63b4845100d60e3c3f68cb91781201612b923a8fdb1da4228806b071e1fb45e047ef84d248ea3f6c38f079e2bdc02683bd11b60e3c1e78af70fda0ef430484f709e2215c3c8880729f11fb61c7860900622dec42b878d223631ba3b4c7eb0ed201ac228853b01d20f5498484150742101c00c80390fda1fbc1e78af915c22b9c5f188568fdf18245f48cb9178d1fb656e8b21079e31423f5c7ed0fde01ac22880e926122c241e787ea8fdf114403586090d662c544168bdc8fdb1da4228806b071e182429d8c9316b21acc6438a9118f21fb41e78b0115ed1fb62288c1300d51da622886790ed11fae6288bde8ed31144035838f191a03a4406845100d60f3c6288bd8873f1acc2e3438f8a760f04475406b88a20e7c035853b193a0f0433c8cfb09ea13c41c787db1016328c673847909a21da460844d189e613d4559406b848e0e7c2688ad908a21fb459b8c7907e21fbc3f588111002328c533806b190d1fb62688ad908a214ec1e0838f0fb6202c65187ed105e2cea3f6c3c1071e1f7440087db218213d44028b4119560f7454144d195b2203c22883c10a760e3c3ed880b19461f74400840d09a21fb45808ce089a30f0427884510a760e3c3f0882d09e6134435b8b31078214ec1c787db1016328c56b80df15e22c0462e480f88a20e7c56c84f709ea2cdc4078af7079e299c3ff880b1946321c23c8bbb16bd203e2068c9309e613c45808c871946203c41584d303223402580c3dd09e613d423c8d1107f22aca035caf707ba01aa1c1c0d907052b661238ad895d71384273824495b30e7c228853b15d632345a283c1071e1f943c98ad8873f03a45758b27082e104c204839f168a32bc1f887eb1002299c406d30916091fb65a58a6716110e7e074845125622c04651880d101e20043f6839f1683299c1f88af896034ac427a8b0116822dd456e4b01a56213d458083f119562be45bac3cf16e92c0695887ef0fd620b44008a6716022c2495884f309e2134c0c1819115c200e49ff4a6789ee13c45334b55905a134a593cb2716aa2bac67d80e908a213dc27a84f125622c441e780df089a1ffc4058ca319ce2dd61ea8a8294cf0f3c5334b2795d633ec074803726592bae33c8450873f0e7c59d4ac58b5a14d2533c0df089920be3ed90c1073f0e7c1218b26900b009c1f890fd07251f66401839289ab009441f439f89ee13cc04285a707ed091627b84f309ea13c456283a31551041e392928c80d7013456a92f508f214c4688846908da05e4007810700d612640fc8c8881d3114407485510aaa20141228d13079e2c440268033170d09162a884d517ca0e7c122840b080e2d446828b5919ca1f643c8882f16291f6642b90d517320a7495a4245996e166c122887e89ab0ef41e783cb09aa1f645338af9178e32bc5a78cef16fd299e43f87ef1022328a3ecc5290fb2299c575887f2182214c8984aeb95f24bd46574a918b3621fc85685c094cf32ac446ca6710fd20a643f8829162913561e583cf077a102c54885290fb214b41cf840709a91f665738bd925ea2f4a26ac88d07f21f643118aeb25e62dd426a8cdd281a309a575cb01281a2baa446c3b3263e2c1423c8b008fb3223458287d916012236304804d25e62dd426a8cdd232a4e7c5c88871058a223226ac6b3009a182427984f108f22d042e3939f10ba20b43c984d510ae43540c18bf917152dd6670847919e52a4630483cf077a14a427984f50c420e7c5ac84071612013498f939f07fa20445ce8016900b03a42288b75152220145cb4c518c1213dc278844b101220043c9885518a2525a5f4c4f709e221fc22588010fd5201630484f709e21054205844b0ffe2014860882d10fe2c546594b9d81e21182375c04d0dd52e5e2aa867919f613dc27984f107aa2a1c5428c2114f5) (ReplayFast.packedGroup 6 0x4cec01280f919421f2c67b8631186e2de414d818f01ea003c00981ff26161e4457a875502a2026c1c18c8a81f308a407b832f183e020404c8249177e00941ba837325c23214192883f0f221d9c5dc8b7905964cd40808c370a621ed4645867b192e185c1ed945281ef4b941ba837301ee307c9708c85177e0204012933b064a0a745f98ad506ce30dc0ff87890f221e3c85c87550f8e08bc11a824f049a1694099820b05ce0b9439e80f901e20a6c3188ca102aa062c0de884706f61abc1af415586c6026c1ae86af03da41d2099c37306ea264a07bc325053a2efc5f980f725ca30dc17082010a3a147a07bc325053a2efc5f987890f5a04cc07b8c3682670b8423a800304f903de3c480f70f5a42e4192829d22ee08d4045800705a21cdc14140f786121e243d690b9064a0a7456a8bf306e60d9c1b885250b4216942ce828304fe001c09980f301ee0bac117824d134222240f4815491130dc41b989a11936091c59a8ad506ce22244d48271116e037c63f48898e3e211c0f481bc90f30dcc489480d8046063c05147c18a8a4d3c9df47b78ac2160a3dac37306ea0a4c167867d19411dd61b9837505960a4a39bc62319411ba61708c1e8abb503c36a43eb97c2333c37483370aba32549688b0b173e1e3488d83eb081632d490484171a111ba62ae8c950dc713f427f83d708c915763718b0b0aba50da371c54b005a080c3c887e307260ef451246818022301a256c44913950fae1f58b0b095a4b4464a44ad969a00942a592ea87d72d341f58d0f0a9212b465a92ad181e1a049c146bda4b6450a256c3eb1a1e15245a6807d004a080c3c887550d790fae1f584fd09fe010c58143eb969a1bf40e783eb196a4ab4607807b21a2338c37184ad01f61ba45ca43eb969a1bf40e7807d21a2338c37184ad01f62e541f586e991f230aa371c0250e6e1d4435e43eb87d6090c21046bd813e1a0606f8cce8abb0ef427e84ff0792119419b451b8a924abca2a44ad81ea03cc615925719c50cd607a862108bd0bb62a583c725510b2603d82c7858e147428d90a504650b1e10181b70f12148485c8232836f12b410141b5861e09dc32e86910e1e190c0da87b510f2222416482c726ca1a0435e85390dc61f0419a81b705da18142ae802904061e2c85984930b051b8e13b87b9273506d63db87bd036917f626781e522511156a629107287106ee0608774815f0ddc2fe870a80d713dc03588eb08a901ae057880d11d613dc27a806b092a2a6a035c80d09b21d7447584f700d6298a0d9c0bd084901ae47584f714f602bc242806b0c7e1ba40d981bb0dc60c749c483cf0f5d13462ea861a88cb15a41d940af901a01ac057846509b22a7c2ab8513037e4b9c548446591d61342057c8eb09ee13cc54e80af101a23ac03584f7149a154c2a78aa1037e2a9c2888a910dde130c4468465084a29ec1f483ab11b52a9e26c880c9543203426c8512911b23ac4464a4d91d613dc27a8a4d153601ac315862f0c5a203424181c909b21302526c80d149a2a7e39284db0a212a4626086ef0a21299e86d8a670a2505e60be817891b700bc63940af91d6236c9a880ae951f0e8401c81ac9507520426940e988a203a4261480d91d62032533c6cf0c95293e9fd84a0949b192c0354a3b83f2144a475c4f111d627524b0c115143d23ae2798c2113a51fb618f838a8d4718b43178cde82ff05fc35183448e0f071428b44ef8aae14d221ac54f0c9502be0578c8d07963262074c553158902be1e083bf19e901ae057843500d613bc3f6806b086a02bc07486ef0e0e23ac28981bf098613041d4846307fe14d2475c43509b201aa383c43500d61364057806b0e0e1ca427b851303f229ec550880f888e23c23f6c4f709ea2a6c383c435184201aa277c4d90a2101ae406806b0746203a0bcc179002d01ae40684f1150e10d41fc88eb075e1fb421a8463015e01ac07484f709e613bc8d48c4b08a214d486585950396130c2098961079a33d46578bd90e0e33ea4b0c4f709e62be45878ae716221c1e5e883ee89df13bc38388eb815e13d42788a8f11d613bc2b492f311b523ae057806b01d223ac67a856912c123ae27a84f1151e0f3403580e911d625869a383b891d715a48d48b0e91b7236c64683c31609236e1e683bf15ed1fb627a84f1156a10d405787ed0e021bec217929b09051fb621a87ed03a2423a3f6c0af086a120c37c86e7211d1c1e1d780e90b1d1b9e0e58431098910d621a94f08d830c5486f443589e613d455986c1015e10d424181c121b61ca4379851303a203a427984d107460ebc8658589150a101c27746c1815e13dc27986f10e02436c0e186c121962a72360c6670cc603a41c084d0886b13d42798ab3086a0e8c268469b8e4a139428844ef815e01ac3734435a9e21b04057806b01d213cc277869b251a4a740fc86f30dee144c0858a8509a211bc21a8531080e1624373ccf5077e326234dd4f1015e1a6c86d81c50d8203a427984ef150a134447d84470dce17cc55d46e7a9b2432c23483af07011a6ea7884f30e521a6c54246c1815e13cc0e190db0e522a1426880cb0d35134627b845589e62a721c0c3fb0a69055e5f190d4815f0e0427b84f1153e0e0427a84f1156a1154057838102ae03a42788ac10fda1a5c625846309be12f222ac38129e102be1c084f309e2)) (q (ReplayFast.packedGroup 6 0x1848e84bc183d2531c6414bbf8a8e0e525cace750c1239da390c72117292eee0e0912697734304988462586d205a43124bad8d32466a5d5d0510d6a3ffa5cec1bf0dde145a5ccc7170b021b025cbc1e928712e565f59410961f10f45874b91a38652525c7c13119052e2e0f7910c970f0a141694b7f8e562fb25bdc353235d2de605e81ac949b179c5264b5d8c522d725bac22904911afe34787150d7d2da603e85a704691efe3df91f296bf073c3854b5d81f60cbc14190a104352d660b9834096a30acc4f34b4d89ea13cc2304b4b8a8a166c9448206968b152c9ac493f85820afc75244c1898224fa164c02505912d0e00f8545269e080a5a0c28506020bfc37c88ea967713248e24b3783d21eba59ac6f90da92cc606080e383de038a43cc1ef089247323fdc8790ff52c9e17c8224964306fc8934b1183de474a587c5e723a52c2e7d884a51f5913061ac84c0927f130449f92ce96133f6478382b3201d2c1658282c10ff52c165828e5105563912582c2a905863b1a368c70b09722492365c6d10d961c2a401c49309222842227c803089d2c0e142832a960315c433592f2847705ec11d4af9886e28a22d4c5a90b561c2a57bd3dd27612bd6a67883895870c6c4c14abf875219ac9e94a6f85760acc80c4a578bbe174429a49cd92ca29bc55f90dd158525be168832a928f418c74c90491dfe2f0c7b5492d8dba24b249ec94712de24f41ac8a5692df0d2c4b7495992b22732578c94915cf04348754ae18c5e11ba201c0cf08052b768208f131dea14e47794adb9e1a19ec78740cd86ee033404981da95b31c9c5ae4ad7a1661eda56ac02707252b4e3788306958b30241694467875204e424184670a692af60138aa78a7a158498b4aa19dae19e476d4a9f81561da252ac32f15b608d2201c4032195292601591be9403225c87c476b891604c43b5939893f317cc9fe49e983de4eaa4a4c66b247924de257940c925b09348db4925a9b211ba329c5570ca5248e317910090f30abc16082c51cc91fee3fd82ad057e3e1a3fdce8b054e399a3b2d0ad29d911d61a591de833313340cc420d98be2a7c07b81c5039a08345c781a908ea063c0c98b43082a33c20d4c1a9082a069223ac475121e08345c782bf17ad1306492893f129224da106cbd706e611d41ba9261184a2a7c07b820d098233c42098415080e33e45a18cad0a8a009449144c1953e03dc106855706e611d41ba9261184a0a9c37f81c5039a131c3b28653144618bc35c8cdb098233e420b8409168606ac6568195094a24b23b2c6ff0dee4a42106c475153e03dc01c81c5039a1d9466d8103024a083413cc0bd0355083654f80f70eca336c0818cff0a920dcc23a837524c2309431182a70dfe1bdc1bb8413258233e436a8b430d6a2804012883f153627e44f482790f121e4c1068c0c8ecb33fc1b9847506ea498461282a7153e03dc37f86f710f233c42098cf90daa1ad45114475853a11d461292e319b61fec6788c5f0eca2e3c1678bd719fe21e6415854925fe21d23b2cbd708ea30949718cdb0ff633c462f819301ea0a7401481170eca1e3c95047fb853a2a7c07b841516862f5c209840719f22a84656447597ae2a9c23a8a9f01ee104c20a824888eb21e423a87fb004a2d0a43cccf1038a317c5538c0d065e07345c781a9032621e23fdcc5f154e30341978a9f01ee2fcc0e986ff03ae1bdc0e281cd1492105c16886d9188202f43fd4a4988ea007c0888cf1038a1bdc28a8c5f154e303419782750dfe0dcc1b88cff05aa1b5c35b830914922954390815a88eb33c40e28c5f154e3034197829d17e6074c0eb81cd08ea31041688cff0c4620fc2a486b722221e3a553caa7004a09045a14aa786ee0dcc98d8cad048633e42cd8aa6956b01f45d54aa798be0a742a2933d040e33c43c8878d0eaa446c553915519fd2a9e2a28a9f01ee10545a1807d101a248c5c74aa182ae331254fcc5f17ae2a7c61282a712712a7e1b98375153e33fc49c829d058a49845c74a9f871a02042a583730c7e33dc5c78ad3175a317a54dd2c7054e42e43c490d4924701f42cd82a721aa47ac3c4879121821d541fa80a309460d4c93287b119b51fee170892288531f543fd84410bce030c21480c308821f543e9875f10ca038ca6580990b7a108213bc2771ee92a4627e922a949b1104a36425d84ba088a4c9d237068a1a7432948f986da04bc3bf48eb83920d1246dc665060a0c1c144832a911b1a749dd4889808614f41e491448fb314a48de41b586a206d23e5c4eb0db51ed618f93868e6f188c197827e8a13123c28446e98bd21c74a6284492395055e2a281568d5f4a944c845ad85960caa0adc15b03d2491a140c0fb0501169607d87850501168629f82008a3f1c04a41830487071074a5e842486f7503493282d485d70f0417543678a9614fc7e143258a7a519a062c02722b5026e01380c501350bae06280a085cf009c3ec845282af00940ab42e58a5e14ac2c5424da1d61e82105c5ad0491062e91d938682ab0a1c17f41338aa215a41eb858e81f305bc0d240f7989e0c9414e8bbf17e60dcc1bb80f7180a4c6c121824118ee326c59a859b0a8a435499d802523d61e4435386b50eaa328440680a316f2060c1a982d1059e248c3748c3681ef0c9414e8bbf17e60dcc1ba80f7065e307c9708081190a) (ReplayFast.packedGroup 6 0x3f5a64acf051e021ae47704bc9917610fc4dd476388a2130a19fc33f047d045e07a819100462f243b181168eb718843ad4c938c2e1642647c1790802025a63acde51daa06447234c639426283421e8a1098a74f6c21d84451395310694b80ee8ff71fec6498e488f730a143dc45afa32e16bc20f4c35a36a0992618c053009e076a617c621193930a60108c2e983b4e1c8cc42b1856243325fac015024504e6241813902452fc604881da8bfb1a441a985fc97b707d48dd4bbd858a47f25dccbb9177a054c0a78e46977b350c0a88d2e9773511c6a64bb78a8a080204ec09d19292ebe04e924a8ea702743a94ba7813a536a066c09d01992bde04e8af68b5302742d446d1813a1b42492c09d12491b2e04e86ca974b027492240af813a02ba5bbc09d193d2dc604e94b896d702749ee4b63813a53625b0c09d29a92d6e04e8ce8968f02748b1473b813a1cea599c09d2451042e04e810a964702748714b17813a462a583c09d21fd2bce04e90ce8e17027438541db813a076a3c1c02f0f05289604e819b21b121460038003013d20ce8b4864a8c6714c431991f9060d1c0e304912487d74b5c93f433797721e2213cc271119d02768c78833066e323c6648bdb04f20fac3818b47013a101c658409d813a09e41f58157082633f2381c337191e09e420a83ea866f0cdc5ed809d23f90cde1de8703066e28946644703877a2c1a141c62905051b8e2b4858a8a4f095c12444ff8a5a162a27ec43f135d13e631088a687db469418341d981e6329a0e7c569195104968fa826b2349027609288330a4e0a7413c83eb03b2073c04e83ed231e30a49e58b46839f13e427e82bf0e05071ea748850824b20cc092854f038e149c5d0918f18510496293829d04f20fac0e78bf1186231d415f8ba50202463c68186e325822d6c9278b1709fe04940c182ed194a104c68d8cd90a8a037c9c046e3857e149c6188ba502020a7413c83eb013a4b045ad41cf89f213f40e786e30e07126c63146e3839e149c60e8bbd058a2ddc080829d249e073c3818af30dc6314a579c1cf177a0bb457947038a4e30745de82c516ee040414e827907d602749608b32839f149c14e827907d60b041618baf16c204040e7809d25822c8a0e7c1cf09ff002c65741d989f213f424d8bda83ab1ad488f41cf85820b0c5b08527175e04045fa41c789fe07640ea84f9038e073c8c794711881149e27f829d0a4e0aac15482a717e22edc5b1854f04ea0754381832706560c1c13791a496c709e41f583ed013a2dac5914527a31e20cc63144ff89fe30d465a84ff89fa13fc184870303aa149c8db83048a4f2dc427e84ff0a4e46dc5b182b9174d2dc61848b7106121c0c0ea8209060a149c6598cb585760acc63a4cb38a4e30d65f882b71779149e18490890a4e2ebc14f8bbc979343044058bc896e332cc61a8b7105662dda61ac2b9057e30d2659cbb716c20ad45de4caf89fa13fc656c569077516362b5858c995706445244ca98c2e42c2583c4fd09fe1192512c3cf144a2c1a653c02b022e42441c84c2f81be1af25ddc549055e516237ec2c104021e3c3c6887122361bd6322852522a913ee29e90f084f309e426386fd0dea1b642f0827984f24b2413c84f909f62eec6758962977713e427d8c2e84f3131c0e381cf04f12ae62528ab8862f0c6c18b4825869a20923dcc31f0f724f5418186ef1775328608082cf0245327607a845c9937324414d4c998e9a4b2a645c0c11915325e2728420992b015465d4c939dda0ac475f40d381a6005a59cd40f047a2ce429a4c8da4761b74a6f4c8b889207bc88c4c8988824dd2643c26b263532166e5903d0786418252ecf3b1aae0f0c79a40a9815203ba44dc1e700c2226c52e487780724ad23a9c56d29750ba63ca8ca90e62092c17446c386b221dc90386c28e67224435987530eae21c442e86450a4a1cca641c3f90195313e1e08ad4979f133c8f7437d83d20df25c2cc4f083d2d7e0e68b5e8e270794389473783da0e1235fc3590d7d13061bc84c08a1307ac28445f785561cda22ac1f108a90c962a5832482ab14fc5e74137826e0552201c5f708051dd6080877480d701ac5c24c8180d6320257ec06b15f931fe0358cd098f701ac6664c3d80d630f25e6c06b17992cf60358b3c98f301ac66a4c7780d6329a639c06b198131be0358cd698bf01ac663400989e60022389c71324911df6266877c98bb151485a4c598baa50a2628c31b26cd313e21284e1080930de2a185c08197032c8654c2b84de0ca2341c49126be0c54341883898471c9490c4c0b80d6302a185c06b184509de1a4830b04ed309e2df8786984b01ac62c4afb843642e457d47e7817a07d43f34bfb8b7a2fea60fc4d90eb9304e4a4849a89a31c8c2684c1192921272607c4e72101303624a83ba980f13642024a4d83da293236fc44524451b1680e8ee7055e3e0a35fc4cd0d7d1b0e36286df0d852c8624891788f731be43788b2106891a0e32e812f0ede1ee443d815927361a0c602c111250d148e109852304fd2fae2a583c30e7d2e3e23c8c3e902f532440b9398891312245c74be98bea147a5f2ca1f0892234a036c03300d92f866b98d7d0c52371a5efce192012064473f4bdd97ba0d5c1aa896697bb288c1ac892a97b3275448d89b121ba27625ebc71f23b12f4660081a4978f))) (q (q (ReplayFast.packedGroup 6 0xfec1dd4ddb804a00a46ed417382e6481a951d2a326354aa674c8e2f031e401a951c17f2501301e603842489ff14c427f499993320c444d752a1a05a26c49aa89d4a03307cc0d681a5039a1b2c80c502d934a26c41a689d895f326c44ec8359123525ae29f938092a7254c4a88af912d5167e47f859f1913238c25388fc935340e48fe8f0a92bb160448f495992ba22b421f896a8e27247c4f289e10e2626a225cd02d23fa3bfa256d37712b24ddc64484ac896312e4258841ca53b0a1c1834345850a0d1494dc6f916054a469da8a56a51343aca06914ca323003c8c85287a5ce43aa942c2c123f949b60e081a4904f14044134c29878630a2381c5390e0518960f18624a4c315144374c9b8c62326a054c0c701510a3634e828c867b18e419e4b1784122c5a004c7b3001104d627a81348d7b008435e462589e618924c9c17313250bae29e82eaa4af19ac9b852518dba48ea925d0f904324eda924c2bf058239e211ec1770479301e603841ea48f4a4c7654cd799ae4a8a762c2c105563b12922d095060548f618e89b0a4570c744da51499d9e50dc7de4d0794e20d6c4a14a31863228c253bcb63090529166838fb6847b08f41a34a0b8212076a146c28d068527fe5c1922f225d251648b89c706b226b249dca0b14ed24be49d892f140e0d3c522492f925e0d544ff493b928a24bc49d4a0ba5da282a53bc92114ee2452528d14906850a465608a51069a29b211ec23d05220d12914d31b111a465a911cb6319b5486684b8482a40f024411f51ef9252280c1ac8a148983130450551eb89420832333c6670e151c4e1a98712a3bf3b0477e8ef91d722d7477051d98e461b628e6c62f05b5472e2c38534a38b1ad46e14ff79dca24e47fb501982ea40628e1cb61247d46fe34b870a8bab1c8c26885d50df61b628ded4a10db118cea06863308dd46d608c811b002d40660e68b5f02e64062059c1f3016603ba8d7cd9b202a0f3c803519f9a8a47f46c942eb804e0baa6d3c71b06fd35be6d382811add463e2a194930b89462e7e289391db10fae01283ea967f00c459f5179a5ba081a8bbced312723f028b9c20904422c5e5f98b16a2d3241c91d928f0765458e01c94b4a29b48ec4a45149851a0a3c190513183f203ba894c1ab035a00c40b751279a362c0a68cc3a9075634620bcc179097d33360e68ccca23f4a1448d51198392025c84a417b839205ec31c8306867b0cf4084829a82fb154c325417b82fa05ec352511586ea425400b81db02120c1a59dca8b150e133c4a64a6994d229b45388b3b14d5069e60081a686fb04bc1be5111934a27544d8882513b144364da8311133d3ec6600913322923ec2116c71b0459442e00883baa2132d8432546eb80661baa883c3bf221543fe391861b0df6517a24bc8990e52125a879c6f721e31c2430d50e3a74e438687083cf07863f0a5e2c6f1178943866c083c11b192c0e1828b03060d437e0168aa6a1bb2bcc9dc50d9a12a0ca2868c31d135d433e29485310c9510160498179080942d61e190b4889f113c8ad50cd8a964dba863d19f050142d602193dea15f34ac9c3849ca15b0dd429a8d1b16664f12852c091002d339e04e8ce703b533ee5b08b3305b5335e67d8cd705763a82850c3151169424601c94b2a11f109478bc4d92501343e68d830688cf119c87449698a8e152ca218f16904f209c26784c912d12c1e6878d8e95cf2b9c87c4a9186e61c2c5838a90990b32148478dad077e3702847c3c7079a40ca820d0411b020efc6c25041878e0f347de45bb8df216ea81ecfbd0cf640d22ddc5bb1a3540662d486a49f6302741dd4f8396c611b21fec3fd21952c860f58b20940328048754f758862076a79ac09d07713c4e618821e834f07cc0d34f0d9a361c2a752c4fd117116ae2d58a918d3a14d2333ca910cce14d2721c8a911c623f486e89009c4f1a943854df191f613244804dc7a0de19ec8354d7388a24f226abd28109be109268dc6690cca14d268cc45102f2130a68bcb332115344e31c86a494630c3c5184d0f9f8a0f0c7eb4d099ab63d241e18f449a03340468490210cfa4052684c67b0cfe4062683c3c11f55045e70c90091ffe39fc08b90049a0b3edc6bf83cf1f5d340e71d93d11c4d34067dd8fb70cf23eca67fc47d07d12c9e391949f0da915ce2b98b2685fb08245f98b3305fa16a429a4cfda72a33f46a383cf1de533f61e083c31a9d2f965f28a2099f7335c7264cf9a8c20caa67ac54f0c62465a679cfbb058a39a2148c2910a6932be657900e99e31b345b04ce991b60ca2673c47d0769338e29e9316983714f460d8ad4909f010c2b0884e99c30af47764cdf99be37cc29c8df099bf14fc2a28e4299bb45cc991410f839607440874a35861e28d266dc451097924ce0c986b91265336601187670eaa4bda66bc2b9057a3c1a66ad2f903fd334618285670b11333e35c86b720dd333637f84c2999306442a29380998f4b0c65a4cc58fd20e7a660c5450a923aaa65dc5250b2a117c25184049973430440594ed000e116a65bc02524da32d60128b829967166c3e04cb1a8562352657c2c51cfd329e162901898c72ccc14b4437887210dc5664af98872256a50dcc63143610e457c4a1b98c6286c2218a188b6b16d42024ca58d72171a64fd0531f2e3dac8038b5d209132767e98faf0d72) (ReplayFast.packedGroup 6 0x17a48e9430d861a265a2e7ca6f1dca0adc78745a399e63b2225dc105053112de09f863325e912d65ee8d07140912ce4aa8a6106b62502131cf17150d057e0af817b86ea0ca20afc4b302f64afc19584b3059a0ca40bd807104d203ac9b1815f096a092425b852f0cd2433c11f93610e4a4e7434c8262896b01c413485530976154c25a44b7a3f22524979415f865612cc166896f065205ec038826901d612dc12485a30c92057c21288a30d9e1b242dc8f0c8b471094451931b25460fe48dd84ec896f12cc195832902f601c42a984b70977057c2e744b78966154c0bd807106520cac1668269096b4534325853125e512ce0bd949126c612cc018804d002d12ce19582db06560ca40bd830905ea0bcc9d0807104d203ac9b184b3006646a4a59852b245912ce03893a104d203ac9b184b304924c6c9f8823f019614bc98f44b380e2039c07681db05124e84a489363097612dc51d94ad030212cc25a90eb1a2112de2f09409048601c4138859101d652449b1872f0b520a7413880d914ae522c2d18181096e10744d483f9142a292a25bc4b70ea5168e2ef9473203112ee03884a109761c942b991d489771274239824300e2039c07681db053a09c407580d929224d8c7bf81ad0b22107425d893b202226f44ae8bdf0782168c76e4f7f8942142c26c84a100e2039c07681db29224d8c8f181809ebf271c4d6834d134525561ab835512a93d4698d82489e2f129c52d4a4ba91e0efc83f4a15a9163c5c52c49a9967626a2476c8ed1496285278bc95306b210dc5589433155d376e34d84349aaf423c20f49cda02e405430490068b9f173c4e64caf85825072597ccaf1dc12afe14482da9217466416d49098bae4f9430d48ffa05e47f478048f7921623dc4848441155d23de21e844911ed1fee14887fb11fd2ade01881a1033a2eba2fbc7890f5a17da478d0551eda412c5ae8f9891df27e430d47fb887a23c2200d1fd0b4508e658287fa83b33e3481b902716ba3d7a0bdc3dd0dd60134194817b03b208e407580e701da019c134928d24761bc420f8d57049108e60ec817b26120f74026827300d200bc1248239046e1a6c37583dd07be0ca4195827304ae10040268069005e46848c88add053a0b7c1de841f084a52b478b92a9074a2adc16688ef12763bac75f8de71dc63b74863916c91df23bc8fe87890f5a24ec3654ab78ab20b6c14491968d973dfc1408ff483b305ec195829d06520f7c1ee86eb009a0ef4123824303b2036407380ed00ce09a4a56928d24761bc4392911500ea4e3c55b893b0d952ade8fe893b0b451b2ea468de71dd23b74013925a8b473d4496d8e1683b3090c123817b26120cac19483df07ba1bac026805904e646840ec85cf0e4a17745978d1b0a2217e436541d984960cac14e8329077a177c2e894ad03b22afc98682650396070c0e883450a26236c206932f156e24ec2d14ab79276376a0ecd4ad0bbe0cac14e8329077a0c24178857528c6295c943916b0c5e24b4206851303ba2adc8fe893b03b12ade49d8ff91cf6385c0c88ab69bb747f46ed45a3a91a3ad46f38edf1dd23b7403d85a7046643ec2d14ddba8fe3ff20eccde71d7e392476e81d91dcd355e04a911491df376c103417ba6120cac19483df0dd60134985817b11de51046ab80eb04d2092420f931b240e4e726abc32b0dd60f7ca208329009a09cc03491a1005e092411c8b2f0a6a0e946ab841e965f0a24a1148ef82f60ca4375804d11de03ac07380ed00ce09a412490a5083e4a8c98d8095212a2cbc00b48efa6121bac0bd804d061209cc034802f049208dc21284c728e24442200c94925da2afa0bdd30926160cac19483dd009a091c12188ef01ce03b403385df0bc2174468d8abf0e5e44549c7817b039244648f3840107761e943a9417b8652346c46d830728e605ea4e6c6cd0d8e3c320bdc2f3020a0bd40ed80170b5205ec38548ef84864c24985832907ba01341de82730bbe17842e88abf262e0ca468d804d23420cac14e86eb0612072c0e888ef068a0c1c16694712542390ca4689cd0892239298bc265261b17fc9fe530b86560ca40268b8124760bc44028575227e09a48d0824926161cbc67d8a56a617508ca0750a585e6041485281daa61301341388069005e0cac19483df0dd609ac2ec923b083e2f14a508249190e23ae14288eb16054a86195832906120b6ca38828525414bfe7808e9b20963db45e19068956f1dac4af4381874a0e02559cab709922aca936c1c924d94bf615f89e6a5f326c4961872113a924b6496923aa5ef1c042dd4acd862a25fa485c90b159a10fc5584a0b802e04160828a0aa5eb0f7487552ed859a1562975c7250c9d4b8e18d898483b306440ec52d1a9622612829d41b20a546fe39391bea59f4f1c5b052c9937a275c22189d4a58727544eb8449117d4aa6257846a91a34df4a7288d1087a23528ddc1f32375288615582c11d81285e50b8a1f087a2882688cd1125e617ec0654ac3863a2b0a92dd25b0b4531b66368a8491e311244785053822a1df2411d05320c63bfc95488231d31376e0168ddaa0233a1c77490212022215c9868c2e9e1b0dd478652c1a01238c40c78e9a8ae7057c36542638ae6098c38552bd8a5e14ac29985aea55f1ae40ca94c28bfb271c4d189c30bfa245a956c4ff0869481e334866b1a36)) (q (ReplayFast.packedGroup 6 0x26ca454cdfd01be357a3f4d35b0b8d175651885d4811f023c5f845d593e60c4c50145bb8b8e1fa45db45af8b3647b20e3c10116ed022e2ec808a82ef340c0bb8d2d078a34920bbc3c707a238a2045c5bb077a05dc04581c70e5222642da85ae8b77022c0e387290c3617c45e288990b7605dc137886a8b7705dc04581c707d212541dd800b002247ec2d7c26f1a55100e201910a82ef17640bb4567915223ec266890087631acc45741778762022c0e3826f21c61dec30192a102ee25121d8c08b038e1ca430d85ef21c622643bd860307d212544fc80110026301c9dc8241154d05de27285d48117185c13781771a56071c39486150ace4e1c24e85870b0a09ac8568533011616ba0bbc56722ee127404581c70ef616ec039803b0ace1094286841f0492355c98e8095190e0ec484b801702ee3dd22ddc1c7011645dc2b3849d18b22e2421a829d186e4e1c12482d5159a0cec23d8b468117159c137808b1a564e1c24e85870b0a2b0c0e387290c2a09ac85685330ef602ec67f85bb24624052582c8bf1362507c4e8408b8ace45dc24e93870482185404c826f038e1ca413886030ef602ec53b946500e62c14045918d19222f72582c985160e4dcc684859d252529de2b491da8117022c53b91c3174e2c1267fc0ad017647ea644c9b506ae278a629c3a5075e1262628cfe91fde1adc7f34c3b8676444261bc0f718762bb41e191fd17652f269c38498942b167496e48af986e459a412c8c31172231c41288b6871f1a0c1c748a5915e509c45244b3896647ba497c8b9113a0d64463438f98a222ca0e3c92f142a09bc0e3886b1a564e1c24f85670c2e40420e3c5d9071e24bc50a86030942071a1c7c92f0c2e12841c74af798a62f2255ed11d072524be2ec826f19122b0c8c583bd142a24bc9bc8abc925f180c1de918b04de322456192a1294243cc2b3826b142a09c479287230db22264263849b017a02b405d938719fe0eac0fe8af7002e05dc49784a7130626547528c509e4b2b0c9004c898bb2423a55ec2710c063c9455e8c88a11f159c137918f2316242456e829d04de0ef450a82710c064a8484793091e4a4bb455e82011172230c4638ed90d72129a984d18b121209bc90049098e462422900ca15017a2f626aac1d122312af6984920101be360455e8d54a40334847058021240237da984cd8d01be384a976c7910f161f8c85985830ac23c8456a8df6a40315847098ce31c153c967ea8fbd1e4a2af4706518f9a563c669c3849a9a330aac1618e62954f2a9c68c859d231e3f0c7de8d811e4214e42b085c524022d4a553cf4d1e8a2a9c78c4d199fd63f147948aa79a322a9a950cec91f6e3eac86f8f1ea33726c425389d4a317185c8bbc3db0acd30de88e8c36a0a73ef48fe8ece99d7133c67550419d9247f47d54a15a082185c2428a14a08312142b34a77a82a30cc5d345678ace163e135923a8acf0e3c30183e90ace0fa4137826b1a5621ac0c5943f2021159e0e3947b1379071e7ef8d891fc23c9c7e0856128960f242c181c71da50ffe05b80ab23f50ee6349919a871f0ffc394861521b643b40e2905300e60e3c01c869b254251921c7c26b04de0ffc1c78d2b03161ca4876905300e6436c0e085110c2a180c2b38587287e0ee22b3d3b5247616ec182841f0ace465c124438f871e414c1ff872921da01cc14e92af22ed0e3e82083ff0e52436c0e085690c2a071482990ed00e6180c2c783bd071e165414e918a871f15a429a838f14ed4b762a2934f040d4abe24589d0a0a70ffc34d905288d32d8c2345053a55e0ffc394851109b243b4137827117b941062c3847f208226f25eec9b1123626244e989d90e364ebc5ee9052a55f0ffc394861521b6071416e92a196c210d2572cae505760a946a04ae59afa0a846a94acd85aa4ccc16e4a5d86362b321dcd15f0a5211fc695886b15860b7c0c58c851de20a741dc923b252600f452e8bb70a422b92662c545198a080a943c59d16850ffe1ff826f281248f423f915e88cb529423243ff87ae0ffa92dd2af1f65491e2a2912499e74b7410143ff84d648ec2c285870c2a1864137827124b6109420d80bb017a02b40fe92471a562b0c1ba90ad23f604dc5a083ff19e6481a92dc26b247616142c386150c3209bc9238d2b215a14cc2dd85af8b5e09222ddc0bb048202b420785bb23f5491e1de9471245b3f04a1b8ed2a317462c8c79246a3ef3eaca1b8ec8a3cf12444724c31802630c28a0cd85029e39ba5ccc8bf13ae2e644cd51118b6e1a922dad4df0b691cd639491f68b9f173c39a50fb8e562262863c55725cd2f265e489c2a14b15a479a508f9dae47f47e1507fa4763c9a81dcdbb1dfe512479d50379da647f47e0502796b614d280cc5512349241e68d83048b6b4e1c1d989070b694056325946481ab17fc06a5011a7de40446e483c11b5140461e783c320753e367c682649feb037c45d4af595ea4d7a06ac0d504c93e6618e88b89f1b4e1c0e891410b6b19a418242fd84320bf2046c08d0b6919b638587530cd930c6008818118612cae0058b2a9eff346c1804f178ad242c2787c53d0a863faa68cc021005634c260ecc1d25c1341e082829a99e7060404e4a6f807252fa530cd19232928561f494088feb532c3fa842a93530b047d7495587f6106a4a0cc4b01950c3618689848c67) (q (ReplayFast.packedGroup 6 0x2692059c0b301de0c7c1368b99137903be2588bdd01660c7c133838904da0a4407784950bc2478c26c89d712f222fc4cd89d913a6274448d871706de17a40f380c10d1e05a409a417793ee353a077c0b304ce121413685bd0e0902ce14884b10486091c2de80ef0bbe10344a180b3294e0a74184827304961b740bb8a5b151229ec47481ed0bce16b20bbd3f502ee33f47b08b25156624e4103807b0f121e443c790b90eaa21c44338233045e4b2c814852513d902ce4a18591052212c405989430bc203bc2de8263048e12c4600824328124a34377834712764fd44de494381de2fc23ccc965128607b42d940ef852212c42de848501de16442f084c70612098c273919a84c70c241318af92899098e263894d14b6098c545894503c6136463640ef852203bc3cc85e104e6090c2de83291782518c9d080d51362275c81689c9149a22fa200ca79233e10045ce8eaf1dd2222476e4c439bc2037c69f4ba79a92037c6f547998bc21e64386c70d05b503be258824701de0ca42f0870d174d02cea0280b281df07cca0280ee8593010c1644c37986e0f041e18db6986f41341e48db0982330441944bf189622f7678b83e897b31e8489f8f0c9783090c12381a1033a046c19483751782076c2069118978350146218272915322a49888ff11f1251a48124a1f8ac206da3ccc32905220b2c5958ba704e6090c50f84950a164c342ef85d1081a3c3436e879907752e9e14884b104d2091c50f84950a1a3ec44b6923b251d287e24d8a1f09d918e631c927896c742541834b2f831e3902559c3250a9214fc8214401a3fa2fc42004a799dc247f47f94a1f8bbe11ec1d48d7314ad177677694371ff916b622085b286ff037c96d429185221d74123837f035a16b4123837f035a0a440fb81ab210a07dc1958329023605bc28b86f100ae0c1a10cc32b0652046c10c830686ff073c148837f18320cac1bf82910962090c12385dd059600ec60c83290e1a0bc414387250dae29e437d8a1e8bbb090c148837f1566306425883290bba24ec9fa83e913792ace1a183410dde06fc28a45dd9832090c2ee87250dae29e4349879904e50dfe148875d06fd294e4ec891b06b626221bfc37f0655159ea3c80d504e50dfe1bf85670e19287e61a82728f7f51344de470d84ea0c2419482851362276457c891b134a1efc6d3456786fe0a4412187250dae1bec28b91d5038609cc89e826486ff0a443ae837f00e608e44c4437f8962090c123837f0a9a0ca48d293c105ca294a1bfc291048629a450f893b05b62cac14e8a1f052212c4121824706120ca416f837506fe513428b91d5137a2acc0e081c304e61254909930d236e2cbc5b1919f23ca159c5ce8b25127214fc3868206973b379c06f8ee096c73fec49c8ee8965f2d8c8c4470d8f0a1b2a1bfc70d289a26f424a89b113a253441bf4ab39dce50dc7fc4a719b8a35dc6ce8d6716ba36d24f2c58113c929a61a18b9d0681294e68d830703a225b424443ed9a360fb2521cee723fa3fe250fc2910e4a1b5c2ee86930486287c1944a23957a09ca50fc79923aa09ca495ca4314e20d2452946d1943e24ac26785e114450a461488ba689130994139429197ba2cbc1238291059606b42f084888cd7447c4ea4489853a0ca4142893b28e23fda148c29117ba2cbc121824705b617843358119023612222fbc4c915091226840908502220c24194872f0bee27542448175253249ac1398307042e30da244ca69156644148e784888cd70c24a388bd88bef0dd4875866b1292015c89f801702de1b4404b4219843a08640b7929904e50a46597832b17ba2cbc2588243048e0c2414e8caf0bee06b41658b590bc20a44a388bc08bef12c45ee829d195e2cbc1238cff0bed29b6536896306b22b0267fc2cb061233fc4d394711c72129c9748ea299ff0a141944cafa02636747738ff9078e47f25e0cf73094e4b7c7d045f78486091c19482df28e238e47b98f0b20e23e842fb84d48c6f3244a068343068218dc9c549b5933e27844da812f1781323e0ba84be9827304c1944c37991e005a5eec5e117b92fc606f8e1697bb121459784b1048e0c245ec942f25f12e9e597832a96ef275439089b0965f099c1368b2e931f51c44c74b2f8b7a2c46a388705a58627544bc89d7274a18ca362c7050d89263e5f2898f131a22cc4b885e916210aae6a982ab1a8106ee1b781ba960f231c1a988b694433c2475d8efb16ba3b0a258c15f0962452c1ee8aa6940f477c8fe8ff312b73d747c5902316ba40aa4acc0271bd922ae51094028e0b3b1478882a71f49199e4ac88ab0882256a258c4b102bd15be37c87010e0a199a258c4b1077a45fa258caa7140e12c425bc31f02bd12c60af826d140e2fdc8c8826707121784258864f28e212dc5f284b8896f4b0c4fc44b18ba2177c1218247093612dc97a8c9108c612c444b8a571e1a15bc4a44abd8f420352553d17f02bd281e0af917f02be281c1ee8327053a51c425c4a35809a4682518cee71c9206446f34a0784da4b0a3ddc3a90ba2295c3dd8cfa940750348e6846e93f32cbc6578f07058639324fbd1fd1b5527ce55e85c486972604487834b130523d639191bc8d5f4ebc35748afa2a226ba18cd16511ea14d215ec319140e0c4c4fb42a5915e0af41528e64915f3a2c1518f8686330c6451a488f911e) (ReplayFast.packedGroup 6 0x33c12182470aaa104c2e8839b0a2614440df81c30de21bcc04b90cb08ce09cc8db8264822f0f2c1e68d9e819f00ec0678243048e15542de83a10812104c2f0803916f20c242c8827304961b7447384a1022e18dc08f41759d0a3b9c162901c822f4bfc1308117125e25944ab85e70f31034671c80df14e1033e195803b07aa034401d85d10aaa033c16d947305120ca2067c0d1048e211401d85d10bc2090c067411f928e479c46a40cf85b606b41cd872f081215542de8309023e074ca388175051a324414588cf11ee167c45480cf0cce29b40bb41d3875250949db8cfb03a6098a0bad19928e2083467d85350ea60eb40bc87a4823f0b6c0d6855501a65094146894281a74664a38882320ba418c35b900681a30cac01d83d5059600ec1cd85d1108a17842048243048e155406887010df6034c08c9081120643a4a3981750c79034e39786fb05960d0c40f837e81a30344165803b073621142f084090486091c2aa80d3023242045ac90cb120643a41778175191e047c3fd8d9b2026387406f88a8823f12dc19440d381a20b2c01d839b0ba221142f0872f0486034c08f836b06ff155429a8409023e4ffc07f84bf28e21a94106875281a70b2c14e872f0076102412182470aaa0a3447e830916564ffc8d094710962034c6cd8e1d06fe3d52069c0d3127a239422488a881a300ec1ea82cb00760e6c2e888450bc2102412182470aaa25343f8828d06860d0451b853501fe005c0688272929b0a741cd8243048e155408c9081120643a4a388175193d240e0b880968fe3250c29a855b0fe2128c48191e7201248145ea47f1929a479c7c08ee1201e3d4c3f88ffe929b41247b58eff20c63e5c3f8c5a725e2152431187f0928714c4858893b11a9240e82e8e2f200e06545ea48fd8a62333491148fb9d06329c7724845882600ea119c8450466284a08bc9f9022d23a6025806c91ab401c8058679201d233e05988c59896432a19bc337116b008c0148dec866f39340128ddc84c317dc5ef4175a19205d419b421f84c2087a454cdf111f904e633181388a77037c4b5432595660c9477b853b1de522167188f0125b63db2422c84511ae11145144845888e110c46a482786e60a4a40fc6fb0e020b2c9c8481b968a3b82403c76927fe48621fec01701660ff23dfcee1032a37b2368d05d13f21b421aac72523a904f61aa813c8f770a1494d83428f4f30c4111479d929245a20dac8b5116e06d44634123824606b23b1c33b038d1a0e06f93828bfb014406b45f7832606546ee45ad8d8e1b345b8456793b2274c26489d48a1f07ac34144778cb611da285c2cb02fd12c65108ee48247048c07f81aa889b00840158d2e885f17dc54544019276247449091e119d502de0ce8b2a815702ac05b801686d703fc1a04337a3124324298876285232a7447d8a6b149a2aea0ecc37106e613020d0ca99152e10f45404177899e13345648a7315522934481413d86b626e209dc8bb138a11244e140f9888a110c46240d3927a239422484a706d5033e22488268167033c069403b8166154c31f84b10486091c5d0803b17ba178432792e7219e192c2e8829d05a242c48b580f9229650248088177081a06b42fe40f98aa6192c8b590cf2162193c168829d25ce2f745d0813b01f24fd41488ef11ec24044884813d085e109c19b895b079a068207ccbdd01f210340bb940921b650fc0e0826282ef523451091fd03b104ee39794ad027624ec9fa413b853a2f7419490eb287e24eca4640af8926404201dc0b30aa62e842588243048e02bc32792e7219e192c14e82d1216245ac01d813b04da0e24133831f0666088425084270a021d748f1840d02ee513467e8f61066e256c200844713ad0cde61b833713cd04ee01d80b3048602bc2e884b1048e154c5d0864f219e0b44858864b22d604ec315862d26d22f64a27413b8e5e142c07cc1ad12761efa01dc4b1016602bc86790b1077a091c32782d10076090c2a9864b22d618b414e85d125ce2e8431f93450a1e2f645b0813b070e09b413383330f76109c1d3842f093603e4280817782ee477c226919f173a22fa226c401174e310c0429311110a1fcc19787571c8a20346f14401960e22720bbc40123fa37540ff87890f224304403895b089a05dc29f88a882ef05dc06f8e28827702cc2a980af0c9618b42e884b1219e091c31f8ba10486143c5ec8c13092a159c19483bb0276236a287c48506120e2439784950a1e3ec458240af81661b4c05785ad06561d74250470584da0caa2d6c6cd0d8e1b4c2a98ba10c8e503c58b84a10a2e1d740e0928f065102be05986cd0d8e1b4c2588247015e503c323832b06660e8c3ae849a815f15c43a980af26850cce1b88267259d0a4607b820d078e0f1458642638ade120a119c8cf08922842117cb9d1a8903be4559400816703bc059832681df08cc13180ef016612c4121822f0b2250fc80880ef137906861e58daa833b06840ce81da84c703bc05982910962098c2f084e70b220ccc529944c8667283c4e38985122e0d6c2ee4263894203be077823384ce02cc19540ef81de2fc2117d2570c6e43aa098c1310f3a4e620b0c00d17e903be12180b3065609b42de89d712f222fc588871706de17a406081e7092a274427a81312732196c40d881f10321e9c3bf884522c205843458333068e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3820ddc1e7037513f671a8e9f031e4032164c6e5059112b64138c62866722cc4c3843f13190c6625384fc81af021c06b42c98e1e1aea131d0eb0d110766644898c821f0ca404540d186ea07648b88c328173090c12380b90bc217642ef803b082610241cd892b17424b9c327864b053a0b440d68263021e0e243ae8333074e01a4a388c9f117e19ac068410f8c9e0b449738ba104e60b2428886f3125a043a164c2730dba193c16881ad25ce0a745d0831884c702e42ec8262843319d456a40cd958a0b7205cc0cd0c2e178405c90cf1951033647f829d048e090c49585530bc2176406684130812433c9738c0919b60b241c5856725860862164cc090736192c315881f22d64b9c867829d1a56288c47d84ad04e6092c69582d30bca464c595893b044a35fc7a18e091d920b2478f45e587aa52b218cc4ad0cd60862066c5d10bb21784495855311fe091c12190cf0c964b9c604916b019a0e2c169866709360a741de83190cd60e8c2568a07081a1b4218cc38b05a60a741de811917da07d408d83190de619542568a07081a52ba066c55318120b4c325829d077a09cc2ff80cd232624ec820919f14f217947cc40cd89ce046408d908503ee1a8c20e88f7019a52f22ffc27306ee154c60483bd0e5e442412f85ff1efe234a495c5d9017123fe2ec85e10c9e02e2087c265021e30d2478c26b11a348ec04548cf930226441a6898291373a1c7248e5b1a66376429f86828f4b081429f93188dfb178432746d1a0f223fa34ec03928c917e61b5931520f917965ce80df23fa385a1bec1cd06f90a4635a82908bc70c6c59044dda4ea0daa10fc04f043d12e61b891be896302c48dd400980560022233c52d08cd0eb634e8a5086fb06fc51242918a821bf2146c447113504d61b6813481d3154c074422fa4964e1a10ec31106f908664789008823f178c2f2878681a7104c1d640b981720874067914b28e2087408f80b90432091c121803b019e10248a5838701a60b2c1cd829d045e4ffc9618c9e845f10241cd8247129a233c1d384ac81a751c414e80d3095a09842fc40d385b60e8c96180d2843b047c1218247043202e416e82d502020a341cd8409127a52b48408903002e51c41d382910962489c10e8acd09fe12b42d5421d8bbe1744144821d045d12c613987a51a550a462568fd0851b047c16e85df01720a4208fc247043202e4146839b09620cac1c38371229624aca3880730da2047c5f244b1851a0e6c26e428d8bbe02e401d82911045086605c82192296104c2de85df04ce00ec14682dd05231b8c333428d931e51c42e742198826103405c85e104e6090c01d824b043252b414682dd039e199a146c073158612d41464219881a09cc36e84130076177c05c82910432519416e800b0cce162c1d48cac8523103413986dd0bbe17442f0841301720ef42709471052108661de8ac309620dac468821885231cbc01d82730b9e12e481b88d11a560a4416a45f9a0923bfc2fc8e2e925742045d281ac91ef17fc32ac3a707f917e603e88e489bb26241b590bf20f90bf61b5865520f908be6aa89068173178405c4217817a4ee205cc8f7045e0a741de85d10bbe090c05c821704e6033c16a893d09ba0bf4144892a89bb15d449f87a085fb34ac57c904085230ddc14482fd1a362d042fc8e26842f0e2c0b8c8450eb902e6121824711ee125411785bd03ee139c8f1917b16f202e460781ab119e13743ae86f3219205c41d38273019e0994a5e82171a56250c8168b0b0521250e8168fb4927f0a2452b421d843a295a49ec39b28c923de1de83d5007623dc49e914891ef08bc1ed83d5053a0ef447b893da7f612b247bc8f723fa0a92495d4731f1923f631c81950326375a47dcf491f923ebc7e78b5d1ef123de781867b1e0d23960128cd491a734ac2569052919f05bc0d5426184c24b0231cce691f6a0644704422f87aa233c01d85e1090a0ef41238639092a0e2c0398bf7158607dc273917b045e234c4c8898b13064a94a0f46398b7a18e4133898f119e01cc01d907d0c72099c12188cf0bba48ec78c46398486233c01d85df0bc209cc47b80730e5e09cc56183bd0c7223948298abd11a123de2f0872f048600ec2ef907d00e618e62ee8f1905fb097c17e45dd820218e2117c22f125647da117d37b1256177415d822e91cb43e424d46398caa18e414948cf8076208e1b58988903f355418147fb862a267a3f8c15102a634da3dac297052a04248be47a59aaa240c90a80168f3314c433293c48e1b48ec3da46e1a86e3c0a2d1cedb286e3f1a1b5c5a306d61b846708e488dc30adc15a8e508b47168c9248edb0586391a35bc2c11fd915be378856e8ceb009c33a46378c6e2c2415b82bb1dc1199e51a83e88b57505c2d594188c7b0c744ba4637961226a476745ab8cfa19fc836459f846e4c52258d1c7075b1b8c1f4437f8b560d1a1b5c2b905660aec74542a5a07a40c2146cec91cd23d0c7dd8bc31f590a2e15293e684c70f5401d42199cde3f647678bbd1f79047e47d893f0dc2393a067c03b048e033c08f84dd03ee102420994ad23c62de484281ab0de21bbc01c80ff065652d4165849508d618f410c8a56823f0cac2f0811f0e19074e2bf8c14823f00ec2098409023e091c8b14117822e46ba08fc03b07aa047a0bbcd9901be386a08fc03b0812) (ReplayFast.packedGroup 6 0x3ac04a82430dd6107a3ccc2890f3126de002803d22591be61e78ff485f31be43788b1705f112b637882f509591d0e04c8b7487eb43543c887550f124304012859b00fa0fd48f680a309462bfa333c557120916266aa92f70609044e75b81130fde3c6a089c11314463d9c3758f5b28423d8a187c54f0b11044e6b080431ec60c3c7b389b70226199c3a18f688ccf03643334743803e010c06c80630e861e54138910f0ab6084c16f8327053a4fe2089c01f008603641048f63061e3d9c4db80630e861e541388f4702263da42a7858b0ab6084c16f8a20936f09c41de83c31eb61544a53430f803e010c06c853f079e1cfc031829d0e861e545ab82df061e0c9c7a3434b8b22469c045411381b23d1c15d85491e361cfc1a581131ecd0d2e7a380d91e36054c7b282bb029a39748498f5b17d63d8a089c3cf1ec50066763834b1e3a3e7c0898fa7003235f41e78043136e381c06f93bc936f3b1c7cf81131f4e0d2c78e8561003235f41238b9f1f521e2c8598b528c170f3c29f814d0ac2525c3c4878b029e1e5485992710b064e6c32e860b264d00664db81131f4e3e7c00c83c118d63e4200ccec7157a00b47c88019136e30b255ec34b1e3a044c7d385611d8e14fc7cf8abd1f5218245894abd957a091c7034abd9d8e044c7d3834b1e3a158429f8b131f3e044c7d386091f52262c83e898b1efa044c7d38ec70a7e08143c8867f0fc63e8c56a8f91148f155495849b7948e26dc7c84a479d8e3e7c08994211f4d26de7cf81131f4e26dc1e786eb1af90c065808300936f1bac76380d906963c740898fa728a235f2089c9b71afa3b1c7cf81131f220f0ca1b41139556044a4dbca470226288c76389b7286d2ace51183df243d26de0188239877a487a089ce67136e2acc6be82391f220f5c2a88f9502262414703411386963c740218ec71f3e037c0894ab3936e288c1ef8c6b243e00bc649841e936f26dc6be8a71944633b24dbce671f3e3b1c11c8f91081610242038e071f523e9406f8cc884733b1c7cf83c30471044e014807d196a1d343aa87310f22044a11cc23923f90d2e91d834b1f4e09ac2c889b706963e9c2b5923b04d609a41a68fa9158a35f47638545077a450c80c8f90936f0d2c7d3856b247609ac134834d1f522b146be8f871d8e007c12b8f410b3a151412587db0fca1f7c85c8793223608c4103835124c10d3605c945286970d345628d7d247609a455e834b1f5202e416a907d13090d2e5628d7d2476095c7a0824b1d8e2e7c3c490b904ce0d342ce8231065a3e1c16a907d119e53bc1a5434d9d8e2b146be801f2476095c7a0824b04d609a41338b9f019e1e247d490b90b3a08c47c38ab3136e0d345384ac5a47609a45628fa9159302e40384ac5a47609a402582571e82092c5628f7d00d23b1c01780311c0e399c15c9152958b012c55383bd02be3b1c13691a100d208e401991fd1f212af61e78f9e95771d5424046bda28a001435e41279446049a559c6091f3d251e06f89469553176401d4a4787ca3e424c5caa713ee02e244ac895008e002c1be819f1645238603d909f0ea2446c96280a306a621ba3d4c7a91ba636bc1e28dcc8f531ea41e383c920e51ea682183d1207d1a8e3e38362835f19440d7862f2431046605e85e1023213ac212465580fa484491792208a7734645238e7889c705848ce44238f524582190d31b084504662f080bd131653bc2ab85d709d2060c01c80bd09d623841d09231210a328491b8421049216e498d825704ce0c1c68583d509c64a0432a8119064245c4a388ed31fa23f7c6c4853b1c1d138e2ab8039074213ac27186a3154a48e2539c32b14e52a863048a9d8b362d0a371c54f0dc51226120848895331bc459a45d78bae153ca7745d78bae1b8a54bc0b90b212a4636786c916b6162a544c6cf0d922d848134a8186ea2b7c8b9808a8baf175c39184eb29de1b642a785690d2529ee137832a94f31c8c30d4a73958651c424d847e94e315146794a6d804a4bec92c4a6ba59648bc43746c79af635b435a8d7c8c272a8433f867d1e291736391854f0d8e17343098cf1204d294e30483c113e529462238a34949b09c403849f183d2122c32d831d13e128de060828d8bd20a3251ac1e700c2124c38d831d299a4742514c7190e2e27820acc49103d62e440ac4a25995a0fa2511c3df0e6528861368d2a942709b491e4a078b3a08d24fbc26d02bd27b662583fc936b03dc5968bb3288a2ffa4d4c2e11125267e7f18fc11da64dfc7384995998e4efa4c7d10d1369262e27581ac930f013493442f985f20882287c7190a1d25d659583b6911f223c4ca4969936e129c4f04863894237223ced23b0f390cfe2f48862835707cc0d5811902360cfa4b2d2f7060d257620b84150db5256e79d8eff0e7e36ea4a6c1f317a10ede60683b68b63155401d456d8ada16c24a3c609109d250e5998c3b0e1524fe2b08212927b13fc91f433fa52e0672048c09116be16dc19f492b80fa53b247fc95d122d23ee4b4904491ef0f84a6048d397ce2dda413c057002d207e36d918728b51ed62ab87ea8e6709c42c846e5865a33da368c55717411aee31887b48d131bdc92a42ab85560a9c1608d7c84cb30fc13280d527d119d62a392d88ccf15243a245ff8a821cca2f2c605271915c654881c68acf15c41dd40e18372)) (q (ReplayFast.packedGroup 6 0x2d0a109c3af074a50fc37c87c30bf6432c0e183af0ad215d406583a50dba156c37f8213071e36ec23b806111862bd44604477917626fc4e19399248227a21c7c309071e26fc4e194d304de26b21c7c38f08ee0f3c03088170e32230a23bd3a50ed50e3e460844513b5084e18482731452084c07c813b13b627842c08816842736ec82f8f3b1d323bfc8038043173e14fc15f878925a21e5418f8213071e256c51c89bf138627140f38476871f28a403093a5071e230a37cc7c30bf6432c0e181d1075e15a42ba80cb074a1b742978529084e241c37c86ff22ea4fb237cc84b0df24fcc444c3cd0796363237cc84b177236247ef8fcb0df22e7c7078789048243049888f4a909734ac137914b01f21fea423c8471e0614f477748478a7e152c818481d888a2a5407147c38bf6032c1d280708f4b1ca447746ff8a32452c13940f981f204ea35ec4a329d918f61e4853d0d7901b67508e5100da3a443d2943680db18f41eb863d00da164231ec6ff0c7a34f401993048dff18f41ec8d3c8c7b1bfc755863d0486398231ecea91ca22e7c3c887550c7a377c75080df01251bfe754863d1bbe39445cf878b21663a84379c3cf0e7d18f63798ea90c7a3a82379c24704823aac73092871ca101b63798eab00da34f413886030dfe377c00d8e511982080c3c8878d0eaa446c7508b9b01be060c2e386a704de24bc74546ff8dfe1bcc755859d00da34f43018b431ca11bce37982471bbd1bce0368d3d04e202e430b8ea90df23a82036c04d04e201b46ef802f243e0f643e18e9080db39445388ea900da0ef43798ea080db09c43e1806d1d211f0e3e18ea0902709bc0af47c38f4a50dc72847a587860f0469e8a711d511cfe29f87a48de714fc92c87910fc62b54748878b21661d54012873f1d4e1bcc75587a58c12434c3e046f388121bcc745473f9ca229c47548413080e3aac74a860919651bfe1208e608de72ad474a463d8c12105c75545cd81be0f343a2448981be4dba132c5610f4908363318d72841332c421d84451431034616884a100e613a43274081987e0354a558264808b01141bb8371016a09ca022c5cd02661bdc37f85cd048e083436a82090c060dcc1ba8371013203dc040804511f64b9426e82d513ce45c4068878d1892068c622911b0911173637b824721e108265f9820906ea0dc40939093021d1226897839f224a32f498e8c16841b02d41068bf304121c240eb86f706e21224123861a841b02d42e685ad15be083437b81c50c7a105428a94708c7b2fcc104870903ae0dc404584888b9b1bfc37b837706e20264093909315be2a0407b80450b2224f42a583bd053a09cc5f9837506e2036439f8d2b15d916b601894fb00620194982457380ca02e22b3cc511f763ed43598fb88a3f1c4438f835e889f009c42544058aa617342d642eba25e01f496641e584820d1a0a0c1411a863b5c76588891d5905061b394371b02305479040679b220abc6b5406593ee1bac032863d01d6288c06c83bd00ce384c76b8fc322261f943ab809304863d32085c2a723f9024e012932280cf024c31e80eb01da039c03383bd028238046f28e0b021647f20a0c0650c7a03641de81411d96009c29e83930fca1d5c12193231d65050606c943b00ca18f408e82431e8904761de943682172cb414e82ad174a375a032c6eb0fde18f40758a23077a01947098e0d1c2a37dc70586090281025e8e08ed680cb18f404987ef01da039c0328067144603641de8097023a000403a807d002e079478783930fca1d5c05082eb15e6042c53a818f1039042e07680e71446025c08e8075002e01f4175810b0002001c78783930fbe446c3ed880b01b2101428f8ed71d9e3b647689277089e109c65d451f9e1e4a9a202cfcd1e46437c76642eba63a30e20f2c7ef0126019c1de8a2300ca039c076863d023a01d400b8fc51eee03dc579810b1cd63efc3148ecb055a4efc1ee903710261e4208ec0d90a3e3f147e18f210ace14e42b0811d013e4c843a7411d804a3b2a04bc0d9012e147c7de8fc51eee3d147e1870310a642e49638faa812f30f413880d9000201d403e807900ee01ec5ff8f491e9a2ff40898f451e9e14f4175860914a60b9c22785950b32165c0f28427080a005c0ed92670e3204a484b8a3d20e9024e3f7863d01d603b4073806500ce288c06c83bd0dd6024c04b89a1023a01d400b8105165a01ec5ff411d823a159c28f8e131c1a182470a45679f7a3f143048fc28a3f3c3c92e411d95ba04747098df71c16050686f8de4823b4974423409781d61bac20f80938dd60f743f7863d01d603b4073806500ce03641de809304d209b412189b5020a005c11d8903012e072408e80cb0e021bcc37d851f1a0e0a4c3188a0b0ae61b5a08ec11d270e159c182411d9a0e4b84298863509060eea049c0ed01ce0364075863d0dd6019c03289a1136a041400b809303b60f7420685130fde0ef413685df0bc244a4505837f075205045a0811d0f8651c44cf4a0b927647da4d9c02525ae4efa4d0d31d012a282a423cfc31d9650ec7a2481d972a39ba08ac91b022a262231ec26d0fde019c1848d2b158604dc032801714424e1c138946b0e2e0c744d989b909ea196c134938f0c7a26841b785e90d22211c40e93989443178451080eb0491288603383091a562b0c09b8065002e) (ReplayFast.packedGroup 6 0x1e44860875507e24a0c63b840d18f50a8617082a10a4510d6a6e8b89086a153c91f856515112ad68a590ed0e5209ca558c2572635044e03d807d02252abe3598bba92c73604a1b8d428ca319443274173848205cc0d2496183da52a249ec38b04e506e603081e7107220ec3b7909902ba06e409d491392c2258a37bc26912f1194649e87230ded176e27287250bb6194448283d50a2119463288aaf09ca1c942f092310c72191c2ed85a91846102c288824925020ebe1d283af09390d262b7890f122624541a49414955f178464b4a958a8a47a4101465189ca178431c87250bb61944a1e884e924b13a403945158ad6343c4a481c1093a14522edc5db09ca155c36d47658eca171a17bc1c91249011602282f68b5301142d44405808a1012047c045011d2a260228a889523011454841ab808a06aa540c04521b9250e02289428ae301142b847a7808a1e9a05bc045016d0676022819c838f01140e34469808a11a2336c0450cd929fe0228f828977011425d4a63808a2ada52dc045214904160228104945301149674a1f808a33ea4f0c04519cd267e0228f34813b011404e4925808a2eba3a9c0450ea523160228924913701145b5484f808a2d823f8c04516b51f160228b468eeb01145994763808a2bca385c0450e15076e02281da8ebf02e4124437386e622e23a8c045033646d40cf809c8e8f2e2421a4601859e429a2cfc045011e08fa09dc1e7240503e609d80f91186111c4f044338fe24fb219cc32b0115096e1388ac8846f0114165810104ba096c3a382f30b3e08dc3a884ff05ca4c5419d83390e16076c21986008ea3011430a8763168d167e16587050c320e2427f859f04e51d1e165874707120c8a12dc387065508de022823704b6071a3a3d08b0eea185427f47098a7e287a383c6470c9214d222ec38111890e8615f80290f890dde153913681270ddc74386131cf60f5c1bb8e870c2639eca6083771d0e184c73d8dd901260f9469940939c92024c74493bf01263a2472485450f221d5473f80df090200141d083bd0e890e863c8875501263a2473f91571cb6392424080050a8a00945f18e7d01be21443c4880b0c2639ec1bb8e870aa217347418569232e18749a383771d0e4ae495d847308ba3a021bbce7f1c920e846998b9f0742024c7448d331c920f3c30485450f1a1e2c88d90b3224a1edc1bb46f38de648949df43a18742184e73f86131d0e0f04a1b8e488d13182486f46138d1234cc3098cec8d131a2472446f7808a470a344d437078639fa309c6891a6609a40498e890c2639ec06c923b1caa42d473f46899c92184c73d8a231cfe5084743461384e2184c5468e868c27184c3758d328c27024c7448e7f0c1214e406c83cf016a3764134801b109e48ec72a43779caa201472d409381260ddc1238243113639fa1bbc37707431bac73d43779cfe024c7438e490a7e091c6ec82431cb601ec1e0925d01b22b22049ce7f0126091c6ec4093812639ec30b854d0486396c724807b0a9630a4a4d8d3281270f5c73f861707ca34cc2aa858d1caa010c20b8dd906ee392400f80df00c61d1c3a880930486396a1bbc3bd19250dd64cf80b8853f0acc14f82b51c89038603087710ebe0384937437394b610ec53143718be611920ebd2eb0a2d071631080f5169105ee032896c81ef184c56d8ed2808b1bdc38480f702f607140228413082a4d22022c04501ee46a429481d70e12071420390cb263d071602281c5281247aa0e2c6f70e0d06a663087ea82f705ec0d4913306e203dc20380f70aa2011438481d7038a0e821b8d35706ee0dcc0bd8617039b3d4421041c58016432c8c141a987ca03da0bdc0f70aa22414022c37102f628a407b83d725ca29fc5408aaf0d120dd414e804501ee2fcc1b981c5039a0dc416e82d30c7e06a449d827516e631a4577860b18ad29fe55790f315290dd65578a8106ea1a2607b84150d110dd65408aaf21e60dd41b88a7f26ae45c405884b518652abe540841701ed2a0607b87090dee0f5c1ec934901ee0f645404a9580ca4d5a540d133017129d62a5802704061e443f1916c947b14f46274a3994da060ca3240f781ee4caa514d313176503de5a280f68ba70ef42e94a2188f24d0250cd113072614f476b404b80964c3c03291a086db0db432e8c4c9423121ca4a4a0d9b3a101c6ca4a0b880e3ffa4f9c60913e5281e16f832893e7037c4ff49e98b3601f48aa922f101902161978085140d27964f289c693cf279c0c981911c41279e597901a93b7146427649bf9c3a38fc35a8e3c936b388c0c78ff29343078c4f746f58d6a150437a406980ca01a233ac675177d267e138803a91fb42e43d688fc92b70cbc57d49038786450a47ec62314a90bde17b8f1291df11dc726801d1a951a4e1e7942c8b5314d434985a90db1222e438888a8007000c10344678a66119a3bac7751a2d225602288949097150c89748178cca501a3f3c06507d112b60328d1086fb072c1be425d8e0212b2027c04f04b902a603280a88ba7288c03845b18ba616c2200c4c708011f0e2a189f2841b14c410644658ad211923b5c4e10fcd1bfe6f294371c1518e627294a284f328445068a1b087e09e20bbc177200915be47e86391c22063c73944378ade127a0d0c1a1086e2ac42218aae8df3105c01d4477803e00a469b438f8c12))) (q (q (ReplayFast.packedGroup 6 0xfe013838d078228f43ef911b007e086473b8703069e396473491230f8648242e3806d0b2a39b4353809504ae29f48fc823f170e1f6201fcb6d1a620f0429e80df05ce28f43f2874b29d6001401f8041092205640f5809b030e0f1a1a7ce6b1ca60d3c72345939ce639dc736841b0b360f642c98d311c8e175600f8a948b271ae473445659cea39bc1e786eb1a610d3e1e08688843308642918e6a8433091c6eb82431cb201ec72380250b1239d429f8e690aca086450c91fd0ade1f6c1a7840d2172086c73645658b12159473a458994462b222b2c3c11cdd148e2b994868a3b15141f8438f8b4e0e3a28dc027004200b468f430f87b60c3a27bc0df0a8a49643a28791000a2aea27ad0670d6a41a2279d4ad28e113c6203858882b71c6c249815a89d7260c253898c88bf247c48c889d123a07bc5874049807218c430082cf09d6194a023c047009202da001c2c10a92188441584a510da21d440587930006117a089c0d90226027a1abc985138e0d5c4d644d38e322072266c0010ec912fe0c081da895f007c69a447ba39213b2230d00d1dc238641fa8ffe866b202c3ad42bd8052215c3c887670f12202c162851b066a133487742798baa232c22282bc811f023c0c04209841209e222dc07d14da4bbc28e934a88b311ec336436da1365312028c05106d906ee02881ba880b01442f243f780a2164a1e3c05124bd0f1602890c4872f014447c439180a227ea1bec0510f0106f602881bc861701443a042e180a21dfa122c0510dd9075e0288848833f0144421419ba25649120bccfd31fce18247f2408791da2d64259406b8a9e213c29a405180a2317c03583db14ee0b82035c06b010e32041c882e1006e03c61ea920c80d701ac63f83c9080a2f32035c06b15f9021e62f805180d62bf40a7805080d701343c1839080a301ac02880870722067c01a82e109e613d49ff8c811a16105c3da840b15fa31dc63c8c7307ae01cc65c8c7f053a1e24a4b8bcc810f01441c88a9f072200d424282e1010e4ffc64084150f6a102c2898245165605e2043c391006a066c0d18751256a32041c882e10f6a102c0eb84bf04890146078806b072200d4028830b033e4ffa028c391020600d40438051002d0c2e1c880350616066c9ff430b87220b843179189006a076c54f909681e301ac23083c7179a444c3ed880b21820b84078854f02a60e4401a84f709e613d46398c3d08b611641cb856905a2001c292861d06160df41fb853519ee1a8463b40f188c2054c1e38bcd078a0e4417084f309ea339462382d122261f6c40580f108b511861e28c7f15fa0f1425783df08c112be57e8a2318fd11864c38afc878b2f341e2829d10990f161e28391112a03ac8d043c595fa0f1429e8021072a1f6c4058153080a0e4417084f309ea2f4c5da845b05a203c60788a2e880b14f4010839529d21f921f8c01f04050f9e16793ca86230c445e343918a460b841c8806b07ce0c2c0808631059e2f3491f8c7f286e0f249278afc87cf2cf41f38c79080a0b8423080f101f631cc49183f088c32cf41f38c79080a0b841c8806b184a148c2a18bcd06ee1e241f8880b08c22b3c639446189e613d4a7b43e788c20f9c6394461905210121f3c391080a3094170806b07ce0c2c29184f309ea03ec3148461102a1e4c49382d1187a2d445e64405984a31ec2918b3d09e613c40ca8abd09a50e4659e8523004e13cc278839118f2101463d893722cd1016291839118f2150c170881118e618bc59e84f709e6101463f865518be0f142b28c7712464ca4257913b07462a1232ac39105c2204463985230c5e0e3423c9329083d1016170881118e62cf4291839118f2150c31780270a9e4b9c35386c90d9e1fc46128535031e29ac32a8c0b0b7231da1c8c2e1102231cc317932f10fe31fc1708553102231cc59e8523004e13cc2788c7b0322134c41687e107220ef420292e690ff20446398523167a13cc278853d105231ec0c88a83220520a617085530da64b9a408c523172620444144523967a0b8429183bd19021ed40358bcd129621fc63d494b832213cc2788ab709a631dc41884090f264efc63c43f187e231da2a3c2bf24fd148e2918b3d190201ac2a3887f18f606444a584f709ea255c1d1895e929713dc27984f112962544610894e90ff101c2098c7718f20fc61f887f30f264efc5e64547835a2bac632452385c232043da8d0b07ae0f5457e8c7f18be148c63d8bcd0a8e01cc0c18a9329d220c22a3c2e105a219fc61e45238826101c63c8c7710fe1fcc3c98b9f17990e5e31480fb16990b862a38523167a0b8420a8c8085c3151c63782e118f215042918b3d179a00b41cb87db218221fc2078c768a8f31bc1708c7918f6151c6408b15157b20b4414c7e113fa2f322a3cc7b05c231e46378523167a102c4148c768a470b846378c790a4631ec2a38bcc83530f540d44547962a20c43c98abc8a4731bc1708c79179a2b1c64080270a820e5c3f287930132151c63b8ac518e643541578522958f13dc2038c770b360fcc860885322aa3092562cca3102a1e4c5e68abd89aa309255bc07d09ee13cc5638ab694c7298c8c945478a8e2cf255bc4f309e24cc249bc7e103222d522a3cc810a8e15961f890fd22050b86637824705c1148e49b830a85c3090c59e8c0b179a309401284d50f12) (ReplayFast.packedGroup 6 0x12c62248b30808b072402242b5856a14ea233c66308cd12be01684ae841b14b410644998bb6316221bc2d100e60464327441d945214d2202c7cb103d0e0e3dc87ba868b1ee41a243558a7a294a19ec60708090bf62a78a88835706ac992429b853a0bf212dcac31a560a1417f41d987f24942073ca470ae601c41368271154e049c0738cef06d60b749688ac31fda3b5c7e1937f007d03b6023918481cf262c2b985ad01ce03b42a9864081db1b4c1aa807081cf039c334825b0fe21cba073c7ab0ae607643168a5719de19a44c5807101da039c31684990c9a314c9c382d3067a27820ecc5730cd2096c959898b0f56154c2e88243048e4d8c0389491086e09b4134870b179207642d682d30c62326c14d8c4b070612c427641d9a56612142d69491210e45c41a182770ada1074263896909d641e4151844303b11fc62b9917e8f5715cc366c7ef00e119a636986cd0ae65224038466584da0c245618d2b27ae51d4334866516711e06a7089848eff1254069476791ee022a0b4c5490a8a41ba09ac16902691d9601f82bf1f71184e15c82b30c251d6e3d88f8a8ea3197c8ae474b863a4faa3a0c2490ebe46b239fc1e303da227a381d0eb14491bce00f87b08ddb16148e546cf9d4641c4785937f207101ae30a806a8d931b2401680251c451b264ac8eee8d4309a40fe451b8a362c946a3801b1bd11a362ab863123451a268fa945d0c35127e8ba849f030d19b668286eb148906e6247844503724a2a32bc4a1030d195670c8ee1201650ec7a9465393ee2c6a328c36b05ba08ca320c0cd0c9d0c8e13783228c3b011c03442a38126505415c82a31d7d09de4c289ad132e09dc4d145e59f5e19fc80545c188f20f6c95d8013171211b2037c3e123b6433c2ed84a080d301a40374433a7da10cc8a0458984ce08fc3af447f87d64b6c7ac43cb848e3ec21e1c4a12812061a17dc07318e200fa15bc1872932441c1e58fc2856b0adc15a806c830f0f0c6c48fb3030e170417d858900de00cc23f85e48b830f0c6c485c1077a0f6491645e59da60f0c6c48033006240dc15f803e8b830f0c0388d888b130f0c0268d8888ff3f047e89107030f0f0c6c4818707ca3f020c3c589078636242e08603030e00bc55941879c1e3f842a1838d1f663b4c23f8ad5250a40dc08587df1fc63dec88d81870b8d11fe23f83bd22bd17061e18d8908fe526a2c4c3c30b1236221e1c5e51fbe01641e180590b8248b22f2c61d1fc215dc02c8fd128de3b4c00f86f3173e383c3c8878d0fc6446c8ad92090bca3f0230ed1211fa2037c1218ed328763d2a305c01b0a720f3c4a345d38cae1a34320870f033e4a521e1cfd11b123b4c00f83c30482091c7d98f4b1fc2174c7f1883f0d6a1e3488d92608ba73b4c1e182471fc215141208f4b1f6600dc6c4801f082a3f7435c926110ba1e4c10382a7057e3dec650803e8787174c70783c3152e3f846c48ed30b8213da2e9c3d70ba517962058fca8ba717942e98e0e8bcb3f4430b8fe10bca3f2c6c4801b0c06037c4ff85451da517967e886171fc2362406f8603080e496c7ee45c18b8204cca3745c1877a36247e088f10b81174e23f890487870f0c7e845c188fe0f24a538fde878736242e08fc1078648b22e0c2691b12036476985c10e663f7ca37853f182a41fa2e0c3d705f50d362de8b7485f73f7c76980651b120ef406c853f182a1fbc793425f829e258a112c05329ae0bec1a6825f044a172c16c8988869b153c029812484bf15ac02991f511e603f40e881c104d209ac1a6824901562a02033c0671a85089614e805323ea097c328856b044a0bec2e5907c889b00b42264593805600a48d54565a556215a2a5c101059649ca25ec40b09790bce0778b670c6d041616e82db020a0bcc14d451d80520afc99e43f1a77e489439f40d381a602e21e0cf311b463bb4305902081a7034c03283e9082628ea069c54d0c2e02e403280d314750e3e1eb94c0869f4ffc485430fa01a0866359900883af1514536409b8f56075a01fce6f007e39ac10c85510136375c1eb89048433026c6eb803f1cd6105c7238e751cee14e4304809b1bae00fc735830f0aae01b420584150b2639b4739859b0d66170442a90b30432090472c838f1a6203ac47442199cea39dc29c8609007e39ac10c8e52861f00fc735809b1bae102c20a8593120908662b287b68137026c698803f0dd639aa04dc09b1cee391c10c8e6d007e39ac06f80990a3a1e443aa80a1080e15ba10cc09b1cee391c10c8e7501be006c01f8e6b0a8a2fbc4ff409b807e39ac10c8e750aa2037c30b8e4701360c3c2c68e530812010c73694eb23e232d2187c03f1cd608641eb8e748137086473a8e470c2e0f347388569061e01b42a4809a8433086473b86f31c8d0866723853f01371a0c1218e58807f00fc73b82191a62090c1238e590782375a01fc543007e34c41e191430fca1e4c1f88e46807f026c01f86090ba639d204dce47007e182473a860323fa0dac2a7949a807f026c72c803f0482375a04dce47005a152c01f8dd7048e39dc2ce8a150f86294c1b5809b1ce900fe1a78d31007e39641e0ce4700f6152c614403f869e34c406f83c3007e39d472390cd2226394c3f28e690ad61d5c0859285196a398c0368cf51cd90d3e01f8a711ce9061e14e854f0d4e48d204dc3bd14ed)) (q (ReplayFast.packedGroup 6 0x41427283ac820b15a420a808b020a072c0e8899f060e120c57881c71405041654082db020a0a1c44d84be88bf0ef4a6e856900d5116e1de8a4c88032b0c24f43c18266185c1de8425083e09c421a8569175a321c3a043bb865600fa1d9c495147507ae0f5848f27c5071e16581c6822f045c1dd4347882e15542098a8e82eb38ec6f782651bf505c67708d971e56402c00f80430e11044e23c83b2819f40c47998ae31b4900ee2f085d9017205d4067803b0812044c3688171191a3042089c0cf0aa6176401d92e70172104c0ba8c1906560ca416690eb0a22144c37881c1187e0c1a067c5d902ea044c0b880ce83731abc08a806c8343449c19441759316176437c85d9108a02e40d08175035a424455441758bb205d40898aa9090a275c2de855508121fac130845f113a247436e81ef0c6624320d0c0b90bb2044c2de89d703420f042de81130bb205d44eb85e101722aa420b84130aaa06e454783471242227438887f48373068408988bd139617644eb871d061206e20d0c0b91552105c20484130bb2044c21386dd080217640ba81a113ae0eec2c08e331e0641946df904d2152065422d440193ae16f44e188bb12ee17842f489c710f213241398b3b0ed627021e0c9c3117626ec38e87f4875b0e1c0fe4341a89a50da0d0c61702262a5a0bac0b902e905f605e807282eb044c2ec80f882270c242de80d904e2090c058811304da057c37c803b0812104c2f08c01253205d431f8591034205f449d83410942045a1a0c9ad138e245c59d86c282fb090c13685e102ea0eb40be41a18b2206820bac26d02be09c401d84130df2300494c85e10812044c1218175095a0d021a3c7eb04c10d06136815f01b230040d0c655096a24ec14e8341110a0b2c2fb840082eb02c4136811302be09c401d84130df2300494c85e1081216c412185bd0b2209b452f815f180209c43f5817509861a2c37d80cb068e29644a981a10126279c68e920b079e2cea0bacc0104e203644eb83c102ea12d41a3893b111a25020bac1751eae3b9c96d8e1e87832cec22189dc868f29644a983590341044e26280b104da057c13886f904d200ec2d8824301b244c48ff91d50ba210242c8832b0652072c0e880c914761bbc14e9299068e130c265893b1a1e195413a82cd059650346ea8093078213740ff87890f22202c3aa81c50226386a26ec591146223fc77444cb816209b4138803b0446433c8488cf8898b09c4422406b8c3201aa233c9bd00c222fa20ec9bb117611044e243bb9b2e402c1e891ae845f48ec3d08c3f045e43aa1d2cef122850dd60f494d113dd08ae0f184cb13e907769df8b9f20d5069689a874304a5011e023926882f7153c54892ac817302e4058c2430b7a0ef403284ad03ba17842e885df016a09b40bd8c010fde241c11583750162295c1bf863109ba0e9424283d5077607cc0d585dd03490eee13880d90cd624ec32a871313aa290c21e83ba81630ea4136849b01610dd625681dd00ca09b43f785df0ba202d40bd8907077a03640698d2b07aa0502115c22b0a620dd425681dd00ca09b43f785df0ba202d40bd8907045614c46008243068209a42f082710162126c3978d2b07aa019460083bd04e247dc1d1893b083a06ac233422b80ca295c05a8c0104860d040ee85df0ba205ec3f78907095a09a413685e101b208ac0be8acc845745c43ec85f9119e26044b88e091e863b24115847e88cf1abc2d143cb8736119c552437580ca1dfc0fc83ca83bb0dd40ee84ad07aa0e9613680b083bb01941388375061209b420b896d07aa1fbc083832911b6503c1d281dc895b09c478b43b5a8e2061a1d9c3b3076a14c45d1409d83020272058c7ef016111d62b5827304ae1d0215ac10124e50a2e15a828a880709c41368403098e4daca3589688807131c221843d07761c741368a5f28e2141442087d704da246c4d884a708ea19944d243bb898e13b41dd89bd074627221ddc71d04da297ca3885051072210440c87d708060fe41dd4403939e22bc48c43bb816a09b40ec8c83095a1c0437d8c0112da13148cc817f060e24ec8ee888e873b21f43d18252847b0ab46b640b1814e082c1948065016a1f9c1cd8399016251c495781f9251a0ea40548c410dde119c11e864b12763402058c06507d202c4600896d129a06ac01c864f217e1c1483e8988841734ac1948186814f02d40328269014e45340bd928f1f62070c13688db07d20e6422e820a814f02d40bd806504da236c053832b07d20e6c1cc828704160e9c4f6420b80ca02d4136817b07d20e6c053832b04164a340fc86f1253a3102105c26d014e0c2413881dda8e2234a053c06507d21fbc0ee839d041609a40c5826d0162029c1238241081647ec97b86f10aae4a34a328a72873b25b418283991a35082e0328037073a25b448341dd80ca09a40c583e90a5e14ac299840303ba002c01b83bb128216e410544038a5e100a0eec52f00ca1fbc134818b04da09c406c83bd23f6425437882ff251a51c40c38ac3245651ac14e8287002e0e9c05a8fb103ba272421e903b161d0fb617283ec84bb0b2c080825d0ae10c3e187900e8a7b418c77f82c1200d121e243927b1a72284229dd06f20a23c1c0eb8e3689d717d461a43d39e3e3edc6bf8fb90c163eba09dc06102761d841e943fd8be60ff217bc1c105ed) (q (ReplayFast.packedGroup 6 0x3bbc03f8f5d013640cc7f983c1206a0b0435a915902aa1e243ca85490aee275c2c883bd02f6014c13382571e66010c10782df062a0ca47de4053878240d47f986b51dde007c2a4897d00a63ccc02181b70a422a520bdc5e902f6218489a825122c230520aac6030b75026e03f82431eb901fe7f9807f2066026c1238e2281373bbc04d903509aa1e2485c81550436408c3c88755004a01fc0c4903282ab05544eb807f20663bbc04d903509aa1e443aa8025031201fc819803b06623bbc04d903509aa1e2485c8fbd18fa408c43385e90991055604d807f206600ec30b82a4813701fc8198eef0136388c0aa803b1f7a0acc1e090310b421e2485c8b6920461b243c8875503131034941902e82ab026c711807b1dde01fc819803b1f7a0acc1e090310b421e443aa832d065e3e2c67b84c2813701fc12390328107188c9a688fd242d01fe03f8da5069a020c05e843480ff3fcc7778155003e15141128fbd04061e2485c81890b3a08c42f4823500ea00143c787c70f5a1e5404181bb1c4631f4159851f00fe3e2c080809b1f7a3bbc159801f0a8a080c3c787c70f121e5401a829520620f0481a824f04f90a5649f88271e6509f635a8363030641da04dcfbd1dde0acc00f854504061e3c3e382df211240d435a831306bd01fe159823500fe001c002823114aa09f415082e30c4e026c12a424f9f7a3bbc159801f0a8a080c3c787c710e240d435a836303060a52112ceef003e020c2ce85451fe6089414e82cb05a2081c7c5903511fa1e22112c0830376388c7f980bd006a3bbc00f81550b3a15141129035078240c45cf878921721e54118824b24763ccc5ab82df21123e2c3d8909d2055089604181bb1c463fcc05e80351dde007c2ce883f05821e2447e90a71f1506ee777801f02aa4b1485c8789173e40c41e09035107e3fca0c4d2871ddd020e2558083044a3ef2041ce8d031240c42558da51dde2e7c0aa859d0f1242e411a8005029e08c41258083258a1e3488d83090a8a31f47f99155037615f419f923b114e170c799824f0ba506ee3a281430375062618481550b3a3bbc2a28577078240d416288570f121e3c3c690b90f8e446c1188ff30d6a539c1d0835f0bd206245eb44ab9d1a055477780290a8a3fcc15f82070f1242e49628e23053300bc0268068852b3fcc01a90351dde0a649ff902f105640aa0aaceef02aa40d414a8fbd05762edc3c6911b0b3a45547f94299834600d4a324295899613147118ae91d1a055481a84cb065a0a6481592e105be3bbc0aa903510ae1e3488d859d09960cb414c902b112e3fcca73871706621e243d692e109763ccc25b8da50f2a31f414a92710ac619641e242999dde215c3c78871222e3fca14aceef02aa40d442b87890f5a1e54265832d09763ccc2b08b5709f2369481584b7112d0556265832d1dde15141e08cf70c6240c4746802902aa3ef416684ab05320a54799800f00260b7c10187890f2a2d5c0348da482ab3bbc265832d19ee3a341e0903102aa1e3488d8ff309ba0d4c93044dd89960cb467b8e8d1dde0ae418484c51c4615149d684dd183a40aa26ecb810449132e7c5832f1fe5132633886770cf60f12262c22917f505160a281431f7a057c6d244c3901a3a3225fc8b900c226b225dc2df05e20ac47c544b9a8d612b6915844310d5123e28885130de24f32089c3d5022511d61ea89bc88bf155405c87ea87df128c1f7443580622cac0344405880a275a0dcc073037110164b888b30dd226321f6d2e70c9618ac24143c18dc629dc035843507be23c20d2c0c10e6e25840d287cc85fb3f247068fd707ea3b3a035c3c100de0bf453b858500d614cc6ed43c180de0bf48a5854f09fe0cac19482cd07da070453342fd8aee0c241e084050dc609bc52f863f05f910d61eb8a76882315148bc440580de1044202893488230d2c20885690e0d1046037864f080b1a6ca3843c18bae0d2e2a790cf126a01ac2c541e383da078c45643038b26392a037c06f07b6049c2a791db0b220d2c3a3843504de117a17ec7af136108966d2814d1d1905ee2f487170c2102de09980b70a9e0ef405c8d8f0ad20f5c6c0817b083e35fc69080c50fbe009c2a188e11ab6465c3188d6b0216350a0e3c6e51ad505ee0bd840f038d05ee123841b11e205ea0e3c411038e363a10bc103042d071e6c085431b16350c4fe87df223635fc35c886f0482356a05bc54f0695023e6c78c151e51014e05b805305fa023a05bc0530a9a15440e380b70176175ca3240b784922ac420f408f80a615ac027854d0db6071c2eb85cb16ca0b6c05b84df0c7207f40ed8763011e0924056840480a70c0c29681c70a9a502c54c80530ad6013c2eb8225053212ec00991f50c721a82112c54d153208943d043038a9a14b40e3940b15320cac029c56b0bae099c25c91f523021e9c0098053070e498a17ec267063e460205bc5cb016d08961128302816f15ac0278269016e47d20e3cbad0a9a2b642b5852d038e1a6417e824122fa0d0c08490830176209a17ec7ef08e9071e34c855c820b163c08283bd038e1854a6e826f078201ac17e845f8a9e5374391832b06520b3428a84a087830ef408286390941071e1e08105077a29343b341058c2a117c22d83c10c2e0ef454c86170e461b6c20a808b171209c439d870b0d2e175c13783290656) (ReplayFast.packedGroup 6 0x36e02b8226808306a400d8111032e14e420a80190c7e101c20981d700920ef40c28ec101b6063406e8040831b01f42cd85c505d6214c1ad83530f5a430407d94ed1dfa128c93240db80fa006c5c1874d0e9e430439c94ed00c6128c0219265125a3ac2020cec100fa006c06d92ef0e9a430402094ed094612a49328efc81b73b0435886ad0072060c1ad835301b61fcc3d980fb27fe3bf207dc0fb0505036e3028bcb00fa166c29c94ed07e6128c21592650ff23bf4122855f0319010606d8bcb00fa006c86094ed07e6128c21592650ffa3bf417080412671061603e859b003614e42bb84c703ba29b43e089b30f120d6c1a98359030a43041fa94ed07e6452c2158a050fee0b4441091390f623e5c0a98f7883af38647708fff277e29b42cd807d0f121f044d990c10e2203743be94ec8033104c0cb85770352105429c8019080e075a00cc03903064ffca1888d50d6a0d4c783905b0de600620ebc53b0d6a38647ff81d71dc106a620981a9019e019453141b78072040c3178cc327fd06a62038049082a065c29c83d91b2e35c46938db11a9600941538a6d07ea0d4c26c87b124ca36e20cbc413036e065c1eb81a9201506de1eb906a83531ad48364197880e012420a86a70696402c8268e331f363c0c2a28025054e29b41fa835309b21ec4932905682ef00f4041c3d5008d014e168864e808f00f401c87b500a6424c3f594b30a6e14ac29682f302ee020c1078415080e065c8378e351e0a41ac827820100fa29b43c483eb03060d4c85c87950f5a036410d80471ee237040f081a91f3a05fc5688216835300e42a582250569065e10786b51e0e38dc828853b004a0fd40c1835309b2465482d87b128620062041c03d02ee014c3da803905e61fac29b8529032e10542038083035237b477c8b29084e12842738974835300f402987b500720bcc0bb8197296610540418407052206da041c7b5007252cc20a8407036e1fac2958537212638d4782906b209e0804536807d0f12060c1f587950f5a03640238dc101063dc40f0832d0352424c82c8dc715a23f5c2a58f9c8107424c2d380831f3a152c6e38fd683c3424c83581e10496095c5718f3e83c31da411f419782ee014c3da803905e61fac29594b32126065c21081e1042241bc8338f0520d613540ca80250f121e3c47287c7000a001c03d83631ee20cb498d82e904ae3cfa108c053007252cc0cb87b50db605dc17982111e0e3c043df8231065a0d8c3e387c910b221d437a423180a61ed401c82f302ee52cc36d81970422424c78184210492321c4f242118f6a00e4a5981e1277e1e3c43885bb0c06424c3da81a913ca08420f0ce371bda0a4471a4197832e078210bd19520b1078601c94b320ce42f43da906f02ee0bcc3f5853704021e3c438882b042e41620cbc40b00721ed417987eb0a6e065c783840b1df2435c42c8871042e515477e4197976e1e3488d92610b92166c1208f6282ef014c3da803905e652cc8498ee1201a05dc0cb86db201640342dd860313c9065e20a84071c3216bc7ff417780a63b843da803905e61bac6cb90932016525c3c6911b0f221d543c490c1003e52cc806900f18aa1fac296853702221acc8048415080e118470c8fff09b2075c5c1807d29da44bc8ca81e102ee12a4310819716961ddc2af833c844b38d48278a391e0906de8378e3720a216bc78340538f6a014c0db4211a0da4194415905680a700ec3da805314de502446a90631dfe0a44830420f999e13d2029c039297e452c02987b511aa083c27385db15f1083e8a5803b0db6144c55681bf03820ca419583451275014e02981bb007606f640282488377102c64640538f6a014a0dbca6f0b5506263578fd880a7014c2d5417b8d520f120aac5391e09033e6e091c51b2d027e0c78ee081370bd4194407f801a52fa029c551234d00f604d903300a640c403f8f5d1dde09047f98e23277e1e243c887950eaa027c1258257019e3ccc2b08211000a00f42618145806201a204fc09b20663bbc03f8f5d0482388c9df878f0f8e1e443aa8ff318fa107c98d832d013e1ac40aa8e8d136a0afc40680a106ba01dc03c837903da05140de830b0faa1d640c4838482ab01fc7ae8ff3013640cc04f86b5206a1a9c120841f26360cb421286c900a6211c7778acf20561ec40bd8f8a813f01fc7ae82410136107c98d832d084a027c0db8183136a3a345fc807f1eba090404d841f263640cc7778e23277e1094196809f01b21e3c3e38ff302aa52741af409f813640cc777807f1eba090471193bf0f1a446c2e387910eaa1b24029903112d6027c00281bb00fe3d7412089b51d1a060c3648ff300a6211c7778031041e40d456786010eb640aa107c09b20663bbc03f8f5d0482388c9df878f0f8e3fcc0299031058219ec1af8fbd06f2057a0ddc09b20663bbc03f8f5d0482388c9df87910e92014c8188da50b0253aa0dbc0d9013640cc777807f1eba090471193bf0f1e1f1c7f98155293a0d820c4c14d01c905ee167864e819f014c03f80cf1eb905567778053206205546d2807f1eba09bc5cf87890f2a2014799808b140e2d5a0aac07f1eba09043648eef00a640c43b9878b2166180c711809b04e240cc42387c10a422dbc2c140cf8496095c067405394e215a477783c1206a369404d90331fe61ad416081550b16))))) (q (q (q (ReplayFast.packedGroup 6 0x11404881da835327544e4843f117d032e2f080ca8333107421c880e819702e4204803b2122032c0cc88e70ba2194431884ef18a6084a0ccc0b90aaa42440658c09017242440d48555017242440659235017215548d49091082600ec1b5819883c7126c1da40cb8bb2104c06580b9082e00ec10b82d903c206b40f182330435078e29180b9082e06b4065803b042e0b640f0821b03331d7420b81ad081200ec2de93850dba08440cc88d7119a227c45288c90e7e34742f48692833306b42de84471456282449881e318421c541ac8d1d144e037c0cc4211835a24a4259856f1a3a053404940cb8172105c204803b042e0b640f085550486018c1128a1b0dba032c2fd826d08261bec3808063035a0d0c2608d1515864f141084225882600ec1368243082e085c16c81ad14d22b0c1a4421b84c2243a10cc901151610ec551421780760b4c37e42118cda09da0f0c03b08be0756151829f007e0afc1548ebc834f0b64145898482ff4af45c2412b825604b439e40eb80de3c1a042c6b50821018e13880630b2203ac01e8085016a03640bf83c9286e00f431e8dec82ff03ac7818b45007903ae04280b500c6036407581a708260e340238f031c660164477817f0f221d545c184072099069e07580b5010a03640d381d5173e1e443aa8413080e38d465a904e83ab104c78241a78a7203ac031838d008e02d406c81a71c9a377465b84071d25069e29c8085016a09c44eb80d9034e37b43f78df90b0230520d3c0eb00c6069c4de853901d6021402c8271071a275c031804711de03642bd83d11dfe1fbc758840700863be4873859b00fa2e0c213874d022643043c387311dfa115ca7641a78a7203644b58cb7031e282a075c063016a0e340d38047007607540428059016a018c07541d583aa41aa0d3c063071a011c04281a71faa07760a68e9c834f021405a805900c60e34075c047034e09c413088fe810b02d40758063008e03640428d371a4e07746a5896b031e365a0eec0eb04e2021401e8a8d1b7d02160758063007a00cca598a2301d600f4031804701b2077471a8f0520d63a7c4b5853f032232dc042906683bb288c075803d01b2077420381e11c663c0c4ca904c83c303ac01e8063008e00cc0f0826d154e084476741e181d600f40318047006607841368aa71c1a0846561920d05b907860758063008e00f429c81dd080e036465b896b1d26063c7ff41dd944603ac031804701b207540ee8e3103c23c020eec06301d6011c01e803301b207746f68e4d04da2a9c7678ac3053a17fc9068f0683bb018c07580471446075406c81dd1bba0786130896a83bb018c07580471446075413889d700c6011c19b87730f221d5406c889104da2a9c706858110d5075606c8e331e0641946648e9c832f3a7c82c82bd20cd03ae0cb85ad01d6288c06c881b168a37b47818e4d031e02843ab87e509f5065e0cb83c11b7e352c13894370b02275a0cbcd4b1b86065c1608d96832f24e46a5411d807a3c147708f0721760752031c0b500c5036e91d8f3e80c7019405883bd01b209a406d811d00c63a7c69b8545182a027e91d8e5680c7047404f806501b623bc13480b1077a09c406c8a8d07aa48ec0cb817f0f221d240318043029e3cea0cbc065013e047406d88ef016203646e08d27277e1e443aa8b83112236c42038dbc82ff080c0ee8cde823b027c06d8e4d00ca352c0a783d51dfd027e03280db11de02c41de80d9007a065c1c987e50eae04746f68e4d013e028208ec11d0079036e05880db032e00f4134923b00ca0ef406c94371a964dbc75840db80ca09a44b68c0101620924020822901b6155c58f817f03560b44595876903c2223441941e1853a0194134826d12da02c498d823f1276108429785db04460bf417f8d2a82ff155c039924302c2264c11f40db871a006401c826d01b605fc4c884b5115607cc0808c4082ff0e3406d8019007209b44b68c01035624eca18896d180206ac490827113ae09a44be85e904da26e438f81e905aa05fc18489df070a1f543e6883d226a08ac12989e3017e44c20ebc15f28f106de0398913007d06a601d82dc832f23ec1e08adc831b50fc0c3418587b612543d240db807a011c05c80da8273519403940db92ba176c1ea86db080e51c4717904920c214f41fa8efe8083010406d805307aa0f5c46a40418082036e1eb85e501b5010602080db87aa401a020c3d7090a00e446a82d10d3621dc919813905dd0066023803d07aa00643538047007a02e4020817701b61ae482e864f05a2327433f83d720c9036e8049007017201040bb86a70c9e0b4406d8c9c82ef083c10c900e81bb040c530846c80834034107804105a20372020c041041d0376806820f0d4e3274020906720c2036e16784f30cd6452c2478d2a80831a9c3274019808e00f40bb801908260104042c407209d01060cb84131e0a14fc830900d082a38d4012867920de01247ce8a6d06a61ec40db9058803300f40238177032e044429c81a9082a006431f8049080e075c0208e2b1bda381400f8b9f054e1e2485c87ad010a37fc0db8e2d0c520a045a582df0ab6158406d8df8808304440cb8539035215dc20a80190c7e101c20981d700920ef40208ef91f2607741538a9b0f121e2c7b187ad216606dc823862905020b7c06e8c270b0503762ad85611e72) (ReplayFast.packedGroup 6 0x180c7828c95018a036ea3e87e8818b01d41208075006a180c2ec8f051dc2329442d87e3013e3ae42ce8ab301b501d60298027014603142ec84c7013e0f04077860300ea3c1c2dd906e8147009400d8d4a80eb03142ec84c7013e0f040778603014601d43ab875510ba1e441cf81ff1e09028e02985d90c0606543df8cc5201901d606285d9049209ac02992ef014601d4089832d027a3b8435180ea827b031404f83c10bb2180c0b482070f1e16ec3e383632019044e2ec8603190e08fc77c904f0b2a1042075c0530bb2180c3c7885909aa448c78240c58bb2092404f83c1018a18da06dc5d91e0a150c1c6809f0c06352c0109143076203ac778409f8bb2007404f8f030492402c06d829d057e0a9c74e8acb1f35036e00e809f0bb241ac7b7859d1e06180c949409f8bb200748358f030c0609040138b451b7e036c1de809f035e3f5400c81dc81b71764135801d20d63c0c2a28241168a014c01282030f1a446c06d904d26360cb43c787c7007a402c0238e9d057e063c1b186b9080e4192077c20f061d036e2ec801d20d6180c897401d84d6036c00e8603027a2d140778019035d03be06d813d00a62d142ec8155022649643c590b30f1a446c3c88755007a009c00e86030f8203bc89281770a42358c2c184071eda0184448413d8226036c00e86030426084409e8e5f250e34da09ec211017a15dc137811301b60074301820501b600742bb85d90c0600f4023801921fe0104490813d0b7508161c68204842715dc08980db003a180c1088213040a00f2109c5d902aa036c01482030f1a446c08985d901b600740aa8603081605da108c6eb01b609c401e9437005e08e2102cb190f1a446ca1b92471ec105de89792471ec5044e12080db003a17640aa860300a649643c6878b223642cc85b811301b62d141de80470aee09bc2ec80db00a62d140aa801d24b21e3488d803d2942180c20387c10b8e476413081ad0b2e1c3c0bb9381121a24542ab81a506121902089c0db168a0ef402386030bb2055400e805324b21e3488d912f0f221d540138e931b623ffc0c7811281b7036c02980271a96006c00e8603040a15dc77080db00a60844726818f0bb2009c6a5801b003a0554a508603007a0bac77c840716f232548ec892084231764135801d02aa180c108804700320ef42e3885521661edc91d8eb08423036c02980271a96006c00e8603040b0f243e185211835076e19a885281b715dc2ec80db03b600f487f83bd03b6011c726803d1dc2105405e8f01192a4c0a0edc3bd0aee0e3465f8cfc81b700741208eb90bb20554301912510aa42cc2ec81550c061edc2c78eb0803b176478285d9040a076c2ec801d1fae036c5a28211007908162ec801d1fae036c5a2803d040a3704108d2b30cf641ba102c5d9003a3f5c5a283bd008e053474f401d81b62d1401e85d90ca6370400f8205077a011c00e87730f221d5402984fd02270184050401d8bb22d1410283bd008e3a7c06d803d0ca63704089801d1e7d08162ec80db168a00f432981db9b82007c29f85d90c061dcc3c590b30f6e163c79f40db8a7e1764301906103b6014c1358027004a37041e8877301b61e2a0edcb450bb2418401e81c5882a4a7ca384113877a0f245c7803d20b210543339067057a41ba00ec5d90aee00741de83c9007a1054333906720de0af482c811308f2125a00ec5d9003a180c13282bf2019027e3018027168a06bc029826b0032027c38793bf0f121e541848dbf24761f0479e85210b32165c938814f00a106be0298fdb277d027e02993bf0f1642cc2a2826b0c063a743db809e81b72b5c06d402784e22dbc01340ef8bb2180c74f91251cbd03164fc823701dd009e062802707ca05b6a1b803c818b009c1f2803d0bb20f0430180531e0a3c1c06287df2236448c77041558a7e0552013c45b00a61764301816d004e1b84a1b8f050f861484671416d8dd600f20a8c5d9049102168d980850f1e1494445409580c601c2048c0310c39014e0298ded0122383418d8938812337b4029838d0122025403593a3286d02560488d271bda014c1c68e37012a0ef49d180610b221ccc08288c70c8624e204ace371bda014c9428e18812337b455383bd286e014e71180911c5e014c6ee8151029e38340ed8d2680a702447178e23008e006401c80b91c3238d40b68557163e38146f68545054e08043c6911b0b9221bc2cd8dff1c5602541e08e330cfe38341688053124a06bc238416d9c6e05b470680910cfa38ba0b6c0191c46011c05c8e350a8238646f682c104021e3c3c68871223651547168877059638145578e31080e2e3471540919c46020c6f68e231bba05b42ab80f1001e288471680f5038a38345d08e05055a02420e2cddd02da388c959814d1a4d05b66f68e371c460714716816d21260f845a78ddc82db38cc0b68e36838b38dc1028e3302db07140b642059c460f84a5f800b257507161de80471bba215c3c4880b038a28b4716416d9c6e19e471784751c45024671180911a4e4acc717815104210246048814f1c5d024671188b50222155c0378e330a7e08140a68ba90f1238344058ba11c0a0244251816d1c5a4b9c26f82608123388c2ab806f1c6605347068ba11c0a22d41028789101603c40078ae11c5a4adc2398090842338340edc9f718d502461ea849c808b)) (q (ReplayFast.packedGroup 6 0x46c48fb4069804e09a4600888d0a6625b40d5823f001a0054a09863128c9019603180271c163604790860b1f85013601390e31f8a009c06c8d8f26de3ca2018c3d31c11009e375806513ee01fc138804d00d200c401340d180c609c425c407f81a201948bf807f13ee1fbc85740d180ca09c44eb89bd0b0227dc51180d11f862d1476b40db8b6a34aa03fc06504d245fc06889f701b6062c0328a231a5601fa06dc06522fe4bcc06d8107219d036e4fb806300ca09c424f807528d5034603292be819f4c048aa40cb963a2d5a062c6eb1a8a031477280cf1dd600ec2ec8ec91dc20f3406580b101a1033e06d80cf0f6a03cc04940cf81b6031477286eb1a8a033c03e85510fd6039a067c577019d03ce0628ee50dd6053c6a240db87ae01f406d8de70dd6351477080f3003614e44f984071dbd03ce06d8de707ae01f41de80c51dca1bac6a28ee71dc22e74304860b0a063abc22988090eae455c4028eb481bb16f431f86b30db6259a06dc3d700fa3b8430485bd082a0e6406d89d708163b7c0628ee51dc23b9c28186eb006e3514a50929f01ce037477184bd1571037631780dc81cf053c04940db818a3b947708ee70a060f5c03e86090b7a3bb436d86b313ae4a7c56040cf9dda01f406286791dc903161ea80c51bce033c47b807c819f03146f384151dce199c77684171dd61acc4ae8ee10dd635141e78a8a818b1bac6a28ee1019e3bac2ec85550196031405887ea819f3b84099807d01321bac6a285bd0c1606f475740c5812600ec0a68ec880fb01f437580da80fb01f4079900b018a407c06580e6818b367c07380c508163ba42a281131b3e007c10187892182039c07989d7018a3cb48059003022e110498880ce822f3ba400f82030f1243048058c15048210e49888f58818b3ba42a285bd003e402c71080df018a4efc5f190028227039c2de80f32016044c1de81bb191a275c71084470189044e0738ee90a8a03cc6cf801f2016275c08b82411eb21674101878921724304089874508824c442059002822f3ba480584f71c41044e2ba89b681e703cc073cffb289a039a079c5d9203e367c77480f31c4209047ac859d0c062d0a079cee90bb2407c2a286031b3e007c80580df13fe400c062c0991dd2407c2a280c52702101c93e40eb8bb2032a03ec0db00fa388420b807d1c42407c774854501b61bac6cf801f01b2080c3c6911b01d630543f78f2c81d7036c01b83bd082a4834205901b20424cfc801407d81b6036404c8ee900fa407c2a280c5196e4e040499003080e279a073d4371dd1036e7fd8b451dd10346136886a819f09047ac407d80761bac7748d9f00363edc2049003201601f406f82431eb211fc2d38cdd05720aec0f0832d012633dc81040c59dd2407c2a28e21201603147ac868314ea367c3758ffa818b407c710900b1dd24efc3c887e30a8a201479680c5019e3fec48194371b3e0ef44fb8986819f0c2480593bf0f221d542a280250222319c3758d9f01be2e6c240804309ee21440b280770b9a0ef408b81df01a2152c1e390211f0a04bc44940c5a0163884774901f277e1e443aa80c50dd600e46cf8b9b09ee060c1de87b502710316710900b1dd24efc3c887e30a8a3fec48194371b3e33bc525404b809609c408c8bf70c9e208a025c0c504e21764025826b17021a0416991f914fa09242978285047d03161388681018a01348da40c585ba0f04062809f060a0ffc93640c5818a2dfc105802d28e103161ee8a4c813f17645e2409b8bb2226204ac5d912a900b6526802d26a21ca42ec861b0bde09c4340802d012a0134034802f180d02561ec8a4c805b1ca42ec83df1131009e3668591004e01c4136802d247a01fe15b89bc80eb50242568186805b275c242849d270e1c5c13a89bd0b0204844cd402785ae009c14592d120863f0c7798e8f1e6e3e3c01480f31351009e16b809500b20a2c96881a7077e0c044eb897f0886111c4c688b323fe09b452e89910416039c4c18fed1fd61ad410e401d804e027c2ec8075018a0074135826f0c2a1864016838f05b6287c124809b0f8a0cec2db921d0dda01fa016c26f04d600741848075018a009c4fc809f0bb20f9401682710c0622cc4b88983110e263431c877b132212d406787151dc240340d285eb1685007603a809f01b60f8424280c5071a009c00e827104d627e416e88b3130a25c4060813a81b7027c1f28027086501d601e8b450bb23c1404f83c1007a009c3018f071dc21ad406d4027813e176430180eb00a6009c1e080a300ea00f45a28f051dc23c1c35a87e881d7044c03a85d9013e03ac0379147007a00d409e885d10b21e4c4388b191dc23c1c35a82f328aa170477e413d8bb2180c42585c701de103c5d541138bb201d401e8b451e0903ae03a803d006a027c2ec80eb1e0a50dc5598c8481d701d401e854301d6068c20780350c06044c425885b10ba1f8c3c98b19086a00f41d28d4a8227027c77c904905da2acc6d840eb80ea00f401a802d013e3c0482e82ed156636f203ac09f071a0f5c023402d805a00f403a838f013d00b6016809f078203ac03a8035017a04e2075c4c7013e1764301806b102603bc5a28f051a9600843f440c58782027a016c0eb018a00b42ec860301263a7c35c87e881d7031404f811112720afc4fc861300d63eba062c4c70bb2) (q (ReplayFast.packedGroup 6 0x301a046c1f9004e09c40c380b50b220b949579479016202a41e58c0680e3009ca3c89c88083009c03840059a8a00145a28d92800b00146cb8551008202346d0803b0bb203ac0538d7f001a25b42c68cd114b9023600283c11b4601046918d970a8a0094051809310ae0b143c88be3011a2832051caab000901061c78005819a00146cb8041018609ac12082431b42348c012807d0c1214fc05187890f1a2f8c3d6911b1b2a03242e3931b080e1a9c1968d9d019633146d140059afe01f46cb80410186090c6d086090a7e275ca5082411a46028c012800517c619ec6ca84071b4647642ab87b50c81033603e8d970082090c6d0860913ad010602080c38682364a020cd5d00fa365c0208da101d6036420b943b1a4501066ae8d970b3a030c03e853f0c12171442e8793014606c401b809301e20102061c07d1aba16746cb86091b46030c949404584ae0be4139831f070e0e2410f9477008900161de83f10009032e37585570da24b9c6b680fb1b31032637580c31b4610dc368823d0125030e14e86eb058a0abc04982b51ad9001605383bd004a02643758da101be028c9de8791000a4b52053c0b101d5028e29f8b9f24b2348a020c04105a205f2020c07d082e01047dc867f202d01063da804100fa031420580a70146030c0a99000818701f420587b5018a01040538aa10145029e3048d7f153a3eb2051c67f1b350236691819119b100be017826f011900be1e0802e811b00bc08285d9164e026404684c702322eb404b402f805e176487f402f814600bc39185d91132023413884e5003a242453c8333048209bc2ec940b04e2298c17b815f17d21aec0ea40a384d6242453d88d0812f245c4d6822d1345023e484832a811b02342ec86da811b17641e088f480ff106c046842480eb09ac9444069885e2a1a02ec03b0bbe17442ba87a1045e4da49484053801a00ec05c824300d217644eb807504e60e2c0478053116217a403f40538076023c1c5805300ba25ec06085d9051a275a02ec5d913ae07bc04b85e900b9025e2ec89d70b7a12348e9408f80760e2c05c85d913ae16f44bb88bb138617a40f7940923a501fe2ec89d70b7a230c38e860f10d220f428440758bb2003405c824300d2275c2de826701aa01d403f808f117222f446185e703e248f42d9408f8496176402989d700bb16040518f031ede36fc79e807b00ba0b1a03fc0b90bb2275c2de807e80eb035405c85d913ae16f403a807f935a26ec45d81ed0bce21ac2d94075849605c406a80b9007601d403f80db21c501fe06a80b90bb2275c01d838d0bb6011c20981ad04c224ec48a891916821c7c0618311122101d603a85db068e24ba03ac03b21c616d446c40698bb2275c01d80f9071609cc06a8198809b101c6c1400d8fde0034026806900760924013826904da25b460081ab00c609c41948345263601d44eb80f30076018c01380d900fa18242bf85811b423bac60a8f2e80eb09a4124931b04e2162c2a888a280d300ec124802704d209b44b68c0100d207e4138832905ca0d142cf406984e2275c01d802712da30040d58075251a041c19486f1068a0c1c034893b059627340738da080eb009c89880c903ae0eda034c27113ae018c304807d23fe24ea026c00d00760924034802704d209b44b685290a5e15a402681f90342167a026c04d00760924013826904da25b4031827113ae01d4a1a93f7014e0ca203ac52f0a5225040d0931a809b14bc294803b04920c24013826904da25b40d084850a5209c498d894111a500360068569001a14bc013826904da25b402682490fde01d40fc859f231a009c4b68c01035614a4297890700fe51e46ab839b219e519203fc02728f209c44eb806300fe41ec8ff8945087224644e78359135d01d601385290a5e25b4483826d011e09c44eb8063094201d2047c3a928e2126c105404d8fde02c4006852f0a5209b4013896d180206ac03189070bc201fc02687eb019901fe13889d700c6009c8d8843908862664a3c910c809b43844a291f6801b01a452b8069004e09a44b68c01035600349268535009a08841118b2b170d0136136802712da096c29b802712da30040d58271053a275c03f804d0aae019634e82dc809b018c013804d21c201948fe809680ff14dc031802704e203642a88591077a1bfc4b1807f09ee023a03fcead09123b2a006c249004e09a4136896d180206ac98d807f0a56167c846823f03f20044111800d02260c1438090cb019500360138269049214ac11f800d12da30040d583c128c901fe013826904924c6c034826d12da30040d582710b162504089807f009e44c4065c06304e22f9a03fc2df04e2162c013896d180206ac03180d9060a275c03f8117127601f42c086091b423bac797801f0195045e13889d700c6272421e91ff245501fe13889d700c641ec49d91ff00fe48c2089c06304e234ac4eb907b127647fc079c42100ff100c4d34069804e09a4136896d180206ac13885310a5a2234034807f0f320884695858b039a09c44eb80f30bc224ea079c02701b201f46bf8ec91e3e34140e9407f804e300444685330a6209a4136896d00fd01a60138c01111a14cc298826904da25b4034807f8076092411f8011044633a2034c02718022234298826904da25b40d582710f3201a412480b10bc2104ca29893b289a) (ReplayFast.packedGroup 6 0x19e572806681730c740ad4081891a134a029c0150941003e2f08053001d0176224836d01c5014e05c805d00821764123859100a5003e05c800f010200ec561864f03110206069800f8102128400740d38c9e034c64985d901ce03ac01d804121c1039e3a5844701cd034e50780eb007621ac2d1408789ce01ca040c03b0715003e05c8c930172003c04085d9010e452c40192d10315021e04085d901a9003e01d86fd001e41f2040c0b9008202e437e80d3064a00ec00785d904ce090c123851b20fa340496880f7040e1e443f180810bc2021a040c7a9010243e48b881871f8643d46c640d38dfa044a007c00f020600ec05c940914ba061a007c103001e0a5c31a852d0a620a4c87b803b01a6452c121837f0392120c084400f8172003ca5980b9008204040e780ae8203040401d80b90082040c186818704be00fa081c0b90206452c01d810d0236452c01d81250b6a2b9c50090eb0cc20a3c23741258076042208dd14b00761444086c4d9281a43ac084cac30319040e081810d0211044e01d80eb0b5504362ef85d1007608ba084c03b0bb24e1c8ba849f13ae10042e792e30b02099c0c541038aa6178491a40fd88922e2ca6240bb911a493429a40ab805e1262051c51d201d02561b780c105c1022ea38801d002a09bc037c66b02260c644ea404b87be042200ac5d9074e01bc04594fd21f60054025858f28e2061c1058ac3026e0e6c1fe404b811600541d388f100961e0c2ec94fd0be629e4872401580de022c2ec90fb02be0fa418494fd074600541d3801d077a0cac194829d002e37542ec860328e2163c0ba809501be35346e483f11b95025605183750199005e2ec8bc50be6183401b8017212a0a1c2c78306811700541d3808b00d609bc19583290176025416d828701550256045806b026601bc1378329074603f405d810328e2161c2c28015012a19ac36740958bb213b423d845123ca07640e886e7012a46645694103a53e14640e1840f105d02ee045826f06560ca4035801501762afc37640bb8bb214cc05d40fd80d6161c2c283b8811704cc1d3858707be0494045406f87b61764a7e8a4e802b0e9c0a2806f0e520434a38872b0dde1bc41d3811b00720e641fe801501fa040c080820b03360c1c195896f24a2205c1c0411b80de043430c83e8821b01bc3948a4e80df01bc2ec85f30c360e9c0a28109826623c2037c5d90be6186c099806f0bb209bc2f9861b0b0e161412e826b06520e9c092810d03a210c44b282410211043619585d9105e043405e816f24520922086c82f06521da49038b6280df1764137832b053a17cc30d85870b0a09741358329229a0e9c0a283c1164e0ef400780350072046c53f806e82131764218841e80df0b7c2f9861b07820074301806f21c902ee37683fb0266107a04ac3a70d1217cc30d83db0c1a00bc2c383a704de090405d80bd07fa436404a810919d21bb2084c3fb034902562c385850be61dd4084810d0dda11741c0809503861db44ed412793620dd44e8410b87b6013a037c5010a3623ec037810b01be0b9c22987ff101220043d6879310aa1b2c1038ef522463bda085c8fb021647f41038e030b4a3892085cdf51bd2379c6f98de30d6a188c439406f8a3623ec0028be100de042c6a386751aa5042e8fe82070f0a35ba037c6c700de1ad46a892851b5901be6d7810b1aa5013e137806f06560b2c194849d0942304409f856b009e049c0ce9252824f01bc19582cb18221864595826b0d1101be0939093011601bc24e84a1034e05c401a81390346494a0d3c77b00e505c62b594dd04d605c4110822327524f820d2c9650651011622684af06050036006804481d7003407541a1801a08620ccc00d0351064600684be83170034202417f801a17f20bec00d0f0105e6006841c82ef00341d64171801a1d020b2c00d0b110556006893c81af003406b4153801a1d7a0a7c00d0411053600682788283003455a413d801a119a09dc00d06e504860068824823300340da4117801a22a2089c00d1c85041e0068af6820b00347cc40fb801a4b0a07cc00d232103ce00690a081cf00349bd40db801a236206cc00d27490356006827281a300340fe40cd801a2302065c00d1161032600688b2818f003444e40c3801a22da05ac00d117902a600688be814f003446e40a3801a238a049c00d118501c600688c680c7003446f40279142003605a802704da0034195402780e2018c013827104da024c1de80a30b22222432b40a384da024c1de807101a1024e05a80a30186024a051c0a31586029c05480b180e6045401f40a78126029c05180b100e2018c138864f0192031c039836b142d0326327807100c609c483e8a16818f009c0f9894d09c60ad40bf40c381620922054c0271805029e05380a31585029e08c809301460bec08c8071036e124408c8071036e061c25384c707aa475a051c0b50019024e4358071078502368db94df07520eda038c7ef1426018c013827101b2275c37b826d011a26c45cb87cd226a02d48988071017e10e42f68141137a08a42ed8399073602c44ec80a309ce024c48d40a3816209c44eb8b970f9a1c7c37b836f0bd205e41d989d10cb627c4355819e8127176c4ec84f109b2266c4e9812f0c49023604680b504e2275c031802728f244c403880c7087226f405883e105ca)))) (q (q (ReplayFast.packedGroup 6 0x740a98c870842131c090804b13b1019e3bd947080bf431c496405580620f5c022404b81be26fa022c0310bb2002c20f8015084a138494082488063012c01880450785012e137886b008a012c00e4031985604f401884b7008a017c250802585be0a7400585d90c0601546948d4d1b96019c0128a15050a321c6b240678016176430180551a5235346e58d7521aa009496e8a150f1214946b287ad04fe0cb4643405f808a5022027d40903221c8451a809280630114018804f0b1e019c04d872b00bd019e02281070039017e19593870801015e00585d904d64a8c124404f8b1e04cc1378041067100c602087a100ae013c00e8323008a002c2ec81070be6026c268872b029a017c1ab803080bf000433683cf1dae193c35b4057803a013c022814f01361cac0a68a05131a032436f8984809f0074191804517120f0414d826f029a01040be8000808b09bc0228067008a0104394805f184217cc91e813d08d2000403a8328808b0104394805f0136011494f8057247a04f4084943f0002101c1958da914663532022c72900be026c099872900be026c2ec804f008202ac0058425247a04f4022800080cf1ca402f85c10135015e099805680cb0c24a2b405f803a1dec4de805f018e10ec48c405f84de010400e80ab027a04ec0d083590009015e875824d021d015600585d90c06372c6948db31a9a166c969403585560012017c15100170a6400540178982193c680401385ea250a005c26f017a017c0058013002e00541ed8329005e00d49ff8b2b0e0500be00580130b0e017c195832900d60b6c14491a3050e0bd41ed8585061218643e28451118a4ecc0934017871e002a009c26f017a002c02f8013005e0cac09e8016808b53745c4806b06560ca416d828505ea1f1426c86a4802f0014046806b04de0ca49d0893a802709ac91d826f00be0cac194800b00d6004c9c7828505b600d412090d90705004e005805f00d60cac1c783290026011416d8017006a02f412081cb011203fc0c084eb23921e72022c29d00d60b2ca0480450bb2180c09e811b1b9635340428dcc802f0ca44a480bd01a2296a009c05f001600bc394929f21b606fc0e094dd06520cac1a2861500262524207846480270bd43e284d91a25002e2c7805f04de0cac0338013001602bc073809f07d20264475826b002e4a7c0a084c7012d005e017800b00260fa4057805f00ce09bc073809f065623ac14e94091ebe5232005c05f013e004c00b872901ee04042f88057076e002c008805504de1764194832b11b62d8c16685592345015e00b80f700ad005e137801700be005400e8485061200bc05e806e80a700540cc801c802f00740298106802702f413784150026483c0df8065253e00bc1ea893b0235004e056826f006e039c00e84150816017c017801700260204059809d097a0cac863810707560d3a04ec01302ee0272059c03700ce02b484a826f0482039c04f805f06860bc45814081816620ba00bc26f00ce017c0408017065502060338037015a017c0bb826b013e035c2c7911480cf30ac02f406581ce079202fc8f1006e019c02f826f013e02f405680810e5204046958ac3248a1a34032408191e2102c0568067013e007401b805f04de026405b886b020e17cc8659251017e47ec886808101b502de00a804c80cf0e3c478405f91e200dc01785d900be1054078856713b1017e47881c5030d0136082922b087e4342025d22b088a0412024c04b0785008e0118a710001008e0008023008215cc7e18fc51d960d9c1de803d07e2382c30482411e8a491c62e8855049642cc3db923b1e4100ce1f1804080471bac000400387c600cc0768b3f017a52d2000cd85009a364402f8d8101d6363c0248d830b36008c6c580050d72350c28e82c122aa00fc001930710a6361c00090c110ee1af41bd404d80be36040758d8f0092360c0118d8b000a013401f851d1a85013602f8d8101d6008c02484211b1e02dc6c685391b06362c00286b90482356c4ad81c715f5012600280231b16017c6c080eb1b1e012401f8039081634840338d8d0a721824652885d0f2601346c88ca11ad60ddc6a1404d80be36040758d8f0046362c3048ca5009a2172033c0231b1634840ca805f1b0203ac6c786b9212602dc0c38d910a06135c418804d8f2613546a1404980be36040248d8d016e0e3c0028d910586017c6c080eb1b1e008c36d8d8b022206b416e8932809300140118d8b00be36040758d8f0c12102c6908ca510ba1e4c2a38d428047017c6c080eb1b1e019c20a80b71a42363429c8609009200fc0118005031e0bac0264049800a017c6c08067080e360c0248d6b082a34840758d8f1a860a9c0ab406780be360420a80fd00be360401c812b053a42fc033412b9a86348402f8d8101d6363c0ab804c81fb00fc6c8805f1b0203f40268d2100be36040758d8f13d2001207ec05f082a360202fcb451a85016e2f480c106de07bc9cb80fd0c661ba402e88351082016c02f913522c221f42ce807b025604960b58125193104ae1cb830b16ae04ac3cd41258182059c0b1839c823704f400241138cbe141a086c719090d042e18e8374821300541b8408d8bb2042a02bc057011902de03580b68207176439a41018bb2186a07bc5d929f9039e2ec94a081c7116438540e183ce0382069c2c50ac9) (ReplayFast.packedGroup 6 0x28dc4f54027804e013a005c04f0016009e184838b2479002e31f800d00ca0a741de8041009e008c00a800100760b441668dd11a9e001469d8d790a8a00a4103878f0f8e24d42498dc90016373c35c8193166e0d92005c3bd002a01040068065000a013c242850d1b7e003434288830fae22041de80411a76019c0058b371361002e0008d4f1a7600a414e803b1ba21514103878f0f8e1e243d68379063e0d741b28691065e1c3c6b4800b1ab2009c360844716fa149496e4027804e014413d85970ac61e1a013c02704ce05ca033c771077a010400081df031e26840ae80e1136204bc18f80a680cb0ef4020804f004600544c48065001a019c00282c11a9d019e3278dd280cb26240278023005a160403289b10926018418b807080cb013c02fc0230eba193c27381b880b3099c4be404f809e00341de826700b200b400e80610126032c2f481ea80b30054020940910c5013e1de8015001a48f4020804f0926218a027c01d009d015e1338055892a26c4029c10b13a101362f390aa8097108ca6240498a4e0042022c31b1311010e8a7883710be430c41a87bd099e1a441a9877923e62dec8b78c05131100de337819e80670dbca6286e9107220d419e887b214500ae05e81f522f62de4091803904ce0c84124401b90fa010c03d801b0249001e00080070081008e0fd802309d201cc0158ac3077500ae01184e90229008e2f0869b09ca176c01187250c72191c32486d9246216a41d7807e8047136c3928517037e1a5c36b86d90c8e1d4c07440098bd22f3a003c0070b5a003c00487650066001a004c00900b2008c00383bd22261f943c985ad007e4bf41c6904100fa0f041b54009805a182402c8023000e0ef488987e50f2616b401f92fd1f5d001e00382991bc9001e02c80230b5a00fc1ee800f1db2061c003836b07823b5c5d8800900560ef42a183950fba20043f2875700b24bbc22780a100f201dc0a5814706160df43ac87f901ca18241aa8597085a12442254009809a00fa003c3dd001e016401180990b5a00fc01583bd1db2150c1ca87e1105a061c0038edb00123b5463a86b30089002602c802301f2061c01f854300560e543ed880b0fc221c476d804b1da243043f280490012440401b846e80133b4476d8bb1007e18ec23182d91d7a002450e404980923b42025c48b185d001e0078059004603e42d6803f00560ef476c8543072a1f6c860800700963b4407a8a49009b063c764404b924600dc5704007813200fc76c85431daa31d46558007089d012623592a9006f128c4958ecc80670ef402c91fd004500be18d90a28033000c423829919fa352c01e80210832103c77c91430fb642e41208eb91dc204748dc83e71d81000e01b80f1071a00bc205841700664144837859b0092000c00c8f070baa370a024c02f0066102c828806d082a41a420b906f01463c1a019c033071a00bc0414033805e105401990bd1c9a3c0420a80c5032602f406e4033805e102c20a841702d200cc47b80490096316c825859b019e4022025c6b300963a4c2cd90d7152a217423b87930ca6335c5db404b8d6600a40698525152901260b48e9f209e41ac16288570f121e3c860887101de00b4669864517761c5c33785250c3e3e741fb940d0bce0fba019c02f082a105c0cb8415005e105c0b4840b0522012402586b3009a166c54a803308ed013674982bd208d012e62d90551996412c74d82010e2e18842cd80290f12047c3c38a950af219640bd4049882a4024205841700923a4c7268e9f1d2e1acc66284a5099901262058417009242f477c8efd03b60e7a024c029057a331482c402f8092102c02583d5005a00bc22384390169012e36e801080930f5420a875d0039011624884d6806300b448e8449018d00362c0802c8017002c006402f801605e2016c00b13ad00960058154803f002c4c7401d80164b2200bc00b01f5005600585908027002c51f401181aa002e008800b002609bc04740118062002c13780ab003a00540268013001613449f280250161002e1378011002600c400f8103005a234404f83d5247614640e08065030e4abc00f80310a32070c0e080110026040c01688d1253e101c1cc839b013e1ca408085ef004a002c1e583ed100e08ec16e8016802300c4009801f0e5204042f78015001617640af802f07d2301c0088184805f00c400f832906561ca400981010bde17c4073802507360e6429a8289005e205c9ff82da805f00c4009801f0e5204042f88329065617bc1cc853505124b9c00a805707aa00c4009809f002a24b4131401f804a00c40458031016e0072009c26f006216142c38045065617641ed80490a3206fc05d806b065209ac94f84d925121ca41dc829d02be009400586030c2a012c20f802f00260b6c3b4823f0b2a014c00f8055018a4b74957901680ab009449d401f804a007c49d80c480a7009449d8004809700c402283db009216142c3832b0a3206fc05d800b190e054a024c0530061011602280550096012202ac031008a007400a804d009700b4478404587ae00c2012c031004a1dec00e8015008a09bc02683b4808b00c41ea8044804b09bc0188055013e011400580250656242416682d124da06b42038329060e0f5402f40258656011401883d5006201540af80670416009407393c329de0c243bd85d90016)) (q (ReplayFast.packedGroup 5 0x2422489d48013000406c801f00122752010c267003d00260168043002a453c41d8865213220d489a84cf0e2217a40048c8b096203048b08a4104aa4b143cf879716ae0c5432e84910065000600f80210fda00b438b8001003a00940ef89d92296307c133849512f217a4054899b13a62744060868f0269009600f872d23c6246a010c05f003f02a4010801f004a0154a564025936200b452889bc8043246c4d8802d14ca294400f81e9004626f401089c90746014a010c7d310ca00b438f84410bce013421480210d3d008e00e89d880431f3c42f87cd06d21a3c01b86be803f00b400f89d5089202a200fd23d28e22dda00ec01d0922008400f8491005a26c422a80a880430074248831d1362007e011802d0152005c02d80148023124401680f30022016a00ec02313a90066009801584ce25e2009c02d018e00c402d4011805a11243fd400d8cd6044a005c187001600fa002c643059200ba001c0910022000c000840f0346106412083bd00160a742428111000a0c24168801300420052002c001000a003400ad3fb033100360088003001a00041de816d003100460008025003a001400783bd098e002c14e848502220924114801104ce00549d48027074606641ea9052802b000400e8005002a044424284c7004a0044133800f04922cac3b4800b02ca48749f8852f0a66088c9c38acd126a1c9c0714011801e00444d88527270e007c69584a6804f00b43fd80f3062a012c4b9402580020074002849a803b0054000848502220c2400e8021892a274409881df1235007600a801d0712002c3b482d1007600040108ad90daa1a540b240218016005400e849b07120c7c3b482cb05a200ec276850b041a099c124921d27e2038a00ec00b059600ec00080110092015c609401589ce126c27080010746003c124928107aa003c20f4013807a47f46a58021023900361ed8001800226f2005c00b010e002c039800d033a11f424d400d8942002c03981a302c2003c9fd817f04b20922005c0730016003c0d9400b80060f5400787eb0a52002c006807324e610840fb8d0d0ec500361ea838d008e002c1ea800f056a00e4078800319de2624083842107f201cca7780350d8a01a4030811680170f541c6804700e6139c00e400580ae0092000c3bd027a0ef40208015001a002c6e980270002353c002801113620ca412582df0e36000424980b903d2215c4f787890fa21e543d6876f10f60ac40ae86871af204b432c82f1042a3562002c00d077a00540208027000200ec6e8800b1ba601940278023063e001435a82670026079c0384013801a124c00980a50e2e00b2009c01300c6) (q (ReplayFast.packedGroup 3 0x7c000800909220062003c011001a008c00080d9003e007401684910026262402283270232099c003800b089253144bc81430c6620d41b785e90182012c18585bf226a006c02e4013801a000400f8015002e1244016850f00b6029a008c00d0012000400f826712f20044248801303ea02f43b5917b00062f6c263818702220c9c0ac933726a604a44ce91952435003600089d4800707d405e917b00062f6a004c001003a060c3358001003a00244f18071005a4574420800d1356059c22480d9003e016402d80950292322a006c01d00120004038802d13c6112438e818301b2007c133800d12f100260548001005a) (ReplayFast.packedGroup 2 0x16801f0002003c06c80230e2200340038491001200844bc85e900061ee418f870d03c6001400b935f27c620d43398390800b00b406184490015000e3b5802d12f212444c480450c8600ac26394950bc6043441c883706a221ec42f8685000a1824005800325121d44066400b805a016c0614009801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32573 : (runProg 6 (evenMask 217) (s32573,get4 s32573 0) p32573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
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
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h20 h38 h42 h76 h82 h84 h86 h88 h94 h99 h104 h106 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u35 := (R u99 Z1765 99)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4225 u20 20) u42 42) u84 84) u106 106)
  have u81 := (R (R (R (R Z4226 u20 20) u42 42) u84 84) u106 106)
  have u33 := (R (R (R (R Z4227 u20 20) u42 42) u84 84) u106 106)
  have u97 := (R (R (R (R Z4228 u20 20) u42 42) u84 84) u106 106)
  have u12 := (R (R (R (R (R Z4930 u20 20) u42 42) u76 76) u84 84) u106 106)
  have u102 := (R (R (R (R (R Z5278 u20 20) u38 38) u42 42) u84 84) u106 106)
  have u60 := (R (R (R (R (R Z5296 u20 20) u42 42) u84 84) u106 106) u124 124)
  have good : Claims4 f s32573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R Z7707 u94 94),(R u1 Z4 1)⟩,⟨(R (R (R Z886 u17 17) u20 20) u22 22),Z5531,(R (R (R Z886 u17 17) u20 20) u22 22),(R (R (R Z886 u17 17) u20 20) u22 22)⟩,⟨(R u102 Z1906 102),(R Z6306 u94 94),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2855,Z6959,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z207 1),Z3863,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1259 u17 17),Z5767,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u99 Z2230 99),(R Z6543 u104 104),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u60 Z3093 60),(R Z7122 u94 94),(R u60 Z3093 60),(R u60 Z3093 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4888 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,Z6007,Z1389,Z1389⟩,⟨Z2454,Z6687,Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z669,(R (R Z5223 u20 20) u84 84),Z669,Z669⟩,⟨Z1629,Z6140,Z1629,Z1629⟩,⟨(R u60 Z2664 60),Z6819,(R u60 Z2664 60),(R u60 Z2664 60)⟩,⟨Z3463,(R (R Z7581 u94 94) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R Z7731 u94 94),(R u1 Z39 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5569 u42 42) u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6412,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2920 49),(R Z6989 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4755,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1290,(R (R Z5820 u42 42) u106 106),Z1290,Z1290⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6566,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3165 127),(R Z7157 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5072 u20 20) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z6035 u82 82),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2514 49),Z6719,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),Z7333,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z710,(R (R Z5247 u20 20) u84 84),Z710,Z710⟩,⟨(R (R Z1762 u97 97) u106 106),Z6166,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2713 49),(R Z6837 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3521,Z7623,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3764,Z7766,(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5653,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2040,Z6474,Z2040,Z2040⟩,⟨(R u60 Z2966 60),Z7031,(R u60 Z2966 60),(R u60 Z2966 60)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4778 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1306,(R (R Z5849 u42 42) u106 106),Z1306,Z1306⟩,⟨Z2344,(R Z6631 u104 104),Z2344,Z2344⟩,⟨Z3201,(R (R Z7220 u82 82) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z562 u76 76),Z5138,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1494 u94 94),Z6079,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2546 49),(R Z6751 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,Z7422,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5272 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1830,(R Z6195 u82 82),Z1830,Z1830⟩,⟨(R Z2774 u38 38),(R Z6867 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3593,Z7647,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3826,(R Z7825 u104 104),(R u12 Z159 12)⟩,⟨Z1167,Z5716,Z1167,Z1167⟩,⟨(R Z2109 u33 33),(R Z6515 u94 94),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u63 Z3037 63),Z7081,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4838,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1343,Z5959,Z1343,Z1343⟩,⟨(R u102 Z2383 102),Z6659,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3233 63),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,(R (R Z5173 u42 42) u106 106),Z618,Z618⟩,⟨(R Z1524 u22 22),(R Z6104 u82 82),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2598 49),Z6785,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,Z7450,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5307 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1858,(R Z6220 u82 82),Z1858,Z1858⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6902 u82 82),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3637,Z7680,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3696,(R (R Z7714 u94 94) u104 104),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z917,Z5539,Z917,Z917⟩,⟨(R u102 Z1956 102),Z6312,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2871,(R Z6971 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z225 65),Z3873,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1265,(R (R Z5771 u42 42) u106 106),Z1265,Z1265⟩,⟨(R u12 Z2249 12),Z6548,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3097 60),(R Z7126 u94 94),(R u60 Z3097 60),(R u60 Z3097 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4900,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,Z6015,Z1394,Z1394⟩,⟨Z2479,Z6696,Z2479,Z2479⟩,⟨(R u127 Z3261 127),(R Z7278 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z683,(R (R (R (R Z5228 u20 20) u42 42) u84 84) u106 106),Z683,Z683⟩,⟨(R u88 Z1650 88),Z6146,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2694 u124 124),Z6824,(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3488,Z7589,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3742,Z7747,(R u1 Z43 1)⟩,⟨Z1023,Z5581,Z1023,Z1023⟩,⟨Z2001,Z6432,Z2001,Z2001⟩,⟨(R u49 Z2932 49),Z6998,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z4761 u42 42) u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1294,Z5828,Z1294,Z1294⟩,⟨Z2313,(R Z6604 u104 104),Z2313,Z2313⟩,⟨Z3182,Z7171,Z3182,Z3182⟩⟩,⟨⟨Z512,Z5105,Z512,Z512⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6050,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2525 113),Z6726,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),Z7341,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5255 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u99 Z1799 99),(R Z6174 u82 82),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2727 113),Z6843,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,Z7632,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R Z7798 u104 104),(R u65 Z116 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5662,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2050,Z6486,Z2050,Z2050⟩,⟨Z3009,(R (R Z7042 u82 82) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z331 79),Z4799,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1311,Z5863,Z1311,Z1311⟩,⟨Z2351,(R Z6636 u104 104),Z2351,Z2351⟩,⟨Z3209,(R (R Z7227 u82 82) u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u12 Z574 12),Z5147,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1501,Z6086,Z1501,Z1501⟩,⟨(R u49 Z2550 49),(R Z6756 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,(R Z7427 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5285 u20 20) u42 42) u84 84) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1834,(R Z6204 u82 82),Z1834,Z1834⟩,⟨(R (R Z2778 u22 22) u38 38),Z6875,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3604,(R Z7660 u104 104),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3831,(R Z7829 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5732 u42 42) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6522 u94 94),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3062 127),(R Z7107 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z390,(R (R Z4861 u42 42) u106 106),Z390,Z390⟩,⟨Z1355,(R Z5964 u82 82),Z1355,Z1355⟩,⟨Z2390,Z6668,Z2390,Z2390⟩,⟨(R u63 Z3242 63),(R (R Z7245 u82 82) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z622 15),Z5184,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6118,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 (R u99 Z2623 99) 113),Z6790,(R u113 (R u99 Z2623 99) 113),(R u113 (R u99 Z2623 99) 113)⟩,⟨Z3420,Z7467,Z3420,Z3420⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5430,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z1870 u104 104),(R Z6227 u82 82),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6907 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,Z7684,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R Z7720 u94 94),(R u65 Z24 65)⟩,⟨(R (R Z940 u17 17) u20 20),Z5547,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u102 Z1960 102),Z6339,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2884 u24 24),Z6978,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,Z5779,Z1280,Z1280⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6554,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u63 Z3128 63),Z7136,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,(R (R Z5060 u20 20) u84 84),Z459,Z459⟩,⟨(R u12 Z1400 12),Z6023,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R Z2501 u104 104),Z6702,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3266 63),(R Z7289 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,(R (R Z5234 u20 20) u84 84),Z689,Z689⟩,⟨(R (R (R Z1734 u33 33) u38 38) u42 42),Z6151,(R (R (R Z1734 u33 33) u38 38) u42 42),(R (R (R Z1734 u33 33) u38 38) u42 42)⟩,⟨(R (R Z2698 u84 84) u124 124),Z6828,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3495,Z7596,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3749,(R Z7751 u104 104),(R u65 Z63 65)⟩,⟨(R (R Z1045 u17 17) u22 22),Z5598,(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u99 Z2016 99),Z6448,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u113 Z2947 113),(R Z7018 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4769 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1298,Z5836,Z1298,Z1298⟩,⟨Z2327,Z6612,Z2327,Z2327⟩,⟨Z3192,(R (R Z7181 u82 82) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5112,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1456,(R Z6059 u94 94),Z1456,Z1456⟩,⟨(R u113 Z2531 113),Z6736,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R Z7352 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z5261 u20 20) u42 42) u84 84) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u99 Z1809 99),(R Z6185 u82 82),(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R u113 Z2738 113),(R Z6856 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,(R Z7637 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3800,(R Z7802 u104 104),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1151 u24 24),(R (R Z5689 u42 42) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2054 u38 38),(R Z6495 u94 94),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7052 u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4818,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1330,Z5882,Z1330,Z1330⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6643 u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3217,(R Z7232 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u12 Z581 12),Z5153,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1507,Z6091,Z1507,Z1507⟩,⟨(R u113 Z2570 113),(R Z6762 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,(R Z7434 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R (R Z5292 u20 20) u42 42) u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1838,(R Z6210 u82 82),Z1838,Z1838⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6881,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3616,(R Z7668 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3847,Z7845,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5737 u42 42) u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2135 u97 97),(R Z6528 u94 94),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u60 Z3075 60),Z7113,(R u60 Z3075 60),(R u60 Z3075 60)⟩⟩,⟨⟨Z406,(R (R Z4876 u42 42) u106 106),Z406,Z406⟩,⟨Z1369,(R Z5987 u94 94),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6674,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R Z7252 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5208 u20 20) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6124,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 (R u99 Z2634 99) 113),(R Z6811 u104 104),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,⟨Z3437,(R Z7472 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z768 15),Z5510,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6232 u82 82),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u127 Z2837 127),(R Z6914 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3668,(R Z7689 u94 94),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3719,(R Z7726 u94 94),Z35⟩,⟨Z961,Z5562,Z961,Z961⟩,⟨(R u102 Z1970 102),Z6404,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u88 Z2903 88),(R (R Z6985 u94 94) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨(R Z1286 u81 81),Z5787,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6559,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3154 127),(R Z7153 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z491,(R (R Z5065 u20 20) u84 84),Z491,Z491⟩,⟨(R u60 Z1407 60),Z6030,(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨(R Z2505 u104 104),Z6711,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 (R u60 Z3270 60) 63),Z7295,(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨Z695,(R (R Z5239 u20 20) u84 84),Z695,Z695⟩,⟨(R u102 Z1750 102),Z6159,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2705 49),(R Z6833 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3501,(R Z7614 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,Z7759,(R u65 Z70 65)⟩,⟨(R u86 Z1053 86),Z5611,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2036,Z6462,Z2036,Z2036⟩,⟨(R u113 Z2956 113),Z7027,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4773 u20 20) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1302,(R (R Z5843 u42 42) u106 106),Z1302,Z1302⟩,⟨Z2338,Z6623,Z2338,Z2338⟩,⟨Z3197,(R (R Z7195 u82 82) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5131 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,Z6070,Z1490,Z1490⟩,⟨(R u49 Z2542 49),Z6744,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3322,(R Z7370 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5267 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z6190 u82 82) u94 94),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2745 113),(R Z6863 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,(R Z7641 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3814,(R Z7821 u104 104),Z141⟩,⟨(R u88 Z1158 88),Z5709,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2104 u33 33) u42 42),(R (R Z6507 u94 94) u104 104),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨(R u63 (R u60 Z3023 60) 63),Z7070,(R u63 (R u60 Z3023 60) 63),(R u63 (R u60 Z3023 60) 63)⟩⟩,⟨⟨Z353,Z4825,Z353,Z353⟩,⟨(R Z1338 u82 82),Z5951,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u102 Z2376 102),(R Z6652 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3227 u94 94),(R Z7236 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u12 Z588 12),Z5166,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1516,Z6099,Z1516,Z1516⟩,⟨(R Z2593 u82 82),Z6776,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3392,(R Z7441 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R (R Z5297 u20 20) u42 42) u84 84) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u99 Z1848 99),(R Z6215 u82 82),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z6890 u94 94),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3620,(R Z7672 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3858,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1247,Z5751,Z1247,Z1247⟩,⟨(R u99 Z2217 99),Z6539,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u60 Z3085 60),Z7117,(R u60 Z3085 60),(R u60 Z3085 60)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4883 u42 42) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1376,Z5999,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6682,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z5215 u20 20) u42 42) u84 84) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1606,Z6130,Z1606,Z1606⟩,⟨(R u60 Z2652 60),Z6815,(R u60 Z2652 60),(R u60 Z2652 60)⟩,⟨Z3452,(R Z7571 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z793 79),Z5520,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1899 102),Z6280,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2847 127),(R Z6925 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3684,(R Z7693 u94 94),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R Z7709 u94 94),(R u1 Z5 1)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),Z5532,(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨Z1913,(R Z6308 u94 94),Z1913,Z1913⟩,⟨Z2859,Z6961,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z211 1),Z3864,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1260 u17 17),(R (R Z5768 u42 42) u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2238,(R Z6544 u104 104),Z2238,Z2238⟩,⟨(R u60 Z3094 60),(R Z7123 u94 94),(R u60 Z3094 60),(R u60 Z3094 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4894,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,Z6008,Z1390,Z1390⟩,⟨Z2465,Z6688,Z2465,Z2465⟩,⟨(R u127 Z3258 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z671,(R (R Z5224 u20 20) u84 84),Z671,Z671⟩,⟨(R Z1630 u24 24),(R Z6142 u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2670 u20 20),Z6821,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3464,(R Z7584 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R Z7741 u104 104),(R u1 Z40 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5571 u42 42) u106 106),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u102 Z1975 102),(R Z6423 u104 104),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2921 49),(R Z6994 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4756,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1291,(R (R Z5822 u42 42) u106 106),Z1291,Z1291⟩,⟨Z2295,Z6567,Z2295,Z2295⟩,⟨(R u127 Z3166 127),Z7163,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5102,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z6036 u82 82),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u49 Z2515 49),(R Z6720 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),Z7335,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z715,(R (R Z5248 u20 20) u84 84),Z715,Z715⟩,⟨(R u99 Z1796 99),Z6167,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u49 Z2717 49),(R Z6838 u94 94),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3524,Z7626,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3765,Z7767,(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5656 u42 42) u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2047,Z6476,Z2047,Z2047⟩,⟨(R u60 Z2978 60),Z7034,(R u60 Z2978 60),(R u60 Z2978 60)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4780 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1307,(R (R Z5851 u42 42) u106 106),Z1307,Z1307⟩,⟨Z2345,(R Z6632 u104 104),Z2345,Z2345⟩,⟨Z3202,(R Z7222 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5141 u42 42) u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1495 u94 94),Z6082,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6752 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z7423 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5273 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1831,(R Z6196 u82 82),Z1831,Z1831⟩,⟨(R Z2775 u22 22),(R Z6868 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3596,Z7649,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,(R Z7826 u104 104),(R Z164 u20 20)⟩,⟨Z1168,(R (R Z5725 u42 42) u106 106),Z1168,Z1168⟩,⟨Z2121,(R Z6516 u94 94),Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z7095,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4852 u42 42) u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1345,Z5960,Z1345,Z1345⟩,⟨Z2384,Z6660,Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R (R Z7242 u82 82) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5174 u42 42) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1525 u22 22),Z6108,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2607 49),(R Z6786 u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3412,(R Z7461 u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5309 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1859,(R Z6222 u82 82),Z1859,Z1859⟩,⟨(R u63 Z2808 63),(R Z6904 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3639,Z7681,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R (R Z7715 u94 94) u104 104),(R u65 Z19 65)⟩,⟨Z934,Z5541,Z934,Z934⟩,⟨(R u102 Z1957 102),(R Z6323 u104 104),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2876,Z6972,Z2876,Z2876⟩⟩,⟨⟨(R u65 Z226 65),Z3874,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1267,(R (R Z5773 u42 42) u106 106),Z1267,Z1267⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6550,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3124,(R Z7127 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z450 65),Z4902,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1395,Z6016,Z1395,Z1395⟩,⟨Z2492,Z6698,Z2492,Z2492⟩,⟨(R u127 Z3263 127),(R Z7283 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z685,(R (R Z5229 u20 20) u84 84),Z685,Z685⟩,⟨(R Z1655 u94 94),Z6147,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6825,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3489,(R Z7590 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,(R Z7748 u104 104),(R u1 Z44 1)⟩,⟨Z1037,Z5585,Z1037,Z1037⟩,⟨(R Z2002 u35 35),Z6436,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u113 Z2940 113),(R Z7009 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z281 86),Z4764,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1295,Z5829,Z1295,Z1295⟩,⟨Z2318,Z6607,Z2318,Z2318⟩,⟨Z3183,Z7172,Z3183,Z3183⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5108 u42 42) u106 106),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z6051,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2526 113),Z6727,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),(R (R Z7346 u94 94) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5257 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u99 Z1800 99),(R Z6176 u82 82),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u113 Z2731 113),Z6845,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3543,(R Z7633 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R Z7799 u104 104),(R u65 Z117 65)⟩,⟨Z1129,Z5671,Z1129,Z1129⟩,⟨(R Z2051 u38 38),Z6488,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7043 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4813,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1317,Z5867,Z1317,Z1317⟩,⟨Z2352,(R Z6637 u104 104),Z2352,Z2352⟩,⟨Z3211,(R Z7228 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z578 12),Z5149,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨Z1503,Z6087,Z1503,Z1503⟩,⟨(R u49 Z2551 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,Z7429,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5288 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1835,(R (R Z6205 u82 82) u104 104),Z1835,Z1835⟩,⟨(R (R Z2779 u22 22) u38 38),Z6876,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3613,Z7662,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3832,(R Z7830 u104 104),(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5733 u42 42) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6523 u94 94),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3063 127),Z7108,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4863,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1356,Z5979,Z1356,Z1356⟩,⟨(R u102 Z2394 102),Z6670,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3244 63),(R (R Z7246 u82 82) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z630 15),Z5187,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6120,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6806,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3432,(R Z7469 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5442,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1871,(R Z6228 u82 82),Z1871,Z1871⟩,⟨(R u63 Z2821 63),(R Z6909 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3663,Z7685,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R Z7723 u94 94),(R u65 Z25 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z5548,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u102 Z1967 102),Z6343,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2886,Z6979,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1282 u81 81),Z5780,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6555,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u127 Z3151 127),(R Z7145 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z5061 u20 20) u84 84),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u60 Z1401 60),Z6024,(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R Z2502 u104 104),Z6703,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3267 63),(R Z7290 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z690,(R (R Z5235 u20 20) u84 84),Z690,Z690⟩,⟨(R (R Z1735 u33 33) u38 38),Z6152,(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6829 u94 94),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3496,(R Z7605 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R Z7752 u104 104),(R u65 Z65 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5601 u42 42) u106 106),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u99 Z2022 99),(R Z6450 u94 94),(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R u113 Z2952 113),(R Z7019 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4770 u20 20) u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1299,(R (R Z5838 u42 42) u106 106),Z1299,Z1299⟩,⟨Z2328,Z6615,Z2328,Z2328⟩,⟨Z3194,(R Z7190 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z524 15),Z5114,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1467,(R Z6060 u94 94),Z1467,Z1467⟩,⟨(R u113 Z2534 113),(R Z6737 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,(R Z7355 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5262 u20 20) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u99 (R Z1812 u97 97) 99),(R Z6186 u82 82),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u113 Z2739 113),Z6858,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3561,(R Z7638 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3810,(R Z7818 u104 104),(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),(R (R Z5692 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2056 u38 38),(R Z6496 u94 94),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z3016 u106 106),Z7056,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4819 u42 42) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5907,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6645 u104 104),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3220,(R Z7233 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u12 Z585 12),Z5154,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1510,Z6094,Z1510,Z1510⟩,⟨(R u113 Z2572 113),(R Z6763 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3376,(R (R Z7437 u94 94) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R (R Z5293 u20 20) u42 42) u84 84) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1844,(R Z6211 u82 82),Z1844,Z1844⟩,⟨(R u86 Z2792 86),Z6882,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3617,(R Z7669 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3848,Z7847,(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5743,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2189,(R Z6531 u94 94),Z2189,Z2189⟩,⟨(R u60 Z3080 60),Z7114,(R u60 Z3080 60),(R u60 Z3080 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1370,(R Z5988 u94 94),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6675,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7254 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5209 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6126 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6812,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3439,Z7479,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z786 79),Z5511,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6246,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u127 Z2840 127),(R Z6915 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3670,(R (R Z7690 u94 94) u104 104),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3721,(R Z7727 u94 94),(R u1 Z36 1)⟩,⟨Z962,Z5563,Z962,Z962⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z6406 u94 94),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2906 u104 104),(R Z6986 u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z268 u22 22),Z3886,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1287 u81 81),(R (R Z5817 u42 42) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6562,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3162 127),(R Z7154 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z502,(R (R (R (R Z5066 u20 20) u42 42) u84 84) u106 106),Z502,Z502⟩,⟨(R u60 (R u12 Z1410 12) 60),Z6031,(R u60 (R u12 Z1410 12) 60),(R u60 (R u12 Z1410 12) 60)⟩,⟨(R u49 Z2509 49),Z6712,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u60 Z3271 60) 63),Z7299,(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨Z702,(R (R (R (R Z5240 u20 20) u42 42) u84 84) u106 106),Z702,Z702⟩,⟨(R u102 Z1751 102),Z6162,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2706 49),(R Z6834 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,(R Z7615 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3761,Z7760,(R Z87 u82 82)⟩,⟨(R u86 Z1057 86),(R (R Z5633 u42 42) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2037,(R Z6466 u104 104),Z2037,Z2037⟩,⟨(R u113 Z2958 113),Z7028,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4774 u20 20) u84 84),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1303,(R (R Z5844 u42 42) u106 106),Z1303,Z1303⟩,⟨Z2339,Z6624,Z2339,Z2339⟩,⟨Z3198,(R Z7197 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),Z5134,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,Z6071,Z1491,Z1491⟩,⟨(R u49 Z2543 49),Z6745,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z7378 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5269 u20 20) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R (R Z6191 u82 82) u94 94),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2750,(R Z6864 u104 104),Z2750,Z2750⟩,⟨Z3579,(R Z7642 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3816,(R Z7822 u104 104),(R u12 Z146 12)⟩,⟨(R u88 Z1159 88),(R (R Z5710 u42 42) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2105 u33 33) u42 42),(R (R Z6508 u94 94) u104 104),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨(R u63 (R u60 Z3024 60) 63),(R Z7071 u94 94),(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨Z354,Z4827,Z354,Z354⟩,⟨(R (R Z1339 u82 82) u94 94),Z5954,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2377,Z6654,Z2377,Z2377⟩,⟨(R Z3228 u94 94),(R Z7237 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u12 Z589 12),Z5168,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1519,Z6100,Z1519,Z1519⟩,⟨Z2594,Z6781,Z2594,Z2594⟩,⟨Z3394,Z7445,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5299 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u99 Z1852 99),(R Z6216 u82 82),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u102 Z2796 102),Z6891,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3632,Z7673,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3860,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1248,(R (R Z5761 u42 42) u106 106),Z1248,Z1248⟩,⟨(R u99 Z2223 99),Z6540,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u60 Z3086 60),(R Z7118 u94 94),(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4884 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1381,Z6000,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6683,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7267 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5218 u20 20) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1619,Z6131,Z1619,Z1619⟩,⟨Z2653,Z6816,Z2653,Z2653⟩,⟨Z3456,Z7573,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z794 79),Z5522,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1900 102),Z6288,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2849 127),Z6927,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3686,(R Z7694 u94 94),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3692,(R (R Z7712 u94 94) u104 104),(R u1 Z8 1)⟩,⟨(R (R Z888 u17 17) u20 20),(R (R Z5535 u42 42) u106 106),(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨(R Z1923 u97 97),Z6310,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2860,(R Z6964 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z213 1),Z3866,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1262,(R (R Z5769 u42 42) u106 106),Z1262,Z1262⟩,⟨Z2242,Z6546,Z2242,Z2242⟩,⟨(R u60 Z3095 60),(R Z7124 u94 94),(R u60 Z3095 60),(R u60 Z3095 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4895,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,Z6011,Z1392,Z1392⟩,⟨Z2477,Z6691,Z2477,Z2477⟩,⟨(R u127 Z3259 127),(R (R Z7276 u82 82) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z679,(R (R Z5225 u20 20) u84 84),Z679,Z679⟩,⟨(R Z1631 u24 24),(R Z6143 u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2679,(R Z6822 u104 104),Z2679,Z2679⟩,⟨Z3465,(R Z7585 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,Z7742,(R u1 Z41 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z5573,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6430,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2927 49),Z6995,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4757,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1292,Z5823,Z1292,Z1292⟩,⟨Z2300,Z6568,Z2300,Z2300⟩,⟨Z3175,Z7166,Z3175,Z3175⟩⟩,⟨⟨(R Z510 u106 106),Z5103,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1443 u76 76) u124 124),Z6042,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u49 Z2518 49),Z6721,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R Z7336 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R (R Z5251 u20 20) u42 42) u84 84) u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u99 Z1797 99),Z6168,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u49 Z2718 49),(R Z6841 u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3536,Z7629,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,Z7768,(R u1 Z100 1)⟩,⟨(R u86 Z1112 86),Z5659,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2048,Z6478,Z2048,Z2048⟩,⟨(R Z2990 u42 42),(R Z7040 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4781 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1308,Z5853,Z1308,Z1308⟩,⟨Z2347,(R Z6634 u104 104),Z2347,Z2347⟩,⟨Z3203,(R Z7223 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u12 Z568 12),Z5144,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R Z1496 u94 94),Z6083,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2548 49),(R (R Z6753 u82 82) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,Z7424,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5274 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1832,(R Z6202 u82 82),Z1832,Z1832⟩,⟨(R (R Z2776 u22 22) u38 38),Z6870,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3601,Z7650,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z174,Z3829,(R Z7827 u104 104),Z174⟩,⟨Z1181,Z5728,Z1181,Z1181⟩,⟨Z2122,(R Z6519 u94 94),Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R Z7096 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4858,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1349,(R Z5962 u82 82),Z1349,Z1349⟩,⟨(R u102 Z2388 102),Z6663,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3237 63),(R (R Z7243 u82 82) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5175 u42 42) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1526 u22 22),Z6110,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2621 113),Z6788,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,Z7463,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5311 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1860,(R Z6223 u82 82),Z1860,Z1860⟩,⟨(R u63 Z2811 63),(R Z6905 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3641,Z7682,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,(R (R Z7716 u94 94) u104 104),(R u65 Z20 65)⟩,⟨Z935,Z5543,Z935,Z935⟩,⟨(R u102 Z1958 102),Z6330,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2881 u24 24),(R Z6975 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1268,Z5774,Z1268,Z1268⟩,⟨(R u60 Z2259 60),Z6551,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u63 Z3125 63),(R Z7130 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5058 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1397 12),Z6018,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2493,Z6699,Z2493,Z2493⟩,⟨Z3264,(R Z7284 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z686,(R (R Z5231 u20 20) u84 84),Z686,Z686⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨(R Z2696 u84 84),Z6826,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3491,Z7592,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R Z7749 u104 104),(R u1 Z45 1)⟩,⟨Z1038,Z5587,Z1038,Z1038⟩,⟨(R Z2003 u35 35),Z6443,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u113 Z2943 113),(R Z7016 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4765,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1296,Z5832,Z1296,Z1296⟩,⟨Z2319,Z6610,Z2319,Z2319⟩,⟨Z3186,(R Z7176 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5110,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1447,Z6054,Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6728,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),(R Z7350 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5258 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u99 Z1801 99),(R Z6182 u82 82),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u113 Z2732 113),Z6846,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,(R Z7635 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3794,(R Z7800 u104 104),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1141,(R (R Z5680 u42 42) u106 106),Z1141,Z1141⟩,⟨(R Z2052 u38 38),Z6490,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z3013 u124 124),(R (R Z7046 u82 82) u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4815,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1318,Z5870,Z1318,Z1318⟩,⟨Z2358,(R Z6639 u104 104),Z2358,Z2358⟩,⟨Z3214,(R Z7230 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5150 u42 42) u106 106),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1504,Z6088,Z1504,Z1504⟩,⟨(R u113 Z2568 113),(R Z6759 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3372,Z7431,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5289 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1836,(R (R Z6207 u82 82) u104 104),Z1836,Z1836⟩,⟨Z2781,Z6877,Z2781,Z2781⟩,⟨Z3614,Z7664,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3842,(R Z7831 u104 104),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5734 u42 42) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6526 u94 94),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R Z3068 u124 124),Z7110,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u88 Z396 88),Z4864,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1364,Z5982,Z1364,Z1364⟩,⟨(R Z2397 u106 106),Z6671,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3247 63),(R (R Z7247 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z643,Z5189,Z643,Z643⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6121,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R u99 Z2632 99) 113),(R Z6807 u94 94),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,⟨Z3433,(R Z7470 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z766 15),Z5463,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1885,(R Z6230 u82 82),Z1885,Z1885⟩,⟨(R u63 Z2826 63),(R (R Z6910 u82 82) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,Z7686,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3706,(R Z7724 u94 94),(R u65 Z28 65)⟩,⟨(R Z943 u17 17),Z5550,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u102 Z1968 102),Z6344,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u88 Z2892 88),Z6980,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1283 u81 81),Z5783,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2273,Z6556,Z2273,Z2273⟩,⟨(R u127 Z3152 127),Z7151,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z5062 u20 20) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u60 (R u12 Z1404 12) 60),Z6027,(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,⟨Z2503,Z6706,Z2503,Z2503⟩,⟨(R u63 Z3268 63),(R Z7291 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z691,(R (R Z5236 u20 20) u84 84),Z691,Z691⟩,⟨(R (R Z1736 u33 33) u42 42),Z6156,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨Z2700,(R Z6831 u94 94),Z2700,Z2700⟩,⟨Z3498,Z7611,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,(R Z7753 u104 104),(R u65 Z66 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z5604,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2027 u104 104),(R Z6452 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7020 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z4771 u20 20) u84 84),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1300,(R (R Z5839 u42 42) u106 106),Z1300,Z1300⟩,⟨Z2330,Z6616,Z2330,Z2330⟩,⟨Z3195,(R (R Z7191 u82 82) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z531 15),Z5115,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,Z6062,Z1470,Z1470⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6738,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3320,Z7357,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5264 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u99 (R Z1813 u97 97) 99),(R Z6187 u82 82),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u113 Z2743 113),Z6859,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3563,(R Z7639 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3811,(R Z7819 u104 104),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1154 u24 24),Z5704,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2096,(R (R Z6505 u94 94) u104 104),Z2096,Z2096⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7057 u94 94),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z346 79),Z4822,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5915,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2372 u38 38),(R Z6647 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3225 u94 94),(R Z7234 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u12 Z586 12),Z5156,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1512,Z6095,Z1512,Z1512⟩,⟨(R u113 Z2573 113),Z6767,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,(R Z7439 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R (R Z5294 u20 20) u42 42) u84 84) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u99 Z1846 99),(R Z6212 u82 82),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u102 Z2793 102),(R Z6884 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3618,(R Z7670 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z3849,Z194,Z194⟩,⟨Z1235,Z5747,Z1235,Z1235⟩,⟨(R Z2210 u35 35),(R Z6532 u94 94),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u60 Z3082 60),Z7115,(R u60 Z3082 60),(R u60 Z3082 60)⟩⟩,⟨⟨(R u1 Z415 1),Z4880,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1371,Z5990,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6679,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7255 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5211 u20 20) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6127 u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u99 Z2636 99) 113),Z6813,(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,⟨Z3446,(R Z7567 u94 94),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5514 u42 42) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6256,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u127 Z2841 127),(R Z6916 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3680,(R Z7691 u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3722,(R Z7729 u94 94),(R u1 Z37 1)⟩,⟨Z963,(R (R Z5567 u42 42) u106 106),Z963,Z963⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6408 u94 94),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2912,(R Z6987 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4751 u20 20) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1288,(R (R Z5818 u42 42) u106 106),Z1288,Z1288⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6563,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3163 127),(R Z7155 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5069 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u60 (R u12 Z1413 12) 60),Z6032,(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,⟨(R u49 Z2510 49),Z6713,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),Z7331,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z704,(R (R Z5241 u20 20) u84 84),Z704,Z704⟩,⟨Z1754,Z6163,Z1754,Z1754⟩,⟨(R u49 Z2707 49),(R Z6835 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,(R Z7616 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3762,Z7761,Z88⟩,⟨(R u86 Z1058 86),Z5640,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2038,(R Z6467 u104 104),Z2038,Z2038⟩,⟨Z2961,Z7029,Z2961,Z2961⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z4776 u20 20) u84 84),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1304,(R (R Z5846 u42 42) u106 106),Z1304,Z1304⟩,⟨Z2342,Z6626,Z2342,Z2342⟩,⟨Z3199,(R Z7215 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z556 79),Z5135,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R Z6075 u104 104),Z1492,Z1492⟩,⟨(R u49 Z2544 49),Z6747,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z7380 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z5270 u20 20) u42 42) u84 84) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1818,(R (R Z6192 u82 82) u94 94),Z1818,Z1818⟩,⟨Z2753,(R Z6865 u104 104),Z2753,Z2753⟩,⟨Z3589,(R Z7645 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z148,Z3817,(R Z7823 u104 104),Z148⟩,⟨(R u88 Z1161 88),Z5713,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6511 u94 94),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨(R u63 (R u60 Z3025 60) 63),Z7074,(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨Z364,(R (R Z4831 u42 42) u106 106),Z364,Z364⟩,⟨(R (R Z1340 u82 82) u94 94),Z5955,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2378,Z6655,Z2378,Z2378⟩,⟨(R Z3229 u94 94),(R (R Z7238 u82 82) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u12 Z590 12),Z5169,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R Z1521 u22 22),(R Z6102 u82 82),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2595 49),(R Z6782 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R Z7446 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z758,(R (R Z5303 u20 20) u84 84),Z758,Z758⟩,⟨(R u99 Z1853 99),(R Z6218 u82 82),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u86 Z2797 86),(R Z6894 u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3633,Z7678,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3861,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1256 u17 17),Z5764,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u99 Z2224 99),(R Z6541 u104 104),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u60 Z3087 60),(R Z7120 u94 94),(R u60 Z3087 60),(R u60 Z3087 60)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4885 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R Z6003 u104 104),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6684,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z7272 u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5221 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1627 u24 24),Z6132,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u60 Z2655 60),Z6817,(R u60 Z2655 60),(R u60 Z2655 60)⟩,⟨Z3458,Z7577,Z3458,Z3458⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5525 u42 42) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1901 102),Z6301,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2850 127),Z6936,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3688,(R Z7696 u94 94),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R (R Z7713 u94 94) u104 104),(R u1 Z12 1)⟩,⟨(R (R Z889 u17 17) u22 22),Z5538,(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,⟨(R u102 Z1955 102),Z6311,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2870,Z6970,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1264,(R (R Z5770 u42 42) u106 106),Z1264,Z1264⟩,⟨(R u60 Z2248 60),Z6547,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3096 60),(R Z7125 u94 94),(R u60 Z3096 60),(R u60 Z3096 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4898,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,Z6012,Z1393,Z1393⟩,⟨Z2478,Z6695,Z2478,Z2478⟩,⟨(R u127 Z3260 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z680,(R (R Z5227 u20 20) u84 84),Z680,Z680⟩,⟨(R u88 Z1649 88),(R Z6144 u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2685,Z6823,Z2685,Z2685⟩,⟨Z3467,(R Z7587 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,Z7743,(R u1 Z42 1)⟩,⟨(R Z969 u81 81),Z5578,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1977,Z6431,Z1977,Z1977⟩,⟨(R u49 Z2930 49),Z6996,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z276 86),Z4760,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1293,Z5824,Z1293,Z1293⟩,⟨Z2303,(R Z6603 u104 104),Z2303,Z2303⟩,⟨Z3177,Z7169,Z3177,Z3177⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5104,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z6043,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6724 u104 104),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u127 Z3294 127),Z7338,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z719,(R (R Z5254 u20 20) u84 84),Z719,Z719⟩,⟨(R u99 Z1798 99),(R Z6172 u82 82),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R u49 Z2719 49),Z6842,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,Z7631,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R Z7797 u104 104),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5660,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2049,Z6483,Z2049,Z2049⟩,⟨Z2998,(R Z7041 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4783 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1310,Z5854,Z1310,Z1310⟩,⟨Z2348,(R Z6635 u104 104),Z2348,Z2348⟩,⟨Z3208,(R Z7226 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u12 Z569 12),Z5145,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1497 u94 94),Z6084,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2549 49),(R Z6754 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,Z7426,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5276 u20 20) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1833,(R Z6203 u82 82),Z1833,Z1833⟩,⟨(R (R Z2777 u22 22) u38 38),Z6873,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3602,Z7651,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z180,Z3830,(R Z7828 u104 104),Z180⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5729,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2125,(R Z6521 u94 94),Z2125,Z2125⟩,⟨(R u127 Z3061 127),Z7106,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4860,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1350,(R Z5963 u82 82),Z1350,Z1350⟩,⟨(R u102 Z2389 102),Z6667,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3239 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5177 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,Z6112,Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z6789,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,Z7465,Z3418,Z3418⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R Z5424 u42 42) u106 106),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1864,(R Z6226 u82 82),Z1864,Z1864⟩,⟨(R u63 Z2814 63),(R (R Z6906 u82 82) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3660,Z7683,Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R (R Z7717 u94 94) u104 104),(R u65 Z21 65)⟩,⟨(R (R Z938 u17 17) u20 20),(R (R Z5544 u42 42) u106 106),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u102 Z1959 102),Z6336,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2883 u24 24),Z6977,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1274,Z5775,Z1274,Z1274⟩,⟨(R u12 Z2260 12),Z6552,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u63 Z3127 63),Z7134,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,(R (R Z5059 u20 20) u84 84),Z455,Z455⟩,⟨(R u60 Z1398 60),Z6019,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2499,Z6700,Z2499,Z2499⟩,⟨(R u63 (R u60 Z3265 60) 63),(R Z7286 u82 82),(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩,⟨⟨Z688,(R (R Z5232 u20 20) u84 84),Z688,Z688⟩,⟨(R (R (R Z1733 u33 33) u38 38) u42 42),Z6150,(R (R (R Z1733 u33 33) u38 38) u42 42),(R (R (R Z1733 u33 33) u38 38) u42 42)⟩,⟨(R (R Z2697 u84 84) u124 124),Z6827,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3493,Z7594,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3747,(R Z7750 u104 104),(R u65 Z62 65)⟩,⟨(R (R Z1044 u17 17) u22 22),Z5597,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u99 Z2015 99),Z6444,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u113 Z2946 113),(R Z7017 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z286 102),Z4767,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1297,Z5834,Z1297,Z1297⟩,⟨Z2326,Z6611,Z2326,Z2326⟩,⟨Z3190,(R (R Z7177 u82 82) u94 94),Z3190,Z3190⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5111,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1452,(R Z6058 u94 94),Z1452,Z1452⟩,⟨(R u113 Z2530 113),(R Z6731 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3316 u124 124),(R Z7351 u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5260 u20 20) u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u99 Z1808 99),(R Z6184 u82 82),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u113 Z2733 113),Z6847,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3557,(R (R Z7636 u94 94) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3799,(R Z7801 u104 104),(R u65 Z126 65)⟩,⟨Z1142,(R (R Z5688 u42 42) u106 106),Z1142,Z1142⟩,⟨(R Z2053 u38 38),(R Z6494 u94 94),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z7048 u82 82),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4816,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1324,Z5879,Z1324,Z1324⟩,⟨Z2364,(R Z6640 u104 104),Z2364,Z2364⟩,⟨Z3215,(R (R Z7231 u82 82) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u12 Z580 12),Z5152,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1506,Z6090,Z1506,Z1506⟩,⟨(R u113 Z2569 113),(R Z6761 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3373,Z7432,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5291 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1837,(R (R Z6208 u82 82) u104 104),Z1837,Z1837⟩,⟨(R u86 Z2788 86),Z6878,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3615,(R Z7667 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3845,(R Z7832 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5735 u42 42) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6527 u94 94),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u60 Z3073 60),(R Z7111 u104 104),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨(R Z401 u104 104),Z4865,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1366,(R Z5986 u94 94),Z1366,Z1366⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R (R Z7250 u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z645 79),Z5191,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6122,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6808,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3434,(R Z7471 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z767 15),Z5509,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6231 u82 82),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u127 Z2834 127),(R Z6912 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3666,Z7687,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3716,(R Z7725 u94 94),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z960,(R (R Z5559 u42 42) u106 106),Z960,Z960⟩,⟨(R u102 Z1969 102),Z6346,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u88 Z2898 88),(R Z6982 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z244,Z3884,Z244,Z244⟩,⟨(R Z1285 u81 81),Z5785,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6558,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3153 127),(R Z7152 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z5063 u20 20) u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u12 Z1406 12),Z6028,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R Z2504 u104 104),Z6707,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 (R u60 Z3269 60) 63),(R Z7292 u82 82),(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨Z694,(R (R Z5237 u20 20) u84 84),Z694,Z694⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),Z6158,(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,⟨(R u49 Z2701 49),(R (R Z6832 u94 94) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3500,(R Z7613 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,Z7754,(R u65 Z68 65)⟩,⟨(R u86 Z1051 86),Z5607,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2035,Z6454,Z2035,Z2035⟩,⟨(R u113 Z2955 113),(R Z7021 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4772 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1301,(R (R Z5842 u42 42) u106 106),Z1301,Z1301⟩,⟨Z2331,Z6619,Z2331,Z2331⟩,⟨Z3196,(R Z7194 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z550 79),Z5127,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,Z6063,Z1471,Z1471⟩,⟨Z2541,(R Z6741 u104 104),Z2541,Z2541⟩,⟨Z3321,Z7359,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5265 u20 20) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u99 (R Z1814 u97 97) 99),(R Z6188 u82 82),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R u113 Z2744 113),Z6860,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R Z7640 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3813,(R Z7820 u104 104),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u88 Z1156 88),Z5706,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2102,(R (R Z6506 u94 94) u104 104),Z2102,Z2102⟩,⟨(R u63 (R u60 Z3019 60) 63),(R Z7061 u104 104),(R u63 (R u60 Z3019 60) 63),(R u63 (R u60 Z3019 60) 63)⟩⟩,⟨⟨Z349,Z4823,Z349,Z349⟩,⟨(R Z1337 u94 94),Z5943,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6651 u104 104),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R Z3226 u94 94),(R Z7235 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u12 Z587 12),(R (R Z5165 u42 42) u106 106),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1513,Z6098,Z1513,Z1513⟩,⟨(R u113 Z2575 113),Z6774,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R Z7440 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R (R Z5295 u20 20) u42 42) u84 84) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u99 Z1847 99),(R Z6214 u82 82),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u86 Z2794 86),Z6889,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3619,(R Z7671 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3854,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1236,Z5749,Z1236,Z1236⟩,⟨(R Z2214 u35 35),Z6538,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u60 Z3084 60),Z7116,(R u60 Z3084 60),(R u60 Z3084 60)⟩⟩,⟨⟨(R u1 Z423 1),Z4882,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1375,Z5991,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6680,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7256 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5212 u20 20) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6128 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z6814,Z2647,Z2647⟩,⟨Z3451,Z7568,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z788 79),Z5517,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1897 u33 33),Z6264,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2846 127),Z6920,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3682,(R Z7692 u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3724,(R Z7730 u94 94),(R u1 Z38 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5568 u42 42) u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6410,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2917 49),(R Z6988 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4754,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1289,(R (R Z5819 u42 42) u106 106),Z1289,Z1289⟩,⟨(R (R Z2293 u76 76) u124 124),Z6564,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3164 127),(R Z7156 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5070 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1421,(R Z6034 u82 82),Z1421,Z1421⟩,⟨(R u49 Z2511 49),(R Z6714 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R Z7332 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z708,(R (R Z5243 u20 20) u84 84),Z708,Z708⟩,⟨(R u102 Z1757 102),Z6164,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2712 49),(R Z6836 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3519,(R Z7617 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3763,Z7762,(R u1 Z89 1)⟩,⟨(R Z1075 u81 81),Z5651,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2039,Z6470,Z2039,Z2039⟩,⟨Z2965,Z7030,Z2965,Z2965⟩⟩,⟨⟨Z300,(R (R (R (R Z4777 u20 20) u42 42) u84 84) u106 106),Z300,Z300⟩,⟨Z1305,(R (R Z5847 u42 42) u106 106),Z1305,Z1305⟩,⟨Z2343,Z6627,Z2343,Z2343⟩,⟨Z3200,(R (R Z7216 u82 82) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z557 79),Z5137,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,Z6078,Z1493,Z1493⟩,⟨(R u49 Z2545 49),(R Z6749 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R Z7381 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5271 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1829,(R Z6194 u82 82),Z1829,Z1829⟩,⟨Z2755,(R Z6866 u104 104),Z2755,Z2755⟩,⟨Z3591,Z7646,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3823,(R Z7824 u104 104),(R u12 Z152 12)⟩,⟨(R u88 Z1162 88),Z5714,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z6514 u94 94),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R u63 Z3031 63),(R Z7075 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z366,Z4837,Z366,Z366⟩,⟨Z1341,Z5958,Z1341,Z1341⟩,⟨(R u102 Z2382 102),Z6656,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3232 63),(R (R Z7240 u82 82) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u12 Z591 12),(R (R Z5172 u42 42) u106 106),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R Z1522 u22 22),(R Z6103 u82 82),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2596 49),Z6783,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,Z7448,Z3397,Z3397⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5306 u20 20) u84 84),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u99 Z1854 99),(R Z6219 u82 82),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6900,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3635,Z7679,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3862,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1257 u17 17),Z5765,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u99 Z2229 99),(R Z6542 u104 104),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u60 Z3091 60),(R (R Z7121 u94 94) u104 104),(R u60 Z3091 60),(R u60 Z3091 60)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4886 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,(R Z6004 u104 104),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6686,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7273 u82 82) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5222 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1628 u24 24),Z6139,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u60 Z2658 60),(R Z6818 u94 94),(R u60 Z2658 60),(R u60 Z2658 60)⟩,⟨Z3460,(R Z7578 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z885 u17 17) u20 20) u22 22),Z5528,(R (R (R Z885 u17 17) u20 20) u22 22),(R (R (R Z885 u17 17) u20 20) u22 22)⟩,⟨(R u102 Z1905 102),Z6302,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2852 127),(R Z6939 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3689,(R (R Z7705 u94 94) u104 104),Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32573 ok32573)
