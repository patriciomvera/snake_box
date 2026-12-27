import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s35039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 7969885255928744820796) (lf 57349)) (node (lf 25841543503883) (lf 1117005968225271886) (lf 25841543503883) (lf 25841543503883)) (node (lf 100344237589254090412032012) (lf 1116992771199762486) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577380161132323209296) (lf 7453376395475658784780) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1122437) (lf 3449251) (lf 990907372917112912) (lf 1122437)) (node (lf 64325524299827) (lf 1134986279256588304) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610181) (lf 1135043453861691476) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926621122665) (lf 7969939277134040809492) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570256915) (lf 138551552344104) (lf 5570256915) (lf 5570256915)) (node (lf 138001394393267) (lf 119852807749672) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725718605909) (lf 16376389748) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 115461338054716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698373275) (lf 918841538581725238) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504384708614) (lf 1135020364117164076) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 101164197019656) (lf 15638257831) (lf 15638257831)) (node (lf 3490065) (lf 891803991053746214) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1204359) (lf 3539287) (lf 891820483728162884) (lf 1204359)) (node (lf 59926403964941) (lf 1117012567442522202) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920481182758551566) (lf 1117004865827602496) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16846315699) (lf 93468420816916) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 119859854393379) (lf 9003056058540317540434) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 1116971880478834704) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 14966423564) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238745) (lf 108862791794726) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10182981059645083369476) (lf 117660831105068) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33539064504365) (lf 1117010363385823272) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241787937) (lf 122607895183416) (lf 6241787937) (lf 6241787937)) (node (lf 2056439) (lf 13288210502) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 102265520816186) (lf 270363) (lf 270363)) (node (lf 15638143113) (lf 819754093865517108) (lf 15638143113) (lf 15638143113)) (node (lf 16175145191) (lf 828737103596027912) (lf 16175145191) (lf 16175145191)) (node (lf 3391789) (lf 9003056036550084984874) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9463472261) (lf 3162467) (lf 8117513256112264724548) (lf 9463472261)) (node (lf 131403384971407) (lf 1080943082922639376) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418129) (lf 9298086866831360507980) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434676557187076642734132) (lf 7748380189865518874644) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1171471) (lf 89619862028304) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 5637505064) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 1004418175557320724) (lf 8120901717) (lf 8120901717)) (node (lf 8255266907) (lf 118758665027626) (lf 8255266907) (lf 8255266907))) (node (node (lf 1499287) (lf 927837191689322542) (lf 1499287) (lf 1499287)) (node (lf 1564859) (lf 1080962874132037676) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 1099000917913403462) (lf 1990885) (lf 1990885)) (node (lf 1056889) (lf 14764703824) (lf 1056889) (lf 1056889))) (node (node (lf 999903581216882830) (lf 13086916672) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 120410416455883) (lf 9150503893848021368884) (lf 120410416455883) (lf 120410416455883)) (node (lf 1126030764498567338) (lf 103363488743436) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3506487) (lf 882806687403638840) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 990900776921169990) (lf 13355835527)) (node (lf 102816619602099) (lf 810727103401459728) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089988771729391762) (lf 1135020364117213262) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147479) (lf 7305793440084505690132) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143082815497) (lf 102265520603176) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279136297) (lf 918834384642424872) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439131) (lf 14966898758) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366077) (lf 134152364916786) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14564139145) (lf 878304193998700596) (lf 14564139145) (lf 14564139145)) (node (lf 1728707) (lf 113254932676652) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1099000918718709842) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 15570141288) (lf 3326211) (lf 3326211))) (node (node (lf 127005875364007) (lf 1080976073842098252) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132458688581) (lf 9298276004821570879540) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449927759) (lf 828739302619283468) (lf 7449927759) (lf 7449927759)) (node (lf 3342661) (lf 945857084065988664) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548869) (lf 3211601) (lf 909830486070214716) (lf 548869)) (node (lf 90068884532267569981440010) (lf 117653516222499) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793800333) (lf 102260219052090) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 7969903243938975268876) (lf 1990771) (lf 1990771))) (node (node (lf 2885787659) (lf 3375485) (lf 118754504278096) (lf 2885787659)) (node (lf 64325255864341) (lf 8043699229632225706000) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 1004379691844468744) (lf 51132995510293) (lf 51132995510293)) (node (lf 66527500640313) (lf 9002956945263654748180) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013707411) (lf 100066497314860) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109995) (lf 112155823800360) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369933) (lf 1004421475300212774) (lf 8389369933) (lf 8389369933)) (node (lf 1056891) (lf 12617351228) (lf 1056891) (lf 1056891))) (node (node (lf 12684845197) (lf 963870386754863158) (lf 12684845197) (lf 12684845197)) (node (lf 15503909063) (lf 138546787287084) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 111059801817096) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 9002983976757023670310) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3359067) (lf 909834882237677636) (lf 1335435)) (node (lf 1351139265865949196) (lf 1135039060579942512) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 999912930287337614) (lf 1080977167783411776) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867123) (lf 107762072190996) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887797105876965343236) (lf 107212047745040) (lf 1044956067077619804) (lf 9887797105876965343236)) (node (lf 1098979476296319124) (lf 9298122862643030704144) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804116164807) (lf 122604942393356) (lf 135804116164807) (lf 135804116164807)) (node (lf 136904835801273) (lf 118758396592166) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12147925139) (lf 131954482479148) (lf 12147925139) (lf 12147925139)) (node (lf 68723839311925) (lf 1135043453861691432) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585317652275527712) (lf 122608163618876) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 2023663) (lf 127556637229126) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 981886984287633466) (lf 221199) (lf 221199)) (node (lf 1044953874094915720) (lf 9150422829054728552500) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16712016101) (lf 9002839845076273135624) (lf 16712016101) (lf 16712016101)) (node (lf 3408175) (lf 7748515314347014651954) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 8117540277710028996676) (lf 13221601413)) (node (lf 1425552) (lf 837748699420786704) (lf 1425552) (lf 1425552)) (node (lf 50033618231379) (lf 1117004865827668044) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 7231925398996240449556) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301985295) (lf 1080971122617221136) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418967) (lf 138546786959400) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711885015) (lf 12819152934) (lf 16711885015) (lf 16711885015)) (node (lf 16980599019) (lf 134151828045866) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 963865988708352046) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 100059853537324) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 1004423676739420234) (lf 1990887) (lf 1990887)) (node (lf 1056833) (lf 118761349382226) (lf 1056833) (lf 1056833))) (node (node (lf 319523) (lf 131952334995520) (lf 319523) (lf 319523)) (node (lf 120410282221707) (lf 9150512901047276126260) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722466349) (lf 9395896332) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375425) (lf 882806689282687032) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 972888576092667978) (lf 7305658333200028598407)) (node (lf 133603213615283) (lf 819734301314039824) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369477) (lf 8855419053356566134862) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130791) (lf 7969876226739257507860) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035389081661512728588) (lf 112161125400616) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524816023593) (lf 1116992771199516712) (lf 66524816023593) (lf 66524816023593)) (node (lf 120410684874907) (lf 1826896) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 111063023042616) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118759605059720) (lf 927848737702264884) (lf 118759605059720) (lf 118759605059720)) (node (lf 11953940561512599404548) (lf 136347495432236) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443580645) (lf 122610311331932) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 6789203551122010554406) (lf 3178761) (lf 3178761))) (node (node (lf 1035923583015338118) (lf 1135019267223158860) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458688525) (lf 918834384642506806) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194319) (lf 7305757406889440149516) (lf 16175194319) (lf 16175194319)) (node (lf 3260743) (lf 9003002001051137835064) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286739) (lf 3195219) (lf 1098981670956695612) (lf 286739)) (node (lf 129205167022219) (lf 136352529055828) (lf 129205167022219) (lf 129205167022219)) (node (lf 120960038027404) (lf 9298077849736501100602) (lf 120960038027404) (lf 120960038027404)) (node (lf 7718199347) (lf 972854491232206860) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 3539325) (lf 127550597431376) (lf 10403029131)) (node (lf 101716973740181) (lf 927820693713305616) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632852) (lf 1004413776705437704) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445145505848) (lf 990873289130475540) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013756563) (lf 13086752812) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 113255335444520) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 1099000916034355242) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 13153992772) (lf 1007727) (lf 1007727))) (node (node (lf 14832279693) (lf 1135007172595253302) (lf 14832279693) (lf 14832279693)) (node (lf 15637995717) (lf 9150395804158429397038) (lf 15637995717) (lf 15637995717)) (node (lf 66528037642341) (lf 120955406614536) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522847) (lf 7231952432688632627242) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 909834884116725828) (lf 7158066364012550996100)) (node (lf 11142328850567594819598) (lf 810727101253877776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436465229) (lf 136347495596096) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867093) (lf 115458653700116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731940491) (lf 837759150552727568) (lf 9731940491) (lf 9731940491)) (node (lf 31339772796967) (lf 9298275985030361579536) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 1099000914021089292) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9187586568371679461560) (lf 134151559610406) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12147925125) (lf 810743601377476654) (lf 12147925125) (lf 12147925125)) (node (lf 139100906021045) (lf 1116988373152940076) (lf 139100906021045) (lf 139100906021045)) (node (lf 843877) (lf 1004418178778546244) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 115462277578826) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 1116999922454822970) (lf 1269903) (lf 1269903)) (node (lf 50033081294923) (lf 963869282075672628) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742795) (lf 1098953083654373384) (lf 7315742795) (lf 7315742795)) (node (lf 3522863) (lf 990889781804892210) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617319431) (lf 3260777) (lf 990899677409542212) (lf 2617319431)) (node (lf 16107552912) (lf 79170474704912) (lf 16107552912) (lf 16107552912)) (node (lf 63228026216531) (lf 8855419052257054507084) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863588) (lf 8117396136133673811988) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892722831) (lf 1135014318145765392) (lf 13892722831) (lf 13892722831)) (node (lf 9076653869361651826838) (lf 98960341893160) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278171) (lf 12819251250) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315707) (lf 108863597101106) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416376981) (lf 1080959579020197934) (lf 12416376981) (lf 12416376981)) (node (lf 1597507) (lf 1116992771199516716) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 122610042732624) (lf 1925315) (lf 1925315)) (node (lf 141304157634800) (lf 134154512400466) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1400995) (lf 138551552344128) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 1116991671688134708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016382146554406048989228) (lf 127552744914956) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506497) (lf 8560199078488010473528) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061023700435124228) (lf 3195253) (lf 1098989367538090058) (lf 9740061023700435124228)) (node (lf 8929043885775664726162) (lf 837748699823554576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045651) (lf 981902372551442516) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 7748524305053594992660) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956877) (lf 117658683621416) (lf 9731956877) (lf 9731956877)) (node (lf 16711622837) (lf 102260219002920) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 14967046232) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245757) (lf 120958627840056) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269907) (lf 1116991674574110772) (lf 1269907) (lf 1269907)) (node (lf 13758931077) (lf 963882476215304236) (lf 13758931077) (lf 13758931077)) (node (lf 1892455) (lf 6789032397843495747592) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 828753596270444582) (lf 3293449) (lf 3293449))) (node (node (lf 57728185999399) (lf 113262784577614) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 1135007169977516086) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 7305793435686459179020) (lf 16040911055) (lf 16040911055)) (node (lf 3195211) (lf 7305793462074738245692) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 9002983988851651575868) (lf 1204357)) (node (lf 1053944578863022218) (lf 1117010368419266646) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523139655) (lf 112155823800384) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662515) (lf 9002956940865608237068) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 3506559) (lf 9002984000946279481426) (lf 13624270987)) (node (lf 134702322573461) (lf 9150512881256066826256) (lf 134702322573461) (lf 134702322573461)) (node (lf 47834326425623) (lf 1004423672310235144) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456441) (lf 97867675353126) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1220629) (lf 113262784528428) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 117653516222504) (lf 1548349) (lf 1548349)) (node (lf 1827031) (lf 1099000916571226162) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 127556503011396) (lf 2105591) (lf 2105591))) (node (node (lf 120956615032972) (lf 918836589504331834) (lf 120956615032972) (lf 120956615032972)) (node (lf 15637995657) (lf 981880382318706734) (lf 15637995657) (lf 15637995657)) (node (lf 13282196222757368004648) (lf 6789149491433807593480) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3424553) (lf 8117513241818613563434) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630585349) (lf 3473761) (lf 990899676335702084) (lf 4630585349)) (node (lf 11745419407) (lf 918813493921382416) (lf 11745419407) (lf 11745419407)) (node (lf 5436465169) (lf 7896134317226884448332) (lf 5436465169) (lf 5436465169)) (node (lf 68727329169461) (lf 9932996628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112709673787525) (lf 918823943845543952) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104730989123407757334) (lf 102258474057768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 1004410478975811604) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 108863060230186) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838659603) (lf 95668450885678) (lf 5838659603) (lf 5838659603)) (node (lf 532543) (lf 918833285130780716) (lf 532543) (lf 532543)) (node (lf 942187) (lf 1004413780866187334) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 13556875338) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 112163272884288) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385855918146) (lf 7600977391653600460852) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943787) (lf 91268860657676) (lf 16040943787) (lf 16040943787)) (node (lf 3375413) (lf 8117414170323392626744) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134560903) (lf 3195245) (lf 972886377069412422) (lf 10134560903)) (node (lf 30240126951443) (lf 7527055287578597376016) (lf 30240126951443) (lf 30240126951443)) (node (lf 102158438020455122562727954) (lf 963883575726997582) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135041812513980596) (lf 7305757411287486660628) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892706439) (lf 98966985670696) (lf 13892706439) (lf 13892706439)) (node (lf 31339772813353) (lf 1116991671687872552) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388745191374874) (lf 12819333180) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9298289549712696230074) (lf 118759201898546) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14564139159) (lf 1135002774548742190) (lf 14564139159) (lf 14564139159)) (node (lf 680003) (lf 102260219002924) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 1004421478253002834) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 134154915053656) (lf 3252619) (lf 3252619))) (node (node (lf 56628540203047) (lf 112163272949836) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 9150566944242804670516) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 8560036924712169029644) (lf 1957999) (lf 1957999)) (node (lf 3195205) (lf 1044936275599687736) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9731907719) (lf 3252619) (lf 990902975944425546) (lf 9731907719)) (node (lf 33538930286643) (lf 927820693310537744) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158293) (lf 1117012562409111636) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 972858889278717972) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 131952334995496) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 112155286831144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869909) (lf 15571083368) (lf 6241869909) (lf 6241869909)) (node (lf 141304224522429) (lf 107764756545596) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627475) (lf 878304194132918326) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 1135019264605519916) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 6789068426640514777096) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 846767994779959334) (lf 3293453) (lf 3293453))) (node (node (lf 10920940896786378440712) (lf 981897981551394894) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59929625468997) (lf 9150512902146787754038) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 7969876222341210996748) (lf 1974385) (lf 1974385)) (node (lf 3375437) (lf 8117450201319434911804) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 7748542341442337062972) (lf 90117)) (node (lf 32438613270539) (lf 1117005970372755534) (lf 32438613270539) (lf 32438613270539)) (node (lf 121509793849541) (lf 1135007169977679926) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194345) (lf 891789699281633292) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187977) (lf 3539321) (lf 115455969345616) (lf 1187977)) (node (lf 64324987412501) (lf 7600977371862391160848) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972254741) (lf 9298140915524447191126) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306077785) (lf 8117513229723985657876) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5570453523) (lf 95668450738220) (lf 5570453523) (lf 5570453523)) (node (lf 103916399583387) (lf 136347495432232) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605901) (lf 860288695038050342) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606779068) (lf 118759872987196) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10403094669) (lf 927841589735833654) (lf 10403094669) (lf 10403094669)) (node (lf 14430101703) (lf 117653516222508) (lf 14430101703) (lf 14430101703)) (node (lf 16040911047) (lf 103363220307976) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 972868784883367974) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335431) (lf 3178841) (lf 7748524331441874059332) (lf 1335431)) (node (lf 59927477723149) (lf 1135026965952036954) (lf 59927477723149) (lf 59927477723149)) (node (lf 12322920481182758518798) (lf 1135019264605519936) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16309182643) (lf 97866467393556) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 138551552344099) (lf 1098993765584830546) (lf 1155085)) (node (lf 846777897163571348) (lf 1134986279256752144) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 135804250415315) (lf 1004410478438940684) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641238713) (lf 111061815083046) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182981059645083369476) (lf 119857706909740) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 68723570860085) (lf 1135024762163740712) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657772625) (lf 1004418177973239864) (lf 8657772625) (lf 8657772625)) (node (lf 2056431) (lf 115462009143366) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 107214866645050) (lf 270359) (lf 270359)) (node (lf 127557845958852) (lf 9150404814656219037748) (lf 127557845958852) (lf 127557845958852)) (node (lf 16712016103) (lf 7748461248061741924360) (lf 16712016103) (lf 16712016103)) (node (lf 3457325) (lf 6936804531906789441586) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 8560235113882099269700) (lf 10000343173)) (node (lf 131403384938639) (lf 1116971880478474256) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965201) (lf 963882476215369804) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028083) (lf 7969741118750436147220) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3154255887) (lf 107212048072720) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669479) (lf 117653515894824) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248486510676) (lf 1004421474092253204) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8255266875) (lf 120957688315946) (lf 8255266875) (lf 8255266875))) (node (node (lf 1761431) (lf 927848737299611694) (lf 1761431) (lf 1761431)) (node (lf 1564855) (lf 1116991671687872556) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 122609103142986) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 15570108496) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346513) (lf 117660831105088) (lf 4362346513) (lf 4362346513)) (node (lf 129206509478091) (lf 9298077846437966217268) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930667) (lf 107761535320076) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359035) (lf 7748515317645549535288) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208417415) (lf 3375473) (lf 9003002008747719229510) (lf 11208417415)) (node (lf 100617462112403) (lf 8855247882485865283600) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970752647314) (lf 8855401038958056620110) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147447) (lf 7453367392674450538516) (lf 8121147447) (lf 8121147447))) (node (node (lf 44531361882121) (lf 107214866432040) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737953542185) (lf 927841584031383592) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003542139083) (lf 13557555274) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 103366441533496) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101165137297544) (lf 107214463828020) (lf 101165137297544) (lf 101165137297544)) (node (lf 1613893) (lf 5637668908) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1004423677678944344) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 134155988795496) (lf 3350935) (lf 3350935))) (node (node (lf 127005875298439) (lf 1117004868713644108) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928551710789) (lf 837769590544482358) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 8117396131735627300876) (lf 7449731119) (lf 7449731119)) (node (lf 3162439) (lf 9002956965054864048184) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 90119) (lf 3244369) (lf 972880879511273532) (lf 90119)) (node (lf 102816082649227) (lf 117660831105108) (lf 102816082649227) (lf 102816082649227)) (node (lf 120960038027460) (lf 981886979388473402) (lf 120960038027460) (lf 120960038027460)) (node (lf 7852679251) (lf 8117477196528920117260) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033271307) (lf 3391869) (lf 1098997064119550032) (lf 5033271307)) (node (lf 64325524299797) (lf 8855355968876922372112) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045589) (lf 1004384089891045384) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950943320) (lf 8117540251321749930004) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161191059) (lf 107214597963820) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109979) (lf 1080976068271767592) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556749) (lf 1099000915765919782) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056887) (lf 134153036005436) (lf 1056887) (lf 1056887))) (node (node (lf 14832328845) (lf 963877534855512118) (lf 14832328845) (lf 14832328845)) (node (lf 14430036103) (lf 1117010363385823276) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 9127460872) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 990883184735125542) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3391835) (lf 7748542345840383574084) (lf 1597579)) (node (lf 1433647) (lf 1135043456478969976) (lf 1433647) (lf 1433647)) (node (lf 1071978770998050958) (lf 1117005965339246656) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528306159701) (lf 108861583835156) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 81000834017446539126980612) (lf 783715955024183312) (lf 1098999263142969436) (lf 81000834017446539126980612)) (node (lf 1098981675319574676) (lf 8855419019271705673744) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116164759) (lf 1004418175020449804) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812360920) (lf 120957419880486) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12147925139) (lf 136350381572140) (lf 12147925139) (lf 12147925139)) (node (lf 68723839311917) (lf 837765192095219756) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585337443753328672) (lf 1004411581708681284) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2023647) (lf 13288439878) (lf 2023647) (lf 2023647))) (node (node (lf 516111) (lf 981891933633462330) (lf 516111) (lf 516111)) (node (lf 127557845958792) (lf 9297996781644673400884) (lf 127557845958792) (lf 127557845958792)) (node (lf 16712081641) (lf 8117414143935113560072) (lf 16712081641) (lf 16712081641)) (node (lf 3440943) (lf 8117459203021131530290) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 972885278900027460) (lf 13221666949)) (node (lf 1966254) (lf 79169132527632) (lf 1966254) (lf 1966254)) (node (lf 47834460741651) (lf 1135019264605585484) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104933028021) (lf 7748434233061047418900) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956875) (lf 1116982327450206224) (lf 9731956875) (lf 9731956875)) (node (lf 7010591510958326464662) (lf 95661806960680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040025) (lf 14966636582) (lf 2040025) (lf 2040025)) (node (lf 16980599003) (lf 101167015591986) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 963877534318641198) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 918834384642424876) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 122609103372362) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 120960372670546) (lf 17249050873) (lf 17249050873))) (node (node (lf 352291) (lf 131954482479168) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 963869282075836468) (lf 120410416439435) (lf 120410416439435)) (node (lf 68726792233005) (lf 115458116829196) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408193) (lf 9002893914660080746552) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3506545) (lf 990902974870585418) (lf 1122313)) (node (lf 102816619585683) (lf 7896026197850478526480) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610195) (lf 9298140911126400680014) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130775) (lf 8117450179329202356244) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035389081661512728584) (lf 113260637044776) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12416639157) (lf 1135007169977434152) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855771) (lf 14094426194) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 12348686392) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118759605043336) (lf 107214463991860) (lf 118759605043336) (lf 118759605043336)) (node (lf 11953940565910645915652) (lf 138546787123244) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 134155384815724) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 8117369124431514189862) (lf 3211529) (lf 3211529))) (node (node (lf 1035927981061849222) (lf 1135019269370642508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710733) (lf 927841584031465526) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194287) (lf 846753701128798220) (lf 16175194287) (lf 16175194287)) (node (lf 3293511) (lf 1044936275868319800) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 7969939299124273365052) (lf 77978150488493595035746308)) (node (lf 837765199679471754) (lf 138551552344148) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 990904631520952460) (lf 9298086856935755857978) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 990868890010124300) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 3359103) (lf 1099005860212703312) (lf 11476770955)) (node (lf 134702591025331) (lf 7896134284241535614992) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 122604673957896) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 9003001981259928535060) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161240211) (lf 112161125400620) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 1080977167783411752) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353229) (lf 1004410480989077554) (lf 16980353229) (lf 16980353229)) (node (lf 974959) (lf 115461874925636) (lf 974959) (lf 974959))) (node (node (lf 14832607381) (lf 1135014320695902262) (lf 14832607381) (lf 14832607381)) (node (lf 13356277897) (lf 837765192497971246) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642281) (lf 127552476479496) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 8560118005998136262698) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3375457) (lf 9002920942854914785348) (lf 1089541)) (node (lf 11745452199) (lf 819734300642836496) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434573) (lf 1135026961187029056) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727597867061) (lf 118757188632596) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112709673787531) (lf 878304191582781456) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633258023) (lf 95660598984744) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 12819005460) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302006923448) (lf 101166478721066) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12147925125) (lf 878300895061114926) (lf 12147925125) (lf 12147925125)) (node (lf 16980091067) (lf 819754091852234796) (lf 16980091067) (lf 16980091067)) (node (lf 876645) (lf 1004421477313478724) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 118760812511306) (lf 1827007) (lf 1827007))) (node (node (lf 1564827) (lf 1135009371618508858) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 981883680853590068) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 9002956938666584981512) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 9003001997752602951730) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 9003002007648207601732) (lf 4764803079)) (node (lf 1966224) (lf 1080943082922672144) (lf 1966224) (lf 1966224)) (node (lf 63228026183699) (lf 9298140910026889052236) (lf 63228026183699) (lf 63228026183699)) (node (lf 9298276040563618513076) (lf 828743702544842772) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11745222795) (lf 10939105320) (lf 11745222795) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 918833285130780712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072694859) (lf 14966734898) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 111062620389426) (lf 16846250203) (lf 16846250203))) (node (node (lf 14563860629) (lf 1080971124630487086) (lf 14563860629) (lf 14563860629)) (node (lf 565315) (lf 102258876825644) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 122610311200848) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 120960775323736) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 927853684363739212) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 1135006070466052148) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824881924623630434348) (lf 9396125708) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3522881) (lf 909828287046959160) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188972292462395396) (lf 3228021) (lf 8117513259410799607882) (lf 1188972292462395396)) (node (lf 8929061900174174208146) (lf 9150422809263519252496) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995624981) (lf 1080981565829988436) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 9002902902068126203924) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956873) (lf 117660831105064) (lf 9731956873) (lf 9731956873)) (node (lf 136351858475188) (lf 963872580610506792) (lf 136351858475188) (lf 136351858475188)) (node (lf 9224371956933029609626) (lf 14765514844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067049149) (lf 127555697705016) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269899) (lf 1116999922052169780) (lf 1269899) (lf 1269899)) (node (lf 1026932878448541828) (lf 981896874993221676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 630578719991365640) (lf 7047274567) (lf 7047274567)) (node (lf 3326217) (lf 828753598149492774) (lf 3326217) (lf 3326217))) (node (node (lf 57727112241161) (lf 963883580894396494) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625501773) (lf 918834385179476022) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911023) (lf 7453367388276404027404) (lf 16040911023) (lf 16040911023)) (node (lf 3244363) (lf 7453367414664683094076) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 9003002003250161090620) (lf 1335429)) (node (lf 8633913991695749628042) (lf 1135024764781297750) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 61028331806791) (lf 963882476215304256) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880275) (lf 972854492574449676) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 107214866432035) (lf 8560280157574954451026) (lf 11476885643)) (node (lf 103916265447573) (lf 963849490866536464) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788998) (lf 122604674187272) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303956283625) (lf 101166210285606) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1243022085866012676) (lf 10939433004) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 35738222026805) (lf 119852807913512) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827023) (lf 1004410481391730744) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 13154222148) (lf 2105583) (lf 2105583))) (node (node (lf 120958896783508) (lf 918841538850160698) (lf 120958896783508) (lf 120958896783508)) (node (lf 15638143173) (lf 7600977388355065577518) (lf 15638143173) (lf 15638143173)) (node (lf 13282196226605860044840) (lf 6789167505832317108232) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3162411) (lf 9002956957358282653738) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3490145) (lf 107759387934788) (lf 1409392645)) (node (lf 16040452263) (lf 927820693310341136) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434513) (lf 8043708269816829296716) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434676557187077582389332) (lf 134150351650836) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13758505101) (lf 918841536031588368) (lf 13758505101) (lf 13758505101)) (node (lf 101717107957927) (lf 4295327784) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 1004411578487455764) (lf 5973401685) (lf 5973401685)) (node (lf 8389615675) (lf 111062083518506) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 107214061174830) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 98961684070444) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 122608834707526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 134153975529546) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826967) (lf 113260637044800) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 918833285667848244) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 93467883945996) (lf 16846250187) (lf 16846250187)) (node (lf 3359031) (lf 8560136028093227171896) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 1098987168514834502) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 7600842263873569800208) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361344659) (lf 981897974504915022) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982748852) (lf 7748479269057321205780) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 13892968591) (lf 107214463729704) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136309) (lf 1135006070465789992) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388745191309338) (lf 14966816828) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2072701) (lf 120958225186866) (lf 2072701) (lf 2072701))) (node (node (lf 12416360585) (lf 1135014320159031342) (lf 12416360585) (lf 12416360585)) (node (lf 1614019) (lf 981886979388424236) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 1004423677276291154) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 127558113624156) (lf 3285391) (lf 3285391))) (node (node (lf 88859811084653856798556166) (lf 963882483530252364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140427) (lf 9298140896832749518900) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584211023) (lf 765688907835981836) (lf 7584211023) (lf 7584211023)) (node (lf 3227973) (lf 101162318168120) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9731907719) (lf 3375481) (lf 9003002010946742485066) (lf 9731907719)) (node (lf 31339638579221) (lf 79170474868752) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076869) (lf 1135026961187029076) (lf 51133264076869) (lf 51133264076869)) (node (lf 2039929) (lf 990873288056635412) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 136350381572136) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 113254932676648) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869901) (lf 1564780) (lf 6241869901) (lf 6241869901)) (node (lf 139104664395965) (lf 108864268189756) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698111123) (lf 100066497396790) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504854511682) (lf 113255335444524) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040927463) (lf 91268592222216) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 7748515307749944885286) (lf 3326221) (lf 3326221))) (node (node (lf 1333122668064743432) (lf 1080977167783411747) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 51132458639373) (lf 9298086854736732602422) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856913489) (lf 8117450174931155845132) (lf 62129856913489) (lf 62129856913489)) (node (lf 3457357) (lf 882808888305942588) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155653) (lf 3539279) (lf 7969903270327254335548) (lf 155653)) (node (lf 90068884478223274941366282) (lf 1135020366734786638) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 918836583665762362) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952553) (lf 909804095912099852) (lf 17248952553) (lf 17248952553))) (node (node (lf 1138699) (lf 3187075) (lf 1098993765584617552) (lf 1138699)) (node (lf 33538930286613) (lf 918813494458548240) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327403610133) (lf 1826879) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306077753) (lf 8560235087493820203028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10134659219) (lf 107214061027372) (lf 10134659219) (lf 10134659219)) (node (lf 138001394393259) (lf 138546787123240) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241820749) (lf 1004413778718703654) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054572732) (lf 120958896275516) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12684845205) (lf 927848737836482614) (lf 12684845205) (lf 12684845205)) (node (lf 15503843527) (lf 119852807913516) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 107761266884616) (lf 16040911015) (lf 16040911015)) (node (lf 3227925) (lf 1044926379995037734) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3277145) (lf 891820485607211076) (lf 1597575)) (node (lf 1351112876580225036) (lf 1117024662070427760) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12322920480632667160590) (lf 113255335444544) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9224480056519836713138) (lf 101165002326036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42334217707533) (lf 89619861667856) (lf 9003002018643323879512) (lf 42334217707533)) (node (lf 1098981675520925874) (lf 8855401004873196158992) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 119311441748119) (lf 1004411577950584844) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 11140726822) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1243039680132456452) (lf 119859854393388) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 68723570860077) (lf 1117012562409111592) (lf 68723570860077) (lf 68723570860077)) (node (lf 5973352481) (lf 1004421476508172344) (lf 5973352481) (lf 5973352481)) (node (lf 2056415) (lf 118760544075846) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 963872585778118714) (lf 270351) (lf 270351)) (node (lf 118760544960648) (lf 837768491032854580) (lf 118760544960648) (lf 118760544960648)) (node (lf 136905372803301) (lf 8560117987306438590472) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522861) (lf 7231952437086679138354) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221568645) (lf 3260771) (lf 945863681135755332) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 1134986279256391696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226540220432) (lf 981896874993287244) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 136905641320629) (lf 9002758786880050085908) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301739535) (lf 963877532305375248) (lf 5301739535) (lf 5301739535)) (node (lf 100617327796375) (lf 119852807585832) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 122605479493652) (lf 16711885015) (lf 16711885015)) (node (lf 8255135803) (lf 127554758180906) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 95668451049518) (lf 12282159251) (lf 12282159251)) (node (lf 1564847) (lf 1135006070465789996) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 1004418179181199434) (lf 1876131) (lf 1876131)) (node (lf 1056881) (lf 884816) (lf 1056881) (lf 1056881))) (node (node (lf 270353) (lf 119857706909760) (lf 270353) (lf 270353)) (node (lf 113813212455051) (lf 927840484922605620) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930637) (lf 108861046964236) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391803) (lf 8117450199120411656248) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355901063) (lf 3408241) (lf 9003056051943247773766) (lf 13355901063)) (node (lf 133602945179827) (lf 9150395787665754980368) (lf 133602945179827) (lf 133602945179827)) (node (lf 8929206034056095482002) (lf 9150548944137946316878) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 882786896194338836) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035172900632860393480) (lf 10939269160) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023605) (lf 100061195714600) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 14966931530) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 107764488110136) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 118757323341960) (lf 918841538447507508) (lf 118757323341960) (lf 118757323341960)) (node (lf 11953940565911115702338) (lf 117653516058668) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7315693637) (lf 122610042896472) (lf 7315693637) (lf 7315693637)) (node (lf 3482023) (lf 16375513196) (lf 3482023) (lf 3482023))) (node (node (lf 819750800901554310) (lf 1117004870861127756) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 837769591886659638) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 8560117989505461846028) (lf 16175194347) (lf 16175194347)) (node (lf 3211591) (lf 8560280143281303289912) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155655) (lf 3342673) (lf 990895278289190972) (lf 155655)) (node (lf 129205167055019) (lf 119859854393428) (lf 129205167055019) (lf 129205167055019)) (node (lf 990904631520952460) (lf 1135009369000771642) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 909804097791148044) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 3416479) (lf 120953527566416) (lf 5033517067)) (node (lf 11363716799950966136882) (lf 9150503874056812068880) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327135043605) (lf 12818907144) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950812216) (lf 972858890620960788) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013723795) (lf 102265520603180) (lf 12013723795) (lf 12013723795)) (node (lf 138001260044443) (lf 1117004865827602472) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053766861) (lf 1004410480452206634) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056879) (lf 108864805060676) (lf 1056879) (lf 1056879))) (node (node (lf 14832607387) (lf 981891933365026870) (lf 14832607387) (lf 14832607387)) (node (lf 8486466157489704943750) (lf 1135026961187029036) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 115457848393736) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 9003056034351061729318) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3473755) (lf 7969903274725300846660) (lf 1335443)) (node (lf 61026049810471) (lf 1135043458626453624) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998018190) (lf 1135020364117164096) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727329415253) (lf 111060607123476) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9887797121270128132100) (lf 878297594512916496) (lf 1099005860212736104) (lf 9887797121270128132100)) (node (lf 1098981675520925844) (lf 9298140877041540218896) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 135804116066455) (lf 1004421473555382284) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360888) (lf 127554489745446) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220741) (lf 136352529055788) (lf 1220741) (lf 1220741)) (node (lf 68723570810925) (lf 95661806960684) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585337443753263136) (lf 1004413780731969604) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 2023615) (lf 134153707094086) (lf 2023615) (lf 2023615))) (node (node (lf 10551816850932691550222) (lf 1080966176089964602) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 127557845942408) (lf 918833285130879028) (lf 127557845942408) (lf 127557845942408)) (node (lf 1117024664621465828) (lf 990866690986868744) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3457327) (lf 945853783786258482) (lf 3457327) (lf 3457327)))) (node (node (node (lf 882786900221427845) (lf 3211625) (lf 9002983993249698086980) (lf 882786900221427845)) (node (lf 16107552912) (lf 918813493921415184) (lf 16107552912) (lf 16107552912)) (node (lf 63228026200147) (lf 8855401037858544992332) (lf 63228026200147) (lf 63228026200147)) (node (lf 136905641205941) (lf 7231952420594004721684) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9731956871) (lf 1116999919636250640) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925158) (lf 918829986595848232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 12819185706) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 103366038880306) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 981880387217866798) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 100061195714604) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 1099000918181838922) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 127557442535506) (lf 17249050865) (lf 17249050865))) (node (node (lf 417827) (lf 136352529055808) (lf 417827) (lf 417827)) (node (lf 8634058124478226456770) (lf 981883680853753908) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630988) (lf 118756651761676) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3440961) (lf 909828285167910968) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541129293831) (lf 3539313) (lf 1044946171204337738) (lf 22541129293831)) (node (lf 6863008549520194945170) (lf 9150404794865009737744) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369429) (lf 9150666037728258162766) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 8560172037099036901396) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035389081661512712200) (lf 10939433000) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 136901614297269) (lf 102258876825640) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029675210) (lf 14966997074) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 115461069619256) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269787) (lf 963877534721294388) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 927853678659469356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 76974940848136) (lf 16443547845) (lf 16443547845)) (node (lf 3227913) (lf 6936804525309719674918) (lf 3227913) (lf 3227913))) (node (node (lf 8486322024707295297670) (lf 113255335444515) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140421) (lf 100061195796534) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943823) (lf 7748479264659274694668) (lf 16040943823) (lf 16040943823)) (node (lf 3342663) (lf 9003056044246666379320) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 9002956967253887303740) (lf 1106053)) (node (lf 1053944579064422562) (lf 981902379597906006) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120960037978252) (lf 1135009369000935482) (lf 120960037978252) (lf 120960037978252)) (node (lf 16846332147) (lf 76973062357004) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 3383707) (lf 134148204101712) (lf 13624254603)) (node (lf 103915996995733) (lf 8043708236831480463376) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587207) (lf 1004418174752014344) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554793) (lf 9003056024455457079316) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161436819) (lf 112163272884268) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150619963546) (lf 1117005965339246632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553297944780) (lf 122607492530226) (lf 138553297944780) (lf 138553297944780)) (node (lf 14093889000144529899582) (lf 118760409858116) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 14832607373) (lf 102265520652346) (lf 14832607373) (lf 14832607373)) (node (lf 15638143175) (lf 7527109347266800336942) (lf 15638143175) (lf 15638143175)) (node (lf 13282196226605860044900) (lf 9127690248) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309863) (lf 846770193803214890) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3408225) (lf 945863679390908484) (lf 872488965)) (node (lf 11745452175) (lf 837748699420753936) (lf 11745452175) (lf 11745452175)) (node (lf 44535523155985) (lf 1135043453861691456) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528306045013) (lf 120956211920916) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13758472331) (lf 89619861864464) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855654) (lf 98959536521256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 14966489108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854496202495295672) (lf 103365502009386) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1237015) (lf 878301994572759086) (lf 1237015) (lf 1237015)) (node (lf 16980091061) (lf 837768490630152236) (lf 16980091061) (lf 16980091061)) (node (lf 876647) (lf 122608700719172) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 120959835799626) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 1135014320964337722) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 1116991671687970868) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 81373255860236) (lf 7181262891) (lf 7181262891)) (node (lf 3309875) (lf 7231970454783723536440) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4765048839) (lf 3342697) (lf 909835983628353606) (lf 4765048839)) (node (lf 1466419) (lf 1116971880478507024) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222141603906) (lf 9150666036628746534988) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135043461982863540) (lf 9002839851673342902292) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 13892706443) (lf 95668450738216) (lf 13892706443) (lf 13892706443)) (node (lf 1515577) (lf 927840484519739432) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374922) (lf 12819300408) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16846250171) (lf 11946033202) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416376969) (lf 1116988376039227438) (lf 12416376969) (lf 12416376969)) (node (lf 581699) (lf 918836583665713196) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 14966161488) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 127557845188696) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 927853686511222860) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 8855401024664405458996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824868412175078228012) (lf 134149814779916) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3547567) (lf 972878680488017976) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972292932182022) (lf 3277173) (lf 945866979670638666) (lf 1188972292932182022)) (node (lf 8929061901273685835922) (lf 9297996761853464100880) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158341) (lf 1117010363385823316) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 7748542319452104507412) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940489) (lf 119857706909736) (lf 9731940489) (lf 9731940489)) (node (lf 1531963) (lf 1116994970222805032) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 14967079004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 12348915768) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1532059) (lf 1135014320561684532) (lf 1532059) (lf 1532059)) (node (lf 1630279) (lf 1080976068271767596) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 8559919828922833928200) (lf 7047274535) (lf 7047274535)) (node (lf 3178765) (lf 9002839861568947552294) (lf 3178765) (lf 3178765))) (node (node (lf 57728185999369) (lf 963883583041880142) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132727140365) (lf 9150503894947532996662) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040714415) (lf 882782498147827724) (lf 16040714415) (lf 16040714415)) (node (lf 3293515) (lf 7748515319844572790844) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 9003056046445689634876) (lf 1597573)) (node (lf 33538124898317) (lf 1135024766928781398) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197556295) (lf 981896874993221696) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 990868891083964428) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 13086916643) (lf 990907373990936658) (lf 13624369291)) (node (lf 134702859493557) (lf 981863889644453904) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104419557713788950) (lf 1099000913752653832) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956283609) (lf 103365233573926) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1243039678052057092) (lf 13086916652) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738222026797) (lf 136347495596072) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241853521) (lf 1004411580903374904) (lf 6241853521) (lf 6241853521)) (node (lf 2105567) (lf 134153572876356) (lf 2105567) (lf 2105567))) (node (node (lf 120958896783500) (lf 927843788759089210) (lf 120958896783500) (lf 120958896783500)) (node (lf 14564237449) (lf 6863008549512073887796) (lf 14564237449) (lf 14564237449)) (node (lf 13282196226605860028456) (lf 6936804508817045258248) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309867) (lf 990885383758381098) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 1098986069003206724) (lf 4630618117)) (node (lf 16040452239) (lf 79170474672144) (lf 16040452239) (lf 16040452239)) (node (lf 7583965261) (lf 8855365009061525962828) (lf 7583965261) (lf 7583965261)) (node (lf 112434528969722038816768052) (lf 6789149498030877360148) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13758472325) (lf 927831143100301328) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957911) (lf 112155286667304) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882133) (lf 1004413777510744084) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255332443) (lf 11409162282) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237139) (lf 918829992434565166) (lf 1237139) (lf 1237139)) (node (lf 516151) (lf 963869282075574316) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 1004418178912763974) (lf 1892581) (lf 1892581)) (node (lf 1056893) (lf 14093533264) (lf 1056893) (lf 1056893))) (node (node (lf 1564815) (lf 113262784528448) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 8043699249423435006004) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 97865930522636) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 9002857885863061717048) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 8117513257211776352326) (lf 13355786375)) (node (lf 92487031319405306755432466) (lf 7527082309176361648144) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970954113218) (lf 1080977167783460942) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 7969840197942238478356) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 100066497314856) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953558569) (lf 837769590141796392) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439179) (lf 13154902084) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019261) (lf 127555295051826) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14563844233) (lf 878301994975412276) (lf 14563844233) (lf 14563844233)) (node (lf 1630403) (lf 1135009369000722476) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 122609640243282) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 14764834908) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120682653817520134) (lf 981896882039767116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162635) (lf 9150666023434607001652) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584210991) (lf 7231952416195958210572) (lf 7584210991) (lf 7584210991)) (node (lf 3260741) (lf 1098979471933440056) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122439) (lf 3408249) (lf 1044946171472969802) (lf 1122439)) (node (lf 64325255864371) (lf 1080943082922835984) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672078421) (lf 1117024657037197396) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528440393833) (lf 81371108868116) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570207763) (lf 136352529055784) (lf 5570207763) (lf 5570207763)) (node (lf 103916399648939) (lf 5637668904) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389369947) (lf 1826924) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975708) (lf 111063291478076) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627467) (lf 107214598045750) (lf 12550627467) (lf 12550627467)) (node (lf 12027664488512300269574) (lf 1080977167783411756) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798375) (lf 93467615510536) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 7969876236634862157862) (lf 3375377) (lf 3375377))) (node (node (lf 1400875) (lf 1080977171206242382) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 963870381587464246) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722695761) (lf 882782500026875916) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359055) (lf 9002893916859104002108) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 8117477222917199183932) (lf 286725)) (node (lf 90068884532266470469812234) (lf 1135020368882270286) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 121509793849485) (lf 927843783054721082) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663541480) (lf 7748542315054057996300) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1812045835) (lf 3219847) (lf 1044953867785797712) (lf 1812045835)) (node (lf 64325524332597) (lf 7896125277042280857616) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045637) (lf 122609103093823) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305946681) (lf 945837292856688660) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403094675) (lf 98966985670700) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 927853678659469352) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369941) (lf 122606687223846) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609204125884) (lf 127555966140476) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14832328853) (lf 107214598209590) (lf 14832328853) (lf 14832328853)) (node (lf 13893165191) (lf 136347495596076) (lf 13893165191) (lf 13893165191)) (node (lf 16577781959) (lf 108860778528776) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 9002956955159259398182) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3342681) (lf 9002902928456405270596) (lf 1204363)) (node (lf 1351139265865949226) (lf 1135039058432458864) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1071978770998051014) (lf 981897974504865856) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 103364025614356) (lf 2007157) (lf 2007157))) (node (node (lf 9887652990688889487364) (lf 89619861700624) (lf 1044953868054364248) (lf 9887652990688889487364)) (node (lf 9002857885867424759956) (lf 9150548910053085855760) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1004413776973873164) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956185273) (lf 115459861659686) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1220755) (lf 131952334995500) (lf 1220755) (lf 1220755)) (node (lf 35738221977645) (lf 1117024657037197352) (lf 35738221977645) (lf 35738221977645)) (node (lf 1585337443753328720) (lf 122607895412792) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 2056383) (lf 120959567364166) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 963877535123947578) (lf 221207) (lf 221207)) (node (lf 127556637982856) (lf 837768492375031860) (lf 127556637982856) (lf 127556637982856)) (node (lf 16175145189) (lf 828737105475076104) (lf 16175145189) (lf 16175145189)) (node (lf 3359023) (lf 8117396152626348228658) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 9002956971651933814852) (lf 10000375941)) (node (lf 16174669969) (lf 810727101253910544) (lf 16174669969) (lf 16174669969)) (node (lf 1728595) (lf 1080976068271833164) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 6789167512429386874900) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5301723147) (lf 981891930814890000) (lf 5301723147) (lf 5301723147)) (node (lf 135801968418983) (lf 136347495268392) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777879) (lf 1099000914557960212) (lf 1777879) (lf 1777879)) (node (lf 16980599027) (lf 11409391658) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 107214061338670) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238779568160) (lf 837769590141796396) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 1004421477716131914) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 16375513168) (lf 8657969217) (lf 8657969217))) (node (node (lf 532513) (lf 119859854393408) (lf 532513) (lf 532513)) (node (lf 129207314784459) (lf 8855364995867386429492) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930605) (lf 111060070252556) (lf 68727060930605) (lf 68727060930605)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 945866977925791818) (lf 13356032135)) (node (lf 102816485367955) (lf 9297969740255699828752) (lf 102816485367955) (lf 102816485367955)) (node (lf 51133264076883) (lf 9298122896727891165262) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130803) (lf 7748515297854340235284) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035389073414974177288) (lf 13086752808) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524279119913) (lf 963870381587218472) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003407855819) (lf 1564752) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 108863999754296) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 118759605059732) (lf 927840490224205876) (lf 118759605059732) (lf 118759605059732)) (node (lf 11953868503918561476612) (lf 119852807749676) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564549) (lf 1099000919121363032) (lf 7852564549) (lf 7852564549)) (node (lf 3383707) (lf 6789167522324991524902) (lf 3383707) (lf 3383707))) (node (node (lf 1035927981531652258) (lf 1135019264605519907) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625469003) (lf 9297996782744185028662) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194343) (lf 828739304498331660) (lf 16175194343) (lf 16175194343)) (node (lf 3227975) (lf 990893080339775544) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3162451) (lf 103361341423676) (lf 155659)) (node (lf 129204361715851) (lf 131954482479188) (lf 129204361715851) (lf 129204361715851)) (node (lf 112713499443340) (lf 918836584202731578) (lf 112713499443340) (lf 112713499443340)) (node (lf 7986896947) (lf 9002920912068589207564) (lf 7986896947) (lf 7986896947))) (node (node (lf 9597722763) (lf 3506557) (lf 1098999263142838352) (lf 9597722763)) (node (lf 103916265447603) (lf 9298077826646756917264) (lf 103916265447603) (lf 103916265447603)) (node (lf 102762974726248130400632900) (lf 14966390792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643491687329514818043960) (lf 8560280123490093989908) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14161207443) (lf 10939269164) (lf 14161207443) (lf 14161207443)) (node (lf 7010609527555859234970) (lf 1135019264605519912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832853197) (lf 1004421475568648234) (lf 14832853197) (lf 14832853197)) (node (lf 1007735) (lf 111063828348996) (lf 1007735) (lf 1007735))) (node (node (lf 12684796045) (lf 1080971125167358006) (lf 12684796045) (lf 12684796045)) (node (lf 14564253893) (lf 1135043453861691436) (lf 14564253893) (lf 14564253893)) (node (lf 66528037642343) (lf 118756383326216) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490079) (lf 7231925411090868355114) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3490139) (lf 8117477227315245695044) (lf 1597587)) (node (lf 11142328850567594852366) (lf 79167790317584) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 119852807913536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 9932767252) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9887797121270329483268) (lf 878301992559493136) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1499191) (lf 9150666003643397701648) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 122604942622732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 11140956198) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1482901) (lf 138549404860460) (lf 1482901) (lf 1482901)) (node (lf 12685107381) (lf 918829986595848236) (lf 12685107381) (lf 12685107381)) (node (lf 1585337443484827680) (lf 122608700489796) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 1958111) (lf 13556645962) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 1116994973108994106) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 98961684168756) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 74774039101448) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 990889780731052082) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3228009) (lf 8560280149878373056580) (lf 1105927)) (node (lf 16107552912) (lf 927820693310373904) (lf 16107552912) (lf 16107552912)) (node (lf 63227623530515) (lf 9150548943038434689100) (lf 63227623530515) (lf 63227623530515)) (node (lf 139104664461493) (lf 7748461254658811691028) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745239183) (lf 1134996725959720976) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651925142) (lf 819754091852234792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 14966669354) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 107764085456946) (lf 16846315739) (lf 16846315739))) (node (node (lf 10134659209) (lf 981891932828155950) (lf 10134659209) (lf 10134659209)) (node (lf 11806492703664705568800) (lf 963870381587218476) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 122609640030288) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 14093746258) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368227) (lf 138549404860480) (lf 1368227) (lf 1368227)) (node (lf 8043708269824413548682) (lf 1080962874132299828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016824881924623630630956) (lf 120955675049996) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3473729) (lf 8117477220718175928376) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1188959098322862084) (lf 3178869) (lf 111057922818122) (lf 1188959098322862084)) (node (lf 8929061901273753084066) (lf 9297978747454954586128) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51132995625029) (lf 9298276019115222040654) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 9002893894868871446548) (lf 16577880279) (lf 16577880279))) (node (node (lf 79724190736521) (lf 13086916648) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 918836583665713192) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 14497079384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245789) (lf 118759604551736) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 981891933230809140) (lf 6107389979) (lf 6107389979)) (node (lf 15369609413) (lf 112155823800364) (lf 15369609413) (lf 15369609413)) (node (lf 134155989721284) (lf 6124949611188743929864) (lf 134155989721284) (lf 134155989721284)) (node (lf 3260681) (lf 7231952430489609371686) (lf 3260681) (lf 3260681))) (node (node (lf 31338833174537) (lf 113260637093966) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162629) (lf 1116992771199598646) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 8117414146134136815628) (lf 16040943791) (lf 16040943791)) (node (lf 3162443) (lf 1098979471933669432) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 8560262131081817030716) (lf 1138821)) (node (lf 1053937981793255562) (lf 1080981571400237142) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 927853678659469376) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 945832894810177548) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 3408255) (lf 8117540285406610391122) (lf 11476787339)) (node (lf 134702859460787) (lf 8855364976076177129488) (lf 134702859460787) (lf 134702859460787)) (node (lf 65426781003847) (lf 1004421473286946824) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 93469628776486) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 7748434236364146507923) (lf 113260637044780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 1135020364117164072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827035) (lf 1004418177570586674) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 120959433146436) (lf 2105595) (lf 2105595))) (node (node (lf 103364428988556) (lf 107214866481210) (lf 103364428988556) (lf 103364428988556)) (node (lf 14564253833) (lf 963865983540789294) (lf 14564253833) (lf 14564253833)) (node (lf 13282160193960349040680) (lf 134149546344456) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326247) (lf 1098971775352045610) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 972885277557784644) (lf 1409359877)) (node (lf 16040452267) (lf 79169132494864) (lf 16040452267) (lf 16040452267)) (node (lf 7583965263) (lf 927853679062138956) (lf 7583965263) (lf 7583965263)) (node (lf 66528305913909) (lf 127553281785876) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9731940485) (lf 107212047908880) (lf 9731940485) (lf 9731940485)) (node (lf 93696104730989123407855638) (lf 100059182366760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1004393986301149204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 107763548586026) (lf 2056315) (lf 2056315))) (node (node (lf 3691175955) (lf 837765199141748782) (lf 3691175955) (lf 3691175955)) (node (lf 138551150198964) (lf 98960341893164) (lf 138551150198964) (lf 138551150198964)) (node (lf 942183) (lf 1099000917779185732) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 127556905664586) (lf 2105473) (lf 2105473))) (node (node (lf 1237135) (lf 112161125400640) (lf 1237135) (lf 1237135)) (node (lf 58829979607051) (lf 1135006070465888308) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040943819) (lf 6789068428839538032652) (lf 16040943819) (lf 16040943819)) (node (lf 3326259) (lf 7969840217733447778360) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3178861) (lf 945864778902536262) (lf 9597689991)) (node (lf 32439284441139) (lf 1134986279256424464) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 9298276018015710412876) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1117027414004498612) (lf 7231970434992514236436) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 11745222791) (lf 107214061027368) (lf 11745222791) (lf 11745222791)) (node (lf 35737953558581) (lf 963869282075574312) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765561280206010400794) (lf 14966784056) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846119099) (lf 115460666966066) (lf 16846119099) (lf 16846119099))) (node (node (lf 14563860617) (lf 1116999921649516590) (lf 14563860617) (lf 14563860617)) (node (lf 614467) (lf 927843783054671916) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 134155384815696) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 14496399448) (lf 3219847) (lf 3219847))) (node (node (lf 30239724216359) (lf 112161125466188) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 9150548929844295155764) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623227781164) (lf 6789149493632830849036) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3178821) (lf 990893079265935416) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1188972292932182020) (lf 3309941) (lf 972888577434910794) (lf 1188972292932182020)) (node (lf 1482805) (lf 918813493921579024) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1135024762163740756) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 945837291111841812) (lf 16577650871) (lf 16577650871))) (node (node (lf 79724123619464) (lf 119859854393384) (lf 79724123619464) (lf 79724123619464)) (node (lf 33539064487979) (lf 1135009369000722472) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 15570821224) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 134152767569976) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1794203) (lf 837769597188259894) (lf 1794203) (lf 1794203)) (node (lf 56630687948871) (lf 1117004865827602476) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798631) (lf 81372987424776) (lf 7986798631) (lf 7986798631)) (node (lf 3244301) (lf 7231970444888118886438) (lf 3244301) (lf 3244301))) (node (node (lf 1333096278779019272) (lf 981897979403911246) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 59928820162573) (lf 7896134305132256542774) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855513644349823500462) (lf 7748515293456293724172) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342667) (lf 7969876248729490063420) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 7453376426261984362564) (lf 1138823)) (node (lf 59927477723179) (lf 1080983770423492698) (lf 59927477723179) (lf 59927477723179)) (node (lf 12322920481182758551622) (lf 1080976068271767616) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16846315731) (lf 91269397528596) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 117660831105059) (lf 9003002015344788996178) (lf 13624500363)) (node (lf 134702591025301) (lf 1080943082922999824) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419557713690646) (lf 12818939916) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 141303956283577) (lf 107763280150566) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1243039680132456466) (lf 117658683621420) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 68723839311931) (lf 138546787287080) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241853473) (lf 1004413779926663224) (lf 6241853473) (lf 6241853473)) (node (lf 2105535) (lf 111063962566726) (lf 2105535) (lf 2105535))) (node (node (lf 120958896734348) (lf 927848738104918074) (lf 120958896734348) (lf 120958896734348)) (node (lf 15637979273) (lf 819754092523339828) (lf 15637979273) (lf 15637979273)) (node (lf 136905372803303) (lf 7231952413996934955016) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326251) (lf 9003001993354556440618) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 7969939303522319876164) (lf 4630683653)) (node (lf 96218744414351) (lf 981863889644093456) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448785) (lf 9150512914241415659596) (lf 5436448785) (lf 5436448785)) (node (lf 112434676543674628493180980) (lf 7231871355800711905300) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 918813498284261508) (lf 927848735286345744) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802102669491) (lf 113254932512808) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901719) (lf 122605479264276) (lf 8120901719) (lf 8120901719)) (node (lf 8255332411) (lf 115460130095146) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237127) (lf 918841538044854318) (lf 1237127) (lf 1237127)) (node (lf 516143) (lf 981883680853491756) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1004421477447696454) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 14496235600) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826959) (lf 10939433024) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 8855355988668131672116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15772246187) (lf 101164465455116) (lf 15772246187) (lf 15772246187)) (node (lf 3473719) (lf 7453367412465659838520) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208351879) (lf 3342701) (lf 9002956972751445442630) (lf 11208351879)) (node (lf 92487031319406406267060242) (lf 7600869285471334072336) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 981902380672499858) (lf 1117005965339295822) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147495) (lf 9002857866071852417044) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 107214597963816) (lf 1187857) (lf 1187857)) (node (lf 66524816023607) (lf 100059853537320) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 14966882372) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 11946262578) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14564139157) (lf 837768497676632116) (lf 14564139157) (lf 14564139157)) (node (lf 1663171) (lf 112155286831148) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1098993770618060882) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 134155183489116) (lf 3318163) (lf 3318163))) (node (node (lf 100617059360903) (lf 1080976071694614604) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535388921869) (lf 9298239976024551850036) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960527) (lf 7453313345080875483148) (lf 7449960527) (lf 7449960527)) (node (lf 3293509) (lf 8117513249515194957880) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9731907717) (lf 3424633) (lf 9003056054142271029322) (lf 9731907717)) (node (lf 33538661834773) (lf 1116971880478670864) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133264076821) (lf 1135039055815114836) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528440295481) (lf 1098959680724140052) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570224147) (lf 138549404860456) (lf 5570224147) (lf 5570224147)) (node (lf 103916399648923) (lf 117653516058664) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294605) (lf 16376127604) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153060609606975676) (lf 12617121852) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698111115) (lf 918834390481076278) (lf 14698111115) (lf 14698111115)) (node (lf 12027736546106338197510) (lf 1117005965339246636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257863) (lf 97865662087176) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 9002893904764476096550) (lf 3457297) (lf 3457297))) (node (node (lf 32438747504683) (lf 1080977173353726030) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625468941) (lf 981884780365381686) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577380161132323242064) (lf 9002893890470824935436) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3408207) (lf 7453376421863937851452) (lf 3408207) (lf 3408207)))))))
set_option maxRecDepth 524288 in
private def p35039 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15628fcc34302820b2a8fbc171006147d641b887f910221fa8f9c5810b5947c6737904d08da411a8f7ce9320a611dc84f51ed8e321c8437e51eb86a600fc090919d06d511863118460a3d31464339838909693e1e7228f8708ee3dfa8f3ce5f202a11dc7fe4461822a11828f2c7490a56451c1a651e386be16fc2ac510f8092443a189c341062547860d781628f3f1f1c3cf437388060dca8efc1bb02c547760b191db835e066a8ecc10b08c5475e236847719e20e7466f51d580b607aa8e9c5170a3211728e8c5890b0a1cd212dc1cd04b5473e1b0810b08c147363668312a397472c718846f1c69472e24484771e9544e63a69138a3930d8423051c780e64716429877190621dc28e1c14105a1409e8139033083240f2307c1cf0b02079a2bbc0c304610ace2bb860f056614ec0ee876310914706199851323790c561a08314a37f0d043668314a37b05d40ce51bb8b7e027c10c45f38be617bc2ac51b7892a130a1b3c35306cd081e0e58089040d382e70591b71bf60f8c70e51b79c1646dc1f08dfca37315841b551b787ce382e7068e0b07f237ca8dac7210e2e1aca8d9c143096546c61a086150c320c5a8d7c3e907ca41428d6c03d235146ae0d78164a35315941b647df90621f7a8d3c1af02d146964188788a34718143018734a343074c09f810d03d61524138519f8df619528cec7e10f171f1c3c550cd8b1643328cdc4c10a5546662ee833f018608ba8cbc73b0d72171428186eb0bfe222c4468864a32b17742e385fea3271d14221852ca3230d4c1f7856506d1463e044885aa31b158c37085d4a317183424280fb0242096c8c4c7b30f05461e8ae874b0e6946161ae851b0a320e328c1c6990d4e1cd28c0c485024145fe04682048f6722143d9517d81a203da8bdcee503de3a7a8bccf1b0ac63c728bbcea903de3bba8bad1752076159c84a51758ac6159481e5173822a119215bc33d056d45c601c836900de1dae3b587d8a2870ce48a1516f80720da28b6c35d00c2036c1c6516b857643328b4c095079d459e0bb8173079d459628c814b006205c40e05163888610dc54151618f921e9e44a87a6837b06f407b515f828605a287ad0f50ff9457636486c70ab107a60e781e8a2b702541e850cd839e43328acd159207637d48145159a2b20f941f18e14a2b341bc1fe8e04a2af16ec1e883cd00521b3c2ac51558ad21a8c2d651538d9614443814df587d60f8c6fa51518bba1802215c51b01b610aa8a7c09507a545368a6903b07f638528a6c3f907fe37d2709ce13211a0ff481c514b838e450c8a4c52d228f1f4441dc83d1075451619e82dd2287071c1a7514181ee059404a913f808e0414018513d8d8a05bc17c513b86821b5489cc5e50e6944de28b83410dae1cd289ac623022a09c2894c53b22521752899c57900aa0e023b5c8870ed544c60298072a25f08ac06f824c8d6b1b3439a46b18d6a1c64358512d8e9a1bf242dc03507ee038c05547598fb617f43ac885b0ba144ae3aa87d6a253215c4428840a24f1b7c245863ea24b16c42e85123808203d405f51218b6608842e8511f8306070288ec3030381446e3ed911990f2216a88bc6e10c7d1d6e3ad88750c7d1fbe3f788850fad44560a781c0a227159c01f848d06d944462aa8541221f10241b9510d88f2442e07e8122a21319dc0a684b28f0f21843c351078fde22143ba51058d2a1a6c39a51038f76225443d51018d9613c287dc3dd0005175e1af90fa8ba71604160806303d514ce2eb85330ba543fe0a881c0a1f716fc04f83d0800f001c00290fa820f024c1198216820b041c08281c0a1e31ecc442886e8f2743c43c9442b8bea10aa87ec21f1d851c1e75d821f1df91c1638287170e0d439e03280308013074c14c90c88007002400190e6a1f7183412d50f982820bac0b150eb8a3610aa3cbc21f21d51d8e3b187968fd720c43f550f78466093287ac89510c543ce44287ee8fc70d6c1b947558eaa1f8a878c88510951fee43487fa8feb0d6c3fa50ef8b6616c475d479b910a1e6a876c7e50fe143ae00380030b660812874c1430381204e3ad8812909b0024000857306fd1d5e3ab884c8fcb1d5c3f250e78b620eea872c75f0f39438e2ea87ef110a215a3fac56d06e51d7e3af87f4a1c338a4772829b1df1437e4428792a1bb15d42cc50db8cc2127a86cc0ed21af20e43bfc8690efd435605b81988297051c0a58030a1a705240a28030a1a304fc09e8030a19f1b2c0bb84f0a19b019c0f54bef8a2e0f0421541ab835606a435d82fb0dd61d9e3e1889511110d3619c834c8ecb177421e874501860714296883310721d9c3b288290efe219c26d80e907d617fa32dc291021209c232ac65b0a821952574cbef05ca0b5c1718ae897df43345f782d91605433616d82e715bd2d6e866832706362d6c27c8b58a19b4334867832109f22d9a867c4f9181543365b18c0986423022865caa1097e2a6a6d6c3f91b594326084861904e1431e0d7819ca18b05040b450c382e605dc1e950bf8e3e1c740c381c0a17b06c40ce50bba17642f485f8f0aa17742ec14382791dc1430622489daa17f09f476650bd9dc642ee77b82811d9542e638f871d216f017c03181c0a15f012485750b588d211ec74150b386a6120c1b350b1a16242cc01a8db4a16735dc858c037007635b2857c40506e5) (ReplayFast.packedGroup 6 0x5dc5ec50d9838a10fc05290d90a59468602b8059038122463ae878e8f4b1e94448519b89762f428cac44321b2464a8bbd1771b1d462e2f4842ca2ff159c909453b909214ea0fbcad9176a0c6416a8be10e7e0d243e8883b244a0bcc0a081f72316020c532917f231f141c5e8517f83861cfc1a487d110762f4429584bb22fe225a8c5cbe1063248940a0873f02ca064c32a8bd1038e141c2958d911ebe12ec0f9848117ae3d6c78b8677072212d28c0c5e90c0d45fe21c8bd7179219dc8b8c383096945be06280ea83ef0b540fb5157822a188c139514186be4502121c34504851d9627d87648f33073c3cc514d8cc248128a5c34323850ace0e482b2a28b07348c5513986a645c2893ce4323e142ce01b91809c271d048cd4df58e76465244cc563224d225e19c914a912b4534709489387d646ba446c3fd2359222e01c91b8910f1b2489c437386be0dca2bbc33f0aed22160a091a091030d4c8d4487986a645ba43ac5b522fd21a6110918e907b1d248a2483187ba37d2417c35f22ad041e0e88106869f0ce41a7422f867e08ba104c1cb041108160e58204877f0d5c1df437b86aa0dea1c0c35507010ae619e82b883bb07240ee41db8392076a118c33f04610eee1ab83ba856b0cf415a425f839a097a12ec1cd04b90d2e19c834a86930ce41a4434786720d1a1b4c35306d11f5601f90b286cb0d4c1b2436d86a60db222bc35908ad0df61aa837c86ff0d541bf445586b211523c6c7d50f191f4e3ea87d28f631f543d847a58faa1e920d6c83d0359200e41e88028f8f20f44174781907a1e02009c7c700251dee3e3877a8ee71f1c3b947b78f8e1eda3aec8310eb91de64188778902b20c440a486790d2219a400c86910011eb643487ac8f4721a43d148199102206240ec88110392186446888a9057223441547c5911a1f123d0c88d0f41211644a88449053225441447fd912a1ff23e1c8950f851eee44a87ba9093218443a482590c22092405c87910151fce43c87f28eef21e43bb4809910e2022420c88510811d4e4428752901f22144074715912e1c52423c8990e29211644987148a77211429d4843908614ea420c8410a751e46424853a8f1f211c29d41ad8f1e06b23c6c79103591d863c681ac80271d84009475d8eba004a3a9c753002548a602587e285f30cec17c42fb86760bea1dec35707790ee61ab83b888b30d6422c50b5890642d2908c1d124213dee0e38f7aa3ff0d048ff51018a2e44028eac1cf23a9443e1ad910ea36714648d951e383a2478a8e6c3412399470605d91c0a3b30d848ec516b8b1645aa8c9c1c52325489e3a49142a2cf0d7c8b3516986be45a28b9c62322e5453e1af914ea2270d4c889513d867644f28adc35f22b544ce1aa9132a223012488850cf8a22433a122c345048910be28d842e84270744109421783a2085a10ac1d1042942be1af90ae89db145c27643d586be0f521e7c35f079d0f361af83cc8cb7074c32d50c983a64322214c51b0851109e28d8426885b146c21642cd86860b32168c34305a10b4e1a182d288bb0d8422e431786820c5a188c34106210c3e1a0830e83d7073c0f541e7839e079a0f6c1cf03d908660e8821884db074c136427183a609c2232c36108c9117e1b0845e83cb073c0f244b78a3212da25ac519096912ce28c84b285970d0c16542cf86860b3a13ac1d304e909be0e9826e84e7074c139421b83a2086a1c6c35d07190f461af83d087a70d7c1e9446386c2118a257c519095d12c628c84b097df17a45f744f58a2e13d2278c51709e113be28b84ee89e7145c27950c386be430a904c35d24113df61778f7ca3a70d848e951bb83a246ea884c519221144d60e991348ba7073c2e9520d80961fd28f4cee5091a3bda3dec46b1b191e6686681eb0b020ea20fbcad9176a2f8439f831906720d243e688810f3207dc03587bd244a47a4862816922be2e8c09a8bd70cca0ae28f4cad9176a2f8439f831906720d243e688810f3207dc035922505e605040b291e9241a3aba8f4cad9176a2f8418c922505e61cfc19c83490f9a22043cc81f700d605040b2812d23d148365f086551d621b7c0c98eaaa3d30bcc5f08319176a489432a91e91eb23d5c36f81931ea547a65e8865517c20c645da9225241a11f46808185024e47a2906cbd117c20c645da9225032606140938cf523d305041a1897312e2070490684bb23d22f5a722ce3f1c8a3e242418f7ea44b12e45e892238a0e4792910c03f06d5487e8ce836a8f1320c43c48120a43b15a42d685490ca5486e4408798903f20f440f521991021ef2878d0f104b5485e0ba8196a42b0cac5a152138c7a0dac3ef88769f0f03ec8f54e419c823e1a908c235012e085a907d1a510ed483602f916303d1482e2c485810d59090e39a824303814826033858b0719458e06b80d300610dae1a9836aa07f152c01281e89efb0d0c3368141059d3dee3a4852a9d0310f48b14e439c8611ac24284811ccd390e721847908ea39a2721ce81091a40fa230c36108c138fe71f8f7d091a390a71fc485090238fa720d2091c8212347bd520988f211d471f51e9828647a2903c479208148163a09203089220a44158895111a20cc40d919b034612728f2c1c723c9480e0b786c508921362900c08302c547fe3668310a3fb472c7898e2908e63c5a8fdc5e70bca)) (q (ReplayFast.packedGroup 6 0x43d686683aa9bd7110c3d8cdeb0f6202ec5e090f524923d0287acdeb176a1d243d880f5016e02c44b9897109ee064444b82d51f2b43440b147b1976a2d0c6f581f721ea2f741238b910f6246f40ce8ba902e60c740ff82131f291ec66f590f517ba091c5c88bb524962d0c27b85130a224a645e08bd9063a2ea436680830f6143d65da81c7168637ac0fb85f921ea46f45d4831d2532491c8d487c917821e9c92950f5a49643d45da8749038e2d0c6f581f712e625c427b8513253214b45e0831d107217245d4886702ea46fc2ff85dd172201e410592d6a4972ed45a181f717c20cac77f52438b923d1287ac745168637ac0fb80f722fa030485e8bc90a2614445e08bd90b9243d2402c14102cd1ec66f581f701ee45f406081b117920c5495e81fd100a1ec493b52318a7e153c32b4751842e084c2df8750a31f172c8074deb94ca2d0c0e28bb524622f046f5817702ea2f645d484fb063a490a6f5d231231e2ed49648deb168607dc925831d17521b3418a8093017e011c0cd524b94ca07145da923124962f02918cbb514ca463c0e28b43253a0c745d486cd25822f740ba923117b24b2494d8f40a463463c5a18bb5253a0c745d486cd259237ac0518a65038a497c2798bc9075e176c062923108414a768c78bb50e924b246f580a314ca0714921923b018a4a72973c38708594b269648bb49bd707dc5a18bb525ce37ac18e8ba9231e1b34964825325d31d3438152e794ca2d0c0528bc104a607dc5da92c914ca463c0e28b430e9a4b0439186c70e0a1054303856b0cad4b268c7874914ca07145a181f709ee144c28892430a5a2f0418e8839014a2ea43bf92c902ea1b3418a80e91722083410580c507a610ac5e452e583fe3af28c7cb4317c22ed453281c3231d4b8e2b48656a5c346ec2054e15843e385296fd0d725554b764158834a5b7493c91352d9818a03a296bc07f006205c40938196a19305d48de86cd03820c4c0cd80b1016e432438052d5816e4592969c17102e600c28d4c1f709ee13ec8d452d18b9217fa967c4d908d61b9a966c617239d43d62ed83b10bfe43d421052cb90561ffa431c8630bfd4b260e281f7018603a43be877f0f4e20e4296870d0e7a08bc5f081fd03fe2ea4963c175237d432686990c8a5671774061883310721e9c3bf886723324acc074476582de1b143b252c58e321c8438152c38ef6217a951c73f06564a8a960c74d03ee1c0c27b851324860cac5f052bf8cde1cd295ec3b12577178c21052b98da20c4c95bc61d0e694ad62f1822ea56708842ff518f8656463a958c7d1107614ba957c03d01594ab60fb84f709fa46a68d4819ca46348c407452ab818603a2954c73d0a59454641c88670efe20cc3d380c30bba45442bb81f301d543a628c90e8a54f1cfc1a686eb254b21843e552a38386029491d52a1825a49f294fc1ff05f54a765e4925f17b24a6e27c8bd0a4bf1b2c0bb925ea533071c9215239a47217fa94bc7452426464a94ac75710b14a4e86b852ea5231e9c3be528f836e058a946c6c50762136a945d0d305a14a260648422a50f1b5c27a52858cca04ec24f52838886490a940c141059d48ee1a6924f01d11d460c084f283ef1d440fb874d247549ee0b786c505f5435604190d524f5466e1c1919b23c90f061d783c117b21ae426a86e908d62f4293fc97312e20dc493ec127006149ee8688164a4f306dc0b252778182034411785e3179149d62c0927380b607a2938c1b702cd49be909852ca4db17ac30352578b0207a23a8c25306322ed40e3923b0e6e0d343e487a70ea20ccc9299256a4d705dc27952698352499e2ed8420a4cb0664931c1b101ed498635c84daa4af2f7418c8bc1087a495a929cbdd16862ea492980bb24a9497e1e084f2a46f020c8be518fa31e490a6fac6bb1bea17740ff88630f4e1f0c91b822e83571aec37581ab11121e9c11752598782060436b84f2a4af2ed40e3924aa49b1d1c1a6523b83ee49345e0925724762994289897312e209241a285eb0c0e169c2d0915d0dfa49645e4843919d2497639a925b8c26195a92cc3450a3610ac39a83c30c26156292bc253247707dc5da8319168649345e08513038e1d241a687c90f4e0ccc5d480bb24ae104420a91bb048e2e440ff923b1d7a1474760839d073603dc30380c10bb208ba92bcbb50632071c5a18749069a1f243d38bdd24a6495604180f6a4a703040678b910bba49460ff822ea49f1e043e8524d83ee2ed45a1833317520c640e3822703fe2e449268a65087e492a926c2472499089e0e38749069a1f2c3d08225044e0ffc1fb9242a49b2ed40e38bdd087a492e92192498a0a2f423d1c34d04521e8c3e752478e920d32922c11902c9490e3a49149069949060b5814105e548fe3bf80eaa47b219c300523b882246ec761486d8fa621b291cd2330a5d48de0d482faa46b14b4919c83b10d548c63fe877ca45f178c118522d8b024752915c6b909b11c564308714a44b06dc0b452138dd648164308834a3e3464c86b80ea83ef2f840fb8bb5231e2b645f0873f038e0c641a687d1107614b47bd922512e625c48f882dd17460d0c862814100fa020c040816714ca049c0c98185087200c467a8bc901aa07028f8cef10caa2f440c98ef7090a38928e1c0bb033146e61b491af8fbe1e3a8cdd19b17ad46b64228832a353) (q (ReplayFast.packedGroup 6 0x149ab8cb3052a3364370821f0baa1f7c9bf836c902b153c9a38ccd0b664c7c67584750c1609dc9be8cb3052a3364370821f0c7e17544398815223211648c684cd07ae338a9bec54f263e33ac23a860b04ee4df443b93830c7d4df6305937ca7071b8436f938199b24dee0ca8cf297934c7c1a0834304da2f2413780f90c324dec19b87270e3e065437e537d8fbe4df41eb91128bab21742ea937f87de339a9bec477102a1f7c22c9113099a338e1f1914f19c54dee67f8ceb19ba32cc66c8cfb091a00fc14591170f131e2443b5379a1be076a9bbccdd26eb159467d53738032009c05f53718b6617429b7c01f017d4d6607c9358a22f11e43059116a68f0d041a29346a6db133c1de530380a643ea664c7310e3e3324981536b8ae64da62fe8596a6cf01c49b2d1c50b2d43ee20c837e909b106487d90ed10994d8e2b98596a52b165c94a85d0a6c343b41dd535f8f3a1de4988535d8c2e47229adc6170ab14d6607e834106864c7c13a86191abd4d5e07d80fd19a24c7c675535580720dac3b580708fd71fac3c7535383ea00e49a8c7e10ee601ca997c215265e084a3b0d2190ec14d3e1a08343269b042413a4c0185ba30029a5c4dd08b93e1e2468f86a693153c32953478126086a9a2c341068a4d0e2df809f04354d061ee85d0a66716cc4204cc9a666332299fc5b507754cf607d8283266e4cee90790b2a66f157c1419336a673115c409c8130fd14cde3069326a66b1f8c00a81e4a6670d0c1a2860ea66316ac355532f8a8e007c0f6532d8ad648a2995c4dd229d4ca604685b507794c9e34184850c794c962b6910ea6070d1498153238372058a990c6170ca14c7e1a08343263b04543118274a63701243f1531986820d1498653178c1a03ec3da82e1262b0484907863ca62718641375311811202b2987c68303ed4c360498212a61715cc984c05307014c1e308810308ad1ed612d87890f694c1625c8164a607181c12553018c2e476297fc6ad02be1aaa97ec05b03c94bee2ee85fea5f30cec35d8844a477070c91d52b78c424ada532c6bb0dd50ea62c68a6507514aee06492baa5ef050c0b252f58132023c2074bd7838a03145eb852ea5e702ec0ce52f180a200e4039876b06cd439e0e0810f21cd4bbe0c086d709e12ea639e8ba8a5db032c066803080ff05cc0b8807f00f200c2927d24f069d4bae35d82f8a5cf19d416952d98e7a13f429652d789f64b261d8843120d54b1e0e2843925b14b06332813b05714ae6869803104c60b3a89fc09303a244fa956c26325014a760a684b6a5371984346527f82e2065a93ece0b112640bc1fe9078821f044c08781c0a4ef41dc70d83e5209549be0ba832f032d497e21f8431153149761a081750381492e06c85e925cd49260ba8314a48f05dc1e384f2a42b317c21c8aa0a3ef10e46154c6f887231ba8d4d1a9155e10e463651a9888610dc54c47c58bea036c21643c982760f2217dc1c703fe0c74362816f248e0bec3e287caa3374584117517186664b1a86bc1c7248d4326286925e9bdf05d48e64deb8c32195a0bfc17f03021d4418a4863908a218a6d5d0d701d12fbe09d8665035a1f0415b41dd80a207725f0c5bd04312f6635c86ea97af10845e8c80110712f26084826c9783053425a4bb5828612d25d4c52b240a1ba20d5c1ff03552e8e39e926e96870d841af84ee95b305d40cd43c98cca0ada0bfc3c902fe13ca532c06b01d525ce0a1917092e31dec3f047b18eba1e721e0c7570fb107de0fb897312e22e8c5e883c115b229943d88bb51792146c0688b4306560c745f08ba90e9a0d048644ad995b22f8490a83c197462f440fb897312e20f043d88bc901a217a42168387178202c405b803102e2049c0cd4bc181a245f40cf90c7033a010c0d9817317b91ec63d88ba303ee25cc4b88431178202ec03dc19f217a067403d80f687832e8c5e881f714ca0f045f0874d23521c9c38143c18f622e8c5328439179210fc5e081f712e625c45eb80bd016a2ed46d587b117a2071492387cb10c21f443e3883b0e7a10e45e485e9087e2f045f790eb17b213f41e08f7a9b5706c406c927d03352f7628d842d03820e1c8fb4bd797a21ec45d18439179217a40fb897312e2067c85e819d255a37bc216817102e6038c1c38031008636aa5e8cbdd1bd629945e88bc917461ec40fb897312e210f45e080bb22fa067c0ce807b808601ec9694bd1886e1ec25d1c7b109ee2e8c5e0924914ca492c5da919b242a2f842888bd917a210c40e38749179203442f490eb085a0ebc1ba838317ae112425d852b106e20cc40e882909361c3c26a525381a217a41c1842ca337492c9248a65176a2e8c5e084f724a62f2406885e9233610b2929c4310f61492e5d18bc10f6210f45ee524997462f0421f87b097472e8c2898be1242b48545da4ff786824ae2681c043234200c25d1c51317c21cf42878bd90d722f4427b81f7176a071c8f2834d09761f443e58bd70f8e218428c81430dd211ac26c84d502da05bc1d78ba9068207045d18a650176032c066819724fe103a5d1c7b1088610e45ee8bc90bd20e0c2134b91a03239742468ff695b32ed43d8844308722f745e4874d0bd246a43038345068616845c88ba305e6079c56c82dd03ae340a8d4c7b103ee25cc4b884391792146c2f486070b42169c8ae925d0dfd) (ReplayFast.packedGroup 6 0x10829cac15d08c94e4629c853527294d561fd803d252530ee2068c3aa52710e40544d2787d216c46938d6aa41f10e406281c5252603aa693c3e9189a1194692846f099e145c69384cb18f1349e2d88cf90d0a057c6934d2599f234b469b8d250d0a057c68d40e181c24efc0544d259a6e4ecc6988471099e325e38e872b2722325a232cc4d07d233e438e872b0d5611946968d371a661a0c23e8c97099e34269d98d30992f145c63c44658e560fa438e86ab189a33e42b0803d27be483c3eb87551a02119434286831a4a34240ad8c9703e601449aa80e31aa1342667c8d091a8e056c64b935708323542684c5190a3634249048d3ea7ef133c25f8c70a7bf121c23d8d6688cb11946a68d6708f64ecc28b8d610c83133c63c4465807a1584392871d0a2e121c90787dd1092119463c84fd0c76190464086090c1a182c13b87010666345c628c10904e5119624385610a32145c08584650c1218ec36f8cfc989b35249ef93b31ab633e4397871d0a32145c6b483eb1aa6181c2fe8c51189a1124623539182be1ab21f4ccf927fa500c67a8ce5276a1c941f4940519be158401e939106d21f6c9fb8d5ca72311bc9c8540581461032919d2330bfd4fde3f993f6a80748349efc0a30821341e26781bf0a2e146c62d8d070a3a106421c8d3f27be2a72683c5170a3231c467c851b1aa2125469d92090726341c64981f3163550066a4851d1a854ffe2658654a7fb028c0da8198a7f7133c66853f98c32042414c8272a7ef16c49b68ceca7eb4c444b88880a77f4efc03853f3a64a06d49068196a7e3101c8b4510d80aa15e41bf463f8c1618fc88653efa3a615043f153ed8dbe2a8a8c2c5190a2e117c8e980210a9246129f5c7f326894fa628c85170a362a4c2248a94a7cf47d434853e580ba46129f1c7d706c94f86392871d0a2e102428a81950dfd4f7e1c980f68eb71d6c3ee53dd81c6106454a53db8032117a9ecc5190a2e146c1e783cd004e4f5e2a78464a7ab145c28d93d3813e16fc1ea53d18c3209ca9e7c40327954f3601d80fd06b211dc659888ca797145c28d83cf079a005c29f87e28e1b1c3429653c9909218ea9dcc2fd066d4ad628c851722e5483e1fd836c8c7f483c31f525581924ad2552c5190a364ee4631925508722a929e3c5190a2e13f42838c709907146428b8c7709f2320a9e2c4391535450e3a49143233703242f1919aa7871cbc38e8606a78301bc05493bf8eee1db292ac1bf24a948f691e834ea77b1d142219193277748cc30053b9837e146428d84370886495454953b780a244e291ed23d0f9d21464248850a767146428b93b2a76b185c8e953b38216117a8b9c36122e52dce5bc84fd16e54ec60418252a75f1b5c0c08314800f159c43788770f661f7c003836aa75b141c3188e1323ea1a328e6c33123994eae3a786b28d6b1d3435a518981f618341418121231209721e0c3c10b2d4ea6344859983e216629d3c10f23914c9e2af9326a74b0bd410c53a380aa076a9d0c581268d4db604583e926d94e7e6bf82831aed4e762a78218a737106454853998e9e1aac9cbc7290c0d4e5622b800d07014e4622384f727214e4e36584eca72313b426783e918894e3e2678c44a71b18ec2e28594a7171a0c2ca5389842e4e1e2a381e8a70b16fc1e9538387ee17f42e85381846607a2057c3f701c602ba9bfc08b07d602aa043c3590202021c3a9537d82b207029bdc1770a294dde28a937582ee13d29a0c5b10bfa4d029acc2fd04e54d1604585b126894d5e2b9805306fd4c0e2b99302a69f0a2c88b8877234a4432103c5b30442081a9a3c2bb03d507762ba81dca68b0fac1dd532b857609c294ec1430961438e32786fe9bd719dc94e4cff811616c41f590e3077533ce14c8dea99d71a94673c29d0ca9337614e86a5233d3346081861108b1327e07d811a96570c7c59b45d58fa6220a279c4f30baa327c5958cd0999b101c9954be784ba1e463db879096572cac66c4be38e861a345e4c8830fa60d3a5a3c743069d2cae664834106860d1498c8ccd05ee2f245a38b2b03ae2ae25e4c21f19f513ce2ea8cdd09e633546688c9f268a2f8c64f934701f62f9c67f828317912f9e01f80fb268e0d0419b8be719671f843c5811c97cf1bec6798cfb07f222025f1cc9f268e09dc14d829d196633fc07d8bc98ace00fc0ca812319e61e1c3ee8bc906d91e263c4863e97930fb467344f3993e2f249a384f319a2332415883410686336498c8ccd05ee2f8c5f3832b168d13ce6688cc905620b549a38cd9269e0a8c2798ceaa69f09e466482b106820d0c5ce8b9f063a2cca279ccd105460a9432584f2991b07bc6465347a6f612249a2c18f196533ae675846f032233ca98fc53f0a9e1942279ccfb0e4e1c7c0d9810b0c2e118c0c88cf309e64d14666931f031e1c0a98fc341068619541508cd90dca0bdc5f34bc9a6ea2f22671c4cf08b11ed607d803f0f692f266688c9f179232cc6718279031e3362671ccb319920ac41a1812f17412f2666880fb04f647aa2ead31f26ee337464f8ceb179209dc2ea8cff053232cc9ac8477196633ec9bf8873807e0db440ac7e10f1604822eaccfb263e33ac3059377193e2f2413b8cdd0baa4d3c6598341068609d407c8815222e22649c04815807e11d43c445d599f6153c9a38ccd263e33ac23a85b3102a)))) (q (q (ReplayFast.packedGroup 6 0xede66181b5277e1a0408c93dd076e335c352829d233e06621dbccc319be330c9df868123ae4ed424c8cbb073a33f42ae8ced19ca33a464780fd109a0eda340c68119694f7666181b502324f7466f932503354f760da8119032d4efe0fa8bef19bd4e460638ca099874db466185610b1a3284063803b272146a601f91a8996732cc1b54cc399864db29caccb5276633b2661ccfd1986057c9ca8cb4a74b334c13f8cdaa72b00fc2b09391a3ae46a61b587e10f1603f408e4cc38ac21cbc38e851b0b1a330c66b81f5191e03d4265815d0c0e33a465a91a923ae03f417391eaa71f317421c8a9e998712642b0938f198632d401f836b0fb21d5c9b58ce899870d8c1ba858d19854e3e8eb8cb508de27b60c88cf488a317e412943b780a60d5432085190a2e146c20c89ed18b2316c9ab84510fda1f9400983b710854d5699293e0a1e303ec30690f1266d475e8eb935519be12346805355a6aa4db69da8ceca6ab475c23b8cdea3af475c2a0856d23a6340423c8ceca3af4d541ce91d719e233b424293b51a014d5624c81bf0a3616349aa910f279e4f0c07b8c8f1942339467e934119d14d569aa8cf508e633b29aad3b519ea4d4e2458d00a26300dc898534181c610642fe8a9689a303dc2684d39851634e2999c1190376059224cc5190a361262982c2bb05e54bfe08c81bb26094bc628d808324294a4e07e846d024146563d981cd108209742d793a49a731b8c31f4d2782be32d2692c7db1a4744642e64d218232477a68fd0df0ed1190628c851b0c81347604982169a0f056c6474d058ee61fb2668cc5b0a0e31aa662c46f07c24e3a661c15d074d330615d826e997b145c28d809507a932ee28b851b080a45a23acc75906d132de3aa9132992f07148ca4c8b839615749994c8784e20c5a626cd4b099e357254ac4391701031e65a8cfd018e33e46268cf5152a33c428e8ce8952b33e49ea8ccf189a33d454a8cdf0b6608842ae8ce9270621743bc886917dd2a561ff822101120d4c01e93b319da11bc54a888c989b4f5466793cf189a337a63cc5c30b2931361fe803d0aba0da4110808907fa00f454a4c3ba2360da25f7c39d191d2aae20c910c8d830e4c67040c7818e33f467c855d0d82339404583eb015a1dec42f934119d12a563f0877b01592a0e2ba805103e6076a360cce5006a00f467e8cf919be1b0464749e78ac20da2063ccfd0446031a070c6631089031e06380e112e3064c66d46c1872633844268ce88d03057c66b467d82b6335a320c5750ae61266665920919c1109621c8ce887d3071c3a4834f228e3dea0d6c97106d1038667c8cbd01c206b465c8561007a0f941b487d721e632fc20c934519890d5e28b93f30df614520d6c35719f206b4397871d0a32145c28d8cbf07be10641f48cc50c0e15742d885fd268a27ec6348c630fe243cc3af836f0eae215c3c78c5d0b2a173430484510c5619ec36d91d30ca23a221f4ccbf0a32146c61c83e919160e7466184bb186d0fa605181bf0a3601ac07180f71505038665e8cf9197603841f48cb9084a3312229c38f02c9109628d8519241232dc1c98c8b00a207cc01a9185198207240458357035a15742d8842510964da465f44258ea6114c42043e9997a038428d85191976482465b81c906ae33e40d68561007a0f941b487df198a16c43c7860923a633042268cbd19f20f9401e856106da1f5c879808b07761f843bd9293197d038665d80e119720e4c64580a319f21cbc0df871d0a2e32fc07b8cc50c0e038c2fe8aaa81c333e40458561007a0f941b487d721e603841de40c7814606d40638198835b146428d85750ae632dc9048cba81c316c466240c787d2028c0df85170a36313406393b301c206b4212838f073a03dc24c8d4f1a7a325420c80e3152213e454a449987d2313406380e1035a109424c84711aae028c0df838f073a350407b8c9d09a3106407193e889330fa462680e1099e06b464b8425a7661c7439585170d56109423284cf08ce31e2232c51d1a9d115664a83931a79109628b8d671ab211c432041ad989a0fa406380e1276606b428c8517084a359c6b0846727ed10960518cf90d0635642388d06835b4ecc0518cf9037e145c28d815f02ba0e3c07b81ad1ac232746ab8d41099e4f720d6c5170a361a146918d211a3a11c426781018832316a070ccf91a9a040407086850d06347c0af8d4682031c7439592fe81c335349d98d4508e2028c0df851b2802351c6a1815d01ee4852063cc4d07d2028c67c87250e3a11949d98d2506a6158401e83fb018e03846a28d4d08de182c1b687d70202210437e84131a961b7c4f341018a32146c2ba85731a0a482469c40e199f215849d98ced07f600f4237936d0fde0db2063d3b3018e35142d88d5c818f14e429a8c4d07d2119469283fb007a33e42b080a30a32146c237836d0fae203c6938c871a9a4e5464880c719a2115422c800f001a04040d680e11a0a48241d340e18fae437c1fd803d03e607740ed80e126a603245f741ad8a2e146c61d40c787f600f42b0846f06da1f5c3aa85190a36031c9ab8d39241234140f992f0818f321c25c85df09a21b041fd803d0ac211bc1b687dd10921f843bd87d7101e1d5429c84fd0c7619f43408845108e20cc40180c7084a06b424c9390818f069406393550a5d06b640181ad0a42) (ReplayFast.packedGroup 6 0x52de14d86fea96b0d841ae84aea967074c1b086230ab124ae495892d0ab152c616f944084cb099494054af85163d62385c2831db11a4e30b86568d1f1a4c385868ea95b0a748cf54a78e7a529aa55c177033152a631886e8a94f142429354a58a0a141c5bc54a3812e085a62bcc570c6e2f0a965d28d25964af2a50c63903ed1c5638a8bd8a93f1124842549d8a2249aa52dc43114b52e6e21c843f1735526e3a0852ea933009c01080dca92f05341695417887e505aa4ac13b0939524671b94911ec5524e7a38e2f05063b52682c05326163414038549185063b72a47c73d0a0e14aa8e6c261239945260d782d298db1d248a4942298ab31b42188c54a91b1d1429342b9a4320ae2a21c05328864d8aa45c30703812d3e3318b4ea9132e242848b6ea90f06040bc8462a90b05341684b7387ce2dcaa41c3330e054e8e2bc93a2a8b30444a2c548188622c2aa3fc2fd0551438e391871b21c551f65e3843914c551ee3dd92c0a8f313dc20a47b58c1a1ed2a3bca41086e28eaa3ac06303d54d6614b9358a8e73cb471582831da151c60ca840aa8df455c169546da8663c6c1f88dd2a8d7143437e4c29983e10c4614546981f62242a33c181062d5196a1f8f391e360f847ae546380ce07a2a2ac06328a951862ba8a830f271e4c2cb539fa73e365a54bca9708622a2aa2fc34b28bb1754348545b8cc64eb2a2cc2ff04e5512ea258b5105ae2da2a2bc3e310f1515616081eaa8a70f8c6c452b1838e4ac2a28c0371b09513e43d88830f761f4c15c81a3069551361818218a8970b6c1728b48a8932d142e28b38a88f042413854459ef6451ca1152b18e924ac4a115443a38a01c29f3d3e70a5d51063318690a87f50f478b83e71e1d50f61f183f91e6950ee01c943aa35f46bc889543b80e21dac43c51f5a3ea14baa1cc40722b550de3ef941896bb50dc194831b16b950de5a9832316d550d655d8ac9063e2ae2a19c3ef07ee370aa18cf1107fa3722a17c093017d347e01c80511506347c038542d808202faa15cb05064a2bb2a14c60d22fd0f061e0836898d303ec6345427803e085a31fc4790c7d4e9e9da93a6a62f0a2498b540183865002688c4f91a2134e62398d38a6d315749b451178516445a9d6c73927594d3e2b1934e815f00d405753838aba4e0a5ebc43917ad05fe36b817e9beb0c946fa514d897e45328a2c28322894fce2409414a7bb04449f953c7838a4f7264ac473192948862b09220a1e30a0c87846b586821ad29b5c55d26d5320e9e38c82a57b032495e528d82de4a32a12c1c325554a0e0e29282840b088410241dd83e60772923c50f248d22361a9888c91170d4c4454875839621d2a11c74906915086068918aa19f145c8674f818ae615d47c0541f83a60744a0ec337283705d418b4e1f9d62387c2468e9ea833158443c541788722c1a102c0890b660812a0ac56706d5504e26e83d2978319dc5e054118af615f439a540f8c320a4c32b53818b024e029d6c4c127592f4633182b6884714b45e88422a81b05dc27846258e521c8c31291faa81706bc0cc54098b6e0f52a03c50f08c5501603081c0a80738cc13f8ed8a8030d1c8b08576a7fb03340e041db8aea076a9fbc291051e066a9f9c1b503664fbe95b8272a7d3146c06881c0998712fc66153e1a7c20fe41f19006a7c33fe41f38ff2a7bf17b42ac53dd8186110c6d59192912f1d2444b53db8b8e1cec2ff53bf818a10ec2ed8422a5b318643284d69812608626b1c71b0e461bf26adc74b0d55354e05d917c9a93176c9de4c8988da12142418c891a6d344625d920325ba14a2671c1c508724b62661c7412535326e41f87d3244d32661ee8419187931c66a693d51a2131a6306825a953f0a0c66944658a32145c9ed93ee820312640da858d02022a7c2328c69195a031c08c91d703321cbc38e851b0b1a4f3c6a38d650c0e32646a84c6988ca2a7c9da84990e5e1c7428d858d18d231c46558d5b018e4f3c8eb8d451aba181c6a78c99883217f462e4c71893211942c6849518e2046406393c3154a32a2638c58d0932125428c851b196a475c62c93c318e610dc6744c6988ca163427b81b503320464063851d1951119654f93b518d212649928464989b15b498d446599761cbc38e85190a36163430384651aa6356c6a48d6908cf17f420c849518c51196397871d0b1a181c6388c4d08ca146424a8467099e31cc2fe8d4298e3119428c8517092a119c6384c69953e4c9465d93b50202126428b851b0b1a351c6b18d59099e4f0c6b28d510bfa10646344c9581fa338a649c29304e12c6625f8b1899134ed46984a9f820212641ba858d07450ede30c86528203330c66f83b709321cbc38e851b0b1a2a7c0298c8923ae00dc080855d0c0e33a49b585fd10a631743b8843900e104066448a9f0ada0e741db93b51aaa475c08c8499037e06d408080f71926106464a93cf033132569df8ca69927146c54880e31941040628b851b221e32ec6b48d4b189a0402644ccfd0b1a031c54f83b7191233a2648c4cb0cad32262ae849926d6212c3aa93570832328465d8ce4953f15b41ce93b50932145c28d858d192a2a7c0638c89221e32ec9e18c9b1932324464985fd0832133c6344a9f873a12648eb8c930b1a326c9e185fd192606fc28d8c5d083210e46488a9f197603da9dfc0e31479)) (q (ReplayFast.packedGroup 6 0x169c8ae414d829a2f04884946328dd1ebe2d2859f22b9049692a92bb10061eba08fd19b21ad04060808cf8800b0494002811eab33026c0ce444f86b20eec3fb875f0026113c3c741a983521082acbc12f00fe065a88bc563222d4d3e01d934ea29b13e48a652898bc64a229f9c03927e509963388264a93b1b2ca4e54858cee5212a31c58b28c5491e36992469bdf0ccc6f743a98bfa0ea2873c35d21cd2f9e0e68be697d317d42f4824a95c32b845fa8be918412fd616e82e917e92fa61708be8a2b33d540f88ea89bbf0fdc1ee8dde9c1b45646f9cdf31c19379e6f3959707de0fdc6ee55979bc20ff47e04de79fb63f241f88de6ab2b1d0429555938b9a564688d8364ab1f0f747df558d87f60fb46f0558ba0623c22ac4d57b1e89561e6e182211d6d56165b6843716e907e60fc9583a4361f32ab5ca17143e11245075031ab0655aa706ce0d07be0fc48184e0d9bfa0f6470655838446087c6dd556baaea3702a59d4b3221155a60aa81c08b07020c2c1556787062f02893d1271c86120c2348e88aa8f016caa950a1aad2559c10e8dcb08ea375265bccb70fad3a5685084771d2952dea5b95471c7552de23a848d1c615206a40843d2ad5160eac18583200e52dc0b45571aae23d5aabed57d1de952de2c190072b060594391871b053e52daac1c583200e54142c1926302be0cd40cb485f8ef6217c2995581886254c2abfd5732a252b9616f8ae4a4671d14919948caa9f553c6c845858b0a079a91ac745246a17faabeceb3044236fa7c4ce3f1f1155ee6e482211d7955ceab695732a5d35d65af82dd169535be6ba81f11add55e655d8ac705be2ada570cb0d15f20b7c57055779dea36540f78eaeaaeb08841118eb4aae70884ab0556daada35b2ab8cec104423732ab7c89715f15206a408b12aadb08846be4df390620fdc1f78df2aad710dc583555d87ee0f747045513aaba3652926d00702d121b6926886d2a254cfe046933eaad33adc10e8dc2aacf3b2475b84751d7d55960f78eb0aac7015444855619ba207cc6dc554f9eb607cc75554bd9e9638d423c8f5e8b07160caa78049297a193c05d87e2aabf3cdc0f98ea2aabb3abc0f98f60aab701440298ea0aa9f1c8c39487310e5e468c2f485e7074e0d74a5e954f2a79393e7268e5508ea393aaacc2e905c22d22aaac0fd08ee47aaaa6c0392851459637f93250e053ab68938e431ea211a47ac45838176160a47ec8fd1b2635ec0f88d8091fb23f40fa81ef1d5923f674d81f31de5160eaa6931b297a55540c5858291bf23f446f82df11cd160e05880b72a9a192c2bd86470e621cbc1d3835d22ca008c2c15165a7be4594a7d90d127f945961ae80b1016e0e2c0789164aaaf15942b08f60aaab1c8c38d83350e05554e2c281e8aaa33d141f18f2e8b070e9c2c194e90bea092aaa7c02329d145fe01c917eaa9b193ca5e4d1f83e6347aaa5d54b091a11dc7f1554b9f9611e47e15549955638b2aa3c4771ea1551678c8e9f03e63612aa1cd831e0e07cc74e55419e2638a423c8f1caa7f0a7c0b2553d8c9e54f2871c7230e361bfc871953d8c8e47eaa9dc2f10d5d54e6a9a8eeaaa6f479455d4f85aa6e07d40f78f84aa6f3f640f98f70aa6b362c0f78ea4aa673f647b881f31b4117b62f6914f29e954c6a968d8aaa5f3b140f98e96aa5b3d0c0f98ea4aa5743440b4552988d212046d95527807e12348bf55078c46541aa92c2a30df60aa2a91c56522f1548616f8896aa3f131c8af551d9bce0f7c7e952398e8a48e22eac7430baa0d3a91cc43d0b9248e2a8dc1ff24a9546674184751cd5545e3a3834eaa2b198c15a55138e8e17faa88c7452471543e0e394f18e9214bc8a390d6a4fb192c3575007836e03da24dc66109353fe67fc83ed07b63fca7fcd00707b23fe28fac35d06b60e92705d4f118a92f463a084bf23ea330a050c1af036e028486849898e621cbc2dc821b1312025c0e04ba997a20be60d382f8912718c4260850717511a3e705927d11260ffc1fd90308bab1754347550d8baa4a6a843cfd90d063f727eacfd521161a148434c0b8d72302aa85c1c70a5d542643086e694fb542453e53e78e82198425f93e692e7131c4b95509887a29daa83c11508c554160978162aa0704bc1564c1f888610fc60f55018c6618dc55154ff8cc229aaa7ec38700d1262604d8988a9f7160c1c654f99eca38e41418edea9ef186413854f581a210a2a79c039006e38a2a78c43d086e30faa2fc74328bd53be0668068931316e410d434b8e860d2c3e6887f28821a443308988985330a421b843d182d53b62db83d0a82f024404781c09477505ca768a3aa23b1cc439794db29464472a76c431147153ae2dc82168793095c1e454e9874e0eb4263838ca9cf026c0e054e5898e2ed2a67d0d1299e00c2a71c9b9086226f2a59c14d29660b4aa70c1d103a62714a338994a9bf142427e8bbca9bb0714a2d54db8b720852a6cc433076241baa6bc5c70b922f0aa6ac7230e361bfaa69c31b1571534640187d0a99f04a40b1426585d60992a66c1c5087214ba2fbc5490a9e17daa65ccf3059d53262898d62a98f10c495e54c5859e0b340a481e8a98705d41978261062553060e781d3059952fe2dc8d1ca97b1c8c38d83350dfd15ee2bd85aca7bf17c49ef54bb84d20c4aa5cc7390c621a32a3dd47b10f5) (q (ReplayFast.packedGroup 6 0x123473c566d863e299286dc13521b559ae28683d4acd302741ea55d38a12141458f535baba63c72259c35d07124d6c25956678a0e2c3aa59c6772965108e0628422accb185c32c548b858a522a9c6c42b2719598eb308f1b07b23ce2b30c3ef07ba3c3a9a4c53f26912c4e21c8b12acbf525c08a91089f9b0f8c7e6565d8c2e118ab2dc09701321702aabc7290e361aca7fed5571e36157478c4e5f8c8619242ac4a63887e298a72bd5a702cd2e465c88ffd1cae120472f4ffd890612147fe5659868a034c04e81c09643130425d8b209f873f0c2358fcaacaf39bc23e8e6aacab027c207565387e200f41b455eb83a201741ae80412bd559461c6854707a912ce33584b2ac9f09fc76e4c1b897e306ab26d2d90545592e01f8368ac93034406583d094b72e6c52d425d8c1a0972b23c03d2c8b15842ba83c0946728dc16f8a32ac8717a4a7d564181a2580ab1fc1430cd61324259563d8b0258dab1dc513082958e61708b9ea9370714a4d52fb88824beab1bc14128e9487e90f8004a92f19dca4b535f89ba541a103d35f040d58d61c19600ac3b1b5418b538dac3a4822225c0530ae60d6401a855d039602242d988430f1e1f943ae844b261531e6115820489c716ec27183d290df027c2df82169023573c2314011892a15cc1aa868308d6182c4088011001a0e043f487550fca2124425884318f218ea408c60b0ae6158c24a868308ae2044407875710de4e32b19c75526ad58c61fb8ed4ac5f185cb16c4dd08c556de33695b6ac5714fc2a78658976f066c992819697572eac5db831d168958a62049228902b00fc40a4fa384ae3e8a95fc519257d51be95b8274905b42ec0fb480187621b140b7928d25ba20b40d2880108414c5630580fd26294e1e11c81e8895b12b41c650c7a18e42f492e946e81db08cc9c3810681cf039c0d280ecac4f589c245847f1eb1589e7af84851ea5589627d83b125bb14b496e84daa9771b44a5d4a9f996a2a7c68056238a7a152432c542783ce07942a39426851b0c8c14654e78426025ca7355cb85d2489a9ddc5dd0e8a56b422193baa5671d14ad684432565557626f845caa97394c23b8fc89c9f552c7274c57ab96528462b53e1937226dc0184ff99ff24f8480750ad86b638326fec3f507e637f2844c7292a8e0b4270ec3ef1c3930461118dbe96ab30445bc831f16a93046195831d182141f6a5a84b30382042c97650778aca15842b390aca0d30fc41fe8f44a01711a42408e189c3742441ef907c9c23386caae906907d6384270dd0891c360f7c83b50058a8e14fc2d65001a002402c20c9004ac43152c2a185acac3f15342a285acab4b0744ad2561da2124332b0dd2d3032d561eac38f1a815b00ec05656198aea165ab0bc34106860a441364e1d86c622541f883ed1c3957660c39114aac7072c044875297530724ab147bb873e33e23dcc43d2bb10a3616d82570d7618cc3dd87b905191eee3dd87c31751545ead691472a2d58562809202903720ac40d561385420a740b355ed808257b2b08c6070e9e1d34328560f8fc63832b06c1810dae0c4aafdc3a32bf60eaab05c5450aae1942b04c5690ca1581e1c189730e52109a861c2f102d517c68618558870b0e142f8842cac0b109c2148729036e12da943c181250d1b4e36786d30ab1580e2f490eaac03034421655ff8afa19bc2ac55fd8466518aafdc0450fc557e640587e6abef20243f855f58e9e181aaf9c74f0cd61aaaaf8c77100e957be04a80beabdb025401855eb812600c2af4c80f1045579e41287e8abcb023c04a90eaabc701c43b9880cabc300e49a8d35106d1577e270846308be19bc5da55dd80f205a21dec5b10779576e01a8070abb31d142964c6d838e31b2aebc3430cda1cd29c2c09f2709169619a87048b3f16942cf8558a16f006c01480be83db42dc0f655d58ce612d25f0c30517c1574e71482831d9d574695b826e92eb57445098a2d0c6e25d2ae8d4a1142218cc4b554a18c625282ae7c61f0c361cd2ae6c487091a38d2ae5cc4b177618cc62455c98b0207aa3b3c7670dd1571e40587da8c2718543098734ab8b0a74351919eaa1b070c3a1950d069d570e3668316ab831ae428086e6ab7f070c195834cab7b16ac30355bb83860c741a6522f819248baadcc6690cce1562ad9c1c32b6556de177914aab6b16ac9d55107a6fe441c9a255b3a49e03aa12cc259056d568e12780db0bea568c21555ad8e8a56b25e4c74105ca2f2466155b187061f12ad6c1c5088614ba861c02907a52f76068942106ba17a4875851b0e9a0e0c1c28607073216ac1c880f71aa602c405b95ad2b62430c2a785530cf2434c5ee50c3a186453c0e090cf0c36050433c55b18e9a221c39a86cb229d356e3218d5aab5f0664ad6c0a309e5116e33584b480ef116c27a407580ee000403a55ab865e49229fac3fd27e956a68d58198a59b433c36592cd0df9569e0968127068a458c0e08173254156960e78244ab4746ec12255a183860d32acfd24f01d1413e0a081628bab070c2ea5043a09e11cc8214c0986be0d6c2054ba78c2e11725accc09174e2cec18d8b58974f0c9c18e8ba698132d8c6048baeab3b18dc94d559b843e3c1aaccc63123dd2cae59a8b2b16895176a2e834ea8df35a4acc821885f31f343e492190f860be415b52bb8e461c5c303519b8b42) (ReplayFast.packedGroup 6 0x170e3a5927c8aef1c8437f44d5932637ac50e4421867a0cfc49a42078056154410b9170834313ec9654125840e06844e8802f004a00ac00e82ed024a104c9f0440181761052191c50d27250bb61ae835f29e904960d089d106c2049486789c6824b0f5ca7189bd034227443fd893b09f60ec4965899722e207f409242078ff609440d089d1004a0074017802b040e4f842898025003a00bc015820718124f82103c2070e190ace25c9126840f22dc44781c50ff624ec1af83611222029495592910efa07fc3fe8997257a59fa0d5c4ff257a0ec43ff87fd084220ac41984010a5a14a4234870909a906860d087f9040e143c0d540e9838a03a2103c865138e0bb4473873d0ff624ec01780250056007445b81c50a5a20cc41c87fd0efe081c4de92bd27c221acb494207938e465c17688e70e7a22dc0e2852d10721dfc41987c30f4e1fec49d80c303420c8c2b186e12d020cfc1a889cb0bba17142e385c3278e45448cc80eb108a15dc01a8051056644f4103486b818621aa3fcc2ed0ff2239e27b84fd2cf50bb61ad835d06be223c45b82ed29ea103ca71488f888610e44e5870da32e26f2191c73d0ff624ec386873d0ff624ec43288b70186071429688390efe0c8c435c0a301d10c8e39e968110ca22dc0e2852d106a218437486db2d260c8c28a486585da06841ad835f081e06aa3fcc73d0ff624ec386d69701460bb443588b685db068405d81ab8ff226e20d0c9c103562d0c4e384fd11ce5a6439e96810ff624ec19f82ed108e211441d87c7111214b429386e7034211ac26c42ed83562d0c4e384fd11ce21944e5873d2d0219743868dab139a149c41988351052218437386270c72258c17695f3138506ae0d5969910ca272c39e96810ff624ec19f836109ee143c4e389c1111e570437389cd0c4e18e44b18df5106620a442293db05db1d3c3fd86652c2a25f44cb82ed04c2482a6fac4f72d021cf444786e71382239c1ad83610a4e12042359034911f270427b88e72d321cf4b4087fb12760cfc447888910762114293865d1b5712e425d94b51385239e0d5969910ca272c39e96810ff624ec19f802b0aa20d6c1af9197137a10e445b80bb11ce40fc20684f7042e24444e08dab11121e9c422922f0e1a075c4e695b712f936ae1ad83610dd61b9c31390a0835726e443289cb03562d0c4e3835f232e4b5c4de41ab8db606ac532c4cd0a2921ae06181c51b5614b20d5c1ab138d0c8e1b0835f250e265c0bb83190646258c097819683571fec49d835f06c24dd4391835d084e26f42f19287132e1fec4dc85090e7a24ec4888325035521963fd893b06ba0d7c1b096a109ee5a7c53294f5137a21944dc94d9138e24449438df5132d2196b5084f72d3e29943fd893b0bba1cf4b40850f138e27042ff9235246621ac43281a10f8e218496756a19686271c27e969f211a29961ae835f086e2992b4fc7fb1276177445b81c5088648d2b40c35f06c21aecb4056998ff624ec1ae835f0bb2178c21389bca7b758fc4e1519786ba0d7cb394a65a9ea26f23fdc7fb048e1fec488969913a2272c21789bd06be0d845329287138e5a744dc85c706be5362532c91113a2272c39d85db132e0c94b4e89b908664f6c8cb8865138e21845a184f714c95a761ad835f2d3702ec20756998ff60d7ca4e89c7122210bc4de82471396104c4dc85c929b1104e1ad835f0176144c209569786b60d7c209868f13715a5601580bead270d6c1af840ead230b0c0f550ad86be42b2532c5c714c922be4578deb11895a3e3a08527097e5a2c46247458e821d14512568d86be281c51192d713d559f621c844313fd4e4e1af836127251feeb4685eb2cf91fe62e589108e1b0d741b086630cc225f46f589c288431fe43fd87fd10721c34210568dad1a26e4015835b003a0d7c05f8e0cad1b0d7c1ad968d0815570628789c7138218c4ae0568dacfa5a34adec74f2b795a3628989d1116e10bc4de84390a1e271c4e085550a862734328863106c25a2ca4f89c2ad170d741b096898286131c258567dacfa0d6c1ae91f5074e132cb10567d939622dc21789bd08760314035967d13a25a1c4e381c501d61dfc41c919309f22702b43c35f29395a162878b42acfb01ac4e5842f2cfa26f2b41c5c50bfd10be2fa842ead03265c35c967fa50e271ab3ec0c508760714075877f1072464c67184f72cf72d0c4e3442f86ba0d7c06d842ea12f0d6c1b09096a137426c23b8e8ea12f425c8248475214959e678290fda1fa3d725a1c177168559de28584ff144559d61ad835f081a0d6c1af868f13b159ce2f48426a5234b1c9489254ace30be40d88177141a0d6c1ae835f085227c496b840b13b10be617c896b2cdf04bc0cd51bd930e37ac50542f985f2284c8de832d123946f617c8a131686283427e8f0485f309dc2aa854305f2195c38242f984ee2d0c5068555005e46f44c382711bde268c362825706c258fc4e08a0b05ae0c6c33282f9284546f613b8555005e00947be82730d9a49248de80ed2b6d44069e8915702224402905c66d059a482ca62412b82e204ac0cd55f38b561314af9547f85de2012a19d47f055950c6a199430ab8f0c7c4495407a80e0662845d08b1c760a04711508b84fe0a2c77044e78e6a139c4084f69ab8e111271ece3d1eea46247b45037a22a066273cd0372116))))) (q (q (q (ReplayFast.packedGroup 6 0x18b256cc12f138d27461ad8361206a1234842462d86c2284427c91971406233421c8ce3106e20644e88ad9210a465c50188cd08722844316863906b60d8473b952720692b6650882570232382424849d1a32e280c21c835b06be274450cc191081d27468cb8a0314220d6c1ae835f13a211e423b902693a328441ad89cd9cfe11d473249cb86b60d7473984751cc1271e1ae835f06c239d473b84191ce1142e2aa85430ca227945128a1106b60d84516850b0b8a42748288475215526f612389569373326ca8544d586ba0d8433084d4932f0714959496b86520b94a11495d86be0d8435d86b912c24a1c4b7491186ba0d84330866312b923ce39e95bf228e533245bc719229506a640187c708660ec40d49260915f0cbc56c47b986ba0d844c28deb13e9170e1ae8361115d135e3a0825706ba0d843468cc309ab198c26a440186ba0d8449a8deb12950ea650a8deb13190acea84883484af12e44dc82b306b60d845a184d704ae285450584f9075242d4735846d20810ea625c84d70566095c5a18a15141613e41d4898b11e604bc4b682d90802056c8fa440185660d6c1b08fdf08d23f121d4c8f305de19b4adb90c528fe56d481f8083025e10bc3fd88c512da59f4171889684af0acc12b84bb0751095e25c947f09760acc2aa802f2ce2261c2008333066a268c139896b04ae26f2200c2b32ce20c645a18a0d06b61ee427e86b9116e283c2e18911252e100446149118b8e247245bc4b9083d170e4ec82b3168628343dc84fd141e17147ae44d789ae27421d4d671031e59d2159c5c3132e0ea425d8a0f132e0ea425d82b3014613dc25c835b06ba0e940358083192e230a2e1c4b906b60d7445b899709ae0ea609289d10b8625b415984f70972155401789c7122209c44c583a9063637bc4d34911856612e448849c792da13dc50e83290752262c488c19128fd170e15984b906b60d844e88a0b05e223cc4e385c30c9619b448882dd1315271e27b8a1d032251fc4c58de9075124467e1848108d23f8a482c197035e059a26dd1b7092a040c30895e908ad135e25d8dfe87cb176421342b385660f94b4982b3097627621f2c35b06ba0d841f284d712220fac4e38df687cb0d741b0890509b60f9470b84951c05271e24a8df092230d6c1ae835f06c2273226bc3fd07c6135a482c35b06ba0d8482284952049135e1ae835f06c2380424a8e06856712e44dc82b28753271c4fa91f501062314479843905ba31b2159ca0b098228642a1855507520954159831909ae36ac50e865917460bc415142b39416130450c83a904aa3df44c584f709720d7c1b082b3250e4dd44d3872104ae25b409782f1218604948da95b50106271c2c68a17118a35244fa42b386b60d7c50a82b3120a103c28a42b39416130450c85430aaa13dc25c835b06c2064c1598e430df6196450e90c30e7a1ae4092808312421ba446292a52b7d0ea648889970752241450e89cb024a37a619589209b5728741ad836105662e8e0978125065225b24e8ca0b098228624e5c12506b60d7c4e5840f13b5272e1eb8a0b120a287427b8555005e150c1af83610a2a4dec0e389c7250e4dd40cb89f50d6e04bc2188ba30cb209ccb188dec920b13dc1ad835f06c2144ca4e8a0b13b6285409284d7138e27d41d8900308d23fca26bc12509ae04bc4b683271241135e2608a19024a0d6c1b082b3032e192c0ba896d0636269a1d4c911075213dc2aa854306c224143dc84d7139636ac4e8848108d237a480a812f0cb136ae25f8daa920b12ec4824dff897e28423dcc4bb1425135e25d8dfe875312ec1d4891109ae37fc50943a9897e0d7ca4e84f709760ea220fc35b06ba22da1d4c4b906b60d745088a0d116e04943a481c70972283c3dc843d106620e43fe88290efe219c72483a913e249a420f43a9824a071c50787b91072219c3bf874906b60d7421782ed128e230c2ee80c325f60ea49de4e49876227c421782ed128e230c97d83eb2849382609794a09bff04946fcc32b1239136e1ae835f06c241d424a905489af135c26d83e5139537d621789469bdb0d6c1b0900b1bee11ac6ff4de986ba0d8472c84951cb536ae25c835b06ba284409283a3074a16ac0418a0f2506230a4e8c35b06c211b42418ff4939b40ac24a901e93970d6c1ae83611fea12547f849c786ba0d7c4e394f51189271e9419197142d136e1ae83611bd212546f644d786ba0d7c1b08fff092a400a20fc4db09ae1c4424a841e932f12e44dc4911932e0d6c1af90ad1221270e4d392871429270635c873f0dd126f61ae83611dae125476849b986ba0d8494e49978aaa150c1b0899708d2120c4dc86fb0cb20a8414b8e4a93730d6c1b089b8932f0d6c1b089971373064c15949978aaa150c1ad83610df6196415082971c9211b47d4497d836a1cd24aec95d1bd625b24b1c2d523f124ee3fd89468fdf1064b2987ef268924660ba830e9223103c4ec49058a262762473c01d07ae5a52447d277111e40b41f58df891530d741af88e70b1a3ccc7928f3f0832246421782ed232e241445493bb1251239e1ad835d0745223e1f1888e916f16ac1d1488f87fa3822435c5b107c61742432c1f31d5120ae2b294568fff17742ed893f085e27523fcc5dd0bb6280c21789568efb44ac1b5470d8aca08842e8911b10f11c2639087170d5d) (ReplayFast.packedGroup 6 0x18c41ae83611bd60abc39c86bb089628540b78921064a224c37481c711121fec3e1929f0801112e09a81a5229a112c19289248897453433086310e721aec44986e9038a071c44488c70ff64be4176894f0bc627e209ac0c3034a0d741b08a13089637ac50e813513d64534b428a22826b030c1ae8361089637ac50e81a5142604d48a68a22826b030c509850b026a069426a833b04ae12dc50387410862149c419883f108a1f4c2f1895b0ff6572c480450b89ee2d0cb3b444b81860694509850b0896288a285c1a50e82030c4c9813509aa284c451833b04ae0d445a184b709ee143c50389eb0862149c41b8833107e21fc42287d30bc6176c2ef85e112b61fec16f94b109ae18d431588430eae572c2cb44b786be0d849ba872306ba109a226cc0913d5112e8a6968b143910ce16f9422826b0d7c1b086b70d8a4dd451140c3ad0e030a075c43f086222fa070c1a506ba0d8407540c3834a030c0708a0d124a1d0409a89dd232e27e42198257299a20cc41f87a70fa656ec3fd951b129d04d63a082570a0a112c463843f038a04d4297894f107e1fec3e995ba88970d74a1089f9024a10c418e929881c3030c6a480e1024904d621f81c52936029496f40e1845e095c7bd8833105204d4946919701c104d611781a504ae0d741b089d9229a276c6f58135130108be27c84fb13b103860d2825713e2453411740c3834a0d741af83610e8a03840618a0f143e453427c8a171bd6263c225844d0ff6254c2f1960513fd113612b82df288a0c74494444b86ba0d848a68a171bd6263c33186c509f20cec42288331c26071420988c8818703841eb87450db60cec0d2825706a2030c45083a9089627e421782ed129e231c2ee81c5088656b44cb93bb106654442c78591108a1afc361912888970ea419d85db08961e9c42286bf0d8610dc2ed88a107ae1b6c22682572a1620fc3e9883910ce071c1a8834d2a22180418e858f0b2244a2226c7fb129e032492889248897095c41995ad0867104c46343e588925252117c7b9026b0b7c1f440eb8cc2198c8de40c38e8a030c20986c5067606941ae835f06c2230c8a684f9118a170c33180eb108a20ccb4784372c0a22fa075c5db0bba22fc21788ac818705bc362833b034a095c0e284432b5a20cc06186611a2203aa061c2572b5a20cc0d2835d06c2030c5058deb130e198c075c8450bb617746fa89f08187095cad688331052110c0e283d70db613e496e84d9089a030c44f80eb0cc621142ed85dd13ea10bc4a540eb84ae56b441c88671066110c0e2835107ca21142ff93bd0cbe16c42c8867f2252545c4cb87fb0801030e12b95ad107e20cc0e2835d06c203ac1f288450cba12dc09a878d0186031411743e58bb61774117c7b9085e1002075c2572b5a20cc0e28663108a176c2ee80eb0ff60b7ca8b40eb86ba0d7c1b09605128503863a2833b034a0d741b085c701d627644f087ff13ba22ec8a684f90d8a464c07089da81d706941ae835f06c210cc28580eb141e287c8a69605142d03ae219850b085e1d1407586c5085e1d1419d81a504ae0d741af84fb087a149c41d822f07ca211a117c6610cc610043b285c281d70cec0d2825706b60d741af8361141a253c1d488c70a0a10f429380c3277617740e293c7106620e491a87a7108a1dfc1f583fd045e1afc075901f089640aa219c74504ae0d6c29487fb0ff2176c219854b141a253c4638505038a2f5c9e39235014620c2294c74504ae14a42a58a0d143e231c28284310a4e071c5eb8839246a1dfc31647f9943e254c388c4310341171e176850b0e22171c3fc85db0bc6254a3fcc74504ae152c5068a1f0a0a10c4a46883910ce4b4449243a986ba0d84330866307511c463a2833b034a095c1ae836113b227843ff89dd229a13e421b86c513b60384a4645c78e8a0cec0d2835d06c21fec2e389d913c21ffc4ee914d038e13e436289db1c2603866f5883301c226022e3c7fb05da142c3a282570a52152c50f81c7247224922a5c4fb08622002294c7110bb6287c0e3843102de5892285c7450676069412b89f113fe27e44ea914d087a13e436287b90a4e198c41d88470bba250ca9087fa834b069429489b0834b152c2e3835f06c24a1c0d285150a1506961b0835f250e288412b85c713ca152c512843d14221414a4688330ffa1fe44668a030762499c0d292391259233621782068a53095c2e389e50a96289421e8a110a0a523441988290a520d7c4668a2d293a28849468ba2919b095c2e389e50a96289421e8a110a0a523441c88670ff21d14b41454b8a5228442e389e50a0a095c1ae835f06c250845018431119a288494390cf136228b439e94a7106a21842a5966d0249152e1b088cd1442433c51685c713ca15542a185510a96172c49548cd8b8e27941ae85292842280c2188a110a0a095c0928f7b10661ff495e89bc8a53233464d85c713ca10fc508850504ae071429488390efe02949558957085e4b1c50144ed86be0d8427a937b09d918b61f592c68b8f325c3168745144a1fe4636883910ce17fc3168a251936171c5168d498a26302264dc5550a8615442a5892a98db18b4512844318d9325e5089685144213e43168745144a095cad6852718db233421b8ba385da280a316d6851812144c31649cb8832272a316ca210aaa150c3288a2d2d3a)) (q (ReplayFast.packedGroup 6 0x2732103c0e1004a030c0d2825706ba0d7c1b086310c6a0acc4da8a07250e10bc1769197084e288c4ad88d11452176427c8997278e071467f923481d7038401285550a86194400e80c3034a0d7c1b0899b13d64a1c31885070a2a423a070c0c3034a0d7c1b080e11346284c9438739141a1ae40758207096e27c2103c35f004a0d6c1039029040e009412b81a514260d841af80c313464a1c50684fd05f220cc35c873901c203ac42285e10bbe227400e8351067e00942aa85430ca2086a103c257034a0094509836106be030c4d19287141a13f417c873910661ae407080eb108a17842ef85550a8619441ae841d040e416c0d2801d113a0d4419fc62f0c5221049f1420786b60d7481041358c5e18a48d740eb86720cfc49d4025803a030c0d2835f06c200944ec80e11346284c9438739141a1ae409a80eb13e104d621784b7067e251a075c35f06b610e4b4d88c2804b0074012844d026a2d0c07585550a8619441ae835f06c2141c831909f0832081c8cb94f52c0a55ac2218c091175081e206844913f104d601280c3034a18c420089b4804b081c06181a5026a1454012863112ea11d424689b502ea0cbc09789c7032e281c05d84ec804b04d428a820701d615542a18651003a10cc220803f02320d8412b909906b60d7c0128db302ae103c1ae836120be10646af8d610aa2062c85181c123221f5c8799211267e3e6a012c35d06c2417c20c802506b6428c8c887d70eaa43cc9ab910d267e3a5472093811f351106103835d0aaa150c32883610866417c12b909901d6007474481911c32022c01e815d1b66038c02993c0886704d428a820701d615542a1865108ee10cc1ad835d06be106450c8e72826b0074061835f06c204d2103c01d01860d7c1b08207026a03ac2aa85430ca206941ad835d06c2110431889751446112c8118419140e0bb4276d19711a2110c514444b8c620d741af836108f2112450e9605025e272c50344418aaa150c328835b06c2411c1af835d204e10ce22084490866465c2064433881a0d741af836105da581421988c488830d741af836113f20bb48cb9605118e10ce221956a840f03ac2aa85430ca200741ad83611686081c2009053208e133c60489dc880305d44ba832f2cdd081e2aa85430ca2030c0d2835b136a26ac318850120a503ae2aa85430ca20d6c1af836101d640ac819897508f204bc73141358a1e4a1c4cd40eb8aaa150c328835f1e760d7c1b0897508ea12340978e74803b04d4075850b0aaa150c3288207003a465c1eb80c3034a0d6c1af836108664a1c28a968d080218c41ec905281d7081c00e9197018610cc8b880eb005615441238216886710c44cf440dad1627d2200c35b06be0d84817907308ea41ea17cc7410a4d007600e835f1e5d0ace1ad835f06c240a423a906684370d7c838401d826a14141b0801d219e0694061836106be0074943874104ae04d41eb85550a860d6c32884ed136a1adc31882b3207900761039197026a0f5c06181a504ae15542a187410a4e20dc40e887f0436267c4fc82f90a2a06a4366801d0c4e195ca6189850753198c16f868c803b1b34199917102ea0d041eb82570056154400e8217075218dc4b4812f2986065c4c280bf0cc60f9406790e913e90ea61b0968b293e27d217cc1a50e8204d412b85550a860d6c17c8651140e18c435c82b320a50be6061899f040e15542a186cd0e9a0be432b83330e010be619881752cdd00be0ba8555005e0ccc6f7966f04e1086e1d8835d034a0ea43a082570a4e20dc43f835b05f2231c04183a70b1a086c34842f984ae0ec40d287410a4e20e43bf8925014a4b1a10dc125034a0b5417282e911be236c0a09504840f42b447380f506ba0d6cb1083a6826b069409281351426030c4d1825702ea0ccc17c84f711de0ba41f441a98ff6081a09ac12506c20d7c06189a3250e283407081a50e72103409a81a9232e27c410d88c3086a0314951891c84370ce48cb89f106c20d7c9438a0d0a061ae412389470bc621144448df917b106a61ad835f215a06540d4891d06563fec80783d9201106a650785030d720d741af87fb128e0cfc2ee88470352218c4f8844129ea230a09ac5550a861b6c328836106be030c4d19287141a140cb38821b065e25d2061c4010186069409a873904ae142420681252cda48147bd440d8b962472159c50907b20f8c15994a684370d6c1af821a880304d429481a4843741ec82983e32155030e2198b43026a069412b852b0186283427e8401130e112c09240c39686069409a85550a86030c32882f5005e00ac2a8835b06be0d843188507093e47bc20087fb04ea086c7d98f9f05ee406c0c7840c8a572d0c09a85550a86030c32882f5034a00ac2a889d913ba08bc318849f0ff6086c49f8f9f03fe2452219c433034a04d44ec8529893e0492219c4f70a1e10ca24fc6bb038e571a225c31f05be5112219d68b026a069420084330d76112c49083251126071c0924433834a04d439c86bb0676095c0708a0d1416261c25b816f13e2127c3e888470bc6251c3fd831f086510060d281350e721aec19d825706ba0d846f5840101c22834505816f096e27c424f88470bc6251c3fd831f23c9127e41d881f0f8e14ac29392610346106424f44b784ae10bc1769197128e230c50795ad0bba46b2200c135034a) (q (ReplayFast.packedGroup 6 0x3d4b078440889713642a9816f085e00a41e882530a520b5406795a50e461c6c269854d0b1a455437f8f450896274c28589de8897112c49384d5231e289a294c1cf2a7214a407a839f1c1a1102294cf43039e3bac0f88ea48a4f0314ad9450b86ba26da281ced51dd609ec71744d989b2094a280c507137d13b60e981d12835136605d816f019e4ec407b44d7921e273c192899489ab249c4e4831d1359134e0e981d1061e0c440d887232b4912de1cd840e893b55846b6448f8036583a226c44b124e172c513444b8b921714497444183a25624489442f81b617d4ad244219036480a0b7c24b02de1084220416f884210bc49c929902de42dc49e80290aa6142427d8959129a2f741e8949c884300740b7893d085e240c49c85570a8a154c2a68421216e071c21889412c822f742f88959045e172c284844b126d10860b7893d087e10c421088aa8883240c1a6c1d12b1105be0b78491089a240c0e781d10a260cd41258415128a0d34ab884c1097625544a485ab0cd62ed446a83932afd0d363a6839b08665324303416f892211340b7894d045e143c19b812f295505be4ac816f0a0225120b7c95912721cfc217848f069a1f2c43087d10f8e11344e091e502de24dc1978441126105be4ac816f245611ac4a2449181760922247c1c712711136124842f1e120744481958b0aa602ec77f893d0b92172c1f983dd12a225647828efd17ba50e2217c90312720c741958327126e2564217893088971aec9534449a3da0b4a220c639128910ce2ab8545192108be0c0822e885f074c0e8833123fd108691b8940883f17bc122441d803a04b495092ed016203da209c59306b9103613583168803007493180b725a50f963a094408767007407a9596800f1834003863c86c300fc2b3931686bf0c4c18785bd1a390d760e384370bb6081a1adc23304950d4629a8d24868f44ac1b4433d89822c6219cc5eb21110c8e199819a85f300fc65942ed88862982159c443087a293212bc01d0da21b542cf423f8af22ea2117c1d303a21b5c18b421b81b6034412442078e8e48f20d4cee71dd2106477541398efe04e20d3c505112d06963a7933082731f3c1a341258e9226e2075c66507c9030e40194c6803b007406184cb083e0072061c01d09964ec48fa402f88323cda015d56d1b2900963a7824e803b007407584130049007601280eb0646030c0d28257005615441ad835d06be0d842898139005e226c4d588b3024a08643a084f9038a5a2c839905d20823e6470989a70b6a20dc4198661103a20a424e81a709b21af400e8637091a25840978e8281c318dc172950c805f0094075851301c233d40158551004a45c410b817506661b341a0813904ae15542a1802f2cde431c0cd81410cae447c84b8701047e057c45b40e1804a03ac289802b0aa245c410b87fb038e05d419981390646030c0d284f92d1659bc070896f0c6e2f2209cc0250186268c1999670824b009407583230186268c4d584492d16269a00ec87f103200740d2825706a21a2c248848f0ae6158401f91b881d70074b4580eb13b6081c11780c31336009412b8125106e3dec0d44125803a030c4cd8175004a0ccc0d28661040e08bc3a089d904ae15542a18361103a206443f83e51302473432b89650c6e40543468285092103ae00e89d92182081a070c35f06c2270a012c2b305da0ecc01282eb0679009609287fb06ba0d8412b81a5004a038410d850705f220d4430883710fe04e43a085550a8619441ad868b0b1a03ac376832b115240f484283a708ee057473f40eb843603ac09287fb04ae038428386dd23c903ae0d281250ff6095c10d802501c2141c17c883710fe52e4174874102721a2c19c883510c220cc075801d0dd21b9c422832b0aba176c2ef85e125290ece09287fb06ba0d841768deb0566095c0d2802501c2086c28382f9106e21fc09c874112da4a6c17488da824b0bb41598257034a0094070821b0a0e0be4419874101d6049419c83b305aa0cf4200895d1266178c4224401834a0bb41d9812505d2030c81f88e304c2258a1d9c12504ae038410d833f8a0e0fa219ec35d06c237ac06181a50cba198448889a704c24a02176c257034a0094070821b0a0e0be441b887f01860bb44bc866329720b8447142ed84ae069401280e10436141c17c883710fe20ec3a080eb06be0d8494382ed067a198ca5c82df05c21fec19f88470d7223da19fc5e311ad0bb61b0835f250e095c0d2802501c2086c28382f9106a218409c8741131a1ae437482ed0ff60cac48542ed834a1d0410d80e104ae009428382f90d7220ec0758421126a178c42386612d16262a159c257034a0094070821b0a0e0be441f87d312d6049210dc139034a095c01280e106c20d7c06189b5250e288c27c82f9106e21fc26b85550a8619441ae821b132637aca4f8a1c84370b844804139834a1d0407580e1004a030c12b835b06ba0d7c1b086310c6e18d43158975136a13549438a2309f20be441b883b103a0acc1d9813913260cf410d847509a6408420e8846843703ac07080250aaa150c32889d115b104e61b0835f136a4a1c511825706a20d746f58261143a112482b849d1f5a0ddc09c8be6840f0074061835f06c2266c94389dc81d7038401285550a8619441ad835f06c203ac103903d210a11bc23b908f1432) (ReplayFast.packedGroup 6 0x2ec0d081d303a208b48ff84d68357074c0e8822d23fe06ac4d68999034224342e48f088357074c0e8822d23fe26640d080290aa62f741e8848f132a52744d484fb253106860e981d1045a47fc2a581a1088206ac05d82f7063a13b45ee848e85ef152c0d580bb045a068427389b717ba10c44dd41ab8882006c17b822d0342152c0e981d123fe150c5ee848f03fe06aa247c99d0862266217bc22d05ee152a220c54b0882244c05d854b045a110417b8912888308b40d0854b087a10c44938bdd122d0bde28992f30106498a0d0c1a103a6074411691ff121a110417b8ed48883074475e41a18036074497281a08357074481884908343152c0d080bb088106860d081d303a208b48ff9243133106862a581d303a208b48ff80290aa6123c05d85010a562f740d583d1293a06840e389948a57006c0e892e5135906ae280822d0a96123c05d80a303a607448ff801b0052154c5ee83d1293a06844ce8999135203240d589a08a0308b42a5848f0176074c0e891ff003600a42a9890d124e244c5ee83d1122e527428041a180360c744db89bb03422712220c1d1088238546ed45018342248a247c48f0a96074c0e8822d23fe00a42a985010e9a2f741a689130a2610448a983d48a03006c0e88927135a07fc2208dda891f07442479589124d123e2a983d7005208b42a58bdd07a2151424744ed935a10f44cc44e7939210f44db41a7887e069a26bd58b121908c686b9161046112460e88ec6845b14b4273822d003608ac0e884d70a0240c42e584911331135e11684d709d9140678484d789ce08b40e981d10656246426b44e7845a074c0e889cf09ce0c7448c89b289cf08b400d88ff0a56075c4c8850109ce26ca2cfc6b70d721aeca70459186360b5c7d1458fab6e24aa2a5c01b04560922116c52d003608ac0e7890f125e234c486873f063e435c3e487a70a860924116922f122e50847bc81cf0106354caa189130722152c784422d83a23ad40e981cf0036075c484822d25f219742aac14105a5154628389d68a970fbc7bb4543803608ac125452d83a6074448c452b839e3a72285c21f2a5d14060e981cf03a20c441878721229113b600d84e783a2112226ac1ff11c1134e0bb966e889307fc75a442fa2b23bba103d1f911b905be17581d3039e47e200dc16f0036081c21784d508722292217c42f048e23ac21b88f8840f006c0b781d1040e229412380cf2b4a234c47288f90bb21c8c0e384ed11c20c7443685c92af608be05d88e8840f081c00d88e4840f08bc0b7801b09aa03143a481d111a60c74103923a845f006c0b7844902de006c26984d503a6073c0e890d70fa220ec27385eb11c2091411781b111ea570c67188fe89cf006c47c44d5885e23aa269c749038a10bc0e984492532435ca7884b909a6267411789f709fa37bc50244d38f9e219c3e888030f02176c8b793bf0c0201ac1ba858d0755112618c84d311c111060e8821d1d79081e05195888037135422081cf03a205bc10385eb048a03040e284e70e92006c44b852d2a6a20e4035923e803713dc0e781d10bd609140608749036210bc00d84492b12140405184d3063248ea224c92f0a0e246a00dc0c1036e06c40e985450052154c0e8801b0e9a570c3038501121a14ac91d80a3217a0cd422483d12c1e244a224c1cf0a160e7ca9c85ab089114ae18c831b2cde241a280c1d12b12028c91d8319063a0c9c0cd812f12bd139e0b78345040e073c12381d10bd609140df844109aa07142178557005a15144dd890f2b12028c85b92c70efe20e428086050a56273c28989bf1e8213e44e29153293a433c36583352392139c37e866b0cad14ae0e2852a8a0317ac303844b0e6e14044e7452b8e7a1406280852c89ab11040e781d102de081c2f582450362091c0e988b5114e071c26a88cf2b8622c418e94f10e9a181c2d588cb0982230226ac247116a229c195852b253111060b782070bd61104ade84d48a57141c46044d5839e091c21781d10bd609140db81b109aa233c12388b5038e232c17492270fa220ec46084d98982523a26ac8b511960ba491387cd243622f421888b9038e229c0e981d12b86112c458858d063a135426c806b03f514a619a966e8a1700a42a9840f2cd6105226cc16902ca144c09784498aae074c2a281cf0cae11241794441839e07440b782070bd609140db81b1018210bc22044d583a6073c25c84c70696517c32e82d2889b163422544418872245c4dd8441089a56f4500444d80d607140e895cb0fa220ec3c080e5014627bc70984c109ee06640ae957088971d3430344419376074c0e78441292e0b2c16989f305aa19b450084bf2a1a0bac4b3863713dd11064dd8749038a260c41e87cd0fa221fc41d95bd140211042c694b1098227ba220c9831402198c4dd82dd0e92073c47e89ef05e6384c260945b09ee1a3450286270b49081e0b784d909aa112c10383190aa610bc01483d1039e153412980cf2b4a14a42ec844101ea54c47a2819522aa358c226444183a25624493890f2532071c43683e707fe3812103c4d909aa05bc10390b70881081e4ef842f13a6176c2a9802907a2073c4db85290882071c16a80f5040e1634a9844d582de10bc26a89d3086e277a26ac16f085e10f421889fc889705bc2a9842f005213641e88545039e006c129844b2a62)))) (q (q (ReplayFast.packedGroup 6 0x145c9d992b5174e2a7a44fc3ff09ee1c9438e85172796339437e93b5241a33b44368cb4913b2ef427c8bba9137145c6768cdf198a3392448c8910a0e13e46294891989613f46224889a9be2f0a436c4cf08e63112433c05100a61262431c01526dd21162af8d009087182c306883f9a624ad468943ff87fe20fc1f983e71a8520fe6a583db1aa90ffe28b851b22d24f2c41f8d3507fe328a41fc3f907f632ba41ec2ef0cda56dc359858124e6431241ac509112d20c6332949490530c7ca22481b813655a240cc64d0c8a1492402d4b328c62f02401c567090e0fe436f875b110112c613a8271052e4eba257c27504e20a3c9d74147895e051c25848018ad21a8c1db47ff83021b5c9d7831310de1ff689a92868ff710fc2849298891f1c5c3a6848e8d971b2ca3547f984423d92103c1d3039e081a3f7c02d11d91fae01688e88f9700b446947c7836656ba3dcc52b02c91ebe287817723851ea62b486588f4b0194a0247a18b52168c292478d899656d23b2c62903310c8e0ba83228e8f47840cb4745a3ca2bfa39fc27321751c060ea91d10b020402376c05311211bae78582831d991ba606c80308dcf0bac40246dd866a05dc288966e8dab071444946d3835e065c362c0b1016e14aa337c443038a47c2257c4af178219bc1384121880a456c29f90ae8003000400681208d871fac1bf445981fa116235fc02d11c915362a685810afe01a401846bd8e8605bc16f8663289d1ade9779439250d1a2e394871b0d591076093841c8b3b02cc07b459b8b3a14c42cd467f806e01ca210c42101d5007600e8e568cbf007472f4639803a57b231ac01d0da518be00e95fe8c5b0074b0d462b803a4b52314c01d25a5189600e87ae8c030074adc45ff803a569a2f9c01d251517c600e919a8bdb0074a9545e3803a3e522f0c01d2a79177e00e90e28143007405045dd803a533a2e4c01d27bd171e00e862480f7007403d407f803a01fa2e2c01d25d9170e00e92b88b4b0074950459f803a44fa2c7c01d0be5161e00e8d028ab3007486a4557803a47ea2a8c01d230d150e00e915c8a5b0074869452b803a43420a5c01d029500c600e80308a4b00742ac4523aaae56f2290c5e92b79139e6dc84e71d5d00b600d822b049600b412445018aca44e2276cdb909cf088474b44d781f618345f344adaa5e35f215cc583089508b615c840e8277332467b81f119a900b6041802c823f374476282211ec103260d9897c805b032408f80bb0342065409d81cf005a553ca8983f30459047e08f802d039e0744abf441385d2104a248c5650fdd09660e39516826f04dc12c448fa83e0682206c179081911262c384ac8883187caae417b827e577203bc17b00ed0d363338d5a86970424b0b42fb803a08ac00d916285ef17b4b0042318b724472114c617274d089606c94fc82df1d0ca58402d827603240d08557005a00a42a985ab02de12e41cd839505ee131cb05942123920f441128431046237cc5028a0113de063c0ca9598844b068418c89e913ae488c4db416f8b56032411280bb200e05940b4812f02de0bca112c5ab0b1a04ec08f80c903420c640e882292ae2063c0ca816b25ee059416a81411ea61484112834b05f6278a114c11f0276032428e8523069a05bc0d08319139e167c4db85cb0dd61e94114434d82761494064811f03420c6486b87cb0f4205bc114834d12fe2fd44f489e328b6275a1a6c4310b96281451585e92c6a12fc50d422983420c640e7957705e60a6c0b29007014608a20b7c1a103a6073c0b78141283e1c8416942fb83420c648f2823107da0fcca10839120950bde1ca9421073600a42a980bb096e0ae620a850f07a908c62188509140908b62a889e8844f172c7a2413b823e03240d0813b031e065405d81a1063200a40e78f41224654c4a9a9539044a4ac411384b90036074c0e88ed51c5e3af46c596271e8e07fc01b9188844f06842ab8545053a1a8c3294225939e14244db413b869a047e0d08319023e04ec86b890e8277006c0e981cf292e24240eb87c90f4e48bc9298916823f047c0d083190036247c48481d70276199448790d705ba0ae43e6411f921e03240d0831921ae1f4441d822d038e24bca47891a8193068418c801b0aae074c01680290aa6073c08f854b17ba089c0ff890f122e071c86b87490bc603243e882311076075c4849497045a479429784f708620894489422d83a6073ca4b891f0aae15142a9854d097e163a113c54b17ba074c6f781a10632006c0e78995133a071c2f180c90462075c4bb9497134a089ca7884bf2b6e26ba113c1d31bde2f742ab802d0052154c2478513044b02ec1138410835715942e6411f803608ac12481a10632006c5ee81ab121e047c48b41ab8036073c0e88e9703ae2f743a681a10632006c2ab81d3005a008c0148553039e15340e881ab12f626eca4b9255071a1ea475c87a1044a028cac484191d76089e17b83d48357074c6f781a10632006c2ab802d039e435c11387c90f961e9c3d09255044a26744e9898301460bec289949713ee433c0bb92cd280d068600d81d1034206ac224822d0a8612445ee88a70882244c21f81a11dfd12461168553088200a41e8949d0356006c48989170e22248a220c54b045a150c3a691530a2600a42a98bdd01760f5420842f7a392433a0d5c54b0356) (ReplayFast.packedGroup 6 0x33b43c38cf1006e1a94a07856d00e6337c3b984770fc2222a13cc13725fe1e1a09bc0870d8213443518569281e334a043cd01010e336a07fc05b2741021e466860b0d820a2c65a88cf19be159c23a808719f21c040ad8683191e4fcc67e87dd0dc24f22043c8cd119e337c1458cb509a2334c3608701026e1f5c3aa80ff1996160415d91d5010d04de36093f31a0d03fe1458701119a021c1cc88a919c1021e64788cd119e337c01c8475051632d42688cd3190a182c45086c104f203a467a85190322328434093f30fae1f843ee8755101e1dcc41288ad0932332c4638053236e0aec5048bfd08ae0df4043806f0cc603fc09b80c5038a1d82467c28b196a1b0413c80e919ea4d54650815b0d02031c235883c919b228467648c5a56a346245fc02704311b0613c8cd689a309e413b86c1050209fc6808cd71a4e1e1c2b480e919ea4ed40df8cb519da056c64788bf09320dd467483a5279e58a46728ca109a220f245fc2550e5606ec0ea82d30d460bca3c3c0e919ea32d4063819119411b0612a88c5274a09e43608cd68edf11b440946c1918a03ec08c8255039a03a467a88bf19f22a7c66e93b5020233c4676861108da204c3608c8f07fe00dc028867f0ede1e1c08e46c1a76a33b423683590c821b0466f803f0ac2232e1b587d71193210444d8cfc917f046412a80e9117e33d2462ccdb0e4b1c9465a48bfab8a2a7a456c05100de038c674483d991e32840748cf5037e146c9968403072233a407b8ce519c21cce071939a8e4b03a40c98cf48e031a0413cc8bf118a09e467c81f1020109e616a8279115a232213cc8c50ad20b540748cf50e661c940dd871d036a1cac13c819329820b3c168861927f233cc3808525062a1a84106883c9193231416a81bb0e5623240ea82d11199232646282d5037604042b48167118a0b540748cf50e661c940dd871d036a1cac13c819329820b3c168861919e64fe43808525107a083418a48c799da125424c48c5918e232a45fc0e919ea22fc46288ca917f232416a81bb0e5604042b488bf0d4222b4a658278917f03a467a82d504ee06ec39588d1059e18644698119117e1bec46748d3919203a467a93b50a3233c46768cb50932064c24a8cdb032233f465082231585234616a81bb119b09e40b348c985aa1cac0dd81d505a2232446648cf8e3a1cac32a87a90d65233616a88bf01d233d446586fb276a09dc65a819504f632846768cd30076186432c826f0ada33f417e8cdf199e11dc11093f4919734041448cb491930b5439581bb03aa0b4413c88c781d233d4462cd01050e25c2461d5e7236d09e60748cf50012064c669827919b523061418f86913b00dc0399131113922fe66b8cb5050a336a158cced221632d2003c2b1000d22f62bf838c902712544548813260d22ee320938a91734f5c1ea48b7807e487a45ac03f0247048c8ce836691531254899488d999633f46708cdf194233b4678888d092a32da453c5170a322a7c8b98cec914b182c3068899913233b244dc5b10b6633949ea8cce91334ad466948158c1a22622ccc815222510961748c0087ff07cc64740e987fe13dc0da88a7033203a438e87250dfa02ec4528ce881d3109445484f7036a229c0cc93b501d211cc2448d45197634c21b6c439184903a627b81b5114e066421288a901d20ffc1eb8ce519fa32f465d853f0a9e33a466f86570a3a00fc2b2867b19e20db435086a50fb233e40808cd70eae19042cc4425916a03a41ff84f7036a229c0cc80bb0a36226c4508bc5084a298244dc8b5075e0ffc27b81b5114e066405d85170a36226c62d8425153922d6454847326da4d4c454c8a7196903a645480e90376584c45380e911520a5c9da829d066a22b465a810103761cac167851719a633b466b84730562300c27e8bfe915b06ec1d081629153229c65a88a9115a00fc01b8bef116922b668088a9115a09dc45380e9116e22d41ce88b9234a21dc8ef828f1156226467e48b984ee001245bc2770ace487a45ac0e9066a0ffc27b81b5114e066405d88a51a5d22ce28c851701f203f422f8d60915b13dc0da88a703320ffc28c8517196a122c23984891ac234dc95a845d230a10141ce8d190c1235041cd8d4d1aae35ac64e81cd06aa014c67c85b10832157432086c2915322a4074828f05d60ffc27b81b5114e066405d854b017a02d43dc80e9065e06ec4568117116301f401848ad8e5e06fc28c851708ba117c2a4854f004207ac6b48245049122ae304860b0c1a474c68b48a9914e06ec0b348a781d2063c08c939101d2063c1ff84f7082a33a41cd851d19e1227e25f8c8081d3145c44f80e90a5f06745c484fd1709067628384f9171903a60da84f7033a0ffc44f88a71906028c97985170a3622a428384f9097631ac45181c5018a22ac074852e91571d2461948a9836a13dc0cd889f114e34a49d98725115213f44558bd30642305492493d5113522ae0da966e81d320e43bf80e89153145c63d832b185d229e44f84f7036a0ffc97988a58a36229427c84fd18c210e455148a58a2e146c451843919a1228e54e85071559227e27b87250e3a1c0a44dcce5099e33b2340c68119e10ffe1ff84f7036a145c44885291135227602884989137145c1ff889d1122146c44f8cdf1142226c67693d522d211bc67e8ccf194208845b748a18a32)) (q (ReplayFast.packedGroup 6 0xe7465f88ab1a2a35441cf81cd19f2190429d9326802304dc0dd839302021c7428c872b073e33e41ab86ab06ee0de46ab8d3b1aaa06d46a786830abe12540088c4e836b04dc0dd839f0e3a040439583570d56021c67c837706f2355c34181f701d233d428b93b326aa145419a81b486f30ddc09b81bb073e1c74080872b06ae1aac397860719f2146c1bc85fd1ad61a0c705437986ee04dc0dd839f0e3a040439583570d561cbc3038cf90726146c62a86831a8235ac64c8d4d19764f6455284951ac10dde09b835703760e7c67c86410e5e1c7430383930202145c28d84651ace34fc6ac8d651aa20d5430585fd1932351c9ea8cbb079a343c65685af04420dda1abc39d037504de0dd83571a660e5c6958d2f06f234b409b81011a6e210c69a856307ba16c420c81bb0e5e1c7428d83a119f2181c32085fd13f61e3c361875f00160eea1bccd2f03760d5c6998397026e040469b884327aa10ec6868d35194608842d983a119f219041bbcc8b10ae4e0a1abc10109a212e469b8843037601ac04380e90e3a1464395851b06ae33e4355855f0d0618f462f887101061d5c86588bb018a19ba1abcd2f03760e641ab810109a212e469b81bb0e3a1cac68d86af0d0e4bc21abc1011a6e34ac26881bf083234b469a85630876328c9ea8d0d011216cc0e581bb0a32056c65c808300764f146958137020234dc421849506ee0de4a34883e837f12e40dd80870e3a1464395851b178a316425f953b25e1040666f80e919ea4ed40dd851b073a0e4c02293250ada0d5c1b983d7073e33e408093c30c8207240df80c7007611541ff8d3f1aca351c6a880550b6215742fe808b0832113c62e4455837601ac22a8d451a9e357422ccaab08324fac3f343ff83760e4c67081bb01d233d41cf93b5073a0e4c99280450ada0dcc67c93c3037e031c01d8101010e22a43f6878b252506fe28c851b195a32bc6538ca91956119c65241bb837e0b540dd8169191e116467c839519c2014c35c8cb50736337c67487250e2a0ffa35cc1bf05aa348222cc1bf05aa06ec0b1858d0232031c1ffc701194106fe0748cf50e5e06fc38e851b08b20ffc6478ca10d72337c1cd838f279e33e46708ce519fa33a407b860726811ae61ff8ca1191e116466b815f0d8233e41ca8ce100a61ae4392c56519f91b060af8cb506c61b0235cc6b90e2b038c1f8913887ff0ffc674470181d227b2360c08719be1584aaa8ced276a4ad4680837d19a51ae665f80872aaa353c9da92b51aae0df468a43ff87fe339421dc0e919ea145c28d93f087ff03a467a93550d8233e43208c8f19be00e435c83d90ac20da43eb87d90eaa1d5c380843b0832165c1ff84988e03323c320935709320ffc9b48cfc8d8303a467a935519be323c22c86c1072a338467e841907b220ac3eb875521e62aac99f8ccb199e08cc12446c181be03a467a93550e021b0466f470181d233d49aa8cdf08b20e5467e80df191e33841ee80530a011b0667c8c8f0d73158432083d92832219c3eb943b0eaa0ffc87d849888b333c46478cd708b21ae40dd812f02c91ae604381f70982021c28c863b897e2f2a2fdc3a50afe16b224bc5410b59116633d84590d46125a268cc8909a234dc663846927663582268cc89090211ac6848cb8892f021c0748cf51a0222949998cb5276633b4235917f19be4d5441e4459837649143c343b5897e07da1bec567118109e63058c8a836b06d40cb413786a60d5469540878d8209e40af8279026e021c18c86c1114e13446808cb506fa1aa467c88450cf611e40748cf5037e146c1da8cdf26aa0e749e78ca1191e33a407b873319c90ed632080fd08f2321445292210fae1f743ec880f10921d5c22c84570c76165424b8ce90e761ae407485fb0bfa1c521bec137114e32d407e8d0108f222942688359153e09e428b851b076a0e841ce837d19f2337c6748ccb0c82211401f9221039201543eb875310821d5404285af15560f5467243b5991e32d409b88a71a0211e445284d1153e1b0413b930519961c040e4803700a603f41ac80e919ea145c28d87690ee61d5440787530fc2443422c8085076a33941e78cfd07ae100c4408cde8e0313442bc81c9196a323c01b8053026e229c6808479114a0d6413c807307fe33e41cd8cdf0ace232a268c137114e0d6413c8d01114a338424c8cb5072a0e5c23c8cf9191e211426887d711160e3c66f44d18c8207244644279810e03a467a81bb04f2064c0b242798d82056c65a88a119da33c413c839909a2125467044d1914233b423685190a363164674843901062a6a1bec6c104ee4c1213cc71d026e1cac3558cf91a0233c43418137114233b46808479010e0c640748c3125e24a6209bc0870d8209dc0748cf5276a337437d813704f20df44008cf9020219046768cf119be11dc01f856106d61f5c3f087d90eaa1dcc3ab88a919c213449f2853d19d20edc33d85950d0317f467e44d187fe2274647437d89a2334a13cc08701d233d437d84d104ee15b432c861919a504de39280878d82021c13c84d119a604dc3c388a1020233e41be8119036a2eda1beccfd0aba33b40b08cf108da190466f837d007e0dac9f287d90a7a1d5ca078ce90cf617f42ca437d99da338467e8cdf1152159401f877c84f3323c09b827919f2021c08081f310ce228436084d119a6) (q (ReplayFast.packedGroup 6 0x243e0a98136921b3ef47dd86831f6d242e5388325150124262eb8e0c810b02148ca435f81260d7c109490783421d342f886fe92071624b4841ed812a0f442a3916703aa332409b852d03d924060f586290a5a04da47bc56507de3da443c48f58362066a477c18b026d23a626586788a6300e402885308a6f14dc2cb476b8faa1dac03a42ed85da2f3a372c6e51c5d1ade04985bf23761adc1ea453180e250ec3b4853126f1239e20c88e3a6ae237eafc844491b714ac22a48d78ace3d9246ac3d92876234e2b392e31ec9234677e84191df50f062b083c0919f05542c348cd82aa04da465c0510aea4d9a464c157026d231e1448f0a918b161c05f48c18c5204da45dc109006122ce0788136915b15b4b3248ab9ba615746e848a7836206dc08b48a58a861bf2450c635111522762958166842309ac10880309137512c5998b3705be07da372c2891e8d1b8e37286e32129226604e80990a3122362338270911716ec1ea44eb89d603221a7cf451e821b9477f41f983f20d3a443c34104ae0572438c49501fa182c99c88a890cf371479582211d7121267618dcf04423d72422c17d108705e4018483f8d5e199c138478f829e01643c740ef828a045a03cc07900fe04dc06580ef0b4a066241ec31d2a1d20ae2e280f6903705943698195200d20461a18141026d20069d795068fef04a409882fa8fbb033c09b46eb8dd6389a3ddc2eb2a091e968f1840e8f1f152c2c385a48f0f54fc0b4477d85f609123b0c23310dd1d7e031805f026d1cee08a862326551ce602981f50cfd1cd62af90dc80b3016402b83ae88b712d422d925a8e671ccc39a8e89090e399a39ac46f08e239ba399d5191d251cbe06d918a8e57026c09b44f187a20f3c2dd84f08e4b2ba456781f705be2b42008c0110f491c76008881a8e030044ae846c18022596235cc011206d1ad60088810803b004400e46818022522a33ec01126f919be00894e68c83004483e463d802251ba309c0112bb117fe00893ee8b3f00442ff45878022505a2a8c0112b9d14ee008861283db00440f6451b8022575a28cc0112229145e00893fc89a30044a0844998022468a234c0110d69119e00892b688cb0044873445580224972227c0110b3d043e008810e887700442c343ff80223fda1e6c0112341090e0088242875f004488f43798022221a1bbc01123a10ac6008918284b700442a841c1802244120dfc011228106ee008913a836b004487f4105802204120aec0110e6904de00881c082472c8458e41018e7252a2063d40b02cd02ae17484c107d1021e20c80532bc61112008c1bb00220d8c67480870156028c01e80c7073233f465a8ce12766040424881232322339444687d727aa49d43cd8c79199d04d629a83ba815702ac0438cb503760574091c08700224e542348cf08157328400887250876021c6748011037602ac67c8cb50c824ecc09b8ce506ca1f5c3aa8123093210641bd88c702ba33c2091c01119d202ac67c8087026e0d943ec87570fae1d5421d8ce50c8232d40dd8aab19c20e5c67893a90cf902ae0dd8399087633a400880ab00b604dc6708ce506ca10643eb90f3267e03b466740ab83760e646658ce1087633a4008813719ca0d948958aaa810f021c008803f015603f423b8135037e048a09ac01119d204d41f783d91a9504d60438011007e02ac07e8477024502ae15881bb026a0e64008803f19d20d8c043837706f215948c887d721e602ac12d93b51a7a351420c85b10776003c1d081b5191247aa12dc0ab002200fc674837923221f5c15883771a9a358412d88c48157004401f8ce906f246443ed91190fc21dec3eb879b0aca0ac41bb83af08764db46388cb10112448411082050bf244bc055437985620f346b5425b81f633a415881bb026a0e646a08419010e1d543d990f315560d5c685837904b50f369da8d5c86af14e429b835686f30abc916437799d200441f783d9037e35ac9da8d44856300441be82b086af0eec005837e856322640088567056104d6008803f19f204dc4f387db223204d49ea843b002215846748ccf194233f42fe91208563021caaa413599ca004401f8cf9026e279c3ed91190fb21d5c3f0878b0ac2190408c836306a606ec04383770b2a0d5c24c81c919fa338444d85cd072e04d46788d0119124ed4158437799d21a0467c435799d2004401f8cf9026e279c3f0878b0fae1d5432080871556475c20c800106fd06fe0088ce907e20fbc21d8cae836b359c9da8d58826f33a400883ef19f904060ae81ba81d318649ac4055a4be004e61f8439151900461ab8cf1026e06ec1cf8013002211ac0da8357020206ec38e872b19f21aac34192f08023004c0da813701d233d4008840303760e4c080872f0e3a146428d8d411ad6353424a8419073e33e430385fd18c5004e0da813701d233d40088403081206ec1c9810106ee35046b58cb11a9a35841aa841901164ecc95a9345037e331c68c839f11661fdc01d81cd19f2004c02a91d686ef06d41ab8137020206ec38e872b19da4ecc1cf8cf9196a1aac341848525e106d609b80e919ea004420183570202355c6aa8d431aa2158c2d88377036a353a1abc357026d0dde08081371aae06ec1c98d3b092a11ac3dd84b90202355c38e85190e56163434186ab18e906d60dd83931a760d5404393b3256a) (ReplayFast.packedGroup 6 0x2724402942108ca3adc74f8f0d138a3c3c04a8365000611944e488051d6e3a7c78689c51e1e025410f8ef9030201ac1d29421014613cc2d385a1045d11964e981808173025405c43539d76273475c41819392000c1a983ef03010d4e07a8d848303000c05184f3100a27242fc80df030203d46be821f1b060d4c1ca8d8f031211943ec8809088a105c28e84491b22154ca1c44658faa063c6bb4449812a169c2d088a1138d0d4e07a8d7d043e360c04a80a309e6169c2d09421074a0d4c1b2c55303a6006c01683d503fe1b5c4704353a8420254117c8a1045e126205cc0b91166129c48c422f812a02dc05d818922b622cc2a784a703b314b44d241818aca000c0bc80a309e620142d385a121de03d430186051afa234c10f83951b06363c0c081d9041300b411741d985ea03d46be8d89011a59041a981c90da21c8422485c105fe14946bf86090a7615446c6952902060d943eb879b0f66210410481d904bd060600180f51afa060400d802d09a9060605184f32c8202c407a8d8901e2169c2d08181093218d405b80bb031e06240ca84651aee36444368d8c83030624224417981ea35ea05cc1af02f20604a778031017245a248cc8b3062e0b2448c48059392091c43796611392000c98c8247261a21bc40296411a3a16f44e889d5139e12624eac24710de17e406f89d31e1a3a7c4e68f0e93a7556c06f850093a3091c43796411a3a16f498693190bf2037c6bd8d89093227346c389cf82ea11224e6caab0832237a4e5c8b3094e20444d249c98006037c4e480f51b163c4475e821f1dfe272c1fc81951e81272e75280510a012726123800301be21bc07a8f111d4a362c797856500a20f8c89c49c78932112645980110891234e6c38d8b1afa35ec4698d88938b16d446949c39d2e087c74e49a38aca121c36f959291a7023420c9361155520360ea8cc91315201607a80038b56000a3bbc52b006204140b347519f9237741108f9089db44e427685670a763d92276c8d32271000e276800301060e54433839b2b0e5624015803900a6037c03787730fc246443b687771d8e374c0449069015113b60018083200e1814123957101de05a407b816505d6032c06685a10b4e1244091802d0b49124633b88050376053210ad57d005607bc276957681df401c0b480f702ca0bcc06580cd025204c414d81a10061000e123886f2c8207f40e886050bf2037c10a83430106401c93180f70cde025c066921103764e042a3854f0b7a19dc1c6880d097212dc1cd8e0d1346000cabb82d505d6057c15f92e3009a1714077845d0ea213dca7c83e91759000e248955b0a023c4478780031e19268e57c8b0d13820b9416a89a315a5203604180f7019a401c04b81d10b4a0592001c419088a201c40690f30ee6000c03744919b0a36246c58d6d0922361a4e0caf9160e450c56649bb93763d146e983df1e7126ee4dd83dd07ee371a4dfc5bd02b926f620c93452bee11124ddcf451b920fac79742158106498c0de85a70b4207443028603048e085407b86d124221c842a789a5098e547c97b82f305360a4418949b99bbe54724dbc1d102a20414025813700d226d604d8030936707d408f49b19ba2088476249afaa1e2c124d6d50f15f126ae39281f705d258e24d4caeb160a0b7c5944215842a151c2de815d042a19bc2a781430cf1269e47e813b06ee079a4d2c57d0cf1268e4bd816293432d5460283251845267e3a686fe933b14ec23382aa933718841524999a6ca01d24cbc897183126560db928f0742059a4c9c5d302c9264604d944c8b3312342cc498f8b8214924c6c09b0431262e0c480b70a2e24024c3d2570062261637c840c8f8f011c0b54079816206540c780b70f8e178c2958078930702e405985e29303159ca918f6492ff11fc749497d809a17124bdc1310bb925e6147829b022d25de394871b0d5d1b461a0815d03761b42317c5c10c5d25c6390897092eb3e8499f907e8c5702c431549718b8224aa36bc6d728cd25be0bc8137021a0c5a4b6c2bd04e125ae008838c92d315448e4496782be06624b2c3c521d5258e2068336867b074c0184123867a048a4b0c75f03c91be6390830105a51bce37986f892bf24ac0ae495d80be07aa4adcef71d960a0c7124959898e4bda4abc957074d1f76115801b031202dc3ee4957875a1314a7d4955827e01a24a9c2eb250125461bb81ea929f0b0c0ae494d891a38da0a3d135028d252e4a58f1709163c724a5c489091a3d7a4a4cc2f09f630624a3c4890e652516399848d23dd250e08b80308da31b442924673a57e19cc29241018d760402385ce330e163d624a0c43f127f10e460b470f838a1b5438793ac927b13e42838c329147228c27c84fd1545248610c8547124124ee21b8a909273103c28793d2926f13749e949358aa224ce08791c88df31be40ae4931926212242458fca92633f142468fe8925f121c728492d891a122c824447f8906121423f9052925719d43388524860708ac00d834504160c0c2958136925308642a78274924b3a0449249278b760572492c43f152d248e3fa86b09243153c33c491f8d2e1a7c0ae491d9e2a246e71984891ea524660ae831708ce19e248bc4670cb51f761a2852b0fb924560db87f702c5244e04b80dc921b2434489901d0d0e405a489c6850d124062488cd23109d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14d44b38cdd0abe3d92298cf2b10de037c7b08dd31e8a365479c857300a60f7c20c88df06fd080e043808324c6401c001824728421c5c38f874d0e9e17e406f820310ce5624015903106aa145c07b8531115636ec6e881cb0b6615cc29a82af094e55cc15d83171b7a0cdc13b829b053a36d46ea8c690c1a1e4229ac02b24c61c7c00182470bf2037c4b0957f133114c606f80cb2062088422483f72ae626f44b081e91d760aec12fc54707aa0c5cb24833705361eba101d2630e3e037c1018dc51e52361c2ae803506ae097c750435783e6232a12fc35712c1080e4379263200e1c7c06f820304be371c6b68dc91ba211161ee88e684bf21bc38f871901be111412f44ed89ca13a401a836489d33d0c1178f3689cb36241178d8a888b11141698357902242e404b9388840721bc93180df05e6258410189bb2a6208fc4de89cd1b7108feaaf8d888407037c10188ab1b7235b46e885791331080e13b886f200e037c12f844505360a74858823f07ee26f46c48ea31e6e157446540878106401c00182470e321d343a785f901be080c77a80871ec2219c01589b306ae0b3c6e9821d006a3c24a21855b0abe3d9414b83b689c70f7c0c044d78252135602585c4810f037c77a886f1e8a3cac79c8f611ba636541ef803503ea021a101c08303fe000c12387190e3e1d3c2fc80df0406219c015957d136611244558dd1094f15cc4cc4449844200d476283658aba510a1abc0032afa00ac4d990070e9e54143924203a4c6401c06f81d110de0d5c1018445059e480407b89610096025c06688fd0bba1c92101c365115637246e28dc71ada3744426820286cb097c1b2444585fa19ba1abceeb1bbe36fc1ab8ee68777562c6e9821d843a3b1a1b2c2231df508fe1aa8f431e5e38bc76a8f470aba15cc2d8808b0076183407d84d7047e0bd4752866f05824cba1abc9bd1dd1097e1118eff1dfa08be1fb89bc84130fbc280420383ea510a0ffc00303fd080629e85490ca107fe04183a683db0f542728414837f264409b41798f8e17b20a5c0df1b16361c6c489cd02f102e61f78f692321000e2d5800280e31204aa64063890250a2001c0030146018c03881a10d7e0c643a481c70f4501c60018071012a018c05c83991b2a091ca318eaf00a20e4478d80390c0a180c07883951eae33ec7a280df029607b41eb83ed1eba08bc2718387093206fc03781410ee626943f0853b27e63d920f6c3991b2a00e43028603072a33ec2fc80df09da44e403785670eda3d944058787088a06bc20b8448829703c467d839507320e0c1c58449035e06fa038c06301720e646ca824728c63abc02886050c060e4478d8f45072a037c79c8071005a02e41cc8063048e518c06f83951e8a0e4478d86030c0a365475780511e7201c4abb83d92c8233ec2d0814b071a005400f87b909da44e414f88d6829702e41cc806300060e540788cfb25ee060c874407187b2365401c8f5719f61daca1d80711c72159c3b98f650fc214ec1b388d516420a7c8af40b980c6000c2fc80df284203d407882471e8a33ec6ca8f2b00a602e40e7860f24ae00543af814b09aa3ce20a5c14b07b6062c7ae414b88320abc67d8445100e1d543d990f306fe0d5c99f85351d8e0eec9868681001e0bd412f8ede8173018c00180f519f63d1407894210b4e168405c83d703da3ce404a882f22b60f3c24c854f0aa6052c0248f1b074a0fb47ae84a7139507b61eb85a707b24c6c78d40b980c6000c7578f2b19f63d14a1085a70b4217e406f89cd1e72025405c8049073610147ab882f22b60f3c2ac84990a9e052a05cc0030176018c00180f51b2a3c6c01c83a5048e037c2fc8f451e563abc4e68f3910de3b1c04a81c900a60d5467d86050c0650842d385a1105e456c1e784990a9e154c05c814b008e38e40f6957703fe139427491fd1e9e0d9c07e87d70ea6080c1008b9483ff03c433e41ed8a6207fc577414b829605dc459418188321114afb933e80c70604031824728c5018e0c081d51992000c123927524ae018c0f6839b041222ca1a9cebd043e3bfa104c209000507b60c0824724ae017c03180152842075466481cf000622cc1a983d703da062ca1f4353800606041a9824724ae017c00a9421039e0d9426ac0bb03d90d96001824724ae018c0ea8cc911661814301805f003e16843079275039e169c2fc80df12e2032436885f1101a02ec4d083651dfd0d4e1a9818086cb360c77c88d111ed0d4e00180f1048e4e04986806308a908260c191aa8303169c001818100920d940c083912842000c09085c1000616842d3818100920e7c1c881d90bf2037c1a987d504121352402cea91e4a271479947d5843e270c77e89c51df513560018181073613521a9c3531d2d170600185a10b4e0604024839f072207641cd8f3f1d7a087c77f84d50ab300b447d84c111d913560588189031e06542ac446587ba27321b2c3d70fc507663028603048e074498c80931a3a4c342a786d1029622cca7788428297052c0ec418180062724402818107e60fbc78b8eb7043e065477c422f894e11220c0c003100a060411783651d6e087c77c820908c9129e04a840709ca0f3a232c395000601ac05880b7031e1ee21b2c0df0aca06044028365276e270a1b2c0df000627240c0822f072a15949db8ea90a3a0654755422f8006) (ReplayFast.packedGroup 6 0x1d657489aa800701d42fc8003010e091ca3180f5043a01e43a791810c0e179ca5f833d0e4617941c480ef009207fc05d838f0fea0692077c72301be3ff407780bb2492459c0c1818b076e3c24a3289a0876f270c35f85c129e60d5a1c4c1a10cbe1bfa19ec00300f21d3c30385e72302087403a833d010d0d96355829d2aad03be008895680f3000c10e807501ea021c03c81a101de0124058852b1166060c229425f8e9a181c391916481df01e40d0800300ea03c407a8247010e518c2fc80df1ffa02c405b852b08aa4c3407789c30d7e097c285954284bf17042ba899881df544c7b08eaf0aea26646ca40798006087403a80f101ea091c043946301de544c03c804904be02c40c488b321d219f429588fb11e212fc7ab425f810e01e403a80f5071e063c0b54079800601d4078821d01ea01e40c4867d075901e6001807501de07fc77a825f00f10cf610184e281df01d4001821d09c60cf40018075010e0194b2186070e9a03ba19ec003043a01d4078818921d1087638f87310c0d08460918f02840701940a1838c820707cc2ba879303b903be362802d11fe02ec2e587ea80eb020c00180750e9e181c8c0867b0206091c04394630bf2037c80380ef2a263d84015859b10a61dc410180511d5d080eaed8dd281df17940e894eb003e53ec2628957042257ca03ac2030206000c0ff8247010e518c2fc80df1ec2020c80381bd24c6544c015917d01ee004403a80cb0ee6215419e80ef071a590c2b886070b2e1c5c3a688ab076e0874ac540ef8006091c0439463010645f493181bd002207fc8038389098e53a40b280ef00960b4c0e98640867b452cabe816304be25ec3924203800607fc043824703a221bcb208083037a498c803810b00220e2426394e902ca012c32041ff8e324e5a085d263037a07fc07b41038006091c04394630bf2037c0818083040655ccab689b1021619ec2cd95f110a5042e93190070bd2179c39887290006091c043946301ee004406594fb29d2131c8d9816501de042c025833d292d08462b684b28407020c12381030bca528c07b41038006091c04394630bf2037c303871f0e9e020c8039263020655ccab689b10aba45f44cc80110ae20e3426380ef02ca1eec247841c8207020c93190070006181c3a7871f0e32091c043946303a221bcb208103071e080c10482d310220594008866f2422012c1084209a00e0bcc0b284d701ed080e0018247010e181c38c871f0e9e020c437964102060e3c926410390de07f4931900728c60eb42078e0d020619f426381ff802248440a5c5470719040e47e82d115c22702043c14b1e56000c08180f50296021c3038247297e179439894210bf2037c0ff82091d8e36547b085731e8a3ce420c818107b64d5c7ae875503164c944258f650abe165c22495128297000c0438607048e040ca5f80f10bce1cc40a58203039e1614aa98149003e3ae410f898b1df5080e001810302963ca42ae80f51b0e17e406f8ea10aea0d920a5c003020603d40438607048e52fc07885e70bca1cc4a1085f901be052c0e785852aa6052400f81ff13161c1a0a5c0df040615742b983a70412052c1b28ea5088a3a8a1b2c1f31331080ea5f80df1b263d0c10182090a6a3cda104c40522b5080e6c980531e86037c1048f1882070d94795800301060d949319007010e181c39882470bf2037c08185172aa5040e1aa95131ec2080c01580531ba63abc76380352bb60d5c68287690abe124c86f95631eca077407c935d055e3d3c08180fd1dbe002471c420390de3d146e98f3907be080a1b2c0830006021c30382470bf2037c1b2886729d6007caa98f291b8a15746c383bf1d410d960018247010e181c04192630e620d94224c75f2aa50d961aa85f90006091c04180df08ca21bc0159589136255cc2b9836526d611246dc90b1109636ec3aa90df19164c2c0ee860909260abc8e78dcb0c1618446ea80091b7911962538db91b9211946e344a789da13a42729531088a08fa1dfc03506ad080e75789cd1e7102a63ba80a8810f508400182470bf21c7c3a6808701ea14c479580df040636541d38f611e8a3b1c25381211e123ce42da8419030202349ab83d707b61f9c87e87f314ca0efa253c0df1d8e154c3b684a68aa701242ad90af0fc63ce41eb81808a63000c04380f50e9e1d3438f8719048e17e42a9820301be361c75c8f29043e157477d8531031e38ac01b83571d42156427145319dce138c29883aa8aa717e4001824728421c7c04380f50406037c2ee8707031e154c34087b30a6a3cdc3c88e2c8f67037c0c78f431c5e1e462ae803728861db6016876b8d8a138a340cd8b1afa1a046c44553880a06248ad88b30aa61b12383c1210d7e1c1c29a83528d7f35f410f8d828d030f740c045dd8006021c07a83a68b83566c7624559835e0b044b0453587ba060420c88e31d8914c612f8141035e258447e8153130626a42e58ae089c70624459425f8d7e00b447d94c105be2372101d30d0126074407883a70092236a0a5cd891b160f740a540878e9e1d3438f87172842000c12385f901be020c8039263010e080c2988f6110ce562401585731ba63b1c10e803509c63c2479c851701ee032c29a83b72886544c15d825f03d10ede2ad855f1eca0a741db941c8a6b498c0018dd3043a3c247b0874f01de)) (q (ReplayFast.packedGroup 6 0x7d46c1413b9dc63a740f88f068243020c1e7806500061f2c123813b0b4e16840f1942102420754307925719920b0c00a80cd093217c431a85351022539407b80bb031608c43f18ff9112215c2104c48d08f23fd2090c1e30276020c03280030f963364090839b02b2057ca778209080222ca104c06500061f2c026862c83b31d0c1a4412180ca020c0f1813b079e000c7818121178208c2090c003074a50842d085a70c061f2c1048049024207641f894e50e4218ba1f8c0030461078e09d8395079e091c2d085a70c0a020c032800319b23c0c0f182eb05a7124411841e380ca180c30283950722000c3e582f303c60e542d085a707e2054409881290b0e00c41c5823184620b4c25d8b8a87e34bdc1188b910a760efc29289a506f108c61188b8683c7401c93180f702ca00440658181826204a4018413b81060f3c0328247000617e406f81e3027650841d3954319b215640af818121f20aec1f888b30242097c0c586551e0a111459d8507168911169cf8f09292251cca4984451df90fc60329263032d060666c954301be25840f281e724c6024400a853d0a8e04843f1821707ae060209dc24700ca020c09d43cf8996020c2d58065048e078e1d5813ba8c6550a032c0650006135c09d8abb156a078c563874305ca0d243e687c910fe1e9c0de83c9079e1634a208691156e19748a543cf80ca04ec00181e3158e0f2455d84d7156a0b943a183490f921e9c0de83cf156e07fc8a543cf80062aec172874306921f3443f83a90c6e2b021e4c003097212fc561808322bd078e00184d702762ad455d806521ae1f243d381bd2b6e2adc0f183b78b56148a0f1cabb05ae435c3e6921909721324a9b8ac11586141c1e48ac906662ae20dec003048e1794559413b80ca000c3e58083037a0194041864100061f2c09d8141209e05a41c480cb019a169209dc06509ae04ec04186410b1a179c00187cb048e183c44d95770ed654e48038dbf02d20fdc25c8b2f16be2ddc1e78b4a82770194041813a837b06f4272413b91fa04ec00187cb048e0edc1f8904f03c610720dec0bb0326049c0de46419992323466a45e78b561d3c26b8065048e04ec32088fd0bce19b47be86ad0c3251643af86108c8303cc3a780030f9607fc359807f1191179e12385e68c23554c30345e78e9e4aec4d345e583aa518c9179421157d1776aac8b6905ba2d422e3c5652b2217422e0c85d0fbe21e46c044d78106019426b45b58a760aa226bd50500061f2c26b44f3a2f6367a276c1410f751356598922f16fd0ede47e813b076e2582262cabd2a6e142419a8ac889671d3c30385e50bce206434544498e222d7a1e7c1d70d790dde664837685a71304118c4bf170506f607b84d50829019603282d500061f2c19a844905e60d0c0a082d3037a057c27192650a2612e45ee874d048e000c932926301ee13dc2888517019615c41e78e0d0736181caa982308893132c0dec0030f96020c1b2818f030a10740a881bd0a2d06ee2a3854f0cf206ea1b2c16510361b14a0542d381e601fc466410b8c0e4604a0440eb8e9e180c34c888680cb000c3e5824700ca042c041844909720e6c1c784c702b2057c0ff821d257650841b283710176498c07b85170196171407582eb066e103413582d281d70b5407582f286cb0194085808308920e3ca10839b043a07fc0af81590972000c12384b305d60cdc0ba84550a2e22cc06581990a2a0d9417e82d3a7120b4a1b2c33705aa1b5c982836489670b5426283650a7a4cd2224c0030f96091c22485a1072213b41a1814107e253bc25944ed85e6082414d85b48893000c3e5821d0756112425984d78d8a401a101c3ab04060592085c0650e9e16ac041860703fe4aec265810a898b0fc41b240eb865e1ebc26b84f7288a03aa1b2c365094f5294a4443658ae208c6a228b612b022aea085c5e50b561d3c12381a506ca15b432c8619283a3474803823080cb000c3e5824700ca0cdc1a08175094e0bcc0418141102222cc9f48517019612cc20e84b9098e259c27b810b074e180c30285a70b42013436889870ce221bc3d284c48217000c3e5839502164aec206897c894f16ac2534065853a0a3c041806509da169c2d085c1098e056417585c7014603c427981890cf9171e30286030536000c3e5804d24c606f407b85c512f2154422e89a50c6a12622e0c4ed0b42020c14d80030f960e9497b84650b6b1b140b244ed8106000c10e83ad098e13b22b7c0bb01ed13b61d68159074e1f2c271815909720a6c026926309da03dc2e2854912f2259c9a5845d09ee143c262ce0d0ae1019600187cb0e9e16acaf991810c0e08742b783a712ae171c010806508be05dc28b40eb96ca2d245b18abb165a13140754571a3ca2d7a2a9cf6f03e6367a0c0ceb51dfe3bec0c08efc8a6b07a400f88a08a6310740cb450b834210040cd44ed898e11921c4c389121d13a6155926f04e913964c1900702c503ae96087c10f7e207c3d680eb245e309a26bc0bb24c913160eb8b93173210845cb44b3883a0592253c08309960eb2247c2712839119693181bd22fa25aa130c26112a5114e1f48af915f64b5c5804449876e00421f8c1e9076e1d7a1dfc53b0ca10ede0c492628713060c931433d83e23a7a07ad58d1fae0fc46f140ef8bd6551a043cae305be2bea03cc341026d) (q (ReplayFast.packedGroup 6 0x3b523d6c431178d1eae5e28437179d146e28d89508f2710a421387c5036e26223c8cbbf088629723b8c77110dd0d0e1a1895e8f0f1f1432047758a8e14fc2a787a48cef2bbc57c831f161d19d633a867712560f0c1c647718f8a175a159c2b316e91db620789370829125e2a484968ed72bc457e831f163d1da61f48a7a8e6351dc589844328ed1c96391842c8e3f2c2c2218a388adf24ac2b742cd859a19c4328471d90ea4394994471194a210e45bd44bd8e9e221a070c4bd01c11c3623b91a88d5b0ff4356462d834218b2383d4d728911b96242892c8daf02c43ee43a98e860ea2258c61909611b4e0d086d28b3b032c2ce4361891a0d82079c62101e51af630c8c9280ef1b3c03b46b58006152a1e9c4dd080614fc1e980270a82118a1bbc1d506ed1ab62d9870c8d5711e498a41138226577a345c1f328c1170ea6085c28bbf06842ef4681927e29da339ca4d16be2db4337c4390249197e5bb8a4d16e22db40e2843927cd19061eb89088bcb446c89043d987b20fbc7e643d99fa60f647ed447b88f61792272cc3708722a1223fc4e508fe595a2e3c3ef0b8d1396824904d091639a21f6c3ed09c918ce76088051e7d18be7878e9f1e1a3c444e28eb68c4b38fc7bf43b38006152c1d94425884a2fb41708c308c1f306c61045f3812e1c722f3c2eb22951796240897e8b9f1b9477541ed83da103a2e2ce0d15c1161661a82e117e115c63a0873d18690b9e2b882e705ca111458642e795f20b9c610457195a611145d6453588e6251c82343ed8a6a0fb41f98fc88adf53042f94559a236173a29acfdb1f820fe47eb444981ea11241fa8ddc8a632c745728afc8a2f0f8c7e744e59fce3f141f78fd689af044409b44d5a6fe4b0c89244c9834217120bec02702fa321a253c74f0d590ca65698329161d126e094816689232bb456e82df15e9112607a8fc4883b500c78143e58a9e16f44d2815c8767155c4c7431b8a120c6a1b2c625133d0cfe8f78945240e1cca087c10f0d690c6e39e9213294d0b2e1948ac88573155c0ae42b58ce60572123c6250561075e5ae8b2a837b2d745a2831f166905fe2f5858482430b9c2228b6881e70c0413740c38da209d203fc75f03d101ee2d3852480cb02c405b80308007000c032807b157601fc1a183190f960d940798ab502ea534a03fc07b0006019455d807f15922adc1238ab306322f7455f8121156a0c6c16b8ab9244e47043ff87d1157a030c56241218f9604bc1d983e50dba1b4c0b184b9158a0b541f484f709f6048455e407f86321f2c194831f156a2ae4097834102ea1b4c20e407b80ca000c123807b067e06f415c817f06861d341238003165a019418c87cb17ba03cc8a98b61036201fc0ba8b670ade11245a9417f8006091c032807b02fe0cfc5b48741037a0ae459b82e7165a2d240eb82b50f56124215ac663243221fc15a82810d190ae659b83190f962d741a08175057203ce0a088110a2e22cc079853085732da459b8b6b0c660b9c5968b4905e625840eb86551ee906f6001806506321f2c1b282b90b1a000c03d82cb16d60cfc5b4874102fe091c5968b49037a075c43d87a7092348bc5ee8b6086cb05041d987ba8573000c03d82cb05722daa165c00300f60cfc0bf806506321f2c12383e5165a2da43a08083098e2d945b1863109da2da433085dd16921a340eb947a837b2da42ee9441169105fe001807b02fe2da42608b6282ff12e42d5836480f7019400187cb067e05fc30281bd059601ec2f8844506321c0c1f8c4f707d10b4e29d92e2859706f40bf8605067e019418c80030f96091c041807b0be21c0c4cf84f70c8e0b4c1ca942107e2050417590f905320b2c0ea83e91ef60ba441987a709a90fc62ee83e885a733bc3c384990282050c4d2407b80f606f60bf833f037a12e43028003048e020c2d385a105a6547c11842d385a60bca0dec0030f96019418c84b907c905fe1f8817f067e019418c8491088a06f2248c2b902ff0fc403dc33f00ca091c001807b02fe111617182e903ed1076459926e80f7000c19f806506321f2c1d9812f21f2177403d43f189720d96123808306c90f961d9812f0da6059219fc5ab07c906762f4844a82ff0c6419f8b89168a0fa4a528b5d09ee05fc0ce433f86520cfc59d43e5848e020c26583658756518c47e808300061f2c1b28151083a033410e83af01ed0f26366899e837b06f41f443898c8619242ab8606837b13dc3a681bc80f7019418c80030f9601ea0ded2bb0e0501ee1f484f700f602ec253414d9b1e21947aa4121a5e602ec9314065829a048400181bd158e0f2403287cb2a6e13dc5608505157a02ec03d41bd8b560e220a6c2d50006048455d8445158e07643e6887f0e8606f430286030b1a1f2c12385a70b420fc434883e50cba198455b86d115860bac263814c888b16ac0dec12105aa000c55d8389158e07643e487a7037a1f3443f881d010601941f8953709ee1114781815f02b20e3ca77850a888b0e9c1d68375098e2b0c5608cc308e2126a1f8cac7079f130456043898242000c04180650f96132c1d58f0307122b0c97b838b08390e26001812109762b02090c065048e000c09083cf01060fc432084450bba1004827814124ae05a40668388888b04840328ee287e3020c1f844019b0607bc74e43f180ca04840f1cee31e0e) (ReplayFast.packedGroup 6 0x11165e088e287fb10e41fe84c109763192200c4c109762a9a1fed215087212fc62c43d983ee130431d43b587b23f24ac78fc0871755dc27985330aca17020dcc5dd2af105ee2de86d882f30ddc03f4169895624ca090cabb156e2ad42c88ab8803b210c7774007800e4894090801d17d205a449b8141219a10b200ec121000e0074129817b02d2050c1d59209100a24da090c179000f001c00e8522800f05ac0978007244a06e48d390e902464314090435d82862f04aea81ea803b0074912825301ee0074129816902d60a560c781a10d89096e1c8840e838307440e0881904b506e60dc8168803b16ac00e42258e42199c1d9421583a2011c04993190a560eba00ed225003a0924129817b02d205040a195c9042a09142bd88050ad60e9210ac01d02f3094c0bd824b02d6489422780f6803b05e430192250492007412241ef8a4a26943e541bd9466290a0bcc249046a092c0b58007234e4314874812f0246048603a8eee8167239c03a813102520a9431e846710a61492038c3b515ad001e8628071000e43d2038c8fd000f001c00e917680c711140908b3680973afc6e582211e9d001e003801d8b0258dc0b440139dfe1474782400782d6092c0168249000e005400f8021027e05ec06b854d075e01a4112825307220e2c2d386050c0616aca9c9577048a190400e914b23f215bc338820d0f4a4fe400986812a460ba438a401daaee54e4016824b07ca149429d85512a461c54212880d101207bca94400782d60924016824b218a00742d5825302d2033c09e80070096401c018844f016624dc9068976800f00b4862801d0b56094c0b481430492168c2c691a7042a55dc0038179246e018c6ba8e0d0bae237449b87a112ee190c8d88645066e01c420084bb037a2d92031c06309e505e60b48143019e15fc0bc4063a46e36fc1fe8b7516da0d745af40078b5609242d48253019e168cabb8169218a0a54031893712be1c6c003406382d6092412980cf02d2092c227895300c6001c3a58337025a0c0a003c13d0286001a10ac169028611942ce8178803b05ac124824b0bf615ac00e82530af605a40679007089e24da00ec16b0bf6012c1c8856b049200b412585f90b421814301801d036e050c2958215048a0f9404f844f0a4a15444b58425101207bc3de8d9690133ac42358ea68bf700740db81430bf605ac1298249005a0a5440480748bf717ec00e81b702d60924016824b0c0655dc12295392a46113c49f45fb803a06dc0b58249005a092c2b485fb042b15a42d086050c06085200ec249005a007249fc71500ea50c4098812915c25954018471589e636fc74d87151b01085629d85250a02060432b4071969a0b6459d400782d65724016867b049655dc031818f042a08dc12d8969111a548c0388d851b2e35ec6bf9529000d01c60f780711d6209f474c406384960a840318977089e0912280c20f0489001e13e8006852b13ccabb80df2a720fbc6c0850100a23a6a031c215127e0a54031463b8c7607da404c97b0aff0e942bf838d101210ac04f8244930f133c38e48e191c2295206cc42d01b2495a4c1d29916bd171eabb95390b8e13ca398c7c50e611e56268852488cb11941d240a59506347c3ca80a5286d17d62fa80db048923de47b8d6f03ea07bc6ec497f8466092246bc8d72af925f6122824892e30254445471580a21c524b5cdbf2a7255dc1fb8d811dd23b9c07189bc8aa7154c7e34853841a214a4b0c233284d257e4e181ef0d7d018e03186872aca365a4a9c3bb06b624feabb8401044635b40f78db8926f092412980cf0489018e13b835b00e235b46c28d971afe00f4031407183de45ec74c80711d611fe66ea87f91d9124b610f8eb2924f15842b28fea91bb092446e825292333f2c72691891f49243e7298e47044236da484c5690b5907062dc85bd038123fe7c98d9b03e63d9a47bcde51ae207cc6eb48e791ce3bd2478c10d04e923b6a3183a491cf304477148e3a8ea12d2470c43916fd237e11b94ea91bb033c20f48d7936600aa12dc69b0d2a096c29d87a891ab1d3c12948439e060a1c7ac4449821a09ca07ac44901ea3f022e4c5c9084d0d1618883130416210a128c7c504a1092e1a2824984960922469cbd116c911ee23d847e919746ec2154895895e541a420cf571082373243dc8951c3a21ea44dc48d1e8d221e21f843114f121ee6fe905107ee37ea436c607230253b2432d4b72a81217623584851c6121565cd8a5890a70bec20f46cfa6ea4a1c367827486db0db453d484d9e9238cc23c8f589083088c781482f9e8a37241118efe903f225c5b143bba0620eea182c305066d206e124926d04a5092e001824a85ff0af417f8136901b3c7478a846b1e251bae84586ea901728f458f87fb15f91f56a3687d4901317d4a7d4807a70a10aa402cbe929f51ffe4da81368fd710e45b047df835e065a3eec18d026d1cce0c481368b774e34a3145358e5225c226bc43116f9043608684d689d7102c2169668867f0cfc399848b0a690a0e7168f3b05063b4a088d4130a9e58b2087c4eb021d01e6a7b86190222043403c826e8b6f16dc2dd82b120091f5678890691b9117de2fb853a8f9716dc49347c787d22eba3e0ce81151610e461e47bf887e10f452047bbac9e3c1a3d9cbb9086e2efa3d7d47d088610dc52f42818502)))) (q (q (ReplayFast.packedGroup 6 0x1f0601886e912c9184e30981968f7f1ff41374793a6861e4a0f6c1ed00611ef60ef82f28f4b00e401f8d768f43312425f8c428f2324ac2aa474b924a1f02396c1b1032d1cae7838f030d063c2a13fc27f1c5d1c7e98286ea8e2b1efc38f46e981aa1ba2140c2e518a20a0236cc10d0c7915562aa82f28d034dec340468b8cbe0592340c15f032d01de03b826c85030a0477f46679dba3a640f98d7e8cbf061c09b465b9b76038c6be464585560f94756461f8c4249222fdc50509f23072185c1370616112227fc4ff084117966e080e31dfd17462a891ce8b8b2f4c27e8bcc8b832f3427d8bba8b6b13e42838bda8b2f141427c8bbc8ab358fc88482f28aa74ebca838311061e187ca434531824a2bf2138c65b04e204f40b24517aa0e4ebc8ab44f59b2e3d8c0f98eb0898b3a8c7698f1f10263cc225bcefd267e3ad220bc03d1b910a061408f46856b1c84394872d05690ffe3e290cd0be90f96400931c86370c6c3c8438b913e31da172c2e51dfd0c6e21e8a6285cb3d1c1458e2e80c7018c17242cb97022d8418f8b56845316940b142279876174210ec1f51eb5004600881ef8996001a098c5bd061222fc31e40f58c6a13d2059c12516bd0046059838b002102e617d8248802303d40f780b90166049c0968011000608741d68153118a04c207ac1ef025e04b409380b90166000c008822701ea57bc28b42278caa315c38a8fef1f963fb47ba8da90aba00e402893508023000c2a5821d074e10540c180b5002107be05c8227209e01d48ee88af02d6000c2a5816323c2066448584b9209e02cc114831911fa13144d485b503dd08a68278ae0844f000c2a58163017247840cc890b01660fb447e8ef1037f599c58440b9837e04c405c41ef86361242098c0b3000607fc40d824922961c6c0f78075025e04c493791ba817302e40df80b311fa12da05cc1bf000e13dc28782490bf202cc1eb83e5097220142f2840f0d02154c2ac8667046a46ec01e841708aa02e409e815302860ffc22f8da3279a35e20dfc191209e08a4001854b00ea06fc57081b9016623f44d485b5044d08a6298819126464a3c0c590e9032a001c25c84f7016617e4124822b0d1617ec47e8ffd05960ab43d086d904520fbc2cb85c08a63065405980030a9617e40df82ca884b109429845b595c210fc0de457b80a215d42bd44b79bce1ef2227c6bb0da90ffe0718f84810f021c58a43e591ee1e921c5c74d0b8d0d9e0fb8baf05be2e82172cabb158e0b9455a41ef881e17120f6c52b00d106fe485950481c32ce45bb8a4d16e22d7c0708b6e8353025c3954131922a0912059c6030006152c2d38007072a092412580b323f2452c0a086711256413c084813118a204b442940b3800e092c12484c70c0a180c001854b06ce054c05981a9048a035c2cf41a987ca08d40df40b380060d9c2a58603000e0e54124824b02a604c403a844f0c0a0b4c0d487c50972131c2d385a10b1a17e432280b32aee197c1c584b70b5e16cc36081ef1d6607b41ff821882631fdc094813100d21ffc12243678352001c1ca82490f8a092c26385a70b42181430180030a96058c947813d048a25a43c383e50a4a14ec1b38075009a393c295809f096e30dc54284391dd50d9e12586030c0a169c2d080030a96001c2638249251e09141f2852508ce16d20d4c24b0492001c001854b0352054c2cf80d7075d06a6003839504921f1425c824b098e169c2d086050c06000c2a5816323c24a3c09e824512d20f9404986b70a4a35a429592870a76119c1ff82f528661b4401980751c9e38f448c83b506ce1f5c3aa874b23da13dc3e39473035244323a5c195017a22443a5490b817a02d429548ff821217fa479c3b51bce025443648e38e9e171e001881a859723f412482cb045617ea165c5c7156a0b2c55d43898e9e000c2a5838891bb04945824669824a2daa0bdc30902f5089633482249103049455d44b38006152c25946bf8d7e3652152c99b054916762ce8880905328dc52288291469210e4988e4d125e395240cd319137e35a23d2c7a51bc920360928a4a90131b2c9e945e58bf21a042f2880528f21ef22f2c55911ee154c47f85650bca594a194c32915f11ef600185f90d021ef451c4805800617e434087bd07d228da3dec7bd0f4a038c6cf96471b311e966b88ddd00721e946eb47bd9b4a038c6f247a58aea1e92153c4670a760a9a3d2cde507823772345cfd91f823dc46d085610d1517ee7dd8fb50ac217ea2e3c5c7160a0c9c56d47a1957a2be41958b0e8e973f147f48e5106fa3e9a38acfed1eea07cc6d44681aa661a0236ccfc71b3e1a2c7b746819fb23f047b896471bc118ee485832b0c7519be5b684391499199e49c84148c8b239c55d8a2f0cde2afa31dca81063a29d22a6c3250656301a28bc63b0a9a0fe428b4011802200c231dcfc91fce0f847e945fb9f7636743458f6c8bbb2b0458f8afd147a23cc58845c7865a0cac568435186d20d441e045c187d22bf22d4c0030a961b4439092488b3b446c0d5431b8b961aec18d4597aa963f821c5c5c70716528477b45919dea24b4771457f8972001a2bdd1c70b2d15bea6892888ab3369c7b981f31fd515367e283e71f7d148e2a8845c89e714ecb0444018802432a152c2a5269a0ab2255c8870d0111962b2855906d5113e6f3819107d9) (ReplayFast.packedGroup 6 0x14fc91888a48d23033c09b4637a602476436386fc8bf71a94a0745f78086059a2c1c169026d04ce099804c8adf06c40ba89c8897b053c2cf42478006152c34c8247097a0cda13cc35904f113ee2fc845e874b183407d878883d312e4925858d0b420e541d086910e5e0b540f48010865b0e941d642df85be05720d6cbe1065900f601e81ad255d132681d902907ce40e2252c15d057e1c0210bc1d10a56086410b82fb08a9117e027825288a7144c0cf443780ae03721abc1b1134d0b0e16181e6861b16f44c642df8b7a085a14ac4090e0900be0178f2884532004402417b8bfa0d5a0a5c2bd136604da07bc12516d1034626783e70e39033606680d10296592205dc0bb0815033e25289328197119c0bd815c81771b2c44586fc81071a841c3404f8496033c0278003010602ec06581a1031e26dc0b540cb8176020c06780b1016e1b1411485e3019a0eba05dc083019e02c405b80bb01ee068414a87b901960eba07bc30d019d02ee04180cf017602dc027800307360e5426584c702be0564b0f8497200a03dc07888b308aa24cc47787ad02ee18a44c682f729de160c12482ab03be0b7a07bc0f7019f020c0674433830a06d2065c0cb019a169493c4387892e4b8a16dd21d0f521a6c2fb429582a21b4a027c083009d081e3de824881ef0564271404f809e132c1d58375040e04b409382950996081c093812d22fa03dc4159225003600b416a88f911d6239491384370add081e0b286d3061a401a027c04f08a604bc0968127040e0a5614a8386840f45f407b882b244a00b410387ef0866236447c88fb11d618dc16d84371fb9114e027928f02c603dc369830d8dae0922027c04f025e057c0a8812d024e0eac1868387875e063c264430da2fa03dc41580cd039e074c4e382f2809f000c06780b7017602c4078804f0fc615042a2856d0d8a1ee439988ef11660e3c38287ad02ee0bdc15586eb09f610f47a0404f819e03c405880bb016e256416a800301be0e9c1d681590cfa1ccc477845502e205dc285845f136a013c1c391670f5613b422984d7290230a4aa1954f063a3ff4a8983f3061a303a229c3ad0972170422981250bf51eae1d380cf01e20eb40ac873311de142c1c380b1016e19f40b889b502ee256422f84b901760b5400187ab09ae10f4a408c29064e550a3d5d53123fa14c216fc6eb067e1eaca4982de893704f424d49c9931a09121a6cefd07ba3c22138c34d04e1271ea4b92e707190c1e0a883069387554478849c1938a3e324dfd57d023e07c427348cb91960ffa488c55d0bfa24449b5430daa8a44e46bb84771b19032618680c8937b1bd437780c8861b0c3440c49b78996587a4c0c98122f1160e00184970ad24b8c32891f30b0526d60e78067006124de2da8f0492533d9424584711d0d0b8e1118d82843b087477842d985c60b645a445838006160c49b4307809a028204dc09b021a0c1c494494f8476253a4d9c09b060e4e74224475ba8a63652103c02d040d159e2b3875a8f6701a431447ad88aa1eb40cd81b302e2112417582748f5b0a3c0c4881104dd157e2af855d1ec910f63d9843d0f59033e07b80cf049126c61118dd089af561421e84d68dff1c9c37f427f9daa09fc77f49ab8cc653fa4d3c1b7022e1ba2476d27511d9268e2f892ba934344dc15f960c933718143e54999863a0cac57b499187d229da256d513095a087caa1423f87c608fa4c7ca9514ad051e5e081469297252c714488d887231823fbcaa90872319a278c7f71119011e02388c489df13c4277498b946210e456a4989978a10e4530497b88722c5a24fca491496295c24f8a5492ef023c06e44af895e14524b5c07d0f71259625f8a8692870e3c21448898c52250a27dc88929be13ec5ed40f584024c8407a40e58386493c072495f886210fc5484949925e24c40fb48bd82be1a040cf43a5917a0e924a3d019202611e472e4945887212fc61c48dfac9a0ab2453c1f11e85202e7758d8b03ea3d0a10ec21d1b211dae584876b1015171612288a70ef916d62da85c4900f13ec2848c7a88f712e423d45b991be13dc403432186422d72280c0d30a0109062dc82409177074c45d48f98a96000c47c493b82b626da480c1cf12011b0e1aa86c291ef0fe44d148df86c62512403c363128d17ee2fd8948868b58dc0b1426984d20d123e3d38f088624ea30fc38708590cb646f815c86430c9c190832d181909b608494470c3e09b22e0c8f7074d13a693f84e88b2f4dcc8b88274826304c40ae44ff900e17d2159c2b3087e10f45294421983e29f2120c2412945093e11e824e85bf0d9c1ec82df09fd0d9e2cb85c085bf0f641b38421024a07dc16f883d17390d9e1b387c692a7151c33c44ff966a2cf459c8b3b167e13fc59948c78a9219c4a62428792a60a1c4638e26850f0a1c1428e3a92a73b8c77b828b1c4924fe04088b0856b1c6415a49319dd63d1c1438efe925f3f5484386870d12424a496c2e905c229a2492c10d04d9246678194af1c6524568b692090489217642e8f5108da38ea400c801091611c473b48f7a19a54c245fc46d090a405244fce2f1e7a11e47a34853947e453451a48059002420423c8e7a88432e945d98b9f08422ec2400ce7f210a11cc84747918f220bca3ffd0771e3a157c78c47fd857e0c040ae442d8dd210b23fbc34104d9)) (q (ReplayFast.packedGroup 6 0x19f6125875e8ce3092c48045f3849617ca336c24b0cf918f6125863c8bff092c2ff45878496161a2a8c24b0aa114ee125853a8a33092c28c44d18496134224cc24b0931119e1258466879b092c1e6437984960de2158c24b056106d612581b4820b092c082415d8496057209bc24b026d155611d95468a9b092c49a434b84961a42186c54d18260c74616429189122252120c23b04910746004833681d7078412440e18cda0bbc3c6845e8197092c124823503a2013c0a88253026e032c15880eb0619032e125804f04a6092411a8151042a08cc0af815b0262032c1798555292e1c84338824108aa1a2c8dd92e908221a3c07092e311ca21ca120c24b072224ea098c24b02fa10ca065c24b02120a4427882410d4e0d2c1618131056223fc06582bd0df10d2e11b82488197092c3538291056223fc366824b05220424278834b11fe2684065424185220424278824111b12396706840f18ad236614882f28483092c15e814b0352484411a82410c0a4012463c24b03121c72460c04f14ed1dde12581a90eed22ce12588c08c2703ec13d86128e532cec27c90cf167d110e550844318f90fee24084831c7500ee1fd803a862b092c38c87210e520c5447f43e1a87a41bc1f0908c91631f1412448198f8a21bc46c40d98bd21f1406c42df880a57ba161c24b270208cc00f82c305bd0b4e12582d288d311a440c4895890e38ea403c24b100d21ce6ea8f0b04463d92120c24b04820b7a088c40302210dde37786f506ed05fe0e785570bd6231c0bf44a189424d723f1ce39043e388239ac7e31e351ba637484288cff59a420843eb80a219fc34191c50e6902b61f580ac8e6b07cc39a44bf897e56522b3c03f091a159a435d4d50895217e2428037074913562fe80e309a902b611185b10116463496180ac815f17f442f80ae90b707ccb2242098412479a428c4411d591b9623f86e508f61224852483fa0ca41fc7d089c1212507eeac181fa900f233c89145678ace50523f2c18b11662312005c0e3006a1dcc3bd806f0016216a361c4190b621b0a3f1ceb7043e3be23dfce2f006e362a393c72711210b8e6b682e31b291ea605881830a5a22ca2cac54904ca07aa26bc8510b290f4e2a1870282230f4c3f1801700320442105c4d70006082a0d9c1b307ba3d0a145c0fd05164cec88b4623822a0aec3118894836706cc8364767819e23ba0d9c3dd1e6d043e0d9810e86970d2c48b402980521d9a30fc56510d50d061a0896e8047008c30f47278a0a201a185c72706151e3e125878e80b3092c02c44f18e5213c2310c05f270d17be027942e8a0317bc28042b98006152c0ea8cc90e9a0ae21d7c24b075d13ae0d884ea86a315741a84269834209a2140c2770501089e2b2822687fb037c1fe461f802a187a185c621061505a60db8168838315a40e042b5ac0e25cc1e182b50b4e07fa1e3c525078e0eca146c4bf15ce2c8c1468af2891752f401ec03d1c7611cc7a8403d88e2122c718403b80760da43f0878b007a003c08e476d8736001a2dbc99b0b6d0dee2b987e50eae0dec25f85948e4715ac88747098eda175a35cc0412bdd01de89a87bf250e01da1bfc1b1033104d6879875500a6106409a837e8d6706dc167895c8d3f18ec52b466f83221c1230ec253049217ac1224613891221ca2f6c14708c110ee0b3816b04ae2412218cd69131a065a192c04f0a96020403e81550fba1d92189c04f0a96065c93f893f2355075e19081d717550246027854b0336067c8d5809102e2010445841d78db6075c192832b17490026004830f8b56117a004c4cb00120b6eaab8271abea117a12bc04f0a960104485942e801300240aa8455049208f4afa93b0841719bc21f8431149d07be924817d846a092209fc51326e5002617884cb001251fc09f82711bdd04fe265800902ca04f409f927905e251fc0ba817d0d7a07bc18b87232c4607ac4be41ef88be05f434f8249046e181a0bec04f04a6132c9cc4009824e04b40048151004b02e422a4009825a049c26581750682013c2a58193003e07bc25e80092b6e19b493a80250d6500261a0817503de146400484cb024e04b40c9808f217a013c2a586e9003e12f41059171025e0c3c0be870904ae0b6a0bec17d283a186430e80250d5d0c3e35891b5236205f2105c34102ea132c093812d0326002404980970d72001a0c9c04f0a9610ec2f64009825e049c2658175009e152c0c9831300120c3c3d48191032604b409381750682013c2a582fb0416184c2f6430f82ea09b41874313825a049c26581750682013c2a595b7218a20443af82fb0dd2244c93a91b5249100263a788e50626002441f48e584ae46d246cc427048210a2445d471081d0cf619e8ee490570a1c0fb480583d615244784801933250d23b3c5250b1e1402161c7210e320ddc16144f18e320afc278473d8d761cf427e876724f5192e3a182e928b90d960d0864b06c9146e8da95570a351fbe3a7926c808f06dc02388c5008249e2255c05509560ba451d47bd804e005c105877c8e631cc412647ad851216623d5c2eb23a91ea6027824c82f7038c0bd4795845609223c4c7190aa91c763af95c88e03049457646ff8e0a197c85f86fe8aef1c642bb46d78dea1bbc32584d10b591b4e37a86ef0a761e52363c54b003200849b987648d8b1b34a4146998a8e) (q (ReplayFast.packedGroup 6 0x6fc15ec1b70fc906fe27780b1032a064402487f5222250bc9d7889505021d9c288839b12864dd495d874b037d0a0615682ab021a0af413a41bf85024aec0df44ef8162443c29f838f012a0f448c58250837f172c7a240f1aba606fa058c39b071e4c6c2a080b105be49ac95d8252816305dc07880b10696503439284ee811b36440468e34874b18fc1d28fac8b1f524c4b685ce811b00dc7a58f5f1eb63cd476190ef1e4e0d6407e860b0ae602340e586ec89c7138c43944c984ee1cfa0dec1bd125a13222c1c04f07360e7c2a5856b263604bc4b442df80920b7a2abc7c50f2514d6400942b286913f680786df20190d8676a8f111e8e0d8471744c9948629fc16e8a6c8977245c31644a5873e1db21a0c39306810dee1bd87f0891f16c43f99119077213f42e643f9898e23a21f5c499092d073e17e8d690126153c09f8448819b1a5c16c86430c92163a033c40500920254033858b039e02fc31580cd0ce10f8684686e1211d0f4e003839b00210d963a6915286830e3c003432987d22b42062c0c512490c163d084c10976313a168c4591d350b260f88eb0854f07cc1f542a585b20c14347429986ee588a05bc341016202dc92495ab08aa14b42474273865226b211fc23f2a8909be31e82aa8187000c2a585570185098e719824f891a3d62120c0030a961f0211ed3e716c9084e1fc83ef1e81054e1f084c880bf054c2c3854b075e017c2d241ad920a1952089c11302d6241c2ef81ad0afa1d3415385690342020403e8031041f00a412441ad8bbe06b2089c1130aee267c1e485e70549044e1b285df034215a432381ad258a1b4c2be829923f219e40d080070e420e6403e96890302044cb2d8582835b1d340d085f102b90516027805681d717ac12440798c320a5c32b40578c32074c1c480570de20cd437b86fb066644049fc827304de009c0108145035a01e439980eb05b2129416382132b46083a109c99503fd083e34c83d4835b015c30c8335066609cc1378021004e1bdc378820f19820afc25281ad0c3a03ae11e80eb049d083e30c8057066a0ccc1378273028a083c16c824105a1083e02b83330c320cd4139802704de051403c8733027e4dcc37d81d30a6a15b4205413f846a084a03cc05706664fe430c83350df609cc00c802103a61d9202bc61900ae193c03c827302e24fe40cb813f033503ae2f480dc80f305d48b880570c9e14fc908881100f1015e1c4805719e61cb43ef845507121864129874d00ae03ac32b81d30aae1bbc0ae940f19e6098c93f827506861cb42898249048a083c16487f5006201f400842c98fbe0204a824263858e16240f580210c7903ae36293f9033d015e30c82530e9a015c36280eb26260a4c39440eb80ae094c3a686c527f2476c30c81d3258a0f4c1c48657052603ac16840578c32074c12985570e9a0e24377910f281e195c0ae86910592098c16388950b0e004402b804100611a460c585130e9a1a440088041285e165a315c0f10c552636001854b0aad25f63fa801926b925ce115801b0b1d25be11b94da897b12f4124438988be16ac1c4419983621cb437d819882a305440a78153000d1ca60978335258a476c47a88af23ba161c47280410b86016c16846e582a2167a16cc6f70de2057216bcb5b0e51090e02287f4842f06a410b41e780b643e40f3406380c61b9407082d915760b5c55b4179848605e24b5d22d132519f633e81ea8dcb2ad459b806305ba0384599466f828222ca23fc18f0cdd11ee23d847f0dca0a4474547178e2e1d34a0e4969921605922e8c151075d14962b4853b0a490c2e2a885d123b2128c26f815c859f1c8418582ce92a31aec6054707810201f42d2889c8b971c1c5a08bbf0b962f7a4a3c5690d4216b21efc45508910ac6982823b056104d604583df026922fe71388bf128d253e402861c9277171c22f464b8386192a49ad24102c924ce00a801f12d524960e1959e9243013c0b2807d010221cc3164313832e05cc189491f924206b248bc04f0a9604b40a788b28bef050c45985f722bd03661ca839b01b20e8400846918cfa1a423f5c7eb14950e1e1c3860312270e1c482c74d05a52406a72823091ff0bf425248f98a76195a110cdb504423882478c1a917c123ae4538eea8f5323ac6df433d82c21ea41ce833d1e311ea60b088f10f523bd2478c8ef07de229e4538ea491df3d840f88eae91d737440f88db88f530fbc775424b84961ea23f2c24b0fc91d9e1258766919b092c46648e5849623c2402c24b1009064e1258192864b092c19245b7849616da467c24b119d226612588988b07092c2c141a9849606a2023c24b008d1b4e12586d28daf092c36b451b8496146a123c24b048d1c76125871c835b092c0d644a5849612920a5c24b02950bfe12582fe8867092c219409b8496026a46cc24b1365033e12580ce9193092c4a748c5849624923fec24b0ff901fe125807e8ba3092c2e8465f8496197a36cc24b0db1148e125852289e7092c2794895849623ba439c24b11890a9e12582a682d3092c0b44179849605e23eec24b12d1112612584488383092c0e0410d849604323e5c24b0fb918ae125862a8ebf092c499473384961cca37cc24b0f950efe12583be8de7092c4ce44e38496138a366c24b0de51a9e12588c88d23092c4a8468f8496247a345c24b21d1) (ReplayFast.packedGroup 6 0xc8e15a8b2906562b1a15ac26106321d3447d89a30a261c0a130d29904c24792139c8cb0e5e19d421542618006290c21c8b1511f60ad409142519bde000c02b83c881ab0354128826105ce001a130c0d506820c6c1cf839d03fe2ed41828f3e84a3094406a831b161a2c2426082610c0e0e7c19142618e321d3457c89ad04e619dc092826115c10c8e128876d0c0d0b9e1cd880a84a3094406a83410636180cafd856d125e2c3447580ef101509462f585e901aa000c18d84b9005e0e6c1ce880b161a28e45668b07293620cc3d3925503fa562455e40d5868222c406a839b06360e740178003147612ac47e8249046655f410540d58682000c25283ab0726152c12887151476462c92581b701aa16940b3425187260c6c12881ff29ca0c1418d8045072607fc2a58eef085e15542558ae105ce4ab421642518e960e4c128431b894a0c6c1ce804512450c6e26586b1241a05aa18ac3a107a50c061a98f4483273bbc2418e24820b02d444e8183024e064a02cc041031e0164082407b8b4201ea17bc6030a490b6e20b8f10858b182c235849508ad060644c8180857b495c308409da5ea027409b41c182ba46d40e086ae84eb257c27241a589960692134c5eb0bd25262133c6a12c1108c60c483cc83cb2dd40018a4c82ff02f4026413b823213dc0cf41098576079200ec04f02fe1e3c1ce839f021204ec2b686b1121a0dbc1c9804f003a0eec417881900a90076084801c83431dc41dd413b827637040bf8059215e3c24133804504620e4c082855d1df63bfc46882bd0bfa0dea082c1a10126060c45d803106be08d4082413b9dfe028c133823102120e4c1ce804f073e00741dd88e710321a2413481ff2b6a04ec58a8439148504ee4bf813a84d31cc487b813a84cf0e7c7834231873a3c0a0bfce2702120e4c1ce804f073e01140d0817f049615b43fa82311dfe099c286837304d20b1478082750c32195c781846d0f8e177c2254275873e0e4c0228267073a0424125856d06e6443c0bf87f5046214341628f01034209a47138eff009e0a8c13a898908da210400e42c58ada1a4ca8382a284d3172421486170c320d5a133c39d0121092e15682c48463237c32a417f873e04241ce82da8213042422f839f11c5042603e817f02120e7c022815b055615b422f82310f5615542258200846309240ad82ab0bd6112c9908651263e171495d82690be608620bfc39d1e063bfc1c98045009e0424175807d02fe5a2420082490f8a0ff2108c07d0342211413380b91199079603e81e504722334125880482ff06841f281150be600c2084c15b1c4e05541c9839d073e04242b686930caa116ca07817f083a1eec0918efb1d9a3c0423684db092a204c2c98c731d3a03bc225417f821215b41c9839d02aa116c1ec8f028213056c1c9839d009e0e7c39581f70dd6246417281470bda100445f8443242a10fc28e96731892100c782401d82120e4c1ce839f276207fc3c68bb5003a15b432b86550c32112c0bf8210803b24340fb8231003904261ce839f0212555cade93b082130e7c1ce8393009e042417b414f829e1dda17bceff02761cc4108c13b03fe2ed41084109808a0e7c1ce8393021215b403e85550b2a194422593b0821301f40d0890d0d620ab4084818111321ba45bf8ac7200204ec1ae8230858b2434358882a85070f0c2e441098252042441642818d3a1bd499042759c4e3b8c13d8ecc84db3c1c4d88f60828b0a5c30c81450cb1097e1bb8200849701f40408844845313fc11983fe8443524c15481f682f7123c3f34149809e0b7a083c0350aba05ea078c6350a4502de01f9450816343b41de408da816058a034c2211c710196242887080bf296c42a402f80921fd41cd838f005e017c0278161016206fc03481b723b648a423f853d0a7e453c214945500c901a6024804f10e50196032953101e23d02032ca3b0e4e553a02fc02f00920564271402f8092017c1ce87f52a0600ba02fc049031e138c0db931b073a1fd429f85410a8a00bc19782a91ad2043413a814900ca06dc15482c50c3900be0df80b100920e3c98d853f0a8a453c017818f011a01a402f815f2175017e0c7818304da057c18a824b00be452a034c47f00d2097a046d211042901a62da818f2cf201a400182f7087901a618d9673041500be058931b0a8206fc024802f00d2118c01380210a1602fa034c0b1263614fc8a781bf005e23d44a1806905ca08a45dd8bcd178a0d9c1d8906a80d302c498d853f229e06fc01788f512861c148ed85450a8201241c7808d033618a403481070b6a59e4105408d91ea476c1ef86ea805f02c498d853f229e15142a0855b037e0e6c024838f0312138c0db834b12860d341d2802f1eba17bc046402f8312138c0db834b229e0f6c24583f309c606dc8a785ef188a30dc01784cf08323c8a017c283005e3cec22483010bfa1b7c19180b705010f6e4948f4f1e72133c1ed8c44874b4c6c29f848b229e2eec5e68bc506ce4b221a6c4e3009e4dcc2c7825f86ce3d020dfc0b1221e14fc8a780490fea0e6c1c78195037e145412f94d5084e013c3a542bd869a234425b4281954631fc62584352ce631820dfc049057a012405887f52222443c027942f032a064417287bf0316156c44a87670a2a1b6c8df8281089238bc7a3889f074902c602780b10092))))) (q (q (q (ReplayFast.packedGroup 6 0x4860c181bd030a10bc8f2920f0241061609183fd114d060e7128eef08da3bb205cc42501723bbc3d4830d11d613141688ee682a349c4373922d03d6201429e858905524eac130412f8936059c373804f0a961f7c21d82ad0546041425885148197024409386e7009e0cd4289824904a624843ef8047285e17ac3a6815522e21b64a924091825e013c2a5812d024e1d9445786e702a2189c0c28151012204bc035804f0a96049c096876501460c643148529115e059c459887305aa0bc41eb818308160e7c1c980cb030e092404b8239036a3e7484690791f16271483041b581820924129881b01b64aec39b926b1146039449e836d0369061e84890a70a3a42a2065c393073e0f5c0b382d500d6013c06580c10492094c40d80db25761cdc9358f431eb6228c0728439127a3092065c16701220c6402781870492094c04b823903fe12d431980cb090a38d20c3c0c105aa01ac0da821b242a1d040c341b58182206c39b81b5154248ec61841b58d063cfa0c1c12d024e013c2a587650b0e00c407c8167012221cc1eb862927ee0b540a88319115e0b7c8dd8182830f48541b6868301ca4fb43b441838c4e11ec13b804f04a617e40c18e21036a061c87041b59cfa3a3428e8e90830f16cc47b8e34830717e431389810b3200143c291a5223221dc78d81831e2e20547c741838b66173436f8f1682a304bc027854b024e04b43b288af04ee05440c18e3b030e22cc439858707ae00c407c8097036a0b7c23d88b51e3906d61eb8e3b036a11ec1cf8393049208e441f41b587ae00143c190f308160e7c1c9906520fe424c20c8974830f05440c1812f009e152c09681270eca22bc3738185836e055412b894f0551060e048812f00d6013c2a58127025a1d9405183190c5214a445786e72c260a740db813d0286095c4858639030a061c0da8eef03061dac0278319014601ac0da854b0c720a741b3851f00d618740ea922d03f23f447f583e70c1d060e0c18fe4836b06e40de8ae106ce10fc86c850901ce26a43bf87cf21ae16120c3c45f0f1a19341124185a6ba1fd41398183918e18720a8c151009e152c09380912c2604b4097876504ae06dc14e858d0c5214a437382530c3a12cc10081ea82a33d1c7af851d1eb104be373816b02a2013c2a58127025a1d943dc809324f21872093c12d0dce013c040895924f2049c45795a900921e6430e896f237643ac1964127810225640b590c32356005c373812724de065c097815192d643d2097d279009e094c30e891f12de08648dd860521d6151c1014127810205ac4ac90c3235649e400b812d0dce013c0ca80490f3204bc2a5824904a6187409394bb041a01ec1d641278432049c98f82aa825f0924129861d0bd604fc3a6821906ca1bcc4a9412d809e152c49940c9804a013c19a82530e9a177c29492c511ea067c064861c824f0a3c472854f0861048656588cb15f5032e23e86df071502e65788b1f0e7a2c6a012c127025a05440128151024e04b406580b9026d032e0bb8185030e0484065812f03ae060c031852f1f71060e0bb81850306061c09080cb02a204bc093812d0776085c2a7962b099224da090c0cb02a204bc093812d009e152c124825305f6167c2f5813f0e9a04dc1d7865f003e4f740c281770e0a4ba431b92c50712244c16783230c3a0eec02d812103c60b5c10e40cb825e049c096804f0a96092412982fb0dca17ac0da837b040e187406780cb0f1249b21bdc127025a092417d843302a20dec1c486fe86f70544093812d04920bec22a812f01c206d40bb865f0ba210cc0eb837b12c20eec2978f0486f704bc093812d04920bec02782530bd6235430e80cb24d90dde0e381c514fd0dce1e5851486df17ac3be43678e9215c21b2c74d08d10cce47b8539100504ee051813a837f10240df42418bd20902128c03910b5011e0278046821f06c4087413f8666094204bc097027d0d7e2b68692813706c404d40cf83622362011c1b7019d0086010802284d3000c13441698c3605a21abc04f0a950d4e35a83c683d30e6c0f4430782aa0c1a1a6c6b1129100de01b86aa869715843ac4341887e251207ad60b01e90c364778ef4859715a436942c9861a0b2a144d4cd187109f613e82891c450ad677b82c91ec509ee71d8ee104f6256a139c2731d1e39b42378e8484e7410c244909a84c319542ca8650834f23ec27d8b270006290c0d3843f08722c3458a924b0bd2098459485130e9a112c12486c5134612642d3827284c313ec59380031486069c21f8b0d04c22c0a0d3c4fb164e000c52181a716062b1c15a8b2906561fec1308b0c864708dc10c86c902b9098658e85070646098215acb03158e013c12982b5107a543c57a831904a10ad6027825314860d045928ac716061d2425c800700d60d2c15a90d916190d2e27c8b1c8683013c58181c71486094c1b2831921ae4a64a8787d1068212e43c08b0d000e4324035916f16290d062828b1c834f0b540018a4306822c3458181a716390d061a0817504920b5458192270fa21e040018a43038a23ec58e834b0972048c0a195b10d162c5406b843922de1b9403581648697489c3e8883b0e920fa4a6684f709f22c5492c8b24868309242f58ac716062bd418e8b1d04c22ca43a6834109f22c9436e86cb035a49b21a0c2b51605098658e850704c1) (ReplayFast.packedGroup 6 0x44c1294181809e152c32380c9035a15a42c091f30a8623b41198007076601f40c0420f83820e1c0fc402381ea0a840fc86f70de213440e08023121107e60e0804f0a9608720e0c0c9035a168c2d5869b0d2a013c12681f9046e070207ac1ad019205ac040807d009e152c2b480f508be181430185a10a76083c38340f5835a013c2a580c924e21604b1b88b28193117c064804f0a96087a064c0f505d60a7c14e804f0a9606b42f0896b0492032428982cb024e2484280852a844b234c5b440f58d461684027854b246203d210fc6a3043b15a4100931f01ea16b210bc7e31c4d02de05b8e2883eb206435b41b584ca06f20d6c04f035a251c0da857d03e906b61d0804f0a961a842d086030c0a03d40d684f30a760de427683f883eb152c12985f1093107c696c82cc83d336b46d741dd802258f40b141db84de0bca0e9c33107910736012831282c700940b1419d8ffa44d20bcc0250c5905be0e68ed482d30fec73c41379e7e362c7178f471e860a9c75240f58c0a0bda06fc5ff1982009c5f0861c810703d41d54073983201cc027821701be09d4041817907d1020e02780df04ea020c0398c49150a070c10b8b470f9a207428e889102ee0924ad887c501b6310c1ba90db026d037e0418073042e265c09284f7112212e4182802502864bdca55880702cd020e027825301be2fcc0398c49009e2a140e18217168e1f443c087cd10fe05a4041816f02f30c14ad8824882df17a4226816e82d3037c5f980731892013c54281c3042e2d1c3e8883b0f9a21fc25c949b02de09d42c6819c81bf01cc624804f150a070c10b8b470fa220ec3e6887f0e862c2406f8c4702d212e4263949b188609d433085e903d2112a0b4cc49009e2a140e18b470fa21e04041874d18922a140e18b470f9a21fc4eb9567060a310c1f48cc309ee189c4d186fc81bf31242098259186e12e4ab3830480e7013c06f8b0900e6489c3e887810996013c54281c3010730dc13a8083258e265c03580a301d313dc070c0252b51037e2908252816301f404084ba81072a1461b827522dd01ce16e80e117e50176012895880af08e4408867c8047180c169400f8f16001401f8c9f001e120c76c80570f160014246803f193e003c770811b01f211dc10e80231dae0e849ae84a109260174b17803f06c63ff474c8ed31da23b7c1f183472265017601f8fb11ed63eac89987550fae46447d7402381f23b5c30b935d2cba008c2518edb09be13840b086a702f21acc29e828080af1e2c002803f193e003c23b8ed70ee600fc3c58c9f043a001424184770236003407c800f091a3b8476d861726ba3b64251805701620172037c35700f50176333822480af1e2c002803f023603e42468c9f001e3b84241821d1db6185cb2e84df1db212849ae84a300ae0d8c1d3405784ce1a842b482b923e5003e3c5800f0232001402b819b2395015e007819b001e0174127803f0f16046c07c800d000a11dc10e87730ec601cc35e8083219a186401f8d8d1dda3c8c39c806f1e9a037c02b826681070d8c04188fd044901ce1b182af00e6020c6c68ea703ba3d32041c0830ad217ec00840738c320b1c15d8d8d1dda01cc0fa8f4d0163020c13386ef0931003e3c5800508ee120c7a4805d049e00fc3c5811b01f2003c002965d099a120c08c891b2c5e3ccc6c78f570aca0f8c1de90f30fae21e202ec24f007e1e2c08d80f9001a003c00284830ef604641b181db03e22474b17805d01620d8c6e6888f255d02c642080e92ae101769ae81d30082017402d80310286023c44a405da6ba05a4020962f2cba13340e98f331d523d542ba80b1176a0174af580310962233ca4240b1892612a47928f5707020f8c05841698732051c1498bb524e205a444a41f18336076e127803f0f16046c07c800d000a11dc241821d0ec63d247a5816107423d3477681f1043e3a9c3ca81da83e30e847a681f11d4e087e2aa821f29ee4f4414c927301c20b1c119919f0caa26f48df421f87423d347a78257052e25fc7808ebf043e16cc1a58f3c849f1e2c002824f08ee12340cd8f50849f120c12742579e9e0fbc79e4225807e01cc6c98d911b1a1584b17935d0942124c6c3857307021d543eb875b2c9508762448004818f0094063421796120ba46244207804a0242041c56901061b5c0da4165804a0592101c04f03fb0ff420041f98996001c04081f90b56132c9d8800683f3132c00380e111aa01f40fc854b2aae1df4013870683f348b428d4071834e0a3403841eb9aee12346cb41b58d4208044a3419b898e1182079c2bb01e60ac20c3c95b04fa09ea0c2c0250335060e248870082a3013c2a5852b00fa10dc459412f85d6170a096c5ab0965048627e901081eb00bc1d340cb85d6013c04881950812444499282ab26e6165c25740b98122049c065812f065e0c64938812d009e152c2fb889d00d613dc37382770492094c11585eb02a2091404f960301720a5c23088e50db2182439b874f0c0a04842128e251dde00140918ef3234a0ad443b9326817349c40278253024e152c44e82490bd604b40658091025e0cbc0a88245013e580c0fe8501032a0c642fb849b00d618a437382a926ba03d410080b90c0a149207ac04f0a961e343268600817308041c680b90ada0e8a05cc62704a609242f5822b09ee03d41df87370172)) (q (ReplayFast.packedGroup 6 0x3fc3d580a7041e01ea028c62501fe083c1cc862500a2029e23d805b0b02240c9169275088a214430288c880a3013c0288e3f0b0249d43d5807b8f8a1ebc10e40519efe413402d8581120648b43d5844505de0f62016c1d510ca02b40668161014e07cc016807b00a2226c717407b929a13d2028c1610f4a01ec8c887d70eaa0e54354805080f738e42468f6480a3014403d848d2a9238aa03dcf2d15563cea028c29100f63d7c0288f2c80f71234ae68e2b00a313742bc930909261174220861b07d500b60568161014e07cc028898110ca072478c8f1d12963c6c1ca86a9005a3c34788857900f6401424b80f309264c243f687e70f6e1dec3f980d1199a58b426e935f1b8603e4013935b1d9e21a41ea825d1d6e0bd42ab40d19e1e59842d884190d860ee430684cd2a0e3b3a03dcf0d0af23c4478d81c903aa180c302855100f6034425180f388c24d2c7678f0f0c1a1b0a068cf111e3612642db85bd2cc218ba066d1e91c4902b611b82631e29029e0f58d8481133bfc7178f451d7a3d1c37085b3091a1192042c57f2a1d01e60ba81d680db0bec45940678d0e069a032ceff0dc23d1a029c301285e20ba022c6e307c100de1278d72803715747a24001804a09247888037003601140298e2f07263c841cf8f430ae6016c1ce8f3f1dd61a240008f3d06ba019435884610441019602d8393073a0d7411c86170ebd000624a846d236e208c41387550f1600041c040459e22092401b801b073e0e4c7908e2f11d63a940b08f3f00ce011476a876f1e7a019417882ab0ada185c99089730896117a032c39f11d63d0c1c98f2102c23cfc7528ed50ede3cf413787ef08bd01160b08f3f0726006c1cf8f211c5e01141c98f2102c23cfc717814700ca19ec17791351e7a22a423688c280cb3d0c139826f03ee15b430c8f3d0b2625cc329849508962f52022c04505d60a4c7a380651e7a084498e40679e220e4c7908e2f008a019c76a828f00f1019e788839f1e860e4c7908f450aba15cc717876f1e7a099c22f85f90fde0bcc14e8f470d06135c99b401b873e0e4c7908e2f008a08ac00d827700ce23ac75281611e7e01b403c8ed529261dbc0448f3c80f301e479e811522ae44d417d82fe80f30194454849508da3d1c3f4856d00f2209433d84c280db019c717804507260b9413f856d0c3225cc7908ea504ee01b417d94f702961df2036ceff1e8a08ac07c8115021a3cf411a88a908da3af43f6878b0f3e1e5c08e40679c5e08ac00d80671dfe09fc14281091dd5019e115801b00ce173c084949280cf15b402981450a05014e0aa80450456006c11c805b116500de788828104923c4403380371e7a014c0368e2f0f7e117c2f58605048e03440ce915680db019c0118f471c5e01b424280cc80db00dc79e80531dfe2d642a982331b16019c01b8f3d00a63d140118f471dfe1b8417285630ad608ac00d820d00da09ec3c886a91e7d01b608a830909e2126422f4053806e3cf403380231e8e3d1471787bf0b0637240298eff015a3cbc088819e80a70a3c76a80fb02de008c2c18dc904ee3d147a385631b1608ac1c88f2106aa014c12b8ebd12fe3a942bc80850f0642cc066403780ce008c7a38d8b1e8a38bc3df822b088e0d6407e8479014e0e44790805300da00dc147858302de3b546e482571d7a25fc7528813019901b67a38d8b04fa3bfa01bcd8b00463d1c01b806d01a100de7a285630cf600da068ced500463d1c17982af228a03361cd8f3e80db008c0368f46814f019c0118f471c5e09dca4982e500db03cc752839b07223cfc0328f2080cf362c3df822b2a6208cc11d8ebd023601b40538f3d00ce013c15040a784ee08ac00d873b292609fc044c8ad019a0d7a033cf4500ce45ac04183d7081210147a089871e5d019ea4993251e82019c0688f2e80db3af40e58f451c5e3724ac482a3040a02243ce877904a63cf41ac80fd0eba01b4053425384ee1ceca49827f12fa22b41af866b05b1046ea9882331d7a072c11d8f451c5e1efc115804f0542094c6e4820501121e741588f3d023603ec3118ed48237469408d42b1a34a362c1ac80fd0eba014c0008f2108da0aa61c78f3e85473724102879d0ef20f5c98842539d7a3d147a1855d04a60f5c2028f2f10ea1e6c42b84512249094e0248f432a6200bc79f82530fea0a3677f8d8b1c5e3d142ae87bf1e8e09f414686e107ca09ea129cf45032a094c16f8f412576112c9358b731e5d0a8611c8233060256240ca825303121fbc39982c105e619b40484067880a019c04140df88ce0a3c17e80df11fd021607d860d010a1d4a14fc04901261ee214cc2390e650a3615782bb228a3b52145c80b00463d1a140c2e702d509f671785630f7e3cf41458d39269e3d0479f81bf1b9109ee717885f1da909ce7a382e5261d09be0fb835f0d063d1a133cf11055e0bbc17590f106be3d1a132c16107450986027937326b909660ec87cd10fe0ea212bc0890f620812127c0a32b1220bc6c5815b02fa0c92126c0a32b12038c015423787f638a42428f1c843f4d8ca21884b086a58ca10ece7902d240f42428e64841f4d6c1fd870a83f316fc20f41c1835e06c43d94181860234744174129876a02546f34113809202fa07acbf905ba30aa011c02301921292011c1c101ea013c06481ad03f2008c10781290302) (q (ReplayFast.packedGroup 6 0x44640d5822700ae362c0c18f470dc2065477f4057832a062c180817d1199014e001858d0232051400680491e2200fc2fc880710c6065402b80eb01da57d418080530111015e2c68d8b000604640a2800d00923c4401f801b0bf23a94a98857a80a7062c12f805700fd01262c68049032a1024992802f100e50bc1728f3f051a04da006c145023216340068f11032a1024992802f026100360068eeb028a3d1400d85f9007e014c1eb84072c963cbc3ec87db0eae44640a3861f00b603b40ca830080a70d8c0208f45000617e435c8195285e270c8778053044d00362c68eeb101602cc0068f108167051420480b2801b16344058d8b0bf204643df801b1dd615ec752814525760d8c00683d71386065404a886d0ec23bfc924874d0a6900366c585f902321efc00d8f452c960d44af087e10fb21b6c00687570f5a166c7a3867b0caa09dc00741478b1a051a0a2c1451e7a05bc788801b0e19060e7a2858d00364aec2fc82511d4a03ac22595f5049208cc75e937106020a74982941c828b03ac0a241479d4a229cb0c41458b1a3d040a3816f1e22060c29f8489007e006c1b587db22323d1410981ff000657d40ce834f028a3bac039840b036a0eb40cd9281084906d62a582310c72184c08a8ed4828b16340b78f11007e3d141098f410912006c1b587db2232051c0c1853f033a0d3cafa8144833b16347a2801b0bf217341a885b10b663cbc75e824902fa1d84a9888eb0ade23320c1c6170b1a263422595f5264105be2c68f41028e15b40b78617131a58420b7cf411e8a000c16f8f2f07ce16c41b18001028e006c2fc8f3d08e605bc2e686db069e060c42593632c323c84752838f0b75060e26790f3101e4ca49fd8ebd1daa0a5c9dc416f90ae216440787570a6e32520a3cf450036000c2fc8f47029e3c4416f81471e5d053e7a38119007e23dc19985b304ee0b94a4981cf1d79051e36f85b107ce23dc2e68f11000221643ab93630b363c8434182a882630ab41a640b385aa16340ff802f2756069c3448f3e814b25fcac44043806e092201dc2390cdd00de01b803b02960d8c000839f07363cfc091814302c900ee3ea814b006e008c01d8907008612e41ca87c5014a1d342d080030a96169c45285eb0d9a1974788858d00e602ccac48f470466123418a81311c5d02ce55e8a4d16be192c5bb40a58e9a1b6c8ba82db1e2217e41eb80b306d256240a3404380761d3401b85a10006152c01185a7114a241c36d917505b63c442fc80432b1202941eb8369028f1f6c88c85331e89029627b83190faa260a021c03700761d340018023120e08d4052864101663c442a5807302d204c4003804300fa053a059c809081d02963a682350466169c2d0814b0bd6000c2a587c521d60e648f191bb0b7e001c23381d30f2100ee01b80230076051c052800705aa02cc5c48b63103e20d4a3c807281673c4479f84811e8d029601d8037004645d416d8f1104563724059816f06d61f5c3cd80a482df372401b802302de18142f585f9091a11d42438d8b0306423473e830b2105060e3568ebc82df17e484a8db10d5a3e5a059c037072a1f1425c8147007608cc3c383d305aa072449c80b2828f00ec01b8605004617ac0019589105e3d1c119823507a604c406f8f1101ef38bc1be8ed4807700dc30285a70b42008c2f580030a96372403583a1007603dcac4824f046608d4775807d010218a428c870706c2119c01440f7806e0e8479f8037004645d416d8f1107321f541b487db22321f5c3aa879b0f8a08ac6e480a504663c442fc8f451e423a9430f88a91e5e1c2479e40a59e8a081475e403b8296069c3a087d5029600dc0d383990f8a0e84035802322ea0b6c788822b000637241b487d721be00ecac4824f1e8e08cc77586871f064e8c82c403b9e8e2afc5178abb1e7e1a1c29340378296029416a8dc9006e01ac127816f1ffa3c440ad81611c5e3cfc241803b103d0296775803703fe052c001854b014a018c0dc807d0102050409780d31165029601b814b2b123d0c0a38233034e1a2479f85f9072e0e743c38f811e220b6c1e04037829600dc77580a52b1208cc008814b0bd6112c01b880b000e12e477580a5034e3d0c3428f47105e0c644d795890466000c1c787c50caa15b4197865103e217740da844f030502960dc814102c500de2f5844b029608ac16a80f7046654c40d3803702de20bc7a180a50d06339c7a340a5905e069c16a88dd0a62339c3188f46806f54c416a8dc91e220eb425c88811e8600dc0528ea481ef0b5493687370bd6112c95d814b000656240b783ad074e12e41ba80f70cd2203444085c12a62077c0f09347039213dc0ce881f0e1e18c40e28319275a089418887130706108c16441c990f61054059419d85aa0eb425c812482df0d8c00081a7079e22020a5c5ab0fdd051e6e4958912fe23aca96824e828b112c673411d891a1ed2067c0db0bea033c408408d804a023208dc0252955043eaf2942c821349c42fb40ffa3ca30aa07dcb11087228f2079c775045903c618782710e360c3c49d40d190ba2132066c2091c4d029e30284990b4e03c2028c02d02c23914028845f0b1618843d5916b2bfa016c48185551d5a2334087874d0e2e01e45c84051805a0584028826480f73ab413b85ed041d0146027805107f60e647c4858124ea) (ReplayFast.packedGroup 6 0xf5c012801b24e2059c40888c52c7a4bf4866872f001a181c4b087170b22082a032c06700fa000c2a580810c52014c01d8049004a006c03280750e9a01fc93887071dde01c40068129073e0c341fb87a90126187203fc03b0092009400d84b9073a0e849ff83ed1bce0cf427b8195050e0ca203ac03b00920f5c03a839d074223ca03ac03b0092000c2a5870702520e7c2e3403b80ce00ea032c02502820ce48a588110e322654303403b8492019402d801b0006152c03a8081007501961248025003601d40a0914b02ce1c641d0926c8093006c024806500ea019e26583b680cb020403e80250006152c337899503fe452c11c824880930194001854b00fa0204029800d00921c1c77783b7004e09040fe404980ca01f4001854b010218a40128e2500360e741d086a725ea00c407c826908964ffc3ff8049030e066c72782f91dc901261d084b9004a0122032c0d5004a3894001854b00ca010443180bf011e18a43538eef1dca120c0394065804a01945af92270fa220ec03e808100ce0c643164067800629340e280250a9601f404080530eca2dc427b84bf13062ddc290820a80cb092406a80250006152c772957d00fa020411a86290d4e064c0394059988253345474043985a10e454040398fd62384388898f168e1f4441d84d880370034021812d0006152c03e808100a618a400d803909720e741d083970d4e4bd495d81ff0b8e092402c812f0e9a1cbcad581b9131e1fac4708711038e127c318950d169e2f8a00dc081004a0034021801b0006152c10585e9021e49bc03283a10732126c216406583fe09248a588ca80c7071496d916e80a7131c012807d0211010e096801b04ee000c2a580250086014c1eb81ff0b8e09248a5873700b218742fa92710972000c0358049037a483c04380f505c20ba45f54059810201f431482350d4e00e2024ceef1c4a0e740248ee480a7010c04080030a9601f43148025025a09dc01c8157073a0e5c353887304920034397823509561d44487803f0093249c00787e12c950116001800d049218741148093013e015425589b906822592021c3a1007100fe0018129285a379a01cc0250171006e001854b00b6092411c801b02ae0204459401b8006152c02d84bd01710036006801b1e8500de4bf81cf0f11006e021801b0006008c01c8301004a024c172803706c6044c2c1800108120a540228ada806f00e401280490f7e010c01182e50bf23c4401b8f451e8e3bfc71786e1091a00fc2b385390c16167479e8ccd138500de00d80390602016411a8049004600dc01286050c060b0c2d781f900a50166024801b0072008c0128301030221bc2d780539386260478887bf0bf20da43ed91191e8a01942e64049803600e41808043006e0e7c40382490082024c001854b046a233446d818b25c100e63028023008600dc1248039073e201c4678399032a02243e280ba807300dc02182490072174c14c40398092092401c8603048a0094788839b24f1012601b860300461814001854b00920a3c12382f3057e1ff424c85f1066d00e601b8043004a18143018023000605f406f80391e22012601280f71e8d00fe0a78f408073152c1cd829e806f00347a18039006e3bac1e980231e8e0e8479f85ab00cd00e600d80a5007201242c0862100a500e600d897f060100de00d8037009200fc2c0862100725624029d6370e6500fe00d80392b1200dc0c78039009200041b180110742000c938861c8073012400083630006152c4bf8011008601041d080590126227201bc01b105e0c04049800106c6000c2a5824902fa08cc10a88eb0022010418a889c8037000c0248023007200dc02180a30036014c498803f148d014e02180a3003600e427b800305aa225c525401b807213dc00d81c5255220e43bf803700a64b1c073806b00c60b5401c84f70092225c006824916c216acad8823d16d1018e77f828b0dc23d1200dc037009200e427b801b0046010c5b5889705aa018c01fc191055900de01c8249032a00da01cc0490046000c2a5803f00720c64059806b00fe01242d58b8f16d60314042403980a60004059803900d601fc02480230bf21c142d58b8f018a0a2c7a2893106663d02062c2d51712130433440b380fe012401180b305aa031438280430146000c52b80e70efe1f3c9138b6a818b02cc16a8043014601fc0018319018a295c5b580e7038604e2062c0490046000c2a5803e816701240298001008601fc01180c5031e02cc2e780d916f20cd459c40d986c6000c0a986b903d10316024807f00461c144989503168902ce02480030a96362c02083a1020902262d385a10b56000c020818904620e641d0854b0492201c0c788cf119a1f142058091006208d4450896305e501fe02480231e823d1436f8f46808b0114090405380a63c440018049145e092455d80370e92028c16f85830856018c0628abe80a701242d5804900a60d8c012802300fe05a4560407f8972220202bc0d9000d014e0248abb034e1d0c12480370146000c517802305aa018c02980e70efe1f3cad083192a05014e0dc806300d613b2024c00d1e85006e3a680031036092401180030a96006c01fc5f12259006e01b8023032a241a006c043001a0094717400d9e8a006c00185f90232051400680491e2200fc02983d7080e592c79787db0b62)))) (q (q (ReplayFast.packedGroup 6 0xafc17940138492180c3028499025e04644788337002605fc0c6897906dd00ee2c681370075003e3018605035a131c0ac802507360e542d385a102c21aa425c800f0232126492385a700de04b437982f2801f180c3028523001e10542c3803e807700ec32e8498807f102c20a818502fe23d40f28171022613ac12481f5083e077c0ed400f9302180c302890707ae169c2d082d50b1a00340bf82490e5e00fc2d4803307761afc10b8735112a21e417d87e101f2003c17c8321019900fe11a81a9112a03ca019c205030207ac10486310baa064a009c49904721f2c0094019813e01dc3a1803f1106208405280190cc60c6401984b9098e5114346807f017e11c44184033813e00cc03b809f0e8600fc44180a50032198c18c94450d1a3bbc022810f020d011627b829b012100fe052801906321f4ca1180768067130405f4019813e0b84059401786761aeca478893106e20ec06280d9011e20743329285108e176c20d800d01110056017839b00323744906802f07360e3c1ce80170032374c3fa8015216200fc6b688ab0db600cc24e845f0e9a49b415e40339b8a17f49b5821f109e244488c85b10a6606846e34019802e0e7401780190066005c1cd802f008a09b40ba404587ee005c01f86db008a002c11180ae808b005c1ce802f00330b8c0ba4017807e1bec3fa8019005e483400b8dcf1b6a374c1f9807308e6372c263935c802f0e7400b80331b29005e01f86fb073a48341fb804500e6005c0718d911aee11cc10a8d8c802f0fdc01f86f70df61fd400b838f073601d47ad8f270bfa08bc043886d1e6901d61fb8073008a00fc37b86f10df61fd400b839b241a01d443680870bfa38dc23982151e9901d61fb926b09f201d2019c03f00661bec10e8f5d07ea01ca019c38f1e56038c3fa8033189a084c1088f39011604d4054421da41a38e401f86fb1eba11cc0228f4f042b0cd41af4213871e06840bac03f071e48340cc81752316082a108c211189a26ea108d663138506268668082816f1e9405b4047871248c2016c45f049217ac01687ef05e2091a016c45f001a092401a88070312065401282d50422011c11c80db005e053c673819d005a387a108c66d012224d2027c357127d00ee027803a803b013c00e4059809e0162021c04f008500e60278038814f0d5c053420f809e1fda104c04f11c10816027898e81f7013c07d41fd86ae2222036c35700d9037e02780de83830d5c0e041f9809e0dda0f6c35703d907c61ab828283d7013c3f541e9809e25da0f2c35711b5078e027921483c30d5c45941d386ae178a0e7c04f0955072e02789908393013c30e41bd809e1a7a0dcc04f0d8d06d6027843683570d5c183419d809e09d20c9c04f093d06460278964831f013c4c5418b809e26220c3c04f1355060e02785dc8303013c388417b809e20a20bac04f056505be027895e82d3013c2104167809e228a0abc04f10a5054e1ab890a80bf013c02f4055809e01520a7c04f1475051e027836c828b013c443413b86ae0d0a09cc04f0ce504de1ab88a08263013c176412f86ae1b42096c357125504a6027863a82430d5c3dc411986ae18d2089c3570c510446027937281430d5c050410f809e5402084c3570a59037602780dc820f013c533403186ae00c2082c04f147103f60278a3681ef013c52540f5809e29ca076c04f149103ae0278a7081cf013c54940d9809e2a62062c04f154d02fe0278aa28177013c20040b9809e297a059c04f148902960278a6e813f013c5584095809e29a2047c04f14d902260278aae810f013c5454085809e29fa03fc04f155101de0278a8080eb013c544407186ae14aa032c29d2691014e24e83f72a2500fe265803f0ada194430a931f26421fd400b838f26ee22c41e840458d4a0c6a01fc02f241a067c675802f073a0232001c0030a96268a01dc0fb242a0db43258768806b1d3401a8195049249b40118906806b1d34001854b134644b4124802324d900763a1825903b21f3443f929b14d610e45fb401b828200240b14013881625c420a400b9e12006c00e800b0756002c783803b1b8200746c18eff020e3a741fb85fd0bca004c01a855d007e135477e840303c900feafe95748077002c01d80138036004c781403b803a006c1d5932503223c2c783801b1e0600746c18e2704960a9c99e8e9d22d63b32005c39100763c143918eff1df6006c781801d1b0637042f2803f080604440d0932d1e02389c07e80231e16002c40b82c4807f00d477d8efd11a208bc22c91070bf23a741ad957480773bfc00d851d1e05006e00e8d83003637040178eff07ae10242028f091e0a0e3c1cd8f070bfa157477e8efb11a205ec981401b9e1200ec00d8e27007e3bf4201813b1e0900fe1cd8f071dfe00746c185fd01461794117803e8037006c01fc38f1df5006e051839b1e0e3bfc00e8d830bfa15742f280350036510a01dc38f073600740518d830bca3bfc7838efb1e120fdc2fe822f1dfa06840f2401b82be078a004c03b00920f5c01f800d0006152c029808100ca05d41e6803b00920f5c012839f073a0e4c938870702ce3bbc337918b0416002490b957d06060922004c065257605d4004804907ae006c0498095062e01dc442804480cb00ec02483d700ca0e7401f406580ca03bc03e80030a960204314803b0092) (ReplayFast.packedGroup 6 0x2f401b403181160044001808f05e60abc95d800d02b2057c04180350bf202440eb8e271b063c1c018855f0206063c38f8e9c812307bc22a4031aa864c14785803106fa3b32047c4cb0117020c044d3990099020e01a88e30ca9004600d8007004a058c8f08153005e0044866871d0105021e1c790cd002101e603c83a6810b1fe434195708073071c01c404b8096067203fd1f7010901ee0d98e1b1ba101e6263920880df1bac13b806f0bda455c08a85172bd6485a037c6eb00f244240374079850e09dc89a855900df117c037891901760b941fe800308bd01d606a80108043230403a802080ef026446640759282000c0b4406f8b564e6202bc025018e0dfc01980e0809701d4ac3404781020542019c0330161011601287468087011cb15403f8d2e0a9201ec025124100ce0ad8324805300940e94019802e00940788934802f117c0008017004a256417882eb001e0b540018019065e0eac00690cd0052048c00940298406053200cc0250002049c090800f039a0eb404980ca802f0cd422f803503990006175802508be00141558001027e00d43a685df24fe18f2000c025000a0aac0cd825508be000c25c895905e20bac16a80170032007443283630002010c01e8507006600a201ec1a303f207140c380952972440c15b401d834e2b7c07e94dd1609006622f8005002e006400e81c3004a0aac0cd800305e20bac16a802910ca00ce002845f00060bc417582d5004a0e3c00681bf09d21cb493f81970d0215240b983710c5a07b40f38233077600e2014c025055659bc006809b2cf200e200ec017004a0014155819b0079006625c82d507d213dc2698166802f009400282ab08be003400184b9004a003c16a81472576005c1f8819e802f03ec17881e3028e066c12a815905d6003c16a81810492005c0ea90cd046608e41d39249021a225433681490d9e59e40b6816703862d1c3e687c924321f0ca8a8c0317ca0cac9754017aa8612b4195831d02fa115460a400588be000c0ac84b9004a256417882eb001e0b5418c8335065e09240098017001a051c0f1801d000a065439982392a26553c36f888d00310016001800d0302067416a82eb05e212e419a832f0026056400780052a2655cc04b91bb0f961042002c319004a256417582f103c612e416a8147003a1d0c0c0819d04920cd40ac8277001e4334119823910ce01a408f866d0f9615cc002817102ee05cc20888490f0622e40b3804b0386093432d82790f45005e16a82eb05e200944ac84b908be0cd41978013001e000c18c893b001a1cdc00b802900860d243e6881d18de010c00e80ab041e10e4238883117f500a63878507087203fa00bc319003200a407a81f9002d00a60c386312972007443e80eb10c2141c08040138632000c0d38183001a004c00c850702f5004e387897a801f117c30286030b4e1684012805712b2004c175830f019200a415586f300de269427481bb0186011498e813d02560444007927880530924009800d0c0a180c2d380030b42009402b895905d60c3c064831900660e6c048812712d6048427b80290aa200fc10191e5028d00fe01280d08067004c19786050c06000c012805712b209dc06489810066153401f8ead067e0634336403f801a067444591bb039201c4b1e873280670324009832f066a0a3c124800d0c0a180c2d380030b42009402b8959061e163416a81b724f2035c04b80d3097200cc03c819d007e222c03b81fc80f301e4ac38195005a102c03b833e80f301d40ca802d081616e403bc1370a4615441a9407580d212343fc405780260bac13b80c9004a058403e808102aa0e7c010809103c2260422f800300764bd40da823500ae065405680718302561c45b806880af260413b864503021cd445b821680270c3c064858d004a004c0b08399073e008422f806b05aa000c0388057028e06040f180fb064e07ec0ec407185aa01ec028818e80770b540ce8051029d004e012895908be16842d386030c0a092400980a70a9a148c3ee85510e4208d41a983b3269606e2009c025061e0bcc0a0893508be00ec1cd80c910c9003e1ca839b004a003c28980128077092400686050c06169c00185a1072a0e6c25c82f301920b540ce800f02fe222c360803b026e13dc46486fd02ba04ec0e08337057e0834b0e40578316000c098404d804a24d2022c02505d61b64155403785e64aec2e38249006e103417d403f817a04ca018c00b1df10086006845e8007011401285e9004200d4225874d00061264124802323da15dc397842b01b60e641ca839100ae46ac01f8903009a13fc2fa83cb09ba037c0388117006101160128075008a05ac947918b070a0e3c1a28010808b01dc0ac824901b6011417584551195011603b80450492036c336872f071e4aec2f48607004a14849ff82f300f20abc03f95fd0576507471386eb1e163b3408e8ef880ff033c3c44077808a01d40128521075a49e4b018149049249e48d58935102249bc465404580ea00942908045072a22c203ac0090bd20204010815504360782022d2792c0624d40b28127012201c41e28372807f17a4303803f0aa2119c01082490e5e10ac1c8839507320f14026824100e246ac08b403f8b4e01bc0f883c304b5004e2d385a104921cbc301824900261f2c310823502fe06c417d85c512f2)) (q (ReplayFast.packedGroup 6 0x4c0ab89a90daa47944a84001801e07fc00a800b001a000c01280010972015c0e680f1005e00641c9803302fa24043fc8069023e121404281e28003002c0018017000200bc14e805712ce010c00440018002009400282d50016003400181cd08a6132c0084017801e07fc0d282490002003c16a800d000617ac2258011807207aa000c025000a003c00a83710016171c124871b0e9e1d340088017003a05840ac800108aa485c179817d05f609ac38b4011804a005498f8ce7176e00442b7401d801e00142e3874d0e9e0924012801506e2002c00b8161071e0004179833702f21cb40ef8954802f0924012800b039a55c400c82350649005600b800f0029005e00a800500161054287840f000607fc00b874f2b7a1be40859669003e009c0158956802f001400a800b081e000c20a850f27a6005c00e83ad074e01740ac809d2ca201840e4401d800a002c20a8025002e005416a840f0006143c9e984f72c760034040807d02c2055404e81790746013c18c94ad2ca22604b2f82f304ee01c4028801c802f001400a800b081e000c00b805b0066055404e823901b9005e00180790759005600283d70092001c00a83a70036021a00ac00507ae01240ee4011801625fc1dd4009836206bc002800b02ee1f2c33f4005800a12e400581cd0012005414e80170012004400a82f1000a00c4010839303fe539418240218012005400284b90016073414e802c8023000c004801505e2004402a800c8023023c004801505d6001425c8031001a00441d590cd0045004600580111c1a00341218034802b092400a80050972002c01b802103a2467c02b4037800a12e400581cc804317ac00a80210ada1d341c488f8804300440058e0d0492008403e8081001205540ad8015000a12e40058033007a01b40cc817d0472074419b898505e500860048021000a12e416a800b006e000c10580e9112d00de01b8009000a12e401880110016092401d9513046600fa01dc037049200ec018800b077608cc24e82232a8500ee0058009000a12e4008803b007f06ac0b2403b801209242f58015000a12e401f804c806f010408280090042001425c82d50016000c0a78b072ade018c27b806b01c1005600a8005097200c404440158012001425c803102b605540018015072600340ff9399096a015401a8341032100d600280310022002c03d86831eca0fdc1ee8e0e802b000c004803b00190016008800b006a383401a8011001638440188005001a00544358009001622f2002c00d000a00dc1c7800902c20c6402380350062004495d9673029e05bc0a28023098e0754982897f0096112ca0e404b80120b54023805503b21f243d387cd10fe1d0c2ec85eb00be500491780e72b3a02e2002c037001205840024047899600da020c0110016383201bc011006a002c7084035806e1d3c01a4037801200c416a800b006e072c27b811b0b8e1d340b3403780120b540108003008e01040a184c70016015c0e687cb02fa55c401b404780aa0492020c0090042070c00182d50e862d1c3e8883b0512002401081c305aa2d1c3e8883b0e86000c02080590e9a00d2020c00900420b54a86863100e500de00482d5000604e201ac5c70063003c004402f81e252b2004c009005e001c001800d00ce073c03a80d50006003400884c7241206741d385a70b4206b40128e4f1086181430184410aa225fc1d9402f80060034008800b1be626e40e7800d0b560edc0ff8015094d004600180108047002c02940118022008a015c077009d008e105800c802300bc001802300220034005802b11ae053a015c0230016047c008802b0776003412485c70fde1d340a781f309ce08e48b38ce7001a002c12487ef00aa047c33680848047003c0088023005f000c2eb40238006001c0058025035a0034252804a8023003400580030bae00442d5839f0742008cab887f9005a55f43438054805b000c006815b0075004600580030bae0eec006811f002209240aa81610b8e052c360874d00aa0f4403280848023000c006800b2afa053c4df80ef2bea073a005c00b0082000c008814b0b5607fc03e878d03d205540f04011801600240058011005a06540b08206805b004413b800f2576003400588cf05aa000c020806b006a028c03e815b02c2055410380470122078493680c102fa448c39b84091ffa020c7138f03005a0394017819309061cd2017c8b71df100b603f84c1028d004601a8655001e0044005816102b601bc0fb8041119e0bcc08492bb006a02440eb872a8023002c4678041006a0cdc01b81e480170044007801100160094016803105d60bc401a85f90006022c04a8097012600bc9bd80b70cda005c100931f12ba456ca89817d095a54bc2d9823f044e551204bc011001600b401a80970131025604a8d928133022c005801100620bac0c4954e812f13dc39381770309024e00880930061025600880311b2a157404a8093875a024c1034095802200c400580251aee00b413b84c7005e3614aaa8d8d033609841554093a64a005a045c0030016022a047c0030117053c006400ba5760034001801100620bc401a80b502a6005c02e829d04024c7c2e382490122086438d8915074e002c041c2c9087206f409480ed063e03da00ec1a7003a13048f240318022022c0ac8035011e00c401683370e66) (q (ReplayFast.packedGroup 1 0x924002800100ce00541eb8049001601141b88163011a100c050897f11fa069c001800d01f6143c28984f7000e12e418c805d0052006c2f587bd0e8a) (ReplayFast.packedGroup 0 0x117c00a8001094a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35039 : (runProg 6 (evenMask 217) (s35039,get4 s35039 0) p35039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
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
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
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
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h48 h76 h78 h82 h84 h86 h88 h96 h100 h104 h106 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u78 (R u76 Z785 76) 78) 79)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,Z7700,(R u1 Z3 1)⟩,⟨Z1026,Z4642,Z1026,Z1026⟩,⟨Z1946,(R Z5636 u106 106),Z1946,Z1946⟩,⟨(R Z2884 u24 24),Z7001,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3861,(R Z7819 u104 104),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1295,(R Z4858 u96 96),Z1295,Z1295⟩,⟨Z2150,(R Z5852 u106 106),Z2150,Z2150⟩,⟨Z3082,Z7158,Z3082,Z3082⟩⟩,⟨⟨(R u1 Z424 1),(R Z4252 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1480,(R (R Z5263 u84 84) u96 96),Z1480,Z1480⟩,⟨Z2354,(R (R Z6232 u18 18) u82 82),Z2354,Z2354⟩,⟨Z3226,(R (R Z7242 u18 18) u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z660 79),Z4436,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1789 u36 36),(R Z5396 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2624 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3397,(R Z7363 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3724,(R Z7734 u104 104),(R u65 Z25 65)⟩,⟨Z1086,Z4704,Z1086,Z1086⟩,⟨(R Z2001 u47 47),(R Z5723 u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u113 Z2956 113),(R (R Z7038 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,Z3954,Z7841,Z244⟩,⟨Z1333,(R Z4887 u106 106),Z1333,Z1333⟩,⟨Z2217,(R (R Z6036 u18 18) u82 82),Z2217,Z2217⟩,⟨Z3111,(R (R Z7179 u18 18) u82 82),Z3111,Z3111⟩⟩,⟨⟨(R Z483 u12 12),(R Z4292 u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1505,(R Z5301 u84 84),Z1505,Z1505⟩,⟨(R u48 Z2469 48),(R Z6468 u104 104),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R u127 Z3253 127),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4486 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1864 100),(R Z5514 u106 106),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2679 100),(R Z6822 u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3528,Z7487,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3765,Z7755,(R u65 Z62 65)⟩,⟨Z1171,(R Z4781 u84 84),Z1171,Z1171⟩,⟨Z2046,Z5795,Z2046,Z2046⟩,⟨Z2991,Z7062,Z2991,Z2991⟩⟩,⟨⟨Z300,(R Z4022 u106 106),Z300,Z300⟩,⟨Z1375,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1375,Z1375⟩,⟨(R u48 Z2254 48),Z6148,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3138 63),(R (R Z7197 u18 18) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4338,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5337 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6600,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z7274 u18 18) u82 82) u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R (R Z4528 u96 96) u106 106),(R (R u79 Z757 79) u80 80),(R (R u79 Z757 79) u80 80)⟩,⟨Z1899,Z5557,Z1899,Z1899⟩,⟨(R Z2750 u118 118),(R (R Z6906 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3578,(R Z7645 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R Z7792 u118 118),(R u65 Z127 65)⟩,⟨Z1262,(R Z4819 u106 106),Z1262,Z1262⟩,⟨(R Z2133 u106 106),(R Z5822 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3024 63),Z7128,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z364,(R Z4206 u84 84),Z364,Z364⟩,⟨Z1403,(R Z5238 u84 84),Z1403,Z1403⟩,⟨Z2328,(R (R Z6200 u18 18) u82 82),Z2328,Z2328⟩,⟨Z3195,(R (R Z7226 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u76 Z611 76),Z4376,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5365 u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),Z6672,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3327,Z3327⟩⟩,⟨⟨Z961,Z4612,Z961,Z961⟩,⟨Z1929,Z5586,Z1929,Z1929⟩,⟨(R u63 Z2823 63),(R Z6975 u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3641,(R Z7676 u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R Z7710 u118 118),(R u1 Z7 1)⟩,⟨Z1049,(R Z4649 u106 106),Z1049,Z1049⟩,⟨Z1968,(R (R Z5656 u96 96) u106 106),Z1968,Z1968⟩,⟨Z2912,Z7011,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z200 1),Z3873,(R (R Z7825 u104 104) u118 118),(R u1 Z200 1)⟩,⟨Z1304,Z4871,Z1304,Z1304⟩,⟨Z2154,Z5956,Z2154,Z2154⟩,⟨Z3091,Z7162,Z3091,Z3091⟩⟩,⟨⟨(R u65 Z440 65),(R Z4262 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1491,(R (R Z5278 u84 84) u106 106),Z1491,Z1491⟩,⟨(R u48 Z2362 48),Z6276,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3232 63),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u78 Z705 78),Z4446,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u100 Z1799 100),(R (R Z5402 u86 86) u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2635 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,Z7391,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R Z7741 u104 104),(R u65 Z29 65)⟩,⟨(R (R Z1102 u18 18) u24 24),Z4728,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2025 u104 104),(R Z5729 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2966,(R (R Z7043 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R Z269 u14 14),(R Z3988 u86 86),(R Z7849 u118 118),(R Z269 u14 14)⟩,⟨(R Z1338 u82 82),Z4893,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2229,(R Z6076 u104 104),Z2229,Z2229⟩,⟨Z3117,(R (R Z7183 u18 18) u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u76 Z488 76),(R Z4304 u86 86),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1513,(R Z5312 u84 84),Z1513,Z1513⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6508 u104 104),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨(R u127 Z3257 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4494,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1868 100),Z5530,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u100 Z2687 100),Z6828,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3538,Z7591,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,Z7759,(R u65 Z68 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4787 u86 86),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2084,(R Z5800 u106 106),Z2084,Z2084⟩,⟨Z3002,Z7097,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z320 15),Z4040,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1383,(R (R Z5207 u84 84) u86 86),Z1383,Z1383⟩,⟨(R u76 Z2278 76),(R (R Z6170 u18 18) u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3152 127),(R (R Z7201 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4346,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),(R (R Z5341 u86 86) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2531 113),Z6616,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7278 u18 18) u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4542 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1906,Z5564,Z1906,Z1906⟩,⟨Z2769,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2769,Z2769⟩,⟨Z3614,(R Z7650 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3830,(R Z7798 u104 104),Z139⟩,⟨Z1268,(R Z4827 u96 96),Z1268,Z1268⟩,⟨Z2138,Z5829,Z2138,Z2138⟩,⟨(R u127 Z3049 127),Z7132,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4218 u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1412,(R Z5245 u84 84),Z1412,Z1412⟩,⟨Z2339,(R (R (R Z6208 u18 18) u82 82) u104 104),Z2339,Z2339⟩,⟨Z3200,(R (R Z7230 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4392,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R Z1735 u36 36),(R (R Z5371 u86 86) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2569 113),(R Z6696 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,Z7320,Z3351,Z3351⟩⟩,⟨⟨(R Z966 u84 84),Z4618,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1933,(R Z5599 u96 96),Z1933,Z1933⟩,⟨(R u127 Z2840 127),Z6983,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3647,Z7684,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3699,(R Z7717 u104 104),(R u1 Z15 1)⟩,⟨Z1069,(R Z4668 u106 106),Z1069,Z1069⟩,⟨(R (R Z1974 u104 104) u118 118),Z5679,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u49 Z2932 49),(R Z7017 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3879,(R (R Z7830 u104 104) u118 118),(R u65 Z225 65)⟩,⟨Z1317,(R Z4876 u106 106),Z1317,Z1317⟩,⟨Z2159,Z6000,Z2159,Z2159⟩,⟨Z3096,(R Z7168 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4272 u86 86) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1495,(R (R Z5285 u84 84) u106 106),Z1495,Z1495⟩,⟨(R u78 Z2384 78),Z6348,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u63 Z3238 63),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u78 Z715 78),Z4466,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u100 Z1847 100),Z5429,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2658,(R (R Z6760 u18 18) u82 82),Z2658,Z2658⟩,⟨Z3467,Z7424,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7746 u118 118),(R u65 Z34 65)⟩,⟨(R Z1154 u24 24),(R Z4770 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 Z2032 48),(R (R Z5736 u96 96) u106 106),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2977,(R (R Z7047 u18 18) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u78 Z275 78),Z4002,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1343,Z4903,Z1343,Z1343⟩,⟨Z2237,Z6100,Z2237,Z2237⟩,⟨Z3121,(R (R Z7187 u18 18) u82 82),Z3121,Z3121⟩⟩,⟨⟨(R u76 Z499 76),Z4314,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1533,(R Z5325 u86 86),Z1533,Z1533⟩,⟨(R u49 Z2509 49),Z6548,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R (R Z7266 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4508,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1873,(R Z5536 u96 96),Z1873,Z1873⟩,⟨(R u49 Z2706 49),(R Z6868 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3543,(R Z7628 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3797,(R Z7764 u118 118),(R u1 Z91 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4792 u86 86) u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2095,Z5808,Z2095,Z2095⟩,⟨(R Z3012 u106 106),Z7114,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4048,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1392,(R (R Z5224 u84 84) u96 96),Z1392,Z1392⟩,⟨Z2302,(R (R Z6182 u18 18) u82 82),Z2302,Z2302⟩,⟨(R u127 Z3163 127),(R (R Z7218 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4358,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1659,(R Z5350 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2535 113),(R Z6636 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7282 u18 18) u82 82),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4552 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,(R Z5570 u106 106),Z1920,Z1920⟩,⟨Z2776,(R (R Z6914 u18 18) u82 82),Z2776,Z2776⟩,⟨Z3618,Z7664,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3843,(R Z7802 u104 104),(R Z164 u36 36)⟩,⟨Z1285,(R Z4838 u96 96),Z1285,Z1285⟩,⟨Z2142,(R Z5838 u106 106),Z2142,Z2142⟩,⟨(R u127 Z3057 127),Z7139,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4230 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u76 Z1436 76),(R (R Z5251 u84 84) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2344,(R (R Z6216 u18 18) u82 82),Z2344,Z2344⟩,⟨Z3210,(R (R Z7234 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4414,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u100 Z1751 100),(R Z5384 u86 86),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2594,Z6719,Z2594,Z2594⟩,⟨Z3357,(R Z7336 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z979,(R Z4624 u106 106),Z979,Z979⟩,⟨Z1937,(R Z5607 u96 96),Z1937,Z1937⟩,⟨(R u127 Z2849 127),Z6992,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3663,Z7688,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,Z7726,(R u65 Z21 65)⟩,⟨(R Z1074 u86 86),Z4688,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1978,(R (R Z5718 u96 96) u106 106),Z1978,Z1978⟩,⟨(R u113 Z2947 113),Z7026,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,Z7836,(R u65 Z233 65)⟩,⟨Z1324,Z4881,Z1324,Z1324⟩,⟨Z2204,Z6016,Z2204,Z2204⟩,⟨Z3106,(R (R Z7175 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨Z459,(R Z4284 u86 86),Z459,Z459⟩,⟨Z1500,(R (R Z5292 u84 84) u106 106),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6448,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7254 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4478,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u100 Z1854 100),(R Z5459 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2671 u36 36),Z6767,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3510,Z7475,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3761,(R Z7750 u104 104),(R u1 Z39 1)⟩,⟨(R u88 Z1161 88),(R Z4775 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 Z2039 48),Z5790,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2984,(R (R (R Z7051 u18 18) u82 82) u118 118),Z2984,Z2984⟩⟩,⟨⟨Z286,Z4014,Z286,Z286⟩,⟨Z1366,(R (R Z5196 u84 84) u86 86),Z1366,Z1366⟩,⟨Z2242,Z6132,Z2242,Z2242⟩,⟨(R u63 Z3127 63),(R (R Z7193 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4326 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5331 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z6572,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4520 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1892,Z5551,Z1892,Z1892⟩,⟨(R u113 Z2739 113),(R (R Z6901 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3563,Z7639,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R Z7777 u104 104),(R u65 Z116 65)⟩,⟨Z1238,Z4804,Z1238,Z1238⟩,⟨Z2108,(R Z5817 u106 106),Z2108,Z2108⟩,⟨(R Z3016 u106 106),Z7119,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4198 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1396,(R Z5233 u84 84),Z1396,Z1396⟩,⟨(R Z2318 u47 47),(R (R Z6190 u18 18) u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3175,(R (R Z7222 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z601 76),Z4366,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5356 u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),Z6656,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3322,(R (R Z7286 u18 18) u82 82),Z3322,Z3322⟩⟩,⟨⟨Z935,(R Z4596 u106 106),Z935,Z935⟩,⟨Z1925,Z5579,Z1925,Z1925⟩,⟨Z2806,Z6929,Z2806,Z2806⟩,⟨Z3633,(R Z7670 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3854,(R Z7813 u118 118),(R u76 Z172 76)⟩,⟨Z1289,(R Z4851 u96 96),Z1289,Z1289⟩,⟨Z2146,(R Z5845 u106 106),Z2146,Z2146⟩,⟨Z3068,(R Z7153 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z406,(R Z4242 u84 84),Z406,Z406⟩,⟨Z1470,(R (R Z5259 u84 84) u96 96),Z1470,Z1470⟩,⟨(R u48 Z2349 48),(R (R Z6224 u18 18) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3219,(R (R Z7238 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z656 79),Z4424,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,(R Z5389 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2610 49),Z6736,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,(R Z7346 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z995 u24 24),Z4632,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1941,Z5630,Z1941,Z1941⟩,⟨Z2859,Z6996,Z2859,Z2859⟩,⟨Z3671,Z7693,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,Z7706,(R u1 Z4 1)⟩,⟨Z1031,Z4644,Z1031,Z1031⟩,⟨Z1955,(R Z5637 u106 106),Z1955,Z1955⟩,⟨(R u88 Z2892 88),(R Z7007 u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3864,(R (R Z7821 u104 104) u118 118),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1298,Z4868,Z1298,Z1298⟩,⟨Z2151,Z5856,Z2151,Z2151⟩,⟨Z3085,Z7159,Z3085,Z3085⟩⟩,⟨⟨(R u1 Z426 1),(R Z4254 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1481,(R (R Z5266 u84 84) u96 96),Z1481,Z1481⟩,⟨Z2356,Z6246,Z2356,Z2356⟩,⟨(R Z3227 u118 118),(R (R Z7243 u18 18) u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u78 Z702 78),Z4438,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u100 Z1796 100),(R (R Z5397 u86 86) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2632 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,(R Z7378 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3725,Z7735,(R u65 Z26 65)⟩,⟨Z1096,Z4708,Z1096,Z1096⟩,⟨(R Z2002 u47 47),(R Z5724 u96 96),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u113 Z2958 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,Z3970,(R Z7842 u118 118),Z247⟩,⟨(R Z1335 u82 82),(R Z4888 u106 106),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2218,Z6064,Z2218,Z2218⟩,⟨Z3112,(R (R Z7180 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R Z484 u14 14),(R Z4294 u86 86),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1507,(R Z5302 u84 84),Z1507,Z1507⟩,⟨(R u48 Z2471 48),Z6472,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u127 Z3254 127),(R (R Z7259 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4488 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5519,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u100 Z2681 100),Z6823,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3531,Z7567,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,Z7756,(R u65 Z63 65)⟩,⟨Z1174,(R Z4782 u84 84),Z1174,Z1174⟩,⟨(R u48 Z2050 48),(R Z5796 u106 106),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2992,Z7063,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z308 15),(R Z4024 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1376,(R (R Z5202 u84 84) u86 86),Z1376,Z1376⟩,⟨(R (R Z2266 u12 12) u36 36),Z6152,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3139 63),(R (R Z7198 u18 18) u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4340,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5338 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6604 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7275 u18 18) u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4532 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1900,Z5558,Z1900,Z1900⟩,⟨Z2755,(R (R Z6907 u18 18) u82 82),Z2755,Z2755⟩,⟨Z3589,Z7646,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,Z7793,(R u65 Z128 65)⟩,⟨Z1264,Z4823,Z1264,Z1264⟩,⟨(R Z2134 u106 106),Z5825,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3025 63),Z7129,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z366,(R Z4208 u84 84),Z366,Z366⟩,⟨Z1405,(R Z5239 u84 84),Z1405,Z1405⟩,⟨Z2329,(R (R Z6202 u18 18) u82 82),Z2329,Z2329⟩,⟨Z3196,(R (R Z7227 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4380 u96 96),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1712,(R (R (R Z5366 u86 86) u96 96) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2546 49),Z6676,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,(R (R Z7291 u18 18) u82 82),Z3328,Z3328⟩⟩,⟨⟨Z963,Z4614,Z963,Z963⟩,⟨Z1930,(R Z5587 u96 96),Z1930,Z1930⟩,⟨(R u63 Z2826 63),Z6978,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3642,Z7677,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3691,(R Z7713 u104 104),(R u1 Z8 1)⟩,⟨Z1063,(R Z4652 u106 106),Z1063,Z1063⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5658 u96 96),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u49 Z2920 49),Z7012,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3874,(R Z7826 u104 104),(R u1 Z201 1)⟩,⟨Z1307,Z4873,Z1307,Z1307⟩,⟨Z2155,Z5960,Z2155,Z2155⟩,⟨Z3092,Z7163,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z441 65),(R Z4264 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1492,(R Z5282 u84 84),Z1492,Z1492⟩,⟨Z2365,Z6292,Z2365,Z2365⟩,⟨(R u63 Z3233 63),(R (R Z7247 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u78 Z706 78),Z4448,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u100 Z1800 100),(R Z5406 u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2636 113),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R Z7393 u118 118),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,Z7742,(R u65 Z30 65)⟩,⟨Z1129,Z4730,Z1129,Z1129⟩,⟨(R Z2027 u104 104),(R Z5730 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2968,(R (R Z7044 u18 18) u82 82),Z2968,Z2968⟩⟩,⟨⟨Z270,Z3990,(R Z7851 u118 118),Z270⟩,⟨(R Z1339 u82 82),Z4895,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2231,Z6080,Z2231,Z2231⟩,⟨Z3118,(R (R Z7184 u18 18) u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u78 Z491 78),(R Z4306 u86 86),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1515,(R Z5315 u86 86),Z1515,Z1515⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6536,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3258 127),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4496,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R u100 Z1869 100) u104 104),Z5531,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u100 Z2690 100),Z6835,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3539,Z7601,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R Z7761 u118 118),(R u65 Z70 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4788 u86 86) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2087,(R Z5801 u106 106),Z2087,Z2087⟩,⟨Z3004,Z7101,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z328 79),Z4042,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1388,(R (R Z5211 u84 84) u96 96),Z1388,Z1388⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z6172 u18 18) u82 82),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u127 Z3153 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4348,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,(R Z5343 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2532 113),(R Z6624 u118 118),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),(R (R Z7279 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4544 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R Z5566 u106 106),Z1912,Z1912⟩,⟨Z2773,(R (R Z6911 u18 18) u82 82),Z2773,Z2773⟩,⟨Z3615,Z7651,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3831,(R Z7799 u104 104),Z141⟩,⟨Z1273,Z4832,Z1273,Z1273⟩,⟨Z2139,Z5831,Z2139,Z2139⟩,⟨(R u127 Z3050 127),Z7133,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4222 u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u76 Z1423 76),(R Z5246 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2340,(R (R Z6210 u18 18) u82 82),Z2340,Z2340⟩,⟨Z3201,(R (R (R Z7231 u18 18) u82 82) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4396 u106 106),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R Z1736 u36 36),(R (R Z5372 u86 86) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2570 113),(R Z6712 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,Z7328,Z3352,Z3352⟩⟩,⟨⟨(R Z967 u84 84),Z4620,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1934,(R Z5600 u96 96),Z1934,Z1934⟩,⟨(R u127 Z2841 127),(R Z6985 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3649,(R Z7685 u118 118),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,Z7718,(R u1 Z18 1)⟩,⟨(R Z1070 u86 86),(R Z4672 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1975 u118 118),Z5686,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2940 113),(R Z7018 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3880,(R Z7831 u104 104),(R u65 Z226 65)⟩,⟨Z1318,Z4877,Z1318,Z1318⟩,⟨Z2189,(R Z6004 u104 104),Z2189,Z2189⟩,⟨Z3097,Z7169,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z450 65),(R Z4278 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1496,(R Z5289 u84 84),Z1496,Z1496⟩,⟨(R u78 Z2394 78),Z6412,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u63 Z3241 63),(R (R Z7251 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u78 Z716 78),Z4468,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u100 Z1848 100),(R Z5443 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,(R (R Z6761 u18 18) u82 82),Z2665,Z2665⟩,⟨Z3498,Z7431,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z7747,Z35⟩,⟨(R u88 Z1156 88),(R Z4771 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2033,(R Z5746 u96 96),Z2033,Z2033⟩,⟨Z2978,(R (R Z7048 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z277,Z4004,Z277,Z277⟩,⟨Z1356,(R (R Z5193 u84 84) u86 86),Z1356,Z1356⟩,⟨Z2238,(R (R Z6102 u18 18) u82 82),Z2238,Z2238⟩,⟨Z3122,(R (R Z7190 u18 18) u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u78 Z502 78),Z4316,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u78 Z1536 78),(R Z5327 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u49 Z2510 49),Z6552,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),(R (R Z7267 u18 18) u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4510,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R Z5537 u96 96),Z1885,Z1885⟩,⟨(R u49 Z2707 49),Z6873,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,Z7629,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,Z7765,(R u1 Z92 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4796 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2102,Z5810,Z2102,Z2102⟩,⟨Z3013,(R Z7116 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4190 u84 84) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1393,(R Z5226 u84 84),Z1393,Z1393⟩,⟨Z2312,(R (R Z6184 u18 18) u82 82),Z2312,Z2312⟩,⟨(R u127 Z3164 127),(R (R Z7219 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4360,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5352 u86 86) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6640 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R (R Z7283 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4590,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,(R Z5571 u106 106),Z1922,Z1922⟩,⟨Z2777,(R (R (R Z6915 u18 18) u82 82) u118 118),Z2777,Z2777⟩,⟨Z3619,(R Z7665 u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3845,Z7804,(R (R Z165 u12 12) u36 36)⟩,⟨Z1286,Z4847,Z1286,Z1286⟩,⟨Z2143,(R Z5840 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3061 127),Z7144,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4232 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5252 u84 84),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2345,(R (R Z6218 u18 18) u82 82),Z2345,Z2345⟩,⟨Z3213,(R (R Z7235 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4416,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1763 u106 106),(R Z5385 u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2597 49),(R Z6724 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3359,(R Z7341 u118 118),Z3359,Z3359⟩⟩,⟨⟨Z980,Z4626,Z980,Z980⟩,⟨Z1938,(R Z5618 u106 106),Z1938,Z1938⟩,⟨(R u127 Z2850 127),Z6993,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3665,Z7689,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,Z7729,(R u65 Z22 65)⟩,⟨Z1075,Z4690,Z1075,Z1075⟩,⟨Z1983,(R Z5719 u96 96),Z1983,Z1983⟩,⟨(R u113 Z2952 113),(R Z7029 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3926,Z7837,(R u65 Z237 65)⟩,⟨Z1326,(R Z4883 u106 106),Z1326,Z1326⟩,⟨(R Z2210 u47 47),(R Z6024 u118 118),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3108,(R (R Z7176 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4286 u86 86) u106 106),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1501,(R (R Z5293 u84 84) u106 106),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6456,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4480,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u100 Z1858 100),Z5473,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2672 u36 36),Z6781,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3517,Z7478,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R (R Z7752 u104 104) u118 118),(R u1 Z40 1)⟩,⟨(R u88 Z1162 88),(R Z4776 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2040,Z5791,Z2040,Z2040⟩,⟨Z2986,(R (R Z7052 u18 18) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u78 Z288 78),Z4016,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1369,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1369,Z1369⟩,⟨(R u48 Z2243 48),Z6136,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3128 63),(R (R Z7194 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4328 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5333 u86 86) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6576 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R (R Z7271 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4522 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,(R Z5552 u106 106),Z1894,Z1894⟩,⟨(R u113 Z2743 113),(R (R Z6902 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3572,Z7640,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R Z7781 u104 104),(R u65 Z117 65)⟩,⟨Z1259,Z4805,Z1259,Z1259⟩,⟨Z2128,(R Z5818 u106 106),Z2128,Z2128⟩,⟨(R Z3017 u106 106),Z7122,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4200 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1398,(R Z5234 u84 84),Z1398,Z1398⟩,⟨(R Z2319 u47 47),(R (R Z6192 u18 18) u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3177,(R (R Z7223 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z605 76),Z4368,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5358 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,Z6660,Z2541,Z2541⟩,⟨Z3324,(R (R Z7287 u18 18) u82 82),Z3324,Z3324⟩⟩,⟨⟨Z940,Z4600,Z940,Z940⟩,⟨Z1926,Z5580,Z1926,Z1926⟩,⟨(R u63 Z2814 63),(R Z6939 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3635,(R (R Z7671 u104 104) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3858,Z7814,(R u100 Z174 100)⟩,⟨Z1291,(R (R Z4852 u96 96) u106 106),Z1291,Z1291⟩,⟨Z2147,(R Z5846 u106 106),Z2147,Z2147⟩,⟨Z3071,(R Z7154 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),(R Z4246 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,(R (R Z5260 u84 84) u96 96),Z1471,Z1471⟩,⟨(R u48 Z2350 48),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3222,(R (R Z7239 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z657 79),(R Z4426 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1786 u36 36),(R (R Z5390 u86 86) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2621 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3380,Z7356,Z3380,Z3380⟩⟩,⟨⟨(R (R Z996 u18 18) u24 24),Z4637,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1942,Z5631,Z1942,Z1942⟩,⟨Z2865,Z6997,Z2865,Z2865⟩,⟨Z3675,(R Z7695 u118 118),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,Z7707,(R u1 Z5 1)⟩,⟨Z1046,Z4646,Z1046,Z1046⟩,⟨Z1957,(R Z5654 u96 96),Z1957,Z1957⟩,⟨(R u88 Z2903 88),(R Z7009 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z194,Z3866,(R Z7822 u104 104),Z194⟩,⟨Z1300,(R Z4869 u106 106),Z1300,Z1300⟩,⟨Z2152,(R (R Z5886 u18 18) u82 82),Z2152,Z2152⟩,⟨Z3086,Z7160,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z434 65),(R Z4256 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1482,(R (R Z5267 u84 84) u96 96),Z1482,Z1482⟩,⟨(R u48 Z2359 48),Z6264,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3228 u118 118),(R (R Z7244 u18 18) u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u78 Z703 78),Z4440,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u100 Z1797 100),(R (R Z5398 u86 86) u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2633 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3415,(R Z7380 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3729,(R Z7739 u118 118),(R u65 Z27 65)⟩,⟨(R (R Z1097 u18 18) u24 24),Z4724,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2003 u47 47),(R (R Z5725 u96 96) u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2961,(R (R Z7041 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z263,(R Z3982 u84 84),Z7845,Z263⟩,⟨(R Z1336 u82 82),Z4891,(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2219,Z6068,Z2219,Z2219⟩,⟨Z3113,(R (R (R Z7181 u18 18) u82 82) u104 104),Z3113,Z3113⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4296 u86 86),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1509,(R Z5305 u84 84),Z1509,Z1509⟩,⟨(R u48 Z2472 48),Z6476,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R u127 Z3255 127),(R (R Z7260 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4490,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5521 u96 96),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2684,Z6826,Z2684,Z2684⟩,⟨Z3534,Z7568,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3771,(R Z7757 u118 118),(R u65 Z65 65)⟩,⟨Z1181,(R Z4783 u84 84),Z1181,Z1181⟩,⟨(R Z2053 u36 36),(R Z5797 u106 106),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2995,Z7067,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z309 15),Z4028,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1381,(R (R Z5203 u84 84) u86 86),Z1381,Z1381⟩,⟨(R u100 Z2276 100),(R Z6164 u118 118),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3140 63),(R (R Z7199 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4342 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5339 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6608,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4534 u96 96),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1901,(R Z5559 u106 106),Z1901,Z1901⟩,⟨Z2767,(R (R Z6908 u18 18) u82 82),Z2767,Z2767⟩,⟨Z3591,Z7648,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,Z7795,(R u65 Z129 65)⟩,⟨Z1265,Z4824,Z1265,Z1265⟩,⟨Z2135,Z5826,Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z7130 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4210 u84 84) u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1407,(R (R Z5240 u84 84) u106 106),Z1407,Z1407⟩,⟨Z2330,(R (R Z6204 u18 18) u82 82),Z2330,Z2330⟩,⟨Z3197,(R (R Z7228 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4388,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R Z1733 u36 36),(R (R Z5367 u86 86) u96 96),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2547 49),(R Z6684 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3335,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R Z964 u84 84),Z4616,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1931,(R Z5591 u106 106),Z1931,Z1931⟩,⟨(R u127 Z2834 127),Z6979,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3644,Z7682,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R Z7714 u104 104),(R u1 Z9 1)⟩,⟨Z1064,(R Z4656 u106 106),Z1064,Z1064⟩,⟨(R Z1972 u104 104),(R Z5662 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2921 49),(R Z7014 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3875,(R (R Z7828 u104 104) u118 118),(R u1 Z213 1)⟩,⟨(R Z1310 u18 18),Z4874,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2156,(R (R Z5962 u18 18) u82 82),Z2156,Z2156⟩,⟨Z3094,(R Z7165 u118 118),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),(R Z4266 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1493,(R Z5283 u84 84),Z1493,Z1493⟩,⟨Z2382,Z6312,Z2382,Z2382⟩,⟨(R u63 Z3234 63),(R (R Z7248 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u78 Z707 78),Z4452,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1817,(R Z5411 u86 86),Z1817,Z1817⟩,⟨Z2647,(R (R Z6758 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3463,Z7396,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z7743,(R u65 Z31 65)⟩,⟨Z1142,Z4732,Z1142,Z1142⟩,⟨(R Z2028 u104 104),(R Z5731 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2971,(R (R Z7045 u18 18) u82 82),Z2971,Z2971⟩⟩,⟨⟨(R Z272 u14 14),Z3992,(R Z7852 u118 118),(R Z272 u14 14)⟩,⟨(R Z1340 u82 82),Z4897,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2235,Z6084,Z2235,Z2235⟩,⟨Z3119,(R (R Z7185 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z4308 u86 86),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1518,(R (R Z5316 u86 86) u96 96),Z1518,Z1518⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6540,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨(R u127 Z3259 127),(R (R Z7264 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4502,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5533 u96 96),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R Z2695 u84 84),(R Z6865 u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3540,(R Z7612 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3794,Z7762,(R Z87 u82 82)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4790 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2089,Z5804,Z2089,Z2089⟩,⟨Z3006,Z7108,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z331 79),Z4044,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1389,(R Z5213 u84 84),Z1389,Z1389⟩,⟨Z2295,(R (R Z6174 u18 18) u82 82),Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R (R Z7216 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4350,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),(R (R Z5345 u86 86) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),Z6628,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),(R (R Z7280 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4548 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,(R Z5567 u106 106),Z1918,Z1918⟩,⟨Z2774,(R (R Z6912 u18 18) u82 82),Z2774,Z2774⟩,⟨Z3616,(R Z7660 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z147,Z3832,(R Z7800 u104 104),Z147⟩,⟨Z1282,Z4836,Z1282,Z1282⟩,⟨Z2140,Z5835,Z2140,Z2140⟩,⟨(R u127 Z3051 127),Z7134,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4226 u84 84) u106 106),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1424,(R (R Z5247 u84 84) u96 96),Z1424,Z1424⟩,⟨Z2342,(R (R Z6212 u18 18) u82 82),Z2342,Z2342⟩,⟨Z3203,(R (R Z7232 u18 18) u82 82),Z3203,Z3203⟩⟩,⟨⟨Z618,Z4400,Z618,Z618⟩,⟨Z1737,(R Z5382 u86 86),Z1737,Z1737⟩,⟨(R u113 Z2575 113),(R (R Z6714 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3353,Z7332,Z3353,Z3353⟩⟩,⟨⟨Z969,(R Z4621 u106 106),Z969,Z969⟩,⟨Z1935,(R (R Z5601 u96 96) u106 106),Z1935,Z1935⟩,⟨(R u127 Z2846 127),Z6986,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3651,Z7686,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,Z7722,(R u65 Z19 65)⟩,⟨(R Z1071 u86 86),Z4676,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5692 u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2943 113),(R (R Z7020 u104 104) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,(R (R Z7832 u104 104) u118 118),(R u65 Z227 65)⟩,⟨Z1320,Z4878,Z1320,Z1320⟩,⟨Z2191,Z6008,Z2191,Z2191⟩,⟨Z3099,Z7171,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z452 65),(R Z4280 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1497,(R Z5290 u84 84),Z1497,Z1497⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6424 u104 104),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7252 u18 18) u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4470 u96 96),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u100 Z1852 100),Z5445,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2668 u36 36),(R (R (R Z6762 u18 18) u82 82) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3505,(R Z7437 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R Z7748 u104 104),(R u1 Z36 1)⟩,⟨(R u88 Z1158 88),(R Z4772 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2034,(R Z5752 u96 96),Z2034,Z2034⟩,⟨Z2979,(R (R Z7049 u18 18) u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u78 Z282 78),(R Z4006 u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1363,(R (R Z5194 u84 84) u86 86),Z1363,Z1363⟩,⟨Z2240,(R (R Z6104 u18 18) u82 82),Z2240,Z2240⟩,⟨Z3123,(R (R Z7191 u18 18) u82 82),Z3123,Z3123⟩⟩,⟨⟨Z512,Z4320,Z512,Z512⟩,⟨(R u78 Z1545 78),(R Z5328 u86 86),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u49 Z2514 49),(R Z6564 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R (R Z7268 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4512,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,(R Z5540 u96 96),Z1886,Z1886⟩,⟨(R u49 Z2719 49),(R (R Z6884 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3560,Z7633,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R Z7774 u118 118),(R u1 Z104 1)⟩,⟨Z1235,(R Z4797 u86 86),Z1235,Z1235⟩,⟨Z2104,Z5814,Z2104,Z2104⟩,⟨(R Z3014 u106 106),Z7117,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4194 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1394,(R Z5227 u84 84),Z1394,Z1394⟩,⟨(R Z2316 u47 47),(R (R Z6186 u18 18) u82 82),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3165 127),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4362,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5354 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),(R (R Z6648 u104 104) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R (R Z7284 u18 18) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z917,Z4592,Z917,Z917⟩,⟨Z1923,Z5574,Z1923,Z1923⟩,⟨Z2778,(R (R Z6916 u18 18) u82 82),Z2778,Z2778⟩,⟨Z3620,(R Z7668 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3847,(R Z7806 u118 118),(R (R Z166 u12 12) u36 36)⟩,⟨Z1287,Z4848,Z1287,Z1287⟩,⟨Z2144,(R Z5841 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3062 127),Z7146,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4234 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1447,(R Z5256 u84 84),Z1447,Z1447⟩,⟨Z2347,(R (R Z6220 u18 18) u82 82),Z2347,Z2347⟩,⟨Z3215,(R (R (R Z7236 u18 18) u82 82) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4420,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1765,(R Z5387 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6728,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3372,Z7342,Z3372,Z3372⟩⟩,⟨⟨Z990,Z4628,Z990,Z990⟩,⟨Z1939,Z5623,Z1939,Z1939⟩,⟨(R u127 Z2852 127),(R Z6994 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3668,Z7691,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,Z7731,(R u65 Z23 65)⟩,⟨Z1084,Z4692,Z1084,Z1084⟩,⟨Z1989,(R Z5720 u96 96),Z1989,Z1989⟩,⟨(R u113 Z2953 113),(R Z7032 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3946 u106 106),(R Z7838 u118 118),(R u65 Z238 65)⟩,⟨Z1327,(R Z4884 u106 106),Z1327,Z1327⟩,⟨(R Z2212 u47 47),Z6028,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3109,(R (R Z7177 u18 18) u82 82),Z3109,Z3109⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4288 u86 86) u106 106),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1502,(R (R Z5296 u84 84) u106 106),Z1502,Z1502⟩,⟨(R u48 Z2465 48),Z6460,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u127 Z3251 127),(R (R Z7256 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z4482,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u100 Z1859 100),Z5509,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2673 u36 36),Z6818,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3524,(R Z7484 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R Z7753 u104 104),(R u1 Z42 1)⟩,⟨(R u88 Z1165 88),(R (R Z4777 u84 84) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u48 Z2044 48),Z5793,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2989,Z7056,Z2989,Z2989⟩⟩,⟨⟨(R u78 Z291 78),Z4018,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1370,(R (R Z5199 u84 84) u86 86),Z1370,Z1370⟩,⟨Z2245,Z6140,Z2245,Z2245⟩,⟨(R u63 Z3136 63),(R (R (R Z7195 u18 18) u82 82) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4334,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5334 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6580,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z7272 u18 18) u82 82) u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4524 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,Z5554,Z1896,Z1896⟩,⟨(R u113 Z2744 113),(R (R Z6904 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,Z7642,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,Z7783,(R u65 Z118 65)⟩,⟨Z1260,Z4817,Z1260,Z1260⟩,⟨(R Z2130 u106 106),(R Z5820 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,Z7123,Z3018,Z3018⟩⟩,⟨⟨Z349,(R Z4202 u84 84),Z349,Z349⟩,⟨Z1399,(R Z5235 u84 84),Z1399,Z1399⟩,⟨Z2326,(R (R Z6194 u18 18) u82 82),Z2326,Z2326⟩,⟨Z3186,(R (R Z7224 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u76 Z606 76),Z4372,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5362 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6668 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z941,Z4604,Z941,Z941⟩,⟨Z1927,Z5584,Z1927,Z1927⟩,⟨(R u63 Z2815 63),Z6972,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3637,(R Z7672 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3859,(R Z7815 u118 118),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1292,(R Z4856 u96 96),Z1292,Z1292⟩,⟨Z2148,(R Z5850 u106 106),Z2148,Z2148⟩,⟨Z3073,(R (R Z7156 u104 104) u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z415 1),(R Z4248 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1478,(R (R (R Z5261 u84 84) u96 96) u106 106),Z1478,Z1478⟩,⟨(R u48 Z2351 48),(R (R (R Z6228 u18 18) u82 82) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3224 u118 118),(R (R Z7240 u18 18) u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4428 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1787 u36 36),(R Z5394 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2622 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,Z7357,Z3392,Z3392⟩⟩,⟨⟨Z1023,Z4638,Z1023,Z1023⟩,⟨Z1943,(R Z5632 u106 106),Z1943,Z1943⟩,⟨Z2871,(R Z6999 u118 118),Z2871,Z2871⟩,⟨Z3680,Z7696,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,Z7708,(R u1 Z6 1)⟩,⟨Z1048,Z4648,Z1048,Z1048⟩,⟨Z1959,(R Z5655 u96 96),Z1959,Z1959⟩,⟨(R (R Z2906 u104 104) u118 118),Z7010,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u1 Z199 1),Z3868,(R Z7824 u104 104),(R u1 Z199 1)⟩,⟨Z1301,Z4870,Z1301,Z1301⟩,⟨Z2153,Z5922,Z2153,Z2153⟩,⟨Z3087,(R Z7161 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z437 65),(R Z4258 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1490,(R Z5277 u84 84),Z1490,Z1490⟩,⟨(R u48 Z2360 48),(R Z6268 u104 104),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3229 u118 118),(R (R Z7245 u18 18) u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4444 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u100 Z1798 100),(R (R Z5401 u86 86) u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2634 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,Z7387,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3732,Z7740,(R u65 Z28 65)⟩,⟨(R (R Z1098 u18 18) u24 24),Z4726,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2024 u104 104),(R Z5727 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R (R Z7042 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z268 u14 14),(R Z3986 u86 86),(R Z7846 u118 118),(R Z268 u14 14)⟩,⟨Z1337,Z4892,Z1337,Z1337⟩,⟨Z2225,Z6072,Z2225,Z2225⟩,⟨Z3115,(R (R Z7182 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4302 u86 86),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨Z1511,(R Z5310 u84 84),Z1511,Z1511⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6488 u118 118),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨(R u127 Z3256 127),(R (R Z7261 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4492,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5525 u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u100 Z2685 100),(R Z6827 u118 118),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3536,Z7574,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,Z7758,(R u65 Z66 65)⟩,⟨(R u88 Z1218 88),(R Z4785 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2083,(R Z5799 u106 106),Z2083,Z2083⟩,⟨Z2998,Z7070,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z315 15),Z4032,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1382,(R (R Z5206 u84 84) u86 86),Z1382,Z1382⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6168,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u127 Z3151 127),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4344 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1627 u24 24),(R Z5340 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2530 113),Z6612,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7277 u18 18) u82 82) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4536 u96 96),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1905,Z5563,Z1905,Z1905⟩,⟨Z2768,(R (R Z6909 u18 18) u82 82),Z2768,Z2768⟩,⟨Z3613,Z7649,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R Z7797 u104 104),(R u65 Z130 65)⟩,⟨Z1267,Z4825,Z1267,Z1267⟩,⟨Z2137,Z5827,Z2137,Z2137⟩,⟨(R u127 Z3045 127),Z7131,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4212 u84 84) u96 96),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1409,(R Z5241 u84 84),Z1409,Z1409⟩,⟨Z2338,(R (R (R Z6206 u18 18) u82 82) u104 104),Z2338,Z2338⟩,⟨Z3198,(R (R Z7229 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4390,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R Z1734 u36 36),(R (R Z5368 u86 86) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2549 49),Z6688,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3341,Z7295,Z3341,Z3341⟩⟩,⟨⟨(R Z965 u84 84),Z4617,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1932,Z5597,Z1932,Z1932⟩,⟨(R u127 Z2837 127),(R Z6980 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3645,(R Z7683 u118 118),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3697,(R (R Z7716 u104 104) u118 118),(R u1 Z12 1)⟩,⟨Z1065,(R Z4664 u106 106),Z1065,Z1065⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5673 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u49 Z2927 49),Z7015,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3878,(R Z7829 u104 104),(R u65 Z221 65)⟩,⟨Z1315,Z4875,Z1315,Z1315⟩,⟨Z2157,(R (R Z5964 u18 18) u82 82),Z2157,Z2157⟩,⟨Z3095,Z7167,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4270 u86 86) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1494,(R Z5284 u84 84),Z1494,Z1494⟩,⟨(R u78 Z2383 78),Z6332,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u63 Z3237 63),(R (R Z7249 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u78 Z714 78),Z4460,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u100 Z1846 100),(R Z5417 u86 86),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2652,(R (R Z6759 u18 18) u82 82),Z2652,Z2652⟩,⟨Z3465,Z7413,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7744,(R u65 Z32 65)⟩,⟨(R Z1153 u24 24),(R (R Z4768 u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,(R (R Z5733 u96 96) u106 106),Z2029,Z2029⟩,⟨Z2976,(R (R (R Z7046 u18 18) u82 82) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z273 u14 14),Z4000,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1341,Z4901,Z1341,Z1341⟩,⟨Z2236,(R Z6096 u118 118),Z2236,Z2236⟩,⟨Z3120,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z4310 u86 86),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u78 Z1532 78),(R Z5318 u86 86),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6544 u104 104),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨(R u127 Z3260 127),(R (R (R Z7265 u18 18) u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4506,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R (R Z5535 u96 96) u106 106),Z1871,Z1871⟩,⟨Z2700,(R (R Z6867 u104 104) u118 118),Z2700,Z2700⟩,⟨Z3542,(R Z7614 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z7763,Z88⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4791 u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2093,Z5805,Z2093,Z2093⟩,⟨Z3009,Z7112,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z334 79),Z4046,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1390,(R Z5222 u84 84),Z1390,Z1390⟩,⟨Z2300,(R (R Z6176 u18 18) u82 82),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4352,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1631 u24 24),(R Z5346 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),(R Z6632 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4550 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,(R Z5569 u106 106),Z1919,Z1919⟩,⟨Z2775,(R (R Z6913 u18 18) u82 82),Z2775,Z2775⟩,⟨Z3617,Z7663,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3842,(R (R Z7801 u104 104) u118 118),(R (R Z163 u12 12) u36 36)⟩,⟨Z1283,Z4837,Z1283,Z1283⟩,⟨Z2141,Z5837,Z2141,Z2141⟩,⟨(R u127 Z3056 127),Z7136,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z380,(R (R Z4228 u84 84) u106 106),Z380,Z380⟩,⟨(R u76 Z1430 76),(R Z5249 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2343,(R (R Z6214 u18 18) u82 82),Z2343,Z2343⟩,⟨Z3209,(R (R Z7233 u18 18) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),Z4404,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1750 100),(R (R Z5383 u86 86) u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6715,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3355,Z7333,Z3355,Z3355⟩⟩,⟨⟨Z978,(R Z4622 u106 106),Z978,Z978⟩,⟨Z1936,(R Z5606 u96 96),Z1936,Z1936⟩,⟨(R u127 Z2847 127),Z6988,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3661,(R Z7687 u118 118),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,Z7724,(R u65 Z20 65)⟩,⟨(R Z1072 u86 86),Z4684,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1977,(R Z5717 u96 96),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z7025 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,Z7833,(R u65 Z232 65)⟩,⟨Z1321,Z4880,Z1321,Z1321⟩,⟨Z2203,Z6012,Z2203,Z2203⟩,⟨Z3101,(R (R Z7173 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨Z455,(R Z4282 u86 86),Z455,Z455⟩,⟨Z1499,(R Z5291 u84 84),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6428,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7253 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),(R Z4472 u96 96),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u100 Z1853 100),(R Z5458 u96 96),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2670 u36 36),(R (R Z6763 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3506,(R Z7473 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R Z7749 u104 104),(R u1 Z37 1)⟩,⟨(R u88 Z1159 88),(R (R Z4773 u84 84) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 Z2038 48),(R Z5789 u106 106),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2981,(R (R Z7050 u18 18) u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u78 Z284 78),(R Z4008 u96 96),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1364,(R (R Z5195 u84 84) u86 86),Z1364,Z1364⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨Z3124,(R (R Z7192 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z524 15),Z4322,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5329 u86 86) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2515 49),Z6568,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R (R Z7269 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z751 79),(R Z4518 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1891,(R Z5541 u96 96),Z1891,Z1891⟩,⟨(R u113 Z2738 113),Z6889,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3561,Z7638,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R Z7776 u104 104),(R u65 Z115 65)⟩,⟨Z1236,(R Z4798 u86 86),Z1236,Z1236⟩,⟨Z2107,Z5816,Z2107,Z2107⟩,⟨(R Z3015 u106 106),Z7118,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4196 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1395,(R Z5229 u84 84),Z1395,Z1395⟩,⟨(R Z2317 u47 47),(R (R Z6188 u18 18) u82 82),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3166 127),(R (R Z7221 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4364,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5355 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6652 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R (R (R Z7285 u18 18) u82 82) u118 118),Z3320,Z3320⟩⟩,⟨⟨Z922,(R Z4594 u106 106),Z922,Z922⟩,⟨Z1924,Z5575,Z1924,Z1924⟩,⟨Z2779,Z6920,Z2779,Z2779⟩,⟨Z3632,(R Z7669 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3848,(R Z7810 u118 118),(R (R Z167 u12 12) u36 36)⟩,⟨Z1288,(R Z4850 u96 96),Z1288,Z1288⟩,⟨Z2145,(R Z5842 u106 106),Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R Z7152 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4236 u84 84),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1452,(R Z5257 u84 84),Z1452,Z1452⟩,⟨Z2348,(R (R Z6222 u18 18) u82 82),Z2348,Z2348⟩,⟨Z3216,(R (R Z7237 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4422,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1782,(R Z5388 u86 86),Z1782,Z1782⟩,⟨(R u49 Z2609 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3375,Z7343,Z3375,Z3375⟩⟩,⟨⟨(R (R Z991 u18 18) u24 24),Z4630,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1940,Z5626,Z1940,Z1940⟩,⟨Z2855,Z6995,Z2855,Z2855⟩,⟨Z3670,Z7692,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,Z7733,(R u65 Z24 65)⟩,⟨Z1085,Z4700,Z1085,Z1085⟩,⟨(R Z1998 u47 47),(R Z5722 u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u113 Z2955 113),(R (R Z7037 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3950,Z7839,(R u65 Z239 65)⟩,⟨Z1330,(R Z4886 u106 106),Z1330,Z1330⟩,⟨(R Z2214 u47 47),(R (R Z6034 u18 18) u82 82),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3110,(R (R Z7178 u18 18) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4290 u86 86),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1504,(R (R Z5297 u84 84) u106 106),Z1504,Z1504⟩,⟨(R u48 Z2467 48),Z6464,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u127 Z3252 127),(R (R Z7257 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z4484,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u100 Z1860 100),(R Z5510 u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2678,Z6819,Z2678,Z2678⟩,⟨Z3525,Z7485,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,Z7754,(R u1 Z44 1)⟩,⟨Z1167,(R Z4779 u84 84),Z1167,Z1167⟩,⟨(R u48 Z2045 48),Z5794,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2990,Z7058,Z2990,Z2990⟩⟩,⟨⟨(R Z296 u86 86),Z4020,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1371,(R (R Z5200 u84 84) u86 86),Z1371,Z1371⟩,⟨(R u48 Z2248 48),(R Z6144 u104 104),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3137 63),(R (R Z7196 u18 18) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4336,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5335 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6584,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7273 u18 18) u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4526 u96 96) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,Z5556,Z1897,Z1897⟩,⟨(R u113 Z2745 113),(R (R Z6905 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3577,Z7644,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,Z7786,(R u65 Z126 65)⟩,⟨Z1261,Z4818,Z1261,Z1261⟩,⟨(R Z2131 u106 106),(R Z5821 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3023 63),Z7127,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,(R Z4204 u84 84),Z353,Z353⟩,⟨Z1401,(R (R Z5236 u84 84) u96 96),Z1401,Z1401⟩,⟨Z2327,(R (R Z6196 u18 18) u82 82),Z2327,Z2327⟩,⟨Z3194,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z607 76),Z4374,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5364 u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z6670,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R (R Z7289 u18 18) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z960,Z4610,Z960,Z960⟩,⟨Z1928,Z5585,Z1928,Z1928⟩,⟨(R u63 Z2820 63),Z6974,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3639,Z7674,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3860,Z7816,(R u76 Z178 76)⟩,⟨Z1294,(R Z4857 u96 96),Z1294,Z1294⟩,⟨Z2149,(R Z5851 u106 106),Z2149,Z2149⟩,⟨Z3080,(R Z7157 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z421 1),(R Z4250 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1479,(R (R Z5262 u84 84) u96 96),Z1479,Z1479⟩,⟨Z2353,(R (R Z6230 u18 18) u82 82),Z2353,Z2353⟩,⟨(R Z3225 u118 118),(R (R (R Z7241 u18 18) u82 82) u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4434,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1788 u36 36),(R Z5395 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2623 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3395,Z7361,Z3395,Z3395⟩⟩,⟨⟨Z1025,Z4640,Z1025,Z1025⟩,⟨Z1944,(R Z5633 u106 106),Z1944,Z1944⟩,⟨(R Z2883 u24 24),Z7000,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3682,Z7697,Z3682,Z3682⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35039 ok35039)
