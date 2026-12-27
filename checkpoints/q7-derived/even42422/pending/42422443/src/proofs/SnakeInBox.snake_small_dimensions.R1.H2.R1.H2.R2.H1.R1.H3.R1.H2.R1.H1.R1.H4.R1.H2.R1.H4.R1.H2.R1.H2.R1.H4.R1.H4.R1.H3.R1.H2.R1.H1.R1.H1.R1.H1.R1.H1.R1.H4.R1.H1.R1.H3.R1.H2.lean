import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s33139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 57349) (lf 57349)) (node (lf 12282306727) (lf 94569274638376) (lf 12282306727) (lf 12282306727)) (node (lf 6241787973) (lf 14966931530) (lf 6241787973) (lf 6241787973)) (node (lf 9224444023324234301610) (lf 1098999263142838308) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 16040419471) (lf 94565516820524) (lf 16040419471) (lf 16040419471)) (node (lf 8929206032956583854226) (lf 801717706465624076) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982748884) (lf 8707691962986127622194) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1220629) (lf 13087146062) (lf 1220629) (lf 1220629)) (node (lf 828762948696850582) (lf 15033172046) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241869909) (lf 6936777493816350752788) (lf 6241869909) (lf 6241869909)) (node (lf 139104664527069) (lf 115461069619256) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 103914386186381) (lf 1116978477548142616) (lf 103914386186381) (lf 103914386186381)) (node (lf 614467) (lf 1062926485121916940) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 882798990016725028) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 7674755370644922777670) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 119858042454056) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 14967079004) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 107763280150566) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3020136461) (lf 1116999919636250640) (lf 3020136461) (lf 3020136461)) (node (lf 92487031301390908245950482) (lf 14362001460) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330785941) (lf 7674728317161321299980) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259515448) (lf 9002902918560800620594) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237015) (lf 6715371526736136437776) (lf 1237015) (lf 1237015)) (node (lf 136901614297257) (lf 136354072559706) (lf 136901614297257) (lf 136901614297257)) (node (lf 105181121531399715726983196) (lf 8117396136133673811988) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 974943) (lf 9002893916859104002108) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939724) (lf 14362001432) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 114355585286180) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 846777889042399268) (lf 7852597349) (lf 7852597349)) (node (lf 3309863) (lf 9003074066341757288518) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 13221666949) (lf 13221666949)) (node (lf 15772115115) (lf 819749693805723692) (lf 15772115115) (lf 15772115115)) (node (lf 7583965201) (lf 666609717644263436) (lf 7583965201) (lf 7583965201)) (node (lf 8255332435) (lf 1062940778773151782) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956875) (lf 1335348) (lf 9731956875) (lf 9731956875)) (node (lf 33538661834773) (lf 1008926169741606964) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248672278) (lf 8117504218126684389388) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 9003074055346641010738) (lf 16980599027) (lf 16980599027))) (node (node (lf 1261038684137005078) (lf 1134986279256490000) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 138001260109995) (lf 1135024762163740750) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232471708) (lf 9002893894868871446548) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658034785) (lf 12617318460) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 756690506821730332) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 11946156082) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1062952873400696868) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 13959495760) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11342585989) (lf 3252619) (lf 11342585989) (lf 11342585989)) (node (lf 7315365933) (lf 117659287601196) (lf 7315365933) (lf 7315365933)) (node (lf 102158438002440724053245970) (lf 7231871351402665394188) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305913909) (lf 111062083518506) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 936836693155233932) (lf 14362894422) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 93091568007182266614972436) (lf 116560715481146) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510733439179) (lf 882786895388770324) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 8707746009480191049784) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 1134986279256702992) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 9298167939321234718810) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890896033) (lf 9002956945263654748180) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440913) (lf 8117504248913009967172) (lf 3440913) (lf 3440913))) (node (node (lf 123156108116112) (lf 116558702215196) (lf 123156108116112) (lf 123156108116112)) (node (lf 6107521035) (lf 936856481008582724) (lf 6107521035) (lf 6107521035)) (node (lf 108807751456828358694338600) (lf 13556596772) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260743) (lf 134155183489116) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 90119) (lf 3342673) (lf 90119) (lf 90119)) (node (lf 127005875314855) (lf 774711502401011752) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241787917) (lf 1062972121162809418) (lf 6241787917) (lf 6241787917)) (node (lf 7315742765) (lf 7231925408891845099558) (lf 7315742765) (lf 7315742765))) (node (node (lf 11476787339) (lf 107212047810576) (lf 11476787339) (lf 11476787339)) (node (lf 15973302414) (lf 8265105209906579554348) (lf 15973302414) (lf 15973302414)) (node (lf 64327672045651) (lf 7674674273965792755724) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130803) (lf 7674692309255023198258) (lf 16712130803) (lf 16712130803))) (node (node (lf 46732801155093) (lf 702640708586242064) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107986125593821334) (lf 117661971955796) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241869853) (lf 7674647256766074994708) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131228) (lf 12348883000) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 103914654638229) (lf 94561490010136) (lf 103914654638229) (lf 103914654638229)) (node (lf 1663171) (lf 882786897200971796) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 93465468026916) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 8707773038774536716358) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 12349415590) (lf 138549740404776) (lf 12349415590) (lf 12349415590)) (node (lf 5436465169) (lf 15839518828) (lf 5436465169) (lf 5436465169)) (node (lf 1958123) (lf 8707755006783841157158) (lf 1958123) (lf 1958123))) (node (node (lf 86321394720901) (lf 13087506460) (lf 86321394720901) (lf 86321394720901)) (node (lf 133602945163411) (lf 16643981364) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206597) (lf 8707745985290935238668) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303956283577) (lf 8117504239017405317170) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838675991) (lf 94567664025616) (lf 5838675991) (lf 5838675991)) (node (lf 136351858475176) (lf 16643981424) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766869) (lf 7231970434992514236436) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105583) (lf 9002902924058358759484) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 16643981336) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 120952655151140) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 936849882931986468) (lf 7315693637) (lf 7315693637)) (node (lf 3178801) (lf 8707800062571324244042) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1171591) (lf 3342697) (lf 1171591) (lf 1171591)) (node (lf 3020251173) (lf 954857684640104492) (lf 3020251173) (lf 3020251173)) (node (lf 62128917192721) (lf 801717702841630732) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846332147) (lf 103365502009386) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171591) (lf 13087719478) (lf 1171591) (lf 1171591)) (node (lf 64324987412501) (lf 138546787516468) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 120955675049996) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 103366441533496) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378251) (lf 116557896908816) (lf 1946378251) (lf 1946378251)) (node (lf 1126003273486450842) (lf 136347495825486) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 778327) (lf 8707754996888236507156) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 9003002003250161090620) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826959) (lf 8264916049926136627228) (lf 1826959) (lf 1826959)) (node (lf 57729796874309) (lf 14966784056) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 945863679390810148) (lf 16577781927) (lf 16577781927)) (node (lf 3522875) (lf 8707854109065387671632) (lf 3522875) (lf 3522875)))) (node (node (node (lf 92368641507460) (lf 3506553) (lf 92368641507460) (lf 92368641507460)) (node (lf 59926403915789) (lf 136350985551916) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605092925651) (lf 8707610877302113878028) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028083) (lf 936842187961401386) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422773267) (lf 917539) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407855654) (lf 138550948364346) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003407855819) (lf 945837291111481364) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 891813888269008952) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 9298113855443775946768) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021037) (lf 1135030259722092640) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564941984) (lf 134150351650836) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293461) (lf 8117513256112264724548) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 10469900316) (lf 417827) (lf 417827)) (node (lf 128656485138570) (lf 990899676537126980) (lf 128656485138570) (lf 128656485138570)) (node (lf 7315742795) (lf 13959299108) (lf 7315742795) (lf 7315742795)) (node (lf 3424585) (lf 1062970465587101788) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204357) (lf 3342675) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 900812289283096616) (lf 1384489) (lf 1384489)) (node (lf 7315431437) (lf 990906273606893648) (lf 7315431437) (lf 7315431437)) (node (lf 8389500973) (lf 101166210285606) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624500363) (lf 9664225296) (lf 13624500363) (lf 13624500363)) (node (lf 7583670313) (lf 1116987273641852972) (lf 7583670313) (lf 7583670313)) (node (lf 64327135158293) (lf 9002839847275296391180) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 9002857882564526833714) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 954842291477086224) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279136309) (lf 136353669906516) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555767837) (lf 8707664924895688933396) (lf 53332555767837) (lf 53332555767837)) (node (lf 9335178535360133824700) (lf 9003002001051137835064) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719763613) (lf 1135001672419213336) (lf 121508719763613) (lf 121508719763613)) (node (lf 97926681115941660810297348) (lf 945837291984273428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 882803388063301668) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 115462009143366) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 92366493564968) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192783) (lf 666609713080860684) (lf 62128917192783) (lf 62128917192783)) (node (lf 8657969261) (lf 8707773021182350671910) (lf 8657969261) (lf 8657969261))) (node (node (lf 6346382602072256233604) (lf 11275624488) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1089971177395601554) (lf 119852807864372) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269653364932) (lf 8707754992490189996044) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905708437688) (lf 115460666966066) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12282159239) (lf 774698308261478416) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 109958679609416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890928797) (lf 9002857866071852417044) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056415) (lf 9002920938456868274236) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 123151745400856) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 11140849702) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 1062950674377408548) (lf 6778560549) (lf 6778560549)) (node (lf 3391797) (lf 129755928952906) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 94565516607532) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027391120) (lf 891789696731217932) (lf 14027391120) (lf 14027391120)) (node (lf 16577880243) (lf 107763548586026) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389081661512728588) (lf 12483584058) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 31339638464533) (lf 117659958689846) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 990868890815528972) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 9002857885863061717048) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 9664593936) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504365) (lf 1008922872280514644) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 9002920916466635718676) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 8707755023276515573828) (lf 3195139) (lf 3195139))) (node (node (lf 2214830097) (lf 954848888547082268) (lf 2214830097) (lf 2214830097)) (node (lf 13490512069) (lf 936852082962071612) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243913) (lf 1062957271447273508) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178821) (lf 9003074071839315427408) (lf 3178821) (lf 3178821)))) (node (node (node (lf 109962438246534) (lf 3391869) (lf 109962438246534) (lf 109962438246534)) (node (lf 130304812884109) (lf 7896107278036934131756) (lf 130304812884109) (lf 130304812884109)) (node (lf 133604958691475) (lf 7674611223571009454092) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028053) (lf 1062942977796407338) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12013707411) (lf 16644333688) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 119860189937736) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 1062930883167944724) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180221) (lf 909828286778523704) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127537679366701088780) (lf 9150593946049359642640) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138551150198956) (lf 765688908842614796) (lf 138551150198956) (lf 138551150198956)) (node (lf 876645) (lf 1098959680724336660) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 129755526299716) (lf 3424537) (lf 3424537))) (node (node (lf 29140078370853) (lf 900805694897848348) (lf 29140078370853) (lf 29140078370853)) (node (lf 7315529803) (lf 13288333382) (lf 7315529803) (lf 7315529803)) (node (lf 16846266603) (lf 1098992666072973348) (lf 16846266603) (lf 16846266603)) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 109962437656616) (lf 3825541159) (lf 3825541159)) (node (lf 44535523139655) (lf 990907373118521426) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554371817700) (lf 846767996390572070) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 24740152582149) (lf 954852740864573456) (lf 24740152582149) (lf 24740152582149)) (node (lf 1369155862324903952) (lf 900822184887795764) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 64327135043605) (lf 8117414146134136815628) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 8707746006181656166450) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747794) (lf 7822122127965194256400) (lf 116558702747794) (lf 116558702747794)) (node (lf 31339638497305) (lf 136353804124246) (lf 31339638497305) (lf 31339638497305)) (node (lf 8389369941) (lf 7453313349478921994260) (lf 8389369941) (lf 8389369941)) (node (lf 1056863) (lf 7674728343549600366652) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730829) (lf 100063074762776) (lf 121508719730829) (lf 121508719730829)) (node (lf 954873085387358340) (lf 1062930883168428052) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1990819) (lf 990889780730806308) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 129755660517446) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1220741) (lf 3490145) (lf 1220741) (lf 1220741)) (node (lf 102815948431499) (lf 981877085260431400) (lf 102815948431499) (lf 102815948431499)) (node (lf 7583965257) (lf 7231790286609372577804) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991999184976) (lf 115459861659686) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 774704907278172292) (lf 11543273516) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339638579237) (lf 981901273039798324) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 8117477196528920117260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615707) (lf 134152364916786) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759301653) (lf 954842291477315600) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001394393267) (lf 1008922871206674510) (lf 138001394393267) (lf 138001394393267)) (node (lf 1008927827197329564) (lf 107762072190996) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067577) (lf 8707800054874742849596) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 1008926169741606936) (lf 1319067) (lf 1319067)) (node (lf 963880284776317062) (lf 1004413778987139114) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 134156258156740) (lf 936852081955274788) (lf 134156258156740) (lf 134156258156740)) (node (lf 3408183) (lf 9003074068540780544074) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (node (lf 4094009381) (lf 102266124582956) (lf 4094009381) (lf 4094009381)) (node (lf 1728595) (lf 990868890009763852) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 108863060230186) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715085) (lf 13423370312) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299813) (lf 138550679928886) (lf 64325524299813) (lf 64325524299813)) (node (lf 67626072629275) (lf 9003074034455920082956) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329366077) (lf 7748515317645549535288) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 900799097828081680) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 1008923971792142422) (lf 68723570860077) (lf 68723570860077)) (node (lf 12987084341976450695200) (lf 8707800032884510294036) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 909834883848290372) (lf 3318163) (lf 3318163))) (node (node (lf 6509830161) (lf 100066027552796) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 990895278490615868) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1062958370958917668) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342661) (lf 8707854110164899299410) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 1062952877763674252) (lf 9150485875051465343020) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605361344659) (lf 9002776796880513089548) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863588) (lf 7674674294856513683506) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013756563) (lf 116559171977294) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 138551887888456) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555817045) (lf 8707610881700160389140) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719037) (lf 8117504242315940200504) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736230924) (lf 774704900767711256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 909804096918732812) (lf 516151) (lf 516151)) (node (lf 942187) (lf 11140382756) (lf 942187) (lf 942187)) (node (lf 3375389) (lf 9003002007648207601732) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414894044026257412) (lf 9150539909450900865052) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5033730061) (lf 936859779543466058) (lf 5033730061) (lf 5033730061)) (node (lf 16040943787) (lf 852004) (lf 16040943787) (lf 16040943787)) (lf 3359055))))) (node (node (node (node (node (lf 90117) (lf 3211601) (lf 90117) (lf 90117)) (node (lf 11342766215) (lf 7379472340983537303592) (lf 11342766215) (lf 11342766215)) (node (lf 7315529797) (lf 990902975072010314) (lf 7315529797) (lf 7315529797)) (node (lf 1941613) (lf 129749620686884) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 16040386703) (lf 1135001672419491884) (lf 16040386703) (lf 16040386703)) (node (lf 8929206034056095482002) (lf 8707664920497642422284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 9002839868166017318962) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004497941) (lf 117658683834454) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986675685277862) (lf 917582) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725718605909) (lf 7231925398996240449556) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 8117513249515194957880) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506572230797) (lf 11274616856) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 81370236092436) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 936842186350477348) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 7748542346939895201862) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 123156577386536) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436465225) (lf 852063) (lf 5436465225) (lf 5436465225)) (node (lf 138554371768492) (lf 8707745999584586399782) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 86321394720907) (lf 1335320) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031319405306755432466) (lf 14630469684) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470319301) (lf 107761535320076) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259417144) (lf 111062620389426) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677910035) (lf 92368640737296) (lf 1677910035) (lf 1677910035)) (node (lf 12416630952) (lf 15033303136) (lf 12416630952) (lf 12416630952)) (node (lf 123709890978005) (lf 828743702276407316) (lf 123709890978005) (lf 123709890978005)) (node (lf 115457138689183988937637950) (lf 108864268189756) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414155484147122316) (lf 14630469656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 47834058006599) (lf 115455096930340) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 882806686598234148) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 114362765934666) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 837764092583641132) (lf 15771984011) (lf 15771984011)) (node (lf 62128917192777) (lf 8707529812508821061644) (lf 62128917192777) (lf 62128917192777)) (node (lf 8255332403) (lf 7674674290458467172394) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956871) (lf 1597492) (lf 9731956871) (lf 9731956871)) (node (lf 64325524299827) (lf 1135026961187029044) (lf 64325524299827) (lf 64325524299827)) (node (lf 12618104422856248573974) (lf 936825695286984716) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 7231970454783723536440) (lf 16980599019) (lf 16980599019))) (node (node (lf 1261038684137005076) (lf 100065222246416) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 138001260044443) (lf 1008926169741606990) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 7453376399873705295892) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 129754989428796) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 774704901304713244) (lf 1269903) (lf 1269903)) (node (lf 44535120453701) (lf 14966734898) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 1098981670956531748) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 129756331606096) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13490069637) (lf 3375481) (lf 13490069637) (lf 13490069637)) (node (lf 7315234829) (lf 119858310889516) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020455122562727954) (lf 7674593209172499939340) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727329169461) (lf 8117477213021594533930) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 14631329882) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593222676) (lf 123157785346106) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510733439131) (lf 891794094777729044) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672121417788) (lf 9002893914660080746552) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8043618171440365453450) (lf 8043735258429244735504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 1117012562409291866) (lf 68723570745373) (lf 68723570745373)) (node (lf 141302345474209) (lf 120956211920916) (lf 141302345474209) (lf 141302345474209)) (node (lf 3457297) (lf 936856481612562500) (lf 3457297) (lf 3457297))) (node (node (lf 303139) (lf 117658213859356) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 1004418178778546244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205487591464) (lf 990902974870536228) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3293511) (lf 15838576744) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162451) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 9150359772062875484200) (lf 12282290311) (lf 12282290311)) (node (lf 7315529741) (lf 945870277333106768) (lf 7315529741) (lf 7315529741)) (node (lf 8389533805) (lf 7305712385186817523750) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 878301992559493136) (lf 13624270987) (lf 13624270987)) (node (lf 15973269646) (lf 8265123224305089069100) (lf 15973269646) (lf 15973269646)) (node (lf 51132995624981) (lf 101164465455116) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130791) (lf 103366038880306) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 756683904919994384) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 119860995244116) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 97866467393556) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 129754720993336) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506840682645) (lf 11543085080) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 891794096455729172) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1062942977795899428) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 114362497499206) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 900812289685913640) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 16375513183) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958119) (lf 7674755353052736733222) (lf 1958119) (lf 1958119))) (node (node (lf 95117487743109) (lf 89620667285532) (lf 95117487743109) (lf 95117487743109)) (node (lf 133603213598867) (lf 16912449588) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330671253) (lf 9002893890470824935436) (lf 121510330671253) (lf 121510330671253)) (node (lf 140754200477940) (lf 936846586007912498) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5838921751) (lf 7379472327789397770256) (lf 5838921751) (lf 5838921751)) (node (lf 16644513960) (lf 16912449648) (lf 16644513960) (lf 16644513960)) (node (lf 121510733455517) (lf 7674692292762348781588) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105567) (lf 111063291478076) (lf 2105567) (lf 2105567))) (node (node (lf 270351) (lf 16912449560) (lf 270351) (lf 270351)) (node (lf 56630687883271) (lf 122610311200804) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315693605) (lf 12348489764) (lf 7315693605) (lf 7315693605)) (node (lf 3211569) (lf 8117513259410799607882) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3195245) (lf 1237127) (lf 1237127)) (node (lf 3020251149) (lf 963864884029063212) (lf 3020251149) (lf 3020251149)) (node (lf 101553901350691461298454544) (lf 828739301008506892) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16443662547) (lf 8117414162626811232298) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 100066497511478) (lf 1187857) (lf 1187857)) (node (lf 33538930286629) (lf 109963377180726) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108007568553951430) (lf 9396092940) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 8117414170323392626744) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 117657408552976) (lf 3959660571) (lf 3959660571)) (node (lf 1126003273486385306) (lf 138546787516494) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 778319) (lf 9002902902068126203924) (lf 778319) (lf 778319)) (node (lf 141304157634784) (lf 1062952873401057340) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 999887088542466190) (lf 819740897712701468) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1477237857751474246) (lf 1004410481660166204) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 15503777959) (lf 13153894436) (lf 15503777959) (lf 15503777959)) (node (lf 3277117) (lf 9003002014245277368400) (lf 3277117) (lf 3277117)))) (node (node (node (lf 109960827551876) (lf 3187075) (lf 109960827551876) (lf 109960827551876)) (node (lf 103915460059277) (lf 138550008840236) (lf 103915460059277) (lf 103915460059277)) (node (lf 118211795902611) (lf 6789167508031340363788) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320661) (lf 8707800044979138199594) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5570453523) (lf 1335408) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 13422411848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120410684874907) (lf 9932406804) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 7674755362948341383224) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569877) (lf 8265123208911926280208) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021021) (lf 1826879) (lf 139100906021021) (lf 139100906021021)) (node (lf 9445746397716005126304) (lf 8707854076080038838292) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326229) (lf 9002956971651933814852) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 136349911810076) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 1062957271447494724) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742763) (lf 990906273405468708) (lf 7315742763) (lf 7315742763)) (node (lf 3490121) (lf 9003074078436385194076) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 92366493351976) (lf 2751782949) (lf 2751782949)) (node (lf 7315628045) (lf 114356189388880) (lf 7315628045) (lf 7315628045)) (node (lf 110016824881924623630630956) (lf 828753597881057318) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7453250302387237781643) (lf 13087408144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583670289) (lf 12214255668) (lf 7583670289) (lf 7583670289)) (node (lf 64327672045637) (lf 7231970430594467725324) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 7674728338052042227762) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670533) (lf 702640710196887568) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772715033) (lf 138552693194836) (lf 31339772715033) (lf 31339772715033)) (node (lf 8389402717) (lf 9002812830075578630164) (lf 8389402717) (lf 8389402717)) (node (lf 9445872510601273245884) (lf 1062950674377801784) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386137229) (lf 426008) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377215173) (lf 9932890132) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 891810587452260388) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 8707809067571555745862) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 12550774955) (lf 1116985074618318888) (lf 12550774955) (lf 12550774955)) (node (lf 53331750412305) (lf 6272559594774731063308) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584194641) (lf 114360350015526) (lf 7584194641) (lf 7584194641))) (node (node (lf 702640716170477700) (lf 13087604776) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089973376418857106) (lf 123151745400884) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 990909030104334484) (lf 7674755338759085572108) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140754200477880) (lf 945853785262669874) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14429642887) (lf 9150359758868735950864) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 8265123239698251857992) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218653) (lf 7453367392674450538516) (lf 139103322218653) (lf 139103322218653)) (node (lf 2023663) (lf 114361826410556) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 7516831768) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 14966636582) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 1098979471933243428) (lf 16443613413) (lf 16443613413)) (node (lf 3424565) (lf 134153975529546) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 1135001672419278892) (lf 59926403964965) (lf 59926403964965)) (node (lf 15034097808) (lf 909804095509135372) (lf 15034097808) (lf 15034097808)) (node (lf 16846315731) (lf 882798992432857130) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956877) (lf 13087752250) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864357) (lf 123157516910646) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 8707854071681992327180) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 7305793459875714990136) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 136349106503696) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 9298167936022699835476) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 114359142055956) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 7674755369545411149892) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 981870486713958428) (lf 6509830173) (lf 6509830173)) (node (lf 14027399367) (lf 945859282216828988) (lf 14027399367) (lf 14027399367)) (node (lf 66527500755017) (lf 1098986069003108388) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195205) (lf 120960372670546) (lf 3195205) (lf 3195205)))) (node (node (node (lf 109962438246532) (lf 3416479) (lf 109962438246532) (lf 109962438246532)) (node (lf 103365704237196) (lf 8043681230626878980140) (lf 103365704237196) (lf 103365704237196)) (node (lf 133605361377491) (lf 8117333081340843999244) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205973) (lf 9003074050948594499626) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14161191059) (lf 16644595832) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669491) (lf 123158724870216) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029609626) (lf 1098959680723779604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067049149) (lf 8707773031077955321912) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736280084) (lf 9298167898639304491024) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150198940) (lf 846753702135431180) (lf 138551150198940) (lf 138551150198940)) (node (lf 942181) (lf 9003074038853966594068) (lf 942181) (lf 942181)) (node (lf 3473689) (lf 134153572876356) (lf 3473689) (lf 3473689))) (node (node (lf 88255274414894044227608610) (lf 1008892084881047580) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5436432397) (lf 14966898758) (lf 5436432397) (lf 5436432397)) (node (lf 15906726091) (lf 14093533220) (lf 15906726091) (lf 15906726091)) (lf 3260747)))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 11274928168) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465414) (lf 1004423677276291154) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930598572) (lf 8707709970787567370278) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 24740957921293) (lf 1008895936393117712) (lf 24740957921293) (lf 24740957921293)) (node (lf 167133283942416) (lf 13422362676) (lf 167133283942416) (lf 167133283942416)) (node (lf 12544308438262509764628) (lf 8707709956493916209164) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9150697582724241866934) (lf 9002893911361545863218) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 116558232961156) (lf 8264843985735028801552) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279119913) (lf 138552827412566) (lf 66524279119913) (lf 66524279119913)) (node (lf 6241820701) (lf 7674674278363839266836) (lf 6241820701) (lf 6241820701)) (node (lf 1007735) (lf 107764756545596) (lf 1007735) (lf 1007735))) (node (node (lf 6936696433977169445004) (lf 13422362648) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026930679425286276) (lf 122608700391460) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8929278100447367282850) (lf 97863514603556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 134153707094086) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 129205167038635) (lf 1008898683024703528) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436416017) (lf 7453151215494289850380) (lf 5436416017) (lf 5436416017)) (node (lf 1990771) (lf 11140923430) (lf 1990771) (lf 1990771))) (node (node (lf 774704907479523460) (lf 13087637548) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 31339638579221) (lf 1008922871206674484) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098999269653250196) (lf 909804097522712588) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615675) (lf 9003001997752602951730) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261025489527685140) (lf 981863889644191760) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 103916399583387) (lf 116555749425230) (lf 103916399583387) (lf 103916399583387)) (node (lf 9298167940976811344028) (lf 8117450179329202356244) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067569) (lf 9002947960054632546364) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 136347495825432) (lf 1319063) (lf 1319063)) (node (lf 1035937878814244998) (lf 936842187357421610) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 12616957988) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 115462680232016) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11342585991) (lf 3178869) (lf 11342585991) (lf 11342585991)) (node (lf 3020201997) (lf 109962706092076) (lf 3020201997) (lf 3020201997)) (node (lf 50033618231379) (lf 76972793561100) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 8707755008982864412714) (lf 2007157) (lf 2007157))) (node (node (lf 14026940557) (lf 1335374) (lf 14026940557) (lf 14026940557)) (node (lf 64325524299797) (lf 8265123229802647207990) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357961290) (lf 801722100888141844) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329235005) (lf 107764488110136) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111123) (lf 954842291477528592) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 9298167937122211463254) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095471648) (lf 9002947938064399990804) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 8707773037675025088580) (lf 3326211) (lf 3326211))) (node (node (lf 10805813393) (lf 102265050841116) (lf 10805813393) (lf 10805813393)) (node (lf 6107553867) (lf 1004411581708681284) (lf 6107553867) (lf 6107553867)) (node (lf 62129453998121) (lf 1098987168514752548) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162439) (lf 9003002015344788996178) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 129754989961356) (lf 954857684640317484) (lf 129754989961356) (lf 129754989961356)) (node (lf 8929206034056162730178) (lf 6936777489418304241676) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982863572) (lf 101167015591986) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161240211) (lf 117658683621454) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 14227767374) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 7453250299084138692628) (lf 6510321755) (lf 6510321755)) (node (lf 141304224653533) (lf 936849884542795832) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86322065875085) (lf 10469212184) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 945832893937762316) (lf 1597507) (lf 1597507)) (node (lf 942115) (lf 91266444738596) (lf 942115) (lf 942115)) (node (lf 3391773) (lf 1062957271447568452) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 9298140883638609985564) (lf 1368103) (lf 1368103)) (node (lf 7315628107) (lf 945866978798223434) (lf 7315628107) (lf 7315628107)) (node (lf 16846250187) (lf 15838576676) (lf 16846250187) (lf 16846250187)) (lf 3408207))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 774711500119310376) (lf 15503532199) (lf 15503532199)) (node (lf 5436383245) (lf 1004423676739420234) (lf 5436383245) (lf 5436383245)) (node (lf 7584194667) (lf 134148204068900) (lf 7584194667) (lf 7584194667))) (node (node (lf 11476770955) (lf 1597475) (lf 11476770955) (lf 11476770955)) (node (lf 11409866894) (lf 8265096202707324796972) (lf 11409866894) (lf 11409866894)) (node (lf 1744981) (lf 7231952416195958210572) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 7231970451485188653106) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 123156241973344) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675685277846) (lf 16643981390) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 51133398294557) (lf 7305712375291212873748) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 9002956965054864048184) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121508719730843) (lf 900812289282998296) (lf 121508719730843) (lf 121508719730843)) (node (lf 1614019) (lf 747678908379611156) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 11408850980) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 111063962566726) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 11275206696) (lf 7046897705) (lf 7046897705)) (node (lf 6510223439) (lf 1826920) (lf 6510223439) (lf 6510223439)) (node (lf 1957999) (lf 7453376409769309945894) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 1597464) (lf 95117487743115) (lf 95117487743115)) (node (lf 102816619585683) (lf 15033172020) (lf 102816619585683) (lf 102816619585683)) (node (lf 117112149942421) (lf 8117450174931155845132) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710125199416) (lf 8707773027779420438578) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1677910023) (lf 756683909751963664) (lf 1677910023) (lf 1677910023)) (node (lf 16644513974) (lf 136354475212896) (lf 16644513974) (lf 16644513974)) (node (lf 139103322218715) (lf 8707691946493453205524) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 8117459208518689669180) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 15033171992) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630151028807) (lf 778276) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047258149) (lf 891813885987192868) (lf 7047258149) (lf 7047258149)) (node (lf 3195179) (lf 8117504252211544850506) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 8633913990596238000266) (lf 11543150636) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750363153) (lf 9002677717688710758412) (lf 53331750363153) (lf 53331750363153)) (node (lf 7718199347) (lf 101166478721066) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187983) (lf 13087146036) (lf 1187983) (lf 1187983)) (node (lf 29140480991253) (lf 123152819290164) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164807) (lf 8707800028486463782924) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 7453331383668640809016) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 109960827043856) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 123152819290190) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 794719) (lf 7674737328758622568468) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 134153036005436) (lf 17249050873) (lf 17249050873))) (node (node (lf 1826971) (lf 94568469331996) (lf 1826971) (lf 1826971)) (node (lf 57729259987013) (lf 1004413779926663224) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 909834881834975268) (lf 16040911015) (lf 16040911015)) (node (lf 3440955) (lf 134154378182736) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13490266245) (lf 3424633) (lf 13490266245) (lf 13490266245)) (node (lf 33538124849165) (lf 123156845821996) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222074355730) (lf 91268860657676) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434528969722038816768052) (lf 114360618450986) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3422724115) (lf 15033720928) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 12483166266) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 909808493555646484) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852565098911132447113276) (lf 7674737348549831868472) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1286173) (lf 8265096187314162008080) (lf 1286173) (lf 1286173)) (node (lf 11658900734476825231388) (lf 1135026961187209306) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1153045214564942032) (lf 9932963860) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490065) (lf 8707800059272789360708) (lf 3490065) (lf 3490065))) (node (node (lf 319523) (lf 119857237147676) (lf 319523) (lf 319523)) (node (lf 128657491845314) (lf 13154115652) (lf 128657491845314) (lf 128657491845314)) (node (lf 108807751488355205353373736) (lf 1062960569982205988) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342663) (lf 16375513192) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3195219) (lf 1106053) (lf 1106053)) (node (lf 15503646887) (lf 819747494782468136) (lf 15503646887) (lf 15503646887)) (node (lf 7315628101) (lf 13959422032) (lf 7315628101) (lf 7315628101)) (node (lf 68727060930605) (lf 7674647266661679644710) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476885643) (lf 9663963152) (lf 11476885643) (lf 11476885643)) (node (lf 130853293572238) (lf 9298140892434703007788) (lf 130853293572238) (lf 130853293572238)) (node (lf 64327135158341) (lf 8117396131735627300876) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130775) (lf 8117414167024857743410) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840614172431630340) (lf 79168327057424) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813353) (lf 123159530176596) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321749) (lf 8117369114535909539860) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345000124) (lf 134152767569976) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638221) (lf 954857684640038936) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 909808494965243924) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 828760191729549348) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 936857581124190278) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483134469) (lf 3293533) (lf 2483134469) (lf 2483134469)) (node (lf 10994736881380184383522) (lf 900812291967615016) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 62127843434569) (lf 16376389748) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 7748542329347709157414) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 95118293082253) (lf 954852741669879836) (lf 95118293082253) (lf 95118293082253)) (node (lf 837769598262853778) (lf 109958679560244) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206549) (lf 108861046964236) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153058410315284664) (lf 8707800049377184710706) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159251) (lf 774698305979777040) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 138555109113976) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 103364025614356) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 8117477222917199183932) (lf 2056439) (lf 2056439))) (node (node (lf 778273) (lf 109958679560216) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 1004410480183771174) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 990893079265738788) (lf 7852564549) (lf 7852564549)) (node (lf 3244337) (lf 120959835799626) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3244397) (lf 1368199) (lf 1368199)) (node (lf 7315234859) (lf 981879282806980652) (lf 7315234859) (lf 7315234859)) (node (lf 123709085524113) (lf 846753699786424332) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662515) (lf 8707709972986590625834) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973581) (lf 954863187500105782) (lf 1140973581) (lf 1140973581)) (node (lf 33538930286613) (lf 12214452278) (lf 33538930286613) (lf 33538930286613)) (node (lf 999917328870719638) (lf 129751768203276) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 846777891995222072) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 119856431841296) (lf 6107144219) (lf 6107144219)) (node (lf 1126002723126591642) (lf 8265123246295321624660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843423) (lf 111060607123476) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 9003074060844199149628) (lf 3162371) (lf 3162371))) (node (node (lf 1318945) (lf 10469408796) (lf 1318945) (lf 1318945)) (node (lf 1477237857751474244) (lf 909830485197799484) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1108016365720617126) (lf 990899676335603748) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3350935) (lf 1062963868517335120) (lf 3350935) (lf 3350935)))) (node (node (node (lf 900812294115606660) (lf 3219847) (lf 900812294115606660) (lf 900812294115606660)) (node (lf 130304812884139) (lf 900814488709169196) (lf 130304812884139) (lf 130304812884139)) (node (lf 133605361361107) (lf 7231889365801174908940) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664576213) (lf 11409358890) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659219) (lf 917571) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 116561655005256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 990873288056274964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245757) (lf 111063023042616) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569869) (lf 9298140877041540218896) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100905906333) (lf 666609717040283660) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564843680) (lf 9003001981259928535060) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375385) (lf 120959433146436) (lf 3375385) (lf 3375385))) (node (node (lf 1400995) (lf 138548935098396) (lf 1400995) (lf 1400995)) (node (lf 5436432453) (lf 1062972120760156228) (lf 5436432453) (lf 5436432453)) (node (lf 7181262891) (lf 114356189265956) (lf 7181262891) (lf 7181262891)) (node (lf 3539273) (lf 1099008059235991656) (lf 3539273) (lf 3539273))))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 31338833174565) (lf 100066832859176) (lf 31338833174565) (lf 31338833174565)) (node (lf 12249124504285802479628) (lf 14093639762) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 139104127639725) (lf 8707691956389057855526) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 89619861979152) (lf 1155085) (lf 1155085)) (node (lf 7583637521) (lf 100063074762804) (lf 7583637521) (lf 7583637521)) (node (lf 51132995510293) (lf 7453331359479384997900) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 107764085456946) (lf 16577781975) (lf 16577781975))) (node (node (lf 85771907383428) (lf 85771570872336) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279136297) (lf 123159664394326) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510321693) (lf 6936804515414115024916) (lf 6510321693) (lf 6510321693)) (node (lf 1056891) (lf 1098979471933636664) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 7516618776) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853765) (lf 14966489108) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 936846584397053988) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 120959567364166) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 954855487496159272) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434513) (lf 6567707499954620760076) (lf 62127843434513) (lf 62127843434513)) (node (lf 8657969257) (lf 936839988938145830) (lf 8657969257) (lf 8657969257))) (node (node (lf 774698310208405636) (lf 11543085091) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929061901273685835922) (lf 7516831796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653364884) (lf 7748542315054057996300) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140754200461496) (lf 120958225186866) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14429905047) (lf 9664102416) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 1008916275210747976) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053717661) (lf 7674728321559367811092) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958111) (lf 8117504244514963456060) (lf 1958111) (lf 1958111))) (node (node (lf 778263) (lf 1117009263874179096) (lf 778263) (lf 778263)) (node (lf 118210990497927) (lf 1004423674323501094) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 882808885621522468) (lf 15906676933) (lf 15906676933)) (node (lf 3506485) (lf 8707854105766852788298) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898317) (lf 100067101294636) (lf 33538124898317) (lf 33538124898317)) (node (lf 123159329702032) (lf 936825693676011532) (lf 123159329702032) (lf 123159329702032)) (node (lf 16846315699) (lf 7453376411968333201450) (lf 16846315699) (lf 16846315699))) (node (node (lf 114908697059469) (lf 102265520767034) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864341) (lf 12214730806) (lf 64325255864341) (lf 64325255864341)) (node (lf 1794139) (lf 9003001976861882023948) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 7453367412465659838520) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 138548129792016) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 1117009263874408532) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450695248) (lf 8117504222524730900500) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3252619) (lf 111063828348996) (lf 3252619) (lf 3252619))) (node (node (lf 2214797329) (lf 1008892084880834588) (lf 2214797329) (lf 2214797329)) (node (lf 14027399365) (lf 12617244732) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 936857579513495588) (lf 66527500738633) (lf 66527500738633)) (node (lf 3260741) (lf 14093713490) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1138699) (lf 3441021) (lf 1138699) (lf 1138699)) (node (lf 129754989961386) (lf 8265042159511796252716) (lf 129754989961386) (lf 129754989961386)) (node (lf 120410953375891) (lf 765688909446594572) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664461525) (lf 6936804531906789441586) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013723795) (lf 16913031292) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 13422690376) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 7231871355800711905300) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 7748569360841078079544) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280076) (lf 1116971880479064080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551150084252) (lf 882782499154460684) (lf 138551150084252) (lf 138551150084252)) (node (lf 876647) (lf 828753594659684388) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 990899677141106756) (lf 3490073) (lf 3490073))) (node (node (lf 88255274378863047984037892) (lf 85769423798300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241738821) (lf 1004423676470984774) (lf 6241738821) (lf 6241738821)) (node (lf 15906726059) (lf 990907372917112868) (lf 15906726059) (lf 15906726059)) (lf 3342667)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 116559507521576) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465358) (lf 1062964968028889170) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307833233580) (lf 7453367402570055188518) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1946296333) (lf 89619862257680) (lf 1946296333) (lf 1946296333)) (node (lf 1466419) (lf 639028) (lf 1466419) (lf 1466419)) (node (lf 121510330785989) (lf 9002857861673805905932) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 108863597101106) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 702640714223419408) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279119897) (lf 123159932829786) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718556701) (lf 7748461254658811691028) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007727) (lf 8117450201319434911804) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 639000) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8412670170696942895236) (lf 111057050353700) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876069) (lf 1062947375842476068) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 8707854103567829532742) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498123) (lf 1134999473396514856) (lf 129204227498123) (lf 129204227498123)) (node (lf 7584096337) (lf 7674512144379207122956) (lf 7584096337) (lf 7584096337)) (node (lf 7852679251) (lf 129753513033766) (lf 7852679251) (lf 7852679251))) (node (node (lf 1171471) (lf 981879287706239020) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 116555749425204) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 8707773006888699510796) (lf 1761367) (lf 1761367)) (node (lf 8255266907) (lf 1062947375842918450) (lf 8255266907) (lf 8255266907))) (node (node (lf 10330428900450345598996) (lf 1008885487811067920) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001394393259) (lf 981902372551442510) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520860) (lf 882786897804951572) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 115461338054716) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 138546787516440) (lf 1319055) (lf 1319055)) (node (lf 8486466154191170060422) (lf 11409285162) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 990895278289027108) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 945870277937086544) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13490069639) (lf 3277173) (lf 13490069639) (lf 13490069639)) (node (lf 7315234853) (lf 11543363628) (lf 7315234853) (lf 7315234853)) (node (lf 102158438020456222141603906) (lf 1062926485121433612) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 7674755355251759988778) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 114909770817677) (lf 1597518) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987297813) (lf 1116992771199991862) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608357357961242) (lf 828743699055018004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68726792364093) (lf 8117450199120411656248) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627467) (lf 1008885487811280912) (lf 12550627467) (lf 12550627467)) (node (lf 33538661785629) (lf 1008926170815397978) (lf 33538661785629) (lf 33538661785629)) (node (lf 12987084341976450596896) (lf 115458653700116) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3416479) (lf 7748569367438147846212) (lf 3416479) (lf 3416479))) (node (node (lf 15100813469) (lf 109961632350236) (lf 15100813469) (lf 15100813469)) (node (lf 7181295691) (lf 909834883244310596) (lf 7181295691) (lf 7181295691)) (node (lf 66527500509225) (lf 936859778536783908) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211591) (lf 14764802140) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033385995) (lf 3383707) (lf 5033385995) (lf 5033385995)) (node (lf 11476983951) (lf 963864884029276204) (lf 11476983951) (lf 11476983951)) (node (lf 8043744303020015894674) (lf 97865930522636) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117027414004498644) (lf 8117396152626348228658) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14161436819) (lf 123156241842254) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 14362001486) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 8707628896098669903892) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653501) (lf 8707800052675719594040) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914386186389) (lf 954848888546885656) (lf 103914386186389) (lf 103914386186389)) (node (lf 565315) (lf 9396019212) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 828755793682972708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 1098986069003403332) (lf 3440925) (lf 3440925))) (node (node (lf 10847144912192706764834) (lf 1008892085954936860) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 6241738765) (lf 1004418179181199434) (lf 6241738765) (lf 6241738765)) (node (lf 16846250155) (lf 16375513124) (lf 16846250155) (lf 16846250155)) (lf 3457359))))) (node (node (node (node (node (lf 286725) (lf 3293521) (lf 286725) (lf 286725)) (node (lf 100616656707719) (lf 7895981175048344272936) (lf 100616656707719) (lf 100616656707719)) (node (lf 7315628113) (lf 1062960569982378058) (lf 7315628113) (lf 7315628113)) (node (lf 8389501035) (lf 1099008059235991588) (lf 8389501035) (lf 8389501035))) (node (node (lf 13624254603) (lf 107212047581200) (lf 13624254603) (lf 13624254603)) (node (lf 15973302438) (lf 9150539918246993887276) (lf 15973302438) (lf 15973302438)) (node (lf 51132995625029) (lf 7453313345080875483148) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 7453331380370105925682) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029701) (lf 136352529055856) (lf 29138736029701) (lf 29138736029701)) (node (lf 1107986675685179542) (lf 16912449614) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8389369947) (lf 7453286327881157722132) (lf 8389369947) (lf 8389369947)) (node (lf 139104127525053) (lf 120958627840056) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521223348365) (lf 92366493253656) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630403) (lf 828743701672427540) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 990885382684229668) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 8117477228414757322822) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 136350717116456) (lf 12416524455) (lf 12416524455)) (node (lf 7583965263) (lf 15838576735) (lf 7583965263) (lf 7583965263)) (node (lf 7584211023) (lf 108862791794726) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049483) (lf 13087146008) (lf 95118293049483) (lf 95118293049483)) (node (lf 133603213631667) (lf 917556) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704470319253) (lf 882782499758440460) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554745) (lf 114361155321906) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691192343) (lf 774698304234946576) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475176) (lf 138553498501216) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890977949) (lf 9002839851673342902292) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 8707755018878469062716) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 917528) (lf 270363) (lf 270363)) (node (lf 43435608825863) (lf 1826852) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852630117) (lf 909828284765110308) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 936859780147445834) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 94563234906156) (lf 1417261) (lf 1417261)) (node (lf 62127843385361) (lf 765688905285795852) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 8707691958588081111082) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171595) (lf 12215148598) (lf 1171595) (lf 1171595)) (node (lf 64324987412517) (lf 1135030259721961524) (lf 64324987412517) (lf 64324987412517)) (node (lf 118211661586583) (lf 115458116829196) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 7674692312553558081592) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378259) (lf 9664315408) (lf 1946378259) (lf 1946378259)) (node (lf 1126003273486450858) (lf 1135030259721961550) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 778331) (lf 108861583835156) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 8707854098070271393852) (lf 17249050849) (lf 17249050849))) (node (node (lf 1237135) (lf 7822194192156302082076) (lf 1237135) (lf 1237135)) (node (lf 57729796874311) (lf 12348809272) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 936856480001851428) (lf 16577781959) (lf 16577781959)) (node (lf 3506491) (lf 990906274210873424) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13490266257) (lf 3449251) (lf 13490266257) (lf 13490266257)) (node (lf 59927477723173) (lf 11543642156) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410953392339) (lf 747674510937079820) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676543674628493180980) (lf 8117504234619358806058) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570207763) (lf 15033983072) (lf 5570207763) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 136351925076026) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733373595) (lf 936830091722522644) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792886373586534460) (lf 108863999754296) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 33537050976269) (lf 954842293356625936) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399599773) (lf 1117015860944175200) (lf 103916399599773) (lf 103916399599773)) (node (lf 1013431976714698912) (lf 129752305074196) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277077) (lf 115461874925636) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 123155772080156) (lf 352291) (lf 352291)) (node (lf 119860392116362) (lf 14966882372) (lf 119860392116362) (lf 119860392116362)) (node (lf 1925227) (lf 1098989367538040868) (lf 1925227) (lf 1925227)) (node (lf 3375433) (lf 134156257230956) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1138821) (lf 3277139) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 11274715176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6241689613) (lf 14966980688) (lf 6241689613) (lf 6241689613)) (node (lf 7584194605) (lf 6936804525309719674918) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 10939924496) (lf 13624369291) (lf 13624369291)) (node (lf 3020234769) (lf 1008900882047959084) (lf 3020234769) (lf 3020234769)) (node (lf 46734814781461) (lf 8707691942095406694412) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 8707709977384637136946) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840616371454885892) (lf 9663873040) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772813337) (lf 14227996756) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057749) (lf 801722104512135188) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513899808129212) (lf 8707854095871248138296) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682637) (lf 94565516541976) (lf 121506840682637) (lf 121506840682637)) (node (lf 5704851525) (lf 936830092729516052) (lf 5704851525) (lf 5704851525)) (node (lf 1892515) (lf 846774590507466788) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 8707800060372300988486) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 10994736873683535806474) (lf 9150485872852442087464) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 44535523123217) (lf 1062970465587028060) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584194665) (lf 111061815083046) (lf 7584194665) (lf 7584194665))) (node (node (lf 95118293049477) (lf 963859940924637212) (lf 95118293049477) (lf 95118293049477)) (node (lf 1089973376620322978) (lf 1135017065582231604) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470204565) (lf 891789699013197836) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315284664) (lf 9002947954557074407474) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 8264916043329066860560) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665770) (lf 1008916274136858696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218709) (lf 8707709960891962720276) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056431) (lf 8707773033276978577468) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 119852807864344) (lf 221207) (lf 221207)) (node (lf 98531217821732469624815622) (lf 1004413778718703654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 101162049536036) (lf 7852564517) (lf 7852564517)) (node (lf 3162419) (lf 13556842570) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 1008900880973856812) (lf 33538124898341) (lf 33538124898341)) (node (lf 15034097864) (lf 882782497342259212) (lf 15034097864) (lf 15034097864)) (node (lf 16577880275) (lf 7674728333653995716650) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435957261) (lf 107214598438966) (lf 5435957261) (lf 5435957261)) (node (lf 64325524332597) (lf 116560447045686) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553951382) (lf 134149814779916) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 8707709980683172020280) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 123154966773776) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 9298140914424935563348) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 8707773011286746021908) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 108864805060676) (lf 3187075) (lf 3187075))) (node (node (lf 2214830105) (lf 900805692213329948) (lf 2214830105) (lf 2214830105)) (node (lf 114912455614661) (lf 1004413780195098684) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642343) (lf 107759119400996) (lf 66528037642343) (lf 66528037642343)) (node (lf 3547567) (lf 1098992666073170000) (lf 3547567) (lf 3547567)))) (node (node (node (lf 109962438164612) (lf 3375485) (lf 109962438164612) (lf 109962438164612)) (node (lf 130303739125901) (lf 7822320301741961707564) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410819158163) (lf 7453250294686092181516) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028069) (lf 129753781469226) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403094675) (lf 1597552) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 117661166649416) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 81370840072212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180253) (lf 8117477220718175928376) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85835946946058649289785356) (lf 1008885488885170192) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916332482716) (lf 122604942032908) (lf 103916332482716) (lf 103916332482716)) (node (lf 843877) (lf 1062930883168501780) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 13154189380) (lf 3408153) (lf 3408153))) (node (node (lf 1466531) (lf 900805692616146972) (lf 1466531) (lf 1466531)) (node (lf 6241787979) (lf 1004413780866187334) (lf 6241787979) (lf 6241787979)) (node (lf 16040960235) (lf 1062963868517138468) (lf 16040960235) (lf 16040960235)) (lf 3162443)))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 57727112241189) (lf 102265856147496) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285802430476) (lf 14966997074) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 139104127590573) (lf 103365233573926) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1946263563) (lf 107212048023568) (lf 1946263563) (lf 1946263563)) (node (lf 167128720539664) (lf 12482723892) (lf 167128720539664) (lf 167128720539664)) (node (lf 64327672045589) (lf 103363488743436) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 882803390479368242) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 702640711941718032) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136281) (lf 14362214486) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 7231952420594004721684) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 7453367414664683094076) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730837) (lf 12214255640) (lf 121508719730837) (lf 121508719730837)) (node (lf 1026937276696404162) (lf 990873288258060308) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990851) (lf 11945787428) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 13288407110) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1155205) (lf 3473761) (lf 1155205) (lf 1155205)) (node (lf 15772000427) (lf 9150548923247225389096) (lf 15772000427) (lf 15772000427)) (node (lf 6510223433) (lf 6789068428839538032652) (lf 6510223433) (lf 6510223433)) (node (lf 7584161873) (lf 8707800042780114944038) (lf 7584161873) (lf 7584161873))) (node (node (lf 774704907479523466) (lf 11544059948) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 33538930286643) (lf 138546787237940) (lf 33538930286643) (lf 33538930286643)) (node (lf 1098995421161226388) (lf 111060070252556) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615723) (lf 129754318340146) (lf 8389615723) (lf 8389615723))) (node (node (lf 963870385950048390) (lf 79170072117264) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399648923) (lf 1117002666804641864) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520916) (lf 7748515297854340235284) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1153058960071049438) (lf 936852083566051388) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 86441664369572614215221262) (lf 117655261069336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575462789314) (lf 1004410480452206634) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 909830483788398628) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 1062960569982451786) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964941) (lf 819749697698054188) (lf 59926403964941) (lf 59926403964941)) (node (lf 123159329702032) (lf 9395535884) (lf 123159329702032) (lf 123159329702032)) (node (lf 16309182643) (lf 7674737340853250474026) (lf 16309182643) (lf 16309182643))) (node (node (lf 14026940559) (lf 963872585778118714) (lf 14026940559) (lf 14026940559)) (node (lf 33538661720085) (lf 136351656640566) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626206978123) (lf 1062926485121990668) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366109) (lf 7674728341350577111096) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698127515) (lf 8265042144118633463824) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 8265123247394833252438) (lf 33539064438813) (lf 33539064438813)) (node (lf 12986944728738600452128) (lf 936830093333495828) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3285391) (lf 8117477227315245695044) (lf 3285391) (lf 3285391))) (node (node (lf 6509830169) (lf 85769423585308) (lf 6509830169) (lf 6509830169)) (node (lf 114362699792580) (lf 14966816828) (lf 114362699792580) (lf 114362699792580)) (node (lf 66528037642313) (lf 13288128548) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293509) (lf 134154512400466) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 129753983303820) (lf 900814490990870572) (lf 129753983303820) (lf 129753983303820)) (node (lf 133605092909203) (lf 8707628891700623392780) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618513108) (lf 7231952437086679138354) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161207443) (lf 109962102440008) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 136352864600136) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 7453232284685629177876) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 114361557975096) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663780156267462668) (lf 1134986279256981520) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 909804095509356556) (lf 516155) (lf 516155)) (node (lf 942183) (lf 846767993437601828) (lf 942183) (lf 942183)) (node (lf 3522841) (lf 8707854102468317904964) (lf 3522841) (lf 3522841))) (node (node (lf 88255274414891845003001860) (lf 954848890426392604) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315480645) (lf 1062958370958917695) (lf 7315480645) (lf 7315480645)) (node (lf 16040943819) (lf 14764703780) (lf 16040943819) (lf 16040943819)) (lf 3391821)))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 3825541157) (lf 117659019165736) (lf 3825541157) (lf 3825541157)) (node (lf 100949364644900102929432590) (lf 14764728412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554371817644) (lf 7674728331454972461094) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 3020038157) (lf 107212048302096) (lf 3020038157) (lf 3020038157)) (node (lf 32439284441139) (lf 14227767348) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206611) (lf 7453367388276404027404) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306077753) (lf 8707755013380910923826) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 116558702747780) (lf 9150287701274697891856) (lf 116558702747780) (lf 116558702747780)) (node (lf 66524279021593) (lf 14630649946) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369885) (lf 101165002326036) (lf 8389369885) (lf 8389369885)) (node (lf 974959) (lf 8707746011679214305340) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615939732) (lf 14227767320) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026937276495052932) (lf 122609103093796) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315726437) (lf 1098976173398310948) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 1062958370959196230) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (node (lf 12550758539) (lf 9298275998224501112872) (lf 12550758539) (lf 12550758539)) (node (lf 6510223377) (lf 81373255860236) (lf 6510223377) (lf 6510223377)) (node (lf 7852679219) (lf 134151559610406) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 94568939651116) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834789) (lf 1135023662652096564) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 114358605185036) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255135803) (lf 1098976173398753330) (lf 8255135803) (lf 8255135803))) (node (node (lf 1261038683667218452) (lf 79172353818640) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 102816351084699) (lf 1008923970718318670) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135028616763703452) (lf 8707745989688981749780) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034801) (lf 120958896275516) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 92369446043676) (lf 1826977) (lf 1826977)) (node (lf 1035945575395639430) (lf 1004413779524010034) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 103361072824356) (lf 7047274535) (lf 7047274535)) (node (lf 3522871) (lf 120960238452816) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13490266247) (lf 3309941) (lf 13490266247) (lf 13490266247)) (node (lf 4094009357) (lf 116559775957036) (lf 4094009357) (lf 4094009357)) (node (lf 102157552558725185994768402) (lf 1098955282677268492) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867061) (lf 7748542331546732412970) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14027071633) (lf 14228676692) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337364) (lf 109963645616186) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825608357357895706) (lf 846758097832935444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 882806689014251576) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 79172354031632) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 9150593986731289870426) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345474257) (lf 8117513229723985657876) (lf 141302345474257) (lf 141302345474257)) (node (lf 3375377) (lf 114362363281476) (lf 3375377) (lf 3375377))) (node (node (lf 15100813457) (lf 10469621788) (lf 15100813457) (lf 15100813457)) (node (lf 7181393995) (lf 1004413780731969604) (lf 7181393995) (lf 7181393995)) (node (lf 108807456308923179341512744) (lf 945866977925742628) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227975) (lf 129757136912476) (lf 3227975) (lf 3227975)))) (node (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (node (lf 16040419495) (lf 1008900880974069804) (lf 16040419495) (lf 16040419495)) (node (lf 8929188018558074372242) (lf 8117369110137863028748) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980628) (lf 828760194950823986) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7748434236364146507923) (lf 10939662414) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 14630469710) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555816989) (lf 6789203541226405904404) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224522429) (lf 9002947957855609290808) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506572230805) (lf 85769423388696) (lf 121506572230805) (lf 121506572230805)) (node (lf 581699) (lf 14966423564) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 846770192460890148) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 9003074065242245660740) (lf 3473693) (lf 3473693))) (node (node (lf 10847144904496058220550) (lf 1116978477548830748) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7315480589) (lf 13556768842) (lf 7315480589) (lf 7315480589)) (node (lf 15772246187) (lf 1062970465587003428) (lf 15772246187) (lf 15772246187)) (lf 3490127))))))
set_option maxRecDepth 524288 in
private def p33139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16d478581e30b3a2f240788e7b0c7e4274816878f0f221d3c3a987af0f560a8c1969085214239143cd8e1104fa428c81a8c8b01b2061c059479ba0f23c340fa8dab2122161c2c290571db600ec01380f11cf6038c0f1863f0b3a16d4785909d205a1e3c3a780f31e0242543cd84850b7e07fc023909ea14700ec31782990196033c03583d51ded42866d581e320f23c340fa85870b0a424482b8edb0076009c0788e7b0c7e038c2ce85b51e164274816878f0e9e03cc7809095107a12141c185eb0afa16f484fcee707a20e62842c5870b02091c1299084a05b078c5e4909b191607cc1238267205a3b2284ec2211b55426e0f1802d04d207e284ac3830f1e1e543a787571016217423186672106135436a86d71d923c1c25581970a7d42462c3858505ba0b1c68f8e7b007203c40135057a0f23c342c28581212a1e3c3a7880b212200dc01c8c8b1a3e0fe420784991dda3c1c82b83eaa12342543cb87590fae36ac01a837d03ea41e4786859d0b0e16142bf80272122347c24c906987220f041e29068a133322c84bc3f91dd9424607187970eb21f5c3c7874f10160df483c8f0d0b3a03c40798e7b1e0218fc2468461072212f484850959b5600d40f1859d044207da849c1e305b2093c0fc50918b0a15fc1e083c5077a3b9a842c2451c8940b68448193206a034c05841f583ea421476485870b022f246d5802d191640b4722826b211e0912816c1f51b5601347088217210e3c2c0f2804f1dce16f4021902d0005421e2da8dab006a3b6a842c1f5009a38440f290791e1a16746d58217006a0b6476d85b51e16421413381f283eb421c0fa8daaa11f012c024800d2112423619d81caa11721844265089831a036405841f5809a38440f2801920f23c342ce85870b06085c0fa81f705b20b1c7648e7b05660cd41248e44a10f36ac842c04f1dce16f40268e110f1e1d3c3cd804303ca085c0ff508385b2420636c8666a0fb18bc2ef50798b663c2c83c85b71db616cc83e8f0aa0ff08847ff507d87ee104483dceed010e322a83cc5b71db616142c083f707d23bb283bd077092e124478384e11e0141de407885d20ae199c36b8f06a0eb0b7401881e3048e09ac82d8ec90f2a1b643ab885d0ccd41ce78481e30b3a161c2c285831792416c7ff81f91a3e085c16c804101e2384415982b11d92013417d8337004e031c0e58189022941c634c8135060941be78084e1090141b677b83c91e1141ae2288ef6a0d30eec77350678b06007c00e85b71e1a36ac01681f9058e0acc73d505584a609a4722808519151d766d5875d1a3e16d47858021001e0e6425583fb1e0d1d762da8f0b0bd20e042db8f0d0b3a01d400781e3070a00c416e906719160214722839904a6121482d878f0f2a1d3c3ab874d0f461d9c42e823107f63c1c24e90551e02052c31e80e70cce1b643ae50678b6a0ffc7855065802e003c03547ef8fde21ac3c75063802e003c06d806aa0c3165c2c1839e8ebb043c086800b039e04940ba877b0eba1dbc0a0505f8caa1b44159505d8922039c087505b8b5e0b740fc50598d3204d4267505789aa138478083830c7a039c231505583c61214254849d1e1a3c0416e80e703f2414e08790518f2a213c3b3504f805a078c0b48f0709523c3416e81f90f1e1d3c3d1822e8f0f06dc41188730f0d413601f839aa097050435190498eea20ec4345047837a06ec1458733060d41161bc81270d0a0bb435187b710fa218a08fc6c509e1046608f8011023101ce04280b080e301cc00680708adb15342b6504187124102821d035022941062ff809107d115de2bb85e0a07f1b3c1a3503d8c2640ee2ba85dea06b03bc07681ca800709340014ff58b7e001c2f090350f351c4e0bd8187014e072c0768ff48e231c4439287129feb07ac059802702f6061c7fa501383de404a81cd02503951f8e41787e2a06f21ac3f747db8e9e1f6a003c007000216fc0ff503590d6210a815c385205540ce43587a28007001c00185eb045d40c63ab880ea05f1d4c42247dd8ea61f72816c7a503fd1e76436879ca05716dc257839e8f4b1e7443687a4a05321ac3cd5027906e1d8e42b87628c4704bc09980268c3f188c2c0861ea04b04c40968026a0471b140ab84f0a0430164107486f8f8221f4437501f81e20ac280ec05b00c2009a80dc7290d0308d4144467b8d02160c33d5019a0320c741888996a0332b5c18789a898ef097412d824918ed405e6fd826318ad405631b86331e25404e078864d056140460dd81c10341403e8078edd07f23bba807c3fd081e3b52806d00d1de6104476a500d87fe0fe4770500b88223c5a804d009201639e41618efea0170b3c15b8eaea0133a2476382bd1e75401e0de81c3034140168028c9b081e3d1a802c411081a3262801c2ef06493ffe0f181f49ffb3a0c7ff8ffc9ff33fe480182b705963652801ce89057236e263dcc7b189a0b1c64e4fff9ffe370c15c8e90a0031c9411c834a9d073a0c16782b70596367a7ffc2bd05a6363a7fecffd1d073a0c16182d91b193a0e6d982bf1d053ff66d08e75058e3b427fdc6330c6e3d2a59acb2f1ff6256659a843f12b13fee21b843b08462572597c439087a109c5974ff99cf236a415f8ec69fef1cac0288ff580aa072a7f9c03f073d3fc601e811c9fdf3fbc666840f1fbd3fbe208840d1991) (ReplayFast.packedGroup 6 0x159a2b2c54d0ac915ae2a6856aa22b0e1c88a50eb871643aa86fc1ed21bd41662a89058a0af07bc82b502b808240aa896c03700d144ae09e9129906a1dc64338770a24f083c2e28288a24b03cc08e5123850a03240628068a24300cc1c8511f8b1619e240ec83b10391eee43387baa23b08cc1a2485f8cca0e443eb885ea18b0394862511b8ed2217a88cc5b5073d445e0af811ea22b01642e583bea2270324063802687230df41c851118a5e15a2800c15d2001443e147829112a144368868491091a34e2886cd5d09323d9a23fc38b08fd3da62488f688f071f3c3c1510b829e1afc22d84dc9b931b1c1a34ce999d23724670848b1b9915762a2855ca2133dbc6b284951fb9441e41a886590ce2192882c54503a614442ac4315862a260c18b8a14862b0c7c18a8996a20722cc18f88a49fb7013401c80689ef335b47bc848f1fb54406393872d0e1143161be8033021a43141c8447f8cae11fa87bd0f7135143fe0a980a7033543f62a886950766134223fc0fd08fd43ee1c485ff0b3543e602680688f4f1f343d350f7944e0c4c56b50f581e61202879d0e921d943c600c8068a1df37cc2438dca856b0ad4013823f02ba0d2a876c04d041d43ae2a7855108f543a62e485c50e6d439e1198346854307a41504df5871603cc23f4ced8d8e0d22674cdf519d2121c6764df5892a123c6fa50e5871611fa871c6c7069543860aa81a0a1bf17fc0488244a1bb14cc22b50db83b602b407050d98b46178286bc28721ab18ac314859aa1a7434c86a8ca507ee334a86ad0d321aa0fd465450d587f6434e65e8cb9081a327a868c409080a0fcc7ab50cfa032433c54983171551433e80c8992a19b1cb439286b2a1971cec3704f7787fa0fe47bb47d7905e1f5a864d05102191da64178768901f16bc0f1880f1016213c435879510b607dc18f8664a18f16cc3818678a18b1f643b5c7cd0ed540862e59020a187042c0b950c1818a038285fc5450e8611242ad4713815a029c3898051004d42f6819878ea17702ec3a28736a1730e1c2a883be851b0a3404583e88f5f21ac3d74f7fa17216bc2d58f7ea17337442d38dd2a16f166c3348618a16b03f424142eb86f20baa859c38700a60efa858c2ef204142be013902505520c12856cf5f082232fa855c08707cd42a62a88623004e05440e550a78a8a156c0b890a590661dee439877a81771b0c360859a816f02dc00780baa143021c1f4502183d6408284ad0a11eca42547a950a1a142428e1fc83f7198942867d484111965427e362852d0e1d42660a684dea12b0ffc1fb8ca0a123021c1f55087870e0a2c02c83bea10b14b41b68710a0f741ec7b2840f198941ee2068413194141e66608fc908223d8283bc5f30c3920e641d8838a0eb00f481a8026a0e71afc0a78330a0df15342988568a0d3153c3688736a0cf01041cd50578cae03f415841a58c8e166c345867c8347068c0dc81a4821f0b2424c80e5021d41562d281f6a09f170402383ae83eb07d4784484d85b2099c0fc47a3807a04523abc0db01651d56226856c8ea700f43a7c19302291ad60f1878f0fa2210c0fb83910cc21782358c6b50e4e1ac22bdc247017108c640a887d0ed907d683c8f0d03ea1d5431f8e7b04623b6c2da8dab1e1641542bd8eed010e322c01690730f1e1d3c3d187528af707d41188edb0b6a1d5c785423183ea08c44268f0684631d54118857b1dd940b62028ef68af741e4786863d1e0213842c2858107c90cb63ed87d0846341e478687550c7e39ec2bd857903ea01d400e800f0b3a161c2c183f91916021472283f707da3c2c77b908701b636ac19687591d92424c3c7874f0f4608c23acc19904e202ea196c247049e02ec0cc8ec8846308c419682b28eab07d43aa8f0b0b6a3b6c4268f070eb2391404280912131213620783f520f51d662ce87551e16421c6d587670f2e1d643eb85b51db60df40fa801d002e41e478685850afe40b4776884d20d140b62ce87551e16421c6d587670f1e1d3c41e85b51db60df40f181f5002e003c1fc83ed0bda322c77b857d01b616f477383d300d521362c28583090a1234837479b8e0e187a3b3c22104923ffa3aac7551b551d762c2857f07a60eea3aac60303ea41e42dc87550eaf1d741ea83f11ded1d5630190790b7207d482a8f0d0b3a3bb40438c8b005a1d4c3d1874f0f1e41cc84d82c71cf51d4e0fa8eed010e322c01680911c8a17ac30190790b7241540f18075001e3c342ce858504620cb483387950eae1d9c20584131dee3c1c1ea8399090a12742558f011a3e039c16e904f021d07d683c8f0d03ea161c2c28dab2122415c76d803b004e1d5411087528eab18f431f8f0101fa39ea3a9cdab0f36347c01890791e1a07d484881e30b3a07dc3c7874f0f461e543ab90571db616d478587531c8a17ac12987551dda211603f822e8eab16742c2858120ee0faa3a9cdab0f36347c01890791e1a07d484881e30b3a07dc3c98755109a1e443a988450f56415c76d803b205a41e478681f51b56424482b8edb0b6a3c2c64582690f36347c01881e30b3a07dc3c887530f56428a81ec3d500d540b62da8f0b04ba16d4785902d016a032c3178298a05b16d478590791e1a16742c2907504d6121476483990db218bc1e0903c8f3707d42c3858520f23c346d5909120ae3b6c01d802701c6)) (q (ReplayFast.packedGroup 6 0x47be145820304160c9a8f6d113051547ae1c5838909dd47a632690c6a3cf1a1c17551d5888a47528f2c0190229440e881816e90031e2440051e382b6072a3c0c7810f8d21e60a586bb10f205d23b0c76101a14786660825b1bd5477e01e80b0a3bb18bc75551db84020a1c142873323ad4766100828b23af071c18351d5861e45d28e9c1a3034200e402e91a8a3a300fc88c51cf8072420c01351cd9e8a34b424c8f1aa397420c03451c980760e623aac1df0e8e1d528cdc5c7077944160e98105233644128e3c1570a4e06828e2c0f10235470e06080e0a383077c3a3856ca37f16042c8867ca37b208c41951bba2da0e428a3c747228d46e60de856ca36f1cbc8ac51b5902a20c42ae51b384160a9401351358e8e44d28d8c15102a640728d7c23321c546b6033844ea35702a48545179829645e28d4c15102a6009a8d3c159039545e61ad9178a34b049c0a051a390461fea8d0c15521c5467e0a88111033d46762ae919ba252050a8ccc3a1083d465e393872d0e1d46563488736a327194439b51918bc2463e8178790a2ff05548bf518d8d8a149438750698d3241a28c5c201050d462611991590386438a8c3c763106e155a8c2c26f016d460e28b873d0ab5460611987250e520d2c0e19158a2ff08cc8ac917d8e5e0d2a8bdc14b22f31aec19951778b6e0e721d7c00b0fca0eba8bac1d922e715748948140a1271d0c84990bea2e300fc1cc516f850a0a2c31482448ec31dc43b0516d8f321f628b5c5250ad145a635f83db09bd459e11b8600a2cb409418351638da213d2055c0ab014a009a8b0c3a30d0e04ac26151338c4e44ca8afc03d01654576365815905560d328adc0c522b308cc1445157847e0a128aac1051acd21de305873b0a3e053435c83db0dc621dc26f477d8efa454e3b8813c90f31b8c3c1c78310f131c61348c70a2a3053c35f8332a29f053c26f514d818a436a8a5d0930ab545262da8396a28f0774299856aa28b07742b6514382ae13ca8a0c627083944fe2e583bc90ef1fac43b513d82c21b44279513b8e66134289cc55108ce408a89bc0c5051144d629990b6a26702fc20e51278d8a13ca888c6270746107a885c1df0ad1440e3bd876ea1ef1134879c1df0ad942de0ee8568a14f0e8c1e5477f8ec61dfa84cd0310fa9424e371908f90ba20ca844c1290279420e024804b039541ee00b806890bf16b442f50798e7a145c897505b818e0a1282ac0fd0cae0aca822c00d0032047215ac1ef05691c4e01e87128d6b16b435a4f778b6642da441c017211d22060f5912690ff07ac879480f85a6203a43ec1d3214d0a361c4828c8ab31d042ac487b8b5e420a439c317208921c683d907890db1534888486b8a8e442a433c3ff1eed218688188f2862b0c5487b48458bda211242bc547213120ee018905a905f16bc849482983c641523e7c0372111043e019810e8ecf16943b3422d83ce08b2117c1e7045d0f8e1c083e28ab715142ad43ad86fe0eb21d7c37f075d0bb61bc82ec83fb07940fe41ff83ca07fa174c37905d10b9e1bc82e6865f0ddc19741f783c607da0f9c1e303e507e60f181f8854707a41514461870611821d8c37f076111761c1845c88cb0e0c232445f8706117a26fc54709bd10762a5841c89b7151c26d47898f9e1e223e4c7cf0f911efe3e787be8eef1f3c3bb41b7907606da3c0c83b0f011ffe41d87fe8fd720ec414476590761d923e6c83b0fd51dd641d877480171f3400547998f9a1e62416c82f1059201e417880690ab215c42a47fd90ae1ff23d9c8670f65206643388188fd3219c3f4485d90e621c2411c8731045204e43988128fef21cc3fb47c390e61f0a3d8c8730f6120f643e883c8eb721f43ad482190fa208240ac87d10291fe643e87f88f8321f43e047b790fa1eda427c84f10b91f2e42787ca900b218440247f190c21fc23d6c8610f59200e43688028f5721b43d5478d90d61e323a6c86b0e99202e435880a8e47220c391484191021c8a41fc87f0e4520f643d87228afb20fc2be478d907a15f23c5c8410af906de3c581b68f131e340db47858f1206da3adc785036d002e3ad800a8ea31d44005474d8e9a002a426c1e30b4e2132898c04109560e7a198c37706610cce1bb833289bb151c26e44c18a921302261c5490985106e2a5841a883f152c20f44638706118a897c5450ab115562a285548aaf15142ab5119870a446288bc54f222d047e2a7811ea1db07ac8764ff3870a3fca87dc1ed21f543d61c590f4a163172c85850bf83b242fa855c389215542d632b90b4a1230e24848509b8b56426a837c1dd20dd1d76027875ca0bf07bc82f507386ee41ca850c3892141413e1bf904ea0c300fc8305067870a419a826c3852099408e2969022873b0e141ce439b870a0e6a276c54f09d90e661c28398873f0e141cf4397870a0e5a1f3c38907cd0f961c483e4a03f07bc80f447b871611ea107c1eb041d09160f68244855b07bc15642b183de0ac2241c38b090511f61c5847c877b0e1c1de44d38aa2134a268c55109a1133e2a884cea037031c80d42af83de0aba159c1ef05650efe1c383be87770e1c1dd43b7870e0eda1dcc38707710fa61c483e887d70e241f5448187161202265c551099513362a884cc8ad315342b444f58a9e13d2278c54f09e113be2a784ee89e7153c27945678a9a) (q (ReplayFast.packedGroup 6 0x1e240df4baf8aa216fc2de8baf222a2fba400c80108391ed694f87b4975b15442df85bd175a44545ed534584b62e9a5d9c551176644545f95343809a01ba5fac04122312ed62a885bf0b7a2ed488a8bf4a65743ac60b53038bea186a97bcc2107fa30028bdc64d223703c41594bc5979e0afc5d78bc5177e0bbc809482b8e064c52412c5b125ed1f263269302838b153c85541bfa53a15340df81c50a9e40ac99547898e0a14da321c63d22364172151d1070d45002e31f876b0b5a0df4164810f01ca199c33281cf029a190c15182a10a1613741ad8127104a20ac3dd87c90f12493c005917aa68304a40eb873d267f44ac89752b18b064ac2965c57f25954cf6380854d0a9e12b429b533b8b6a44c299cc3d525314cde2a6854f0a6d4cd62a7930d81224c32999c7050a754cc632682b2a65f153c1f383e5001e16041cf50b58aa2153c85a532d86120c9288dd11b0ccd1a9635291070aa94ca62a8854f265143ae32590eaa657066c29c532981e611f285ac38b21694c9e2a793258be60f92991c04f07714c86368816106954c7e13880b68c87190c35d82a2a63b07ac114513f80b244fa2acc5450a1e19742ac91070d414c6e02381fe84d309a441d5319a06608ba988c2652621426e829909aa62f1b1427653158bea09b431053138bea1872988c2d702ce414c0fc530f8be60fa2986c5ff07d54c2e8c78ffea6130db413d53078a6e055c2a0530582ae13d2981c33505651e761ff8de08ea31e743a8530185de0ac297fc1e31022202c3cc885b1076184433350c9a192426a97ec08f01220d2a921c69924854bee2c0857f0776005c1f452f9809e0efa97bc03503f11e061b587808f3f08e40ae8344853307fc14c87ad0f3d4bd601e811d25e7007405c52f184263ffa977c79d0f214bb627090f4a5d70a8c087835b0ccd4ba600e80b480f703ac03d41e58e0a0dca03dc64508c501162d9867e8017079403d804500154b9e81481fea5cb005c05a52e3806e4a9a970c011003a02ca96fc7070c414206248863d21014b7634f8664a5b709a47ff52d98b7a18b496c52d78b7a4b5a96cc3c70bbd4b5e1e392d58c6e177a969c5bd0bbd4b4632590e4a59f2b2c18b8af6812f025c3a652cd862e2952965c5890c414b262c48618a58f1ff440d52c58b6619dc2c88618a58704a491e9049a09204f2960c5f321414a0e2d987010ced28369418a0ca18b126486252bf8b66186295ec5910cf14aee32580f3094e439295cc00d0032046a949c791205e4a4a303c6070f194ade8dd81f6a56b066413a52b3a31e177a958c011073d4abe2c483e8a55b40c43f051918b4a464441452ab8b5e0b1c0fb410d81ca0b1408652a98be64242953c06b254b005c05952a3a37607e21d6c5bd07594a862709090a53b16dc94e529f8eea04f294ec4a91fe54a6e2f98618a53300ec1cd508ba116184a94bc64d055d4a5600e811a9fe306547f850518b6a4a1a086c10d20a220a2949c3c50b7a4362948c039251f129c946c0f302354a2e4278794a51316dc943c03b073d4a1632590f4a507283c1898992955f0ddc35d883c95332a6c1aa8ade939f273c557835b153145b68b68ffea503162c1dd927ca4ff07b40f58286a4fb11dc26951938caa464a174c685053e0c4417446e38d761b8a93dcd1b1dfe0b746d44681804e444c34052798b6e413293bc66d0cea435293ac289051608dc102859aa4e71ca42b652718bea1862937c1c109e947e60ec80bf23f21572936c1610da213c2935c7450ce21aba934c7490d5d499e0eb84452339030e06080c3004d499629892638e9242da7fbc7291fee0a2a930c1d9088a157292fc68702560bb292ec1290d06130292dc51f10f149663cc878aa11f423c373487986b621e292bc225043e380a38fc835106e219442a86a30e3e18e292ac62309a141d604281ed20e9494e04280b88667074c1995251862e48ea927c317024e1a141764c5b84c6097462d524d84c60974625524b991e096c6d852499c06096c66b52478bb221ca80bd017248b097412d8ccca48704d426952418d72452a91fc1d7028148f634186a0a477049c916523982a2066a91bd0d310ce3d5c2088fb481ef03ec07b81caa46b3ec466683f91ee127ee289851509f627ea919c3d5007601ba4c8c9910c16263a4dec6110c1e26f2918c46709953fbe7f78f6ca45f0f548e4522d8e8245ce0eb9172a45707742988566a45305540e552278a4e15aa912c1550695479e09591e6a447062481a5221a3e63ff28d0c36b23412d9e35f914e92eb10f42128b4892e32d9c4b8843d12e9487e0aa8cec96cf10fc2208b66a35f193433e47818a660774870433382961afc27f83330f0205d28a9c155235d1e16064820b05151df601b80b082df119c26740cd82960ddc0e8877d02de03348a98784a40b48140ad82aca43b16cc33c521b850a48660e38308a40b415c90282aea42f17f412250938d76424a90ac1af0665484e08181cf02e548460e9843d2305483e35c86e2a41b0504905c7750f7948263e1876ea40f1df40bc52058caa13c2901c03900d548060968300a3ff0a1411f9024a3fb420c03551fb854a444a8fcc41d23ef1ff441b51f582a204440ce5073853e41ca391c12b0e4547ce07882aca3e304d426847bfa11e1b82391c54906ee1a1c14f82eb0f7e1c8a8a5c73d2295) (ReplayFast.packedGroup 6 0x14c422953c18326045400e80b0a40f073c90353bf833202da9dec0f709054eee2838fb587b63ed29dcc7290e661aaa9dbc6ab065535fe6bf8df885470a8c2ae53b584020c1a9d9ca45063a262a4e3c109138d4ec634286a2a75f4ebc6e683fb1b894ebe1fb840d1bc50a3e1478a24a75b18341488a28a75710cc54053a992520a545005107a20e15729d3ca670c1629aa9d2c73f0d0a4e8e31c86a310ca214a9d0c0c505094e7e41b88550c714e765948aa7063a269a9cdcb2b1652197c55353978cbe3f9a843ca4514b20d545354d7f9bf64e5c130824d210e35fc04290411b6e4e241f88db8a73332541fb8c92a72f18bc53353958806102c62753939b8e104462a539187f2326a9c7c08501694e3682d83e8a71703d4158538981b64e1e01b80b4a70b076c0cd53838c2228f29c0c6ab14d14dde0949172a6e7013c1dd5087a10e098412f8c5ca10f31341318dc085430394150471383d61c4a35ad0b3210d0df61be86b4a13700b484d50c9805a4322340d27f0d0149d686a9274a33b075c8ce51ef819247ba8d9c1ef236542be2cb90aea6231a449b952dd8b424b72840c2db2101492601693108ab31ce42ac524189fa4902086c031021947e621991f898b7316c92451a583aa46928bac44522e9448627f9120a5b700b496d4bbf80622efa3c4c5a30f1109a60f18268a5b3167c96c4ff781923fda8bfc36722fd45a60a79168a22310b4888535984ae4dda098c13126b149f6348927ca2a70da48a9522783ba489a8e3c1dd238d460e0e99182908b1d1c43641e783ce211241dc1e310754a162539284a047153c811537f8372070c070537d878e375a9bdc37126f30dd40aa834c8c871244321537780ee17ac117537589c20faa441c08504d60124026888322dd4dce2cc85970c46009c1da84d0a6e340d408e51d383b6474a8f8c69923e10bae34282eaa6df0d9c9b6c23326414dae0428081051148462ad91f7083d423e3a1860b211e48429b4c01d002203740c780b2a6cf055c278536583ba159a9b1c1c103760672940c019025e4a029b0c5f707d54d7e2e183baa6bb1ccc2a8813309a24d6e02981caa6b3081c1835357a6ae342c15f8ceaa6af0b5c1608d96a6ab0a4c52d4dd5878a0f246ea53538b7e07fa750cea1058a0b747574ea19ab60b1c6844d4b9d420b1c1628d4a9d43341416e8ea09d7f4d4c75f82dd1a1d4d4e16382c51ae14d368c982b293f327e420683f71e5927e678e83fb1e2d26064c0810913f14cf62888d62a66f4cdc99e8a9f0206267a99ec10b020a264a99bc97b139a04244f0532f88b614146af532b853e0b7a994c5ff012214b41f55315817e10d4313841ea56f021412251e98e521cbc38451e38e8a1aaa8efc54f23c546d627d90bea243053460d505383a605ca60dc1d302e930163a0923c8c8700c416e8642854318fc1504bfd8e82075c8da925c8f130f1489041c983922ff45bf878918420ff46009327082630a25fec1c9253a30840e28c010b6e4ce45f1c3ef181d2ece13780b487bb42ac60041c983922ecc99a83dd037e2f9c5bf8c29038a0fdc6004bb58c96120a0e4cbe7176a2ecc99a85a300660e443e9902f039230242ef8221174d07265f381c9184218bc61483f5264e30020e4c735039218bc61485b30e0218645efc5f505112f3e2278c0e9797193433c4bc58062414c0fb4bbf85a207da5dccb3b16a210cc4b34bb783c620ec85e8844976b2ed45db8be7093230b25dbcbb7090a4caa5dbcbb5091e2f9a5dacbb7090a16d401d932f07320f545da4bb7890a0e5c01d83d522324cbc5dacc01181e0fc46144baf81e204725d5c5b71fe52e7e0c991de8ccb17743324757806e02143ab4b9b8b4a088496a918f03ed2dbe94581f69057089c87647d78b22160c3104767806a4ada1eecb95037e153c1ee8b6f255240ac99e8b9f17360fd45d543dd972a0f7499e8c2087bb0f7461285a5172a06fc2a7933716fe4aa43eb882b175e2f7c01a848707221f443ec87d320521e648178bb50ece2f145e78217057e2efc80982e503f91d9e2a792a90b661c0c3b3931517712ed65d785a504460ae416585e1177e2f3c34e91e88faf153c95484f726521f5c5f14bad83920a2a415d33710552ac62a8932290570fd45f343dd972a30941ee8ab10d3a16942d9902b175a08842f088490f3207cc12c8249179620ac5db4ab187ba1a745ca81bf184a153c5bf92a9044200d42d281f70f2240bc2f08baf267a0fd45da47d798360fd45fe43dd956230942d28b95265216cc0df854f266e2dfc9548be706fa00d40fb878f0f2e1f5c1c88485267a19f431d83dd07ea121c5fe43dd8b4a078c5da8c0507ba1e32994c4a726514cde8158b949563088461243df8b6a41321eec54f07be0f7455852d58b4a088496a5335878a2f9a97bc1bf16fd4ace158834ca1d7127c8754c098b7e16f45d94bed803a04725edc01d02291cc69598ffe837f06fc99a873503920a220dfd2f7172a4d4c5ed935518124d34398872b266e1c2c0df8beca69b15342a7934ca6ab0ffc6004bdb89562f6a9a9d33b17b54d460788114a0ff00b42d2825b20fd4d3e102828aa69b065c29c534b82ca1b5429d5349807243c408d4bed87f22fb29a3c5a51ffd4cce0cb854d0a9e12b4999529f8bea09125f7c4a126512f6e5f383f918011e262a6854f0952)))) (q (q (ReplayFast.packedGroup 6 0x5e44e281d30a2a156ca2588330ef644840bb944714c505e606285850afe1cd40ed80a3015206041b581cb041605e292fc58514d6497c1ba46a594ba10c43a182130442087c2c286250d4a29ac92f943f1389512e06d8ef8a8931ca42b44c1ba752306ca20c0db24e7077c9394c1b80e62804110821f2752510453380950b021cbc532874314ba10c4352834f288627140e990a10a2a156c419877b02ee306c890814514c613cca23c529148a042c52f46a594ba10c43a1872f0e521c2c387865b0cde13dc3528a68a88301cc50093a914ce084c110821f0b0a2994535925f138a189452e84310e8650fe8c1883710aa510292fca5d08621d0c06286250e66076c05180a90416295430585130c72214c42c87bb10721ffc92f855b14c206ac311943e834f182c7a1417980aa45ba0bbc177034e05e2a22c0311ffd510e062858503b6028c054820b06455106305863884171cd48129229039645bc0a8820b004d50fea1f841e8287050c0d4813e99070b1c641543f874213429e0c0fd096539cea1f82dd058a39cc9e08ec0a87f35cc67e82c7256e0cd4688542d8a2e460c8528178a7530a3c9d48a66a6832a9c9a08b0ea7ef445485982849b130eec0648284958b2ad449f84331589220e4cc82931af6250c188893480e74fdc0398d891105369614989489b1350b41144d7f965235ee14989529aeb056480e4adda19e07d254ac0372851220e9fb8883202d26ee210806f130611349168a22910735fc9fb8073051e036c06980d927ca220c4dd8a250433089410c8d7a93774f9413f8d89044a2892441c0370b0a16742bf87351b6236bc1268d7d04fe021444193db1aea072c10d85bf0c4601bc82783c11b4a177c023884320524d4a4ccc99915522a5418b8994933326ec18e8311133126ee56e830f1375405680a8efd0c5e3beaa1bc05926bd50be50d84311445500e50a8983061e283a9f5ca31084a28ea9beca25063e269a02ac055041d362e51382911651311e6238d8a9bb708fc1b84073a7ee01cc80b47e3808e4d4a039cd7f00e6036c9f280d927d6019c113857f0fc62bd46c9cde926fa37e2671cddb19c60b246c94073a7ee01cc80b4c51a86e3742039cd7f18a24fdc9f5940300ca089c2c2858127b601cca17832523f64adca15542f8e5250bca1ec199287342dc22954038162405a9f9caf5052625128fec0870169316ea1e828498a34fdc80b93f71afe4f949f58c5100ca089c39480730ada25bc05a808528393146113857f18a11f3e01d806a8163419401b80b10f9d31469f28af523fa316ca1c83c726e631428fed3db0f9f419439a80370f9e47f29c1cc5118b60f149f98263189d28e64c38a3d270628ec51c93ed83ae4902628cc5104c637629f5d3f727d6500c06d9016851f0a3c887829312454faea018d7f27ee03149f593ed01c2076c195942f8e521ccca1786aaa7db018c06285850e6a0364a1f832927da072c17a9025010a4e82a1fc0d900ba018c2c2857f0e521ccc35585b70cde0f5c1ba92f9014642a29f5c0c5287e036401b942d27d550fea1a80c527ca0384a1c81df2861500e6bf93f7202e00dc87c9402a87b031c05a543ba72a37442028c5ca87337bc1318c54a86f09346c0543595ea0a4450c54339646109458153af82c20d326ffd3af1bca37441fa8dfe9b1336247015431960610ac59153ef80aa4fbaa17c66f06e950b613f942b9bf609346c24d8b9b16092c62e4d89849a3622a14c0b527a3031c9e84c4784c60934623496fa84e257e4af842512dd509e5818433164550766f7824d1b0510be2178b02a6832c8c4d38b17165650740849340a78f1cbc39493c6a84b0f6c65b54238cc204246b447b5a81a04243da542196462c0c59481d9017e10cc3a0841f23ee15729edc1c327b60a12a0fc65f0e72075435088690eea05028ffc33705653e761d18f9ca3f747ec0e391fea3f71cd439981cb23f60c22a0ecb0f163e140c595541583ae5052a0dc12723a9505634281270e825052147c28f221e2492a0cc60f01420f6c65e493b90ee24eaa0ac55d106a1dc43dd88652829505e7e7862f1fa1413e39a83bf2166005c827541585d604f416486a0a82318bc7b2540fa822503aa09cfc10c5e3f0aa08c6370c6635baa07cd590c5e355aa06c1090cc20b8aa05c5dd1b5d502639487330d65501e39c865f0d415016007801700dd500e39a803700d2220c8914d799bf2086c6bc5401809a012c18453ff866a0c229fec74127f7075c2ae53f984020c929fbd3e914cd4fd618c8a00a7e7380c6ec83c51ba14fc6522898b04020c3c52a53c1866a4ada058c18101614d764228118a11b00f49e0504f80ae45bc84682848fc74d7c1db801701924d748b7833b05091e963d281fe8f431e843f1904ea7d701bc39a801721064fac9d053ef85ea083a9f2d3ef0c664f929f7ce030c6e37ba9f6c083030202e29f5c33b22dd4fa66fd862f1bf14f9e9aa892aa7cb18bc6f653e38746429c26188150fcd281e52e8a5b07462982502ca05140e280a9f0c31314014f7e53493a514a94f7687b8a64a7b70cec046916e940f0e8c50353d9863e28029ebc07507d14f563058a52a7a7065c08c53d1810a0a12039c1bd031a01cc14253cf82064f36895855ca7971574084912aa71b41049c653c9a066079a9e3c52f0e114f1634f8fe6a787) (ReplayFast.packedGroup 6 0x96c5688e35199a089c9d0806100b6031418585870b0a1604397873501b6036404292b720ea407407b8159039647ec31180f506920c949398aa71ce619cc337837503324d9c9a04e3595a2161c03985d1049209740ff81790afe4dcc114827f18ee39c472d80db1cd60f1c57a4ad18b0e01cc2e8825b04ba409c5688ccd0b0e05e40ff80730ba2089c9d0805b018a09742c285810e6a036c06c93d1256e38d4939901d15e62a945808159058a10b40e580f51d59448681a8136a17b2c949d28ad2a14710b45804ad1a04e0c2c2c381790afe1ccc3a190a3064240349b991730242049c09484d115a1428e813858700e617440ff817903ae1d0c185825d0afe1ccc806904f0aba20d43b8822727424dcc91f81270252422c3d5908f9596175c56b508b9632175c577504f83ae18948068e14a04f17442c38073049209740ff8179045209fc63b8e7101b618dc735500d88863e362188aea9c2b1d0c9cf855c9963146437345d18b0e05e42e8806703fd319e8b9812714a917462e88a668fdb03e40e545d18ba2296a3d5c2270b0e16149218135061203f482a823f203917462c381791962089c18581ff00b6084403987ed0642262c52a81271c2a29940ef80cb0b0a16742bf80c527420a5c9b98a5d0f521eac81487911ffe00c40168e3518ce18bc2e84e358e6a036c83a940e9c2b1d0c22191728fdb1fb46584cbb824e1d0c8b947ed8b0e05e418581ff01960844039859d131629a42eb829714ba1eac21687911ffe00d401883cd0fda050a658c7290e661acc0fa858702f208a44c58a69062e080452a4cafa3e2298263ac43124a129b68068c8f190a0fdc6434a3994ea10c453643b18b820ec23f6c7770fd907fe0398a39248a07fa62dc429150107fe0398179147207fc533492fa34a482c9274873826a0c1a3f1d2ef03e51f3697787e68c0b110c49743a58e7e21ca0ffd24503fd07de01a81f683ff29740ff83a507aa109ca0943a5842216741d2802d1ffe1e3c81986050c5e4d641ff84111eb24104729460594ba109c302875d1f85181610883a50b3a00b43028fff0f1e40a47cc86a50fc638f2302c22727e23c2a1d2c2110b021674666862f0f9a329c3c790330c0a0fdc70a8cbb208231d20ffc3a50c5e15fc9b9863127ce2974108859d18b632bc96d878f2052114471a81ff1f1932be3178631195d316e3178631042209fc62d4caf88a2330a633cc6703fe32ba3e6cfff25b600d465345d198d207fc65843a58afe4dcc31893e714ba08441d2838d0b6e1f341138451198a3f3471b8f8f20fe17441d38f9da5ce1e3a70dc01900d51f3631893e70e52189439986ad14d21cfc2eb8639079a1f3442c43a58afe4dcc31893e708a2386a0ffc3a7074a07fa734cf71078a3e62723ccd719520f146584e1b9c363f341e28f8e9c2b4d640f3822f27ae32ea62dc451198639a496d90bd26b118c63188a6d086a24aa51cc0730e5228e412c825d0492316c01b80b7016a021472681991c2938be1b5870e9c2b0634a1c8e6b0ad625ba62dca3900e6092412e82590e520a4c4a38037016e02d421380851c9a50f47354a3982f2299c51c8c5b016e38542294c5b806e02d49e8822727e2405251cc037147250a4113827f27e2391a51cc037045628e462d4e1b9eca18dc7bd4a39844e4fc40fa492da1161e4a438d02701a11f9e2e0931a8c63111c216892c883703e48ff417982f2405c5338179275201cc31280c51402087c110841b131618c41ea86a59fc6332c2088f6e8c632974213858101c207340ed81df138a299428a87430ab6441441b8a5f10aa0e4c31c909510e2182c1f2852914d5106e50080730426088410f93a902f2262c0628a5b14ba18943f380e1089e296c20d873f0c621cec5348a6b0cde4f1c3528a5e88371d7452e85810c4a1ccc51c89c5039e386c3f6841b0eee281c0a0812109a1386e52d8a5d084e1cbc39a87290e660f2c1e68a07071e132c8f88a5f08ce21fc1f28a6307b638ba51cc44f14ba109c394862514721fa442986391c2b182c89a8a6a9473296c52e8427079a0e3c8378a5e8fcf109c0e681db03be037c4e28a650a2a1d0c8b9855b036620d441887e90ff20f34851841c8837109c3f387e90ff2214c20d863907fe32ba352d22f082f0e3c7b8420b8746175c7cf417980e61a940bc8291211d05e651293a90d4a01cc12c825d0492105c7a18581143642842138179006e036c05c80851cd505e650d81df018a16142bf872f0e6a1ca405180a9041605e40c081991452072c2b584f300aa188c2268a21209e287c50c85071f39105e3528073275228e470a84171c36423e0f88aa69c3701cc9d486a514723854512841784ba096404a85810e5e0a44a178a23137e1d0c0e990a10a2a156c419877b0fee44840ba8417144205141c684f30b72196c382908f14513856124825d04b2393413f8e1b04262894a1780db1e71306ea1793ea94734ea435280c500e6092412e82590b0a16042bf872f0e6a076c05180a90416428460d944302f206040cc81cb09e601549148a39043e084c70a4a39946228ec2128a38a4530a445118a1b130628a4510843127d9306e05481db018a16142c185810e5e1cd472692b7245205541a480f500960ad2352d3a92882306c0398a012752299c1098221043e0254532874314ba10c4352834f24be)) (q (ReplayFast.packedGroup 6 0x2c5a14bc07914cd07f60948ce3046205020a4c72921ed051e29784ba80f301e49d480730b661ca4399814903fa43dc3558291144e260c031805d143616d42d986030c4a288ca17925103ae051c50a8ad110621fe414b83d723e2036c50f812913761a7c6fe825b199d0a5e31283a10eba107c7e281b30d3e48b20fec291143616cc50c89830e521ccc72982910c061ca431285d7036e18d451141498b661ca43998a5d0292262c9c08a010bb2180c394862527ba06de2188146829316cc30187290e661aac52e8a5b140215fc9b9862514d2262c2ed842d0e7e18e44298819063e338c65793de828f075c70a4145a2ae009a09fd1350c3d01e603985b30e521ccc355813f036e0514149890f128e35ec03c80730c3e109c0a389430d0a0c5c3018625074a173c0a48293078208442da85b3226a07d405b8915044e02846328ccf1946315c65687e7006a40a41be41478526243c4a38211040208a414984270b6a180c312814702931d748a38de9016e096c65f4147861624d41728427111a22448f8894b02521a0c1d285cf226a02dc48a80a106ba31946518c5709b232b40fe80350292051c1d48750828b04fc534873f131624a452e843500e60a5c03c861f056a29540a281fb075f0c9411442b5925210d44948625056a29848f891350eba02dc4e2809d197d0ad60ea80bf02521a0c0a0876d0ee61fe440a8763083a130406883db08b202745319023138906de09f81b727e64f9a0dbc13f00f206dc039429786164fc411441b78c3e11448a380b7036e0a4c6bd8947122a175c21680a1198506de05b8631125229a44e285d7013a330a09fc07900e604fc30f41539ede3ebc1fc8cca827f1ca403381df00c2016c2da85b30b0a160c39793b9027e10842b590c1228e1eac29787070172089c13f8201003a0ad47fe8a45036e2aa209fc1530e52077c03385b5027e26a44cd85d709ae0e3c436899e827f054c09f872900ce2bac0ef85810ada44d42b480db13ba14940508af107ca509209fc29702a61ca42bf806726e6077c2da85830e6604fc1d787170bae2b5c261908b103f15a426884cb0a5e14943bbc12f0901130e09383a30d0e130c40d881f0ffa1ddc88881ab02811eae0ef90c1228e4f4405c47178e5218d60ef856d1bf2036c12d8cca89af3d8c6e780db04b6329a1d7c30b045209fc1d78e6d049237e21d7c1df0e52175c1d780db226a15a44f5852f01422c441c78ca2827f0a5c39480c50afe019c9b981df00c216d42d9872f0e6a1ccc10081a904524e84185904109ae1c3409f93db0e2e1cfc31a81cb163204849f144d78a5e14cc99b8119079734e46a383c51ac904fe9d0822b018a077c2d986030b0e161439787350e5218942b5870d01b60d3c9ed91fb039613cc1b7812126c6040409f876d0ee61f0442a86390bae2b9c8a88b20852f15fc03393730c0618943998b050e7e175c31c885310ca0a5c35186850d062b340d48afc852f0c2c18b822904022b320a9c57f00ce4dcc06582110b661ca43998a5d052e1ea481493811316019c52d82110c061894399873f0bae18e442987e90796429c3f38a6102f206a452a407980e616cc394873300f2054c26b86ab1af5135e149894f128e189448784310526075c9288ad1128620c410087f904520c2c91681b30252107c091894a82a7019c59780730b661ca439981530d562c042bf806726e6269457986030c4a1ccc592873f0bae18e442987e9214e2c540d48ad3062e42f20a9c07900e6352c3a1806100b6019c301857f0c4a1ccc062937302a6135c4cd899d1352175c31c88530fd2219485386a313421a140d4899689af15fc03393730e86180c399904f22e6049c094908b211e06a610087ab0451054e30187430a8a161c2c2872f0c4a0c2c114827f040222d44cb899b133a26a41bc86850bae043431c81ab035207340e9885910a24f8c4bd88390ffe20f44d090a9136e107426b815309ee0f6427989a2916b180c82788b515ee494456548b58b6a113c1d7cdd50492395c1e28e4e80f301cc2d986031ce601e4633412582124672091c3a123e101e64c583c114ba1ca4312873314ca4e0449480bf03b211243a188b9116a494470a8ad123f229542e78831106e08043fc876304524c54068830b00f248b48ce8a450252048c0928107075d37566ea8dc69ce701cc30185b300ce319a3d5c7ab2741396e2eb8fc098cf1ca4312873314ca296c4c587430886075c70a85d714d21ab4190830b18cd338e0948ce290fb06bc43e4e538d56362a71ac4f309da056c87244d9820613626a5c5b3277124be4a88ad5125e269a671c3a30d06130a568c7430ab926de3a1855493673afc67745d19a96338a26cc1cf220604f21d2c73f274506de54d8a9f0bae0e3c72982491b9d051605f868506f2152c397862503aa049c92787bd0f761ffc0db883f083a051426c83d914c607fe29284f282f3175c1d2410d8bae3852039c10d0b0e01cc92285d0821b15fc2c381ff02f2019c9b980c500c2016c56880730ba2092412e82110b0a160439a80db01b238d404292b720ea40740ac80f7039603d4311899b04ba396c4d989b707463e7c7c78e9f1a923e4c08683c909223d442db8fa09cb726744d0842d07463e3a71ace711cb639ac31b83c713592b462c381ff02f2019c2c3807302f207fc2e8825d0492) (q (ReplayFast.packedGroup 6 0x2712541cd670c5e359253cc12314be01cc3158629116e1ca439986ab148a19a432681090c3629ac28c860b1fbe359c75b93d327d20afc7a1412380e6048c5668c4100ce077c314872914f218745348a5b0bae15a47f1852f0a46182c1f28a8d15060f6c7d74a79824631040338dd514f22a1c03986290c3a0e5c1c78e151ca718bc7b84dd580e6048c6208067072e37542eb8a5f1c2b0e3c7b74dd5824631040338a5a9b371ccc86a9281203935f693b93c6988331044c54d799e163b6c2088c8a99df0f6c7d84c41988229a45308683025224a40ea873f159a18a40398729276629146588a5f20de271430e81032586196c32f93c714d532c608486610ec5310656681230c5218ac0398733116e32bc5348a550d0a049c6208929064a2914a0f8a6b226a271405b809d191532be100813520b231de32b830898d7049c0eb830f279d319e100813526e60c244dd9242959b2b345324c659e1618bc7844acd959a262a45bc8b71176166a234c469099e132c09983ba988b01cc394873314be1aac33588b721a92b365668a5d08623112623c38b070e132a622cc4503ae1d0c03987290e662954a04812706161aac9e68a450212297c33588b711764352622c123165f08041908228959b2b345974c41a59a29a2597ca6914ba31d452a4acd824608043998acd10e629a49d98b2e959b0c2c5668b2f94d22974218897914c12b3609182010c5218ac0398733140f04d41849059137707bc1c586570b3510b6100904685471a0c3a182a30d4606ac43487ff2221048e0918a66856b00dc037412380e618ac09183c1275226dc50085db1176435415a8c41076e281c7cb42b58246280452e842d00e64ea44db88bb21aa262c2ed83c10c4a1ccc53493d9056a29845978a5f159a26ec1944c418e521ccc35586b30c9641641914b2f88d23c2482c8328959b0f041cb838f1dbd26ee09a84d10c5218ac399943707764e841848017054e0912091d3a902461ca487b8a5a8247048c53348b985b637f2091c123275226dc03987290e66262c45c8a5527c222ec5328a5d21aa10c491d89bb14d122e64c58123275226dc03987290e66280445d8a6514ba43540eb874308622234530812915a220d443288b914d219ac357830b22e528161648d9691734f642ec88b88247299c4c58a6514ba297c0eb874308622b4441887f9024629540938a051489048e0eb8625148a28140d98129083e048c5304a0ba13a3c22502d3f5279527de0948bfd247a12449e649c7941628144e38f9693af4f243e849c78bae177450449bb8cd61aaa4dbc1ed03d64e824c6c9b71af125e6094922c885f10bc4c4898d021625e24dbc221042638ea4d9c64b0cf924be382867a91731a0c35148b58c522246039861c911b11a482c4837906e507243ec3a31f3d21562098ca28eef13443bb84ca90a33f047af83c51f1520de12e88508f0720dca1546e18d720534370878302e5214e3318aa890a339ac1248dee865f1aec197483d8b661aaa14bc65f052d20de124825d1cdd207e094881b8e7a45ca40ac69f1f811eae77d8ee5078a3b5a3d0c7390cba32c23afc0a106c604143af477398ee311a3b6c52d22851d8e82486a08ec30284081875f8c22147c0bb87830dcd0e9e18e8741074d1d763a0855c8eb7461c0684751a256155a38bc103063a1d0443e93cc8dbf04d4184463582060d848c18517106a20cc3b8877b027606bc8294631825613022e7c6310b9e275a318c103020a2af226cc661021213622e7c10913ed1366679825b1889135e26b863719de096c62044d7987a096c673442f885e271c4e1442f8206041452443a988a60b921d3c10323390e96100822886fb0b9431b81459d7e26cc0a28e0485cb3a846f88ce70592365214bc6df0e361a820d4c1a91896092463541a984b6092c6be414585920b746cd410d88860432074c7a10fcd026e093873f24a248fc31b807d8eea21a49d8407982062602039c07d00f201cc53385b30e521ccc3558d8b26fa0cac0fa407d80f2269c03985b30e521ccc3558079052e01f40338b2900e603a409f89e900ce254404d81d5160602fc0d4805f0b6a15fc0fa822705ca2b540a28aa7077e040c1eb814308421d82172c1d5017e049c172414580ca017c2c385850e521ccc8f8813520b21d74184856d01fa41540de814485cb05043b98763085203420fec1b909e103a64a88b29035218943998b23284e1d048b99421024204a41d084d1162d01f603e8079134d02c628083db1ead026612c825f18ad01f603c8af5052e01cc2d9857f0e521ccc058937300fa1aac594407d960625440ea842f042218940d481fd162e47c44a880bf0a96075447688e915aa24bc1bc8127234a1db43b987b70ff21d6c3b182eb083a107c074807d01a20e9c3f380990ea102c6058807915ea01cc2d9857f0e521ccc9b98b030d5601e439480730846187c0ef85830c4a1ccc59481a9056a207c58b42b58746338c0fe881b03561ff420f41a986160c5c114820115a902c603c8af5052e01cc2da85b30afe1cbc39486251646075c0d48951085e4dcc5818455017e0ad412d80d10ebe1d8c3fc8837083a49842ab873d09ee2cac38680b107ea328215acdd51bd906a603985b30e521ccc35580791646075c57a857f0e662ca43a09373160610ac2ae9251106a2b5440c81a919c6) (ReplayFast.packedGroup 6 0x1ccc0e78105116a0a5c38591e90a4a4efc4a683e528310a5e1d3865b0c9a1d8c96189431296080436f428f8d0604a482486a2821b048c148809b00e6043414782e3052e1ca48374297851e01cc0918291052e2cb45148b1300ce0e5c7398af8852f1ca4086828f00e6048c04d829105c63114314860d08da0e5c14b8b11082e2bda14bc0730e520434147812301360a441718629188a18342368397052e2bac7398afa852f26dc1cb829721aa236473988de852f3114314872f052e2bb432e85190d42149c9b3864b1fd51a861f28cef15e115661488a1d1ce650d2236c1db018a113403380e1244e286c8508a21084e0f6c7d442e3988a288c593860d0547019c592829715e50a3e08681230526026c394894f20de048c1498955051e0d7c49a428f80e63114091829312aa18346bd89491e861e8443a87b30cba24d433d831d02120a8c171410d82460a4404d80730ab226dc350871b021a23cc5828b2d13d64354306873b039e0d8c050851f10ee21e4590828f15cd043639490f7136e01cc62281230c561ccc08688f5160e2be486a85d70c1e11a458d820b876e21f2086c72921ee26dc0398c45024618ac399860d08da435423483b7021a278c4ee820b13bd11b61c288d9159a11b2086c3630c1a1cfc1ba8f4b0bae043454d471b988a1ccc59289e711ce288c593873f06c6435430689e7039e2c9c5928aa506ea0c74081865f25863b3c58a8caf06491a862ac80c500e63114091809b0d421c6c6c58b2d13d62c443068e6d22a91c6e039812301360a442ac86a1018a311438d8a2913da2c4c0828e6d15051c6e0398c45024618341ba9337023219ec6978c7706be197454f46a1964a279c5938b0d0e7e19743af455980e6311409182930e6635ec9d490a72206255448a873f21aa18341b18915039e255449a8375063a040c32f8ecf25860c94657894a88db175c352442ba706096c72342df889a503a151c12304ba096c6b9908d19b10a5e2eb8fe2851f148c236926c82e71ec4995410d8cbe1d8204dc09b1352026c4d3809b00e605cc0918291201a260c0868325219e266c2eb8f08821b266c2eb899d0c5218ac39983a518ce0c2c15189a08137026c5948173013625d40eb80730c56048c3998743021a23c44798d7b15ee2c14062855d106a206414b8ad722c22c649b98d9b09a206ec14780e1010a107c41b429792ea18a43158733074a319c1859377163104366c58122813705cc04d810d05be0a5a170c31715a9043604d8173021a0b7e16f8af4821b04340398173074a0c2c04d86290c561ccc633922d02522c5a16fc42b1605043604d810c852f494456a410d82e6048ca1a937d0656289455381f12815026e0b98123201a043414b809b06160c5c1d28e5b1595026e14b8073024605cc086900d0c5218ac39982df1cb6026a16fcc67245a3f04094908a8137026c565410d83ae0a443128a190c1e043214bc173051f154c227417382e6269c0b98b2902e60a3c443855300ce4df4a198296853b493492542978e8249448ce9173154e2b540848129161e223458b4173824605cc14780671b1505ce147817302460a4414b4173851e048c148817300ce286c63a8a1482e7048c148828f02e60a5e033898282e70a3c03381d70e86048c14888870aa601cc195942f141e1d7418e8835106621943bd885d02e626fc170829d052e0dac50b855905be28722acc1d70eba20c43e0883510ca1ecc18e86610212503435093cd04921c6c90a4297852228a49d6829685c3048c039826104b2107c6d8429d80e63b34317841f1d9d05ce0eb835d020605cc9e68511025228744468a1e851f0a74594829d134e0a3c14e855315aa25bc928428f853a221c4d38123051e0804553831d05c10a760918d7b02460a4c487829d02460a4c4a38c7512850a760918293121e048c14988870e660a3c100829d074f0c7449a42e1954e25440eb87410aa601cc31287332842509c1d0875d074e20d44f48865116e2c5c4fb923d161e4e6c16fc41f0ab10a76149890f128e24d40eb84310eba20d43d9829d12f2252a14ec88d026a2524184866102120a7416f825905c1221e8478067024601cc85e910321aa225c44488870526233c18b88a6910f222c18b8886911322240914897920e0a4c45048899112233c44f88a712023a8446248898526222c44b888721862222881c8eb0526223a861c431282942f6399909d21aa429e4778293112522ce4778291116542760f681eb03de486a847c07302464ea44db90d5070e0e141eb80db083e405a827d2f907ad375639e8dd4a04f0c843574fa180360eea7c9c0f11fe1291e52383db14993d4652e83db14c51d8e09386850ec53b960dd84ce846308c492e4ebf838e03826b8c72f0e660a9c6b883089d4310cca0a4e738bae3852737c105071e34e2736c1df00c22a3272bc14b06a6430a6eac1d70212143c99f4d7183820d322acc72f0e5214d43368708827b075c2ac407d80fa04f263bcd730c5e35c2622c5ef0c3521a60f581ef06051d4682a905882e7075c0818173035e1d4220fc5ef0c390bb639c865d0d4103a643488630ffe1edc20f80e905d9048e0918a6694f344a409d48b7826a31dc9214123824629e424286290c5601cc45b85971889310679793911e3d2b3600a802101712a3639a937094f329e44c54a8786c2))))) (q (q (q (ReplayFast.packedGroup 6 0x95c1298c7084af315412b8d82a223102c1f88cb69b03360412a8c4ea21f36d41fc8db6a20f445c9875103904a16c401a91ba9c0b16b47024d1d9a2e349c2468d1c9c0716947f645a98b52168c70150d38b4a16ac2d88f7aa1870fb471850bd9bde0fdc6ee4f05a17a12642478f04a17b3b8c2488ed88ccf18fc33350a7807a128489250a380224bca84fc63d0ccd28b639991e2945728b42138a2aa11f14bc2b5508b8b3e16a47b749ff83de27fa42fc0330932217a4f1c65713c541262d48f7ea01b10e421189f49da71eac1e483c71da5402639a8d5f81ee11f269dcd5f091a34ea7f5c5cf134d3e367da8af31f1a2bd27dad4310886428a7a5c105267905260a48fdc9e6f3d1434f8f409da33b4420083ef1e2d3b4679683ed1e393afe11a80a504ed3abe07e84b69d4308cc0aa8367069539ce119836904e939be3978159111a0d32736c0db21e5391e8d6914c9c4f03cc32c46e382b61b8a70ac5b31795366e1fc8eea8f671ecc9954d8b86da427a602c4fd12f11d063a09107180935f62fb83e485d70bac0d783309af714a43844867a1a648dc4338413081e3d6a6bac527216d345699b8d1e99c70c743418129283d18d60eb863481d303a48bc4cb1837615a2657c52f0e1931de1a9835513d9319e293914297ef00dc0594b63825247c45504b5588b635725a2c42916892d2631b86331fd92cde0cc90b696330b5c6ad4b078a5e1c3a48ac1cf12292b9e77b8815902a3f1256bc5ef0c311d760ec875c959b08a40268980951b0d545724a1f8c2e166a4ffc88d004d21c6438855a8eff1dfc06849f7a5c21e8a476c8ed1335278e07e8480936b149438449a1926a254c18e890e8763011c1d84981806e01aa4bcc73d242125d67af8fc307ee3e8a4a5d1f10649241e07984b0920341548bd84b291e3004c00f80b291db0c7454d48e9801a4a92467d2e1056523168c781f2916f0f1496945d1878a1742453cee71e120f1476d48a18e02442a44fc35315bd225e99b8d230c6e346a446c73501ea1fb2445c0d721e522260ae8d74910f0c14113830890fb00d40188d3890eb3abc15f8df090df36e474482c71e7521b664b8f2b07f23c6a173c12705cd219608c80fe907f040c69648378cfa1c223dac5c3077d1ec679c862f1e6d1eb61fc8d3e8f53182c92046e38dc613d23d0c60b22951d8e67882c91b391d8632682b08ebf2a9c572835313d11ce63a08b2280f301e44c0471b858e3442371c4f308de1502058c72f0e6611c405846b7a82618dc3198fe28d473dcc1638e948d432cac1b089e88c77442c22746099da234541648e7480f301e408589b48bab311c92a45d38b7e389a2bec1ed04ed15667d18f5f07ea3efa236d433087a109c5804469a0122aa220bc1d328590e9e2fb83e885db1cd4041c0830102072a029c05307750b8e159830885bf1664240429b91ce109446e4297863a283a105c41915d5052634f8fe0821b06ec75f40e990de1b8a058c66d0cb1026e05889a70162026c315812300e60a441498983114a228c4d489a5121e019c86a899b0bae043420f8d7d01d104364ce899b0bae1ccc62289ab0c1a03a4234820b134103a64cd899f072e3852058c073021a03a416f89b7052e107c05888ef1af902c60a4807305be03a414b841f136e04343148123072e0a6c4798d8b16aa2cdc86a838f05c614cc8f4864b20462d245b183e501610b8e59b8b55018a27fc7368e6e853704340a4807305be03a414b841f02460e5c4db80c5019618a447688e911de2c3c57a90d50c7638542ee85d30baa289414d87a90f1a18241718e6d1cde27a20a4c2df02920a5a16fc10d165203a404d82df16450b8600b80c922dd0b7e0919103214e01cc1d3812300e6440c85390d505c218a44a88b0f03aa107c04f82df162e04a4176826104ba1ed455342ed85c602dc66642e3960614cc8f4864b20462c7c1f282e285bf2544091809f00e6107c88190a721aa4ea43999135195e27a405b8ad5020a146c666812704c2481a074c07302460434622829701d226dc065862b0e5218943998b2911da2c0c47488ef1656152c86a87390c7643dc57a82df08d22c5c1db86110d06338c1d188191f3e2fdc41f85dd0ba6175435b829b0f5a15f216fc72921ee2bd458783970c22105a074c123021a01cc14b8c4505be03a2170c31d154d0b7e595872920de27a405b8363014218441ba8c9a81d304345818951017e2cac03981232206429c86a910f27522ca46228b0f0852184416f8b1701d24fcc1cb8451071e3d9216fc95103aa1ce455381290d060a8e18e8cb081d30f0458186250e6612f465782e115aa1a1409380e905d90a5e086809b16450436394810d052e0a8c0ef886d00e60a5c08682a3083e048c14882df072e11b45888af7071e183c7b8446d80e6048c148810d052e0a8c20f82df226a048c039841f072e15640628e6d08da1a8430781228d43455473989dc88db2bb42eb860f266e35ba16fc1df018a11340339147137e28740318a8d020a0b7a151c8b5052e048c04d82911446183c1514297821a048c149809b00e6429c881894f052e0e9e20f8d7c852f048c1498d7b00e6440c85390d50136253c4a3810d0c52252414b89150a6622d48f4864b204625341f2860f05c714047da429782460a4c4a480732206429c86a873f128e4ea4314872f0e52) (ReplayFast.packedGroup 6 0x3c5ed4b79a4de133a5a8d2290d1a3b92425c747265500a60148c22900f05848b1480388ce14a498b46c98d921b342cd47218b5e122436d82d9213d1c66020839c89430c7c25046138b5a4262250c721035a06d438c904a8897003c5f640298052100c5f288070c26128422583c12531112e014862d094230ac2a5854507e230545ff9131172612449ec880d1016200c42d844b2102102c0658bd516fa06643c9c03f010e02ca309c029080612845f284070816307c5be849d1fe500a63098029184e212c3c991d116f91e4e61584a116a21274242879316fa0f448264b718e9215925a8cc1f16fa0fbc9608bfe9097184c01484a1185600ec94c839f07a212142048c1f093a1e4e5f88793182920a62f9859a8f270eb495693d88053184c5f28c27185616845a883ed17fe10142008b7d010e00a442584990b420fb45ff8087005217cc60f92a110524f845d1803d032a0b6405980cb0f25212e138824716e22ea44258bd896e317cc12392a110522e8c425c2d91c2100a62d0854b0a8a123484c93d9005200d4019880d17522e0c40181950c6e212c0594b5189420fb430e85f317fd0f8e2a5854700fe17b41f1484b8196112a423c0a303b60382332c5890c39184e25083c107924a645f244a1985612842da8613184e199461148098e8e1592332c3c10cca472460a849d100d19962ce803b0c7a0f041cc8485174a4f644038811101612ac3cc885b0cca2e4a403c407183d199601886648c271284615861318451f4e3a4931a8c2716742c087d316e218b401f8ba5044209745a888091006201c3cc884b108e07cc2f292d50cbe15d43094b518a961514225840707e2032c60f8bff010e424495080b30a563054293819516a212445c94b73809e0f440374b718b6a309a5b6c40b16f91f4e5d287d316f9201629393648fa7152c2a2863720fe033c40247938a96151431b822104b2112c3c981f289432f942508401183d12865d28c2318564f5c2c185810b3a00d42dc9099080a0fb425087d305b20b749ef882984e22f349508bd28fa7128412383ed0b3a00d484c85830b02384424c8b7d25da4f82250c61f07da00d42ce854b0a8a1c1c25080cb0c6e088422588091006201c3cc87d3108e20a41c886610bc912862ce80352132160c2508b7917f602dc6c8852d0a6a1202250c59d006a42642c1858127c62dec5b984e105b212849868b6d16e2093c24c8e10a7c74a848489023016d4f7e5bd93df16d94f865c692a117214f7e9ee8b788943128487a52ed890a124c60f8c1525da2ffa9eec4a125d94266246839121324f662a385490c7a11729ebcbe50792308a332c2dd0cca20a29e7c087004d4f2e0428026a793100c61343ad8a9615241d653c78a8e1524073845ea76303cc013480588961e4e4028792a5e316c497853ad8e86156a559c449086a2aca9d2c68f0e6d4ba602c93a49b230044974401f8026007c05a4cad9b220b741638d029387328c65683c51995249e4e189270142244a4e1c09d013e270a63fcc59058e31fa9d2c5cb07754e8e34a84d0a42f0cf490b4d9199c20b246c85355a6aa0a1a9cfd193055d4e6e6b58d3f07ea353a429c0c9041d197632e8852a72341049ac83e8a70709ac05b464f8ca6193c39b53818d221cdc32984d2a6fb4c3c8209359818e0a229aac0c704894d0632486470e6d4cfe363834c8f7f044408991128aab1cf428786630d761efc2aa4bc99792072a99ec68b0d12166a50fc615143d4cae2978564a6371a3435552f383aa0502977c67123c54b9e3a2870880db0f4c0364c4998620b2462452db8cd2478a966c68d09a14b0e23c84f4a54b17cc1f552a38b8e1cda41bc5810b2220da940ca9915f149f63a48568906f1b0c41b5261a4fe009c889804d0515384e109821f1c252ed625d8bb50965497e1aa8ae0a4ab192c23d524da7e624ac9aa8a769b4b297c6d28b0e9aff35fc5344fa18b1e3e82925caa7052624d2029c58b00a501b6027806ca48b01041cc52418bf60f9291ec671246f14d4388522d8e4a1cb435541c983923092914c7490ad91ffe1ed86270e76182c28386b90c7221643f587ff09be06c420e4541a60e4e142a052278b6a18628ddc3872375487e4df8a2906b6285a90dc7430e7a2caa774cb5d16d2142c4fe4ed38932440a3d5c7ab1da63b7c1e18ee88c8716bc32150818b4e42022d4c5b10b51429e0ca90a6a11f1d1c84750498c06412248ac1d512291ce639f873883ff1b140ff52158d224a02908c5ab25b5482e3a490f68edb1b143b648738d3221ca903c12f24f947fe1b5921e9003152c40051fb806e036c8a380b8a377170c2cd5095a12a32a6654840308160fc464f51ada35a46ec201840b190946ee64484111dad46b677e8ee1080a323a8a8c38922a20e9a8c3c3f11da9460e7b68cc907f23eb28bcc1df0ad529e60eb8a78a2c3036c1eb5157881e10046444d8380220064037425384a6360c66282511bdd455606d827a995332a41f984051eb532a665483ed1979454600f90d4a2973d7c8a1c40f197d006e009801b00dd44ae65f8fa307f23d7a894cf411c2e085c6dd51178b6a4a62806c5c326e536060e084f099670fd465949efa01a27ba636cd81049e0994636510fa21e3132708c0352545360e1298e6a93df27bc21389f098e33c2410d8e1084af1d0c9cf855a84a7)) (q (ReplayFast.packedGroup 6 0x1acc394872b0e8a2aac97c83d501b6037c89b87ed2082182c340861f24694be67e082231bd14666553920b154a491c4c981b3887a075c3a1855d22e620c40d981290ff22a8454e91f10c4e46625b1c42107a62d8c8b9524783f6264c0338a0f154e2a4c1898127248e2aa49058aa50e8645cc2188a9ca48f264c0338a0f154e1cfc92352ed8bea09bc95b44dd8d7e137274dc41d258e130236fc6990dbd374e74d8dd2a58b1b3c1a6509b846e435a5bccb7922293ad600780689d67127c96244e58bf613941f54ea381160f9a74ec4e52481025e2088e950826025c74e8d0b248a12ac75a4e9d88160f547534607895649121bfd2fb0736003400792af0775025e04b837f21364eb21bfc3ff25f2003c04b839b1d464bec74e40979b2e4ec49769319093a0dfc24281e305ba09a43c787951016213c9e48eb301ce18f404b8607075611829e4c37f0b7a3ac4303c5a70c7a181c84f53b1a5da4c642548eb8a5f3102c75392f90b024ce284dc3cf1d39025e07383830056078c16e82692136025c3c750c985ba43229d6c40b1d4d4cae2db867ea633104c75a52f987fe0fa475152ed881648bc75352c58c964ab62708480a37b0b1c16c82dd1a01344e68982c505ae3a42689cd31057e344a26ec1d309fe4eb48de84dca1031604840495592aa28a2941cfdd0c5e3f7a4aac29512a949be2578118a387273463b89daa32b17cc95f4e75853e39d28a3c1c92681209e2a891948ffb146c72b44df8b0618620d5c5b30c39053e1ed86bf029e45a426f882703561ff420e4135826a1a648388309225f080419551218952424e2db839e9e0b076c0cf4d9b80724ec23d4c43d0f5134765148923142e424c51148139bee125c6fe449ba25e126c40988328ab713ec1ed84df8ab646f426f4ca98afe162c33f42eb86aa0baa644c68f0d65311e7828d1c97b316940f94bd397a610142088fcc97a73dec2058f62900b44840e542df85be321464483ed190d0b7e16f8ed707e63b5216fc4051b3503ee40293650a6207742b6872717a62f6462387290a9a03ec097810d0146498207dcc47099e13440278ca901f60b7c8d4511197d215f274dccad1d360b146a04e059b96168c7024777a3920e7c1e885830eed3e7620284111bdd2f665e993650a62451c5ec805d1f3a44641eb91110afe0efa888c6190b124be281cc5a30b5a3f927cecbd917a607742b687290e4e4d9440292290a9a40e47ce4f019db63c042478d1ea0730f441c3805d00ce4444185831510d246a48e190ad01a6028c81c51c39f863dc41f691c31f6144461e8838700ce444403390ad015a034c05181990306072c9378ef706520bd4145526f88063dbc76d8f1b0c5a0ca413088bf204942b6856840b0806328a8e1d2f90b120f927cec1dd0ada1ca49b288050a622f642a68bd31f3944461958f0a9f3b0f5c60383850afe16042c383e51f3a412e82591111f460ffc65f504b9f8633341f98fb09f3b01748d4806701a6028c0e5902521da0a2a431c8631e9d3e467918f3308323caa654c0c503952f660ee93650a62451c2a691c917b202b40c190830772187c35b8af510a22fae2118b0297d316542c3861897b7164c2c2861897b345340ee880517b2470c1f34bd9a6ca451c30f8531239242525e9c1dd015243025bcd05920411fb609687ed16eb1a3c1824b6fa352066a5b6c5bf0bbd2d4681a8b018072046a57fca1f0e152bf621e8a7e942716bc5b7909e91b710f49d648639f3612347c8446381ce124431e84628f8316d494d4575807e02ca2b8c5750ae215bc3d2c7a5045d15d67ff87b70f1e15d498c47b79f3a3ffa188c9871382040c50942eb86220a7c34286bb05d6218ca0342eb8f6e1f0417547b38f661f1240bc15703ba149c0cf46f78d1a132a33bc823102d1926339866b0b35158e31587368a87076c05681a080532c0401484210c92236c2a191630b6e159c2b281b90e922fac32584a30ced150e2a5854915fa00a432485b71602236c291839f001e10842a1856d0dee1c9c39285910c960fa45bc45438c9200a42db8b0111b6148c1cf8013001e2f7494e83850a8606e40dd856321fa2db4364930f09ea192c941859b0d1a17bc39b46498a96151c3248afe91b7152c2a38afe8c932f6c2108b0127ae00a4324858b0dee06ec2a588db21fa2baa46dc54b0a922bf2324c54b0a92236c57e80290c8e2c042108bd30052191c32586490b221084580916316a2133c0e084f521424b145ba48db8a96236c21085490a9600a45808ca907161bdc0dc91630d92166c5ec852320962fa28b1c7470a4a15925ecc4210a92152c0148b011952150c33b87490aca13845ec85ef0e6e1a3457e4ca98dee06e45e68beb0a4619dc5a88afc97d713c43928564979b149408f46f78ada159c91486f70a4619da5c0c03719512dd65ba8b8117d5057e0af8bcca13300dc9e750818b2219fa5bac40b16e92db65b68c269603152c2a28b00a0971b2441484f296eb100c5ba45dd83be159a250c5dd094138460b0880708fe3842772c1611c231b441a44c1d983a123c5f54c07a50e0f5a5c0c40517012fa66038be9080630ba603c401080e2faa5f6c5b7073a004c2cd4bdd8b6e0e5a414c3890b6620a25edcbe5005216cc9e44bd997b2301c1f68bea97b30fc42018bdc97a7148c0b781bb0acd2f360ad802696f7) (q (ReplayFast.packedGroup 6 0x4062806700c64fd4a03804f070e000c08a85cb27de46a40ed90b9039521269e791e2908f009c423811680030f4c35b800084c71104213895c800321241e993f504c6013c01c8069044e000c07880ed0002504c8a283250e4e221a000c3d300024fd413182ed009e00e40348227000624944b7cc5b1261249600e80b304f609dc119811910960dca45fc19526c921264b780008e9f24c49d58a8e84c7098c10893a9009e098c108800107a21d3c5c080688e9f26341089407009e0e1c88a8b79208209dc84c84752155098e00093f504c6089c49284291461098e00082ed07a216a41e983c10006007413188430e6237441f68de48e63100c45f4263803a210c84a92e10e9e098c20183f1080e38746998f570b7e00c40cc8b9b05ae3c5a131c2631c461cc469f474f8e9e3d62421c3a728211d3e2018fe280030bb49fa83d10b520f4c1e0874f0422089c00186b7000237a47e088431c3e34d4398c5bf00621cc2421c0351ffe1e44817931880030f4c1e883c10b5200046e38def27264b840ca840d1bd5000698c8843109240a43cc8fff000200d470f93531ec51d3e3a783d107a642b47e1512d8b024af23a7c04f22590bb61239427018a50ac2e593f5284a4fbc031940707a60f440278387285a009c176874f01224252176d1370ee60364176542f848618a489b542da84a091ca1380c528562de402785cb217203dc06c9016a857501c027800305161ccc3da862900e64eb2a13d425009e44b480b5425848e4fd403382270006364480b54219ace354c2018d38a83f1b7c07e9058a83b0fdc7755411a0820a1a9fad3f507a60f44a0886b7230250661128a24a8271d248a2541187a20f4c10086b72302503656a89a7061e2a9a9fac229131a0f4c9fa540b88d64fcaa03c1eb0046000a9fac6b714494fce09781b6a7e30dcc13d53ed8d66434e3a2867e9b9f192c24045a9a1a616a46e8859f1b9d4f3e334866f0b3545b601a916c8c6718cc31b9410a2db45b41c846339ec618cc7bd53cb9b52097477e53c59bf21a7c6fe5395a78a3f8a8c0cef7279e3b6a594c1df01c12bfe1e986b692a7254c51346a1869e1d7c35091810d8e2bfa4a9cb29052a254a877c29514393fee063808f0395393e820909495d30d845744cc781ee1d3c07047b19ff61ec2630c72f050d31466b384991fcd2416663848d199d177e6758df701e643ba001c9050006168c4c683d307821adc2ef8fc31bd24c6412e80352615177e1e986b7120a000c2d1898d0782100c6fd8e3d006a16fc2ef8007109233343cc874f0f063ffa126c5c70d1a0efa004c24d0011098e1f68fb0800f4b548c7907e8007000c1e88f7080070f44001800704c631441e88ca30e9f07b40278387006e4f2a003c00307a60f443a781ed1b8e001c45fc3f11b891d3e4c689050c5e4fb42cf83c10b7e177c4219033205200241e88e50801317ac9a98009045d001e1e883d31b8e013c1c390992729000e482862f0b3e26341e883c104ba000c7ff8791205e177c2df8e20800700c41c3804f07820f441e9898d120a318401b825d0c5e167c0038e1f1a6a16fc3a785df004e210c04290330006393a003c031070e013c1e083d107a626344828c6104ba18bc0038cf50e9e42641f88e1c8e9f00dc0f688bf0e9e09d2003c3c1000d318612e859f27e241fc7ff8c611942001e2df92d5108640a400353f18c5e167c3c8902f0bbe16fc70f8cc388163182482c3d307a22f4c1e883d3009e0e1c01b93f1004e07b41438285136e1ca40de856d19863d8c7bd8633113a10fc4824cc38b32161c8a88cc2a7e3021c6618f631eb33d647bd4cc399863d641f68fb699873f341fb8fa697a72f4c66b8bd327e2330a7acc4031eb14fc65e98403194d4fae9f5832a9eb30fc47ac53ed87a238829f5c3230d1e0c229d8c10d26fe4ec29f3c6e30a794f8e145807318894f8625693d2a137164484d53dfa6d602d29ebcef7279f100c78553c981820fa29d8c3870766166c34893ad099e030c0138473264a024a9d6c387076604bc9d64ef19df60fb477853ad899e11dc2cd4e138442384a8a1c401228520a63258828a6333f045b68e32a5f709ec042827481134a7c044828aa5f34dac93052478bea09bc30d5199843e1d9e2d8876698eb1c0494d4b63a04241c488a48598e024afa41ccef70c6e3c22112c225043e37e23aad05520e11cd690580688e571a3435946398e8a1c2c39691e28bb3031414541b78d1a133a0d9c067141e06dc1128aa700ce283c0db85d91552482c55289930c7206cc1914639954e019c50781b70bb22aa49058aa50e86264c21e8ef722e62d8c0938a92836f2a7455386271326019c50784270c722aac0db8aa906560c7c395875515491cae39f8c7515262d8c77b41b7954e189c213863915561cac4c9805d00c6031446188c124161d145528743036e180c3078a4527420a2c820823504661cd43978027152e20e40a78aa30eda057c27984f50a5203dc6cd933701be355a41cc72f1186230427b850d0e1249dc54f41b78c4e06da31cc993154e1cec305863910b220e48cc920b154a075c2898256a333264c0338a0f15520cac18f93fd154a113477d472b9326019c5078aa70e562aa419585d9063e3c223ffc4270ffd1cae553920b154a10f4553924723320c2c3478067141e017403180c51186) (ReplayFast.packedGroup 6 0x76421a80bf1152145443cc09d10e113b644988dd11de008400a838907162e0443c9135115202cc45288e30d8a149427648a5912602743138435017e0e1c1c4838b07b605345bb8801114a048409484cd11c121e646e88ef11ea2f6c39d860b175a224c010801507120e2c45480b30a3e027443c8cbd17bf234c5b1c3db16c52eb6477860b11ba0e2457f8cef11c52bfe2938afe970307544524b63900e238a595c1c10376067a58fcfd31eda12347f04b03891e358a57fc15723d528f61c2838910cd28ee16c8d96946b4cc482a80f9023d194e329847a93833bfc6f882cb1e750006000804f138226ec0628070944334bc6e082dd1e99285650a82d91a25285650a8cf30586336a50ac2c105b6367a503c1b31b95270600092e893774d7c145499584664fc24c3c6fb0dde1cda4aac26d06e925362d9847681d30d6c07449478c9e1202491c5c70d320eda26dcf5f1f8a12646a943bf877e314c0178dc4877f00b401a8c9e849b171c34683b68433384c10c8c70836737841fc8c56800732b46e940018002136c0d9804f000609348f186e90b664b6c3a2898d070e248c06283bf0515248e9d488b1143e43545d6856289b706cc001898d09b6248c4aa8a3c9247013c0d9800309b64ea44c6800107a601a401b8039077e0a1c145826d038606f40cd81bd24524ea41198603144a288c4df921f0a2e347244bc30f14290efe39987290bde50243da86ab0b660efc19144db8002031450b93e30516352c26d48398bde17c439b41b3800626340d98a249053450c8a5840919451ae60938317247d172e2bf92c88367000c0d983d3062a0ca441c44dd8b6245b226dc04f070e018c4db93a1018a08d414580270e664eb43da44c7a752026c2ec41b3809e0cac0d943bf87660df634c8a06836721cc3da83bf0516171c8eb400380020e1c0f585cb000640841be93a90c2e185450f869325b606cc88a437d8002187c001800109ba40841e983a116f2445422c8699098e0df40b792a509b625445818a25163e10a41ed86b91f4d136e4aa84db124625344a383db084e1ffc35cc2211bb9136e14a8a1b14424c5435c850707b6468c26d437d809e000c03480111fb600041e9837d0b9f173c553437d96f22124810882906fa0bbc82a89e320be1ac4750895312fe0c7444b497f93060a5448748498b66211e325867e90532c3c4d3942312a61ac485881090d4335a467582c71a15173e49a8295141d150616982cb1e8914ee13e91a7253d137602780031d69135e1b9827288ef43545ef859a836741644dd8134821b173c4bf810b1329000e02785cb217207ac00083d307a20e1c03180672042031450b83330006135c9bf810d01c2077c0d980270d0208d4399809316f244544148477108e1a8426e8541109214ec5874849947628d44c38f4b13811a8630b93b08a832de426e85411f7e18dc66884051ee915065bc84dd229618dc884842715f511de0b793248367019c5bc80fd009e00740f583871b3600040018067109244dc1368063018a0f4c26b80e103be172c85c90210666285c1e891150d3211ac23b8475275a4a942d986170a8206cc1be82e50d423b42424c06703d6000450b87330e522de488a80fd275a2d8c2d993b68d6b3f146a98fa31bd22edc73244d783d6013c1c388490155000e1c3804f07a607ac2e590b900c6019c81080c500060cce8d481db03960384051902480070ccc08c80672042000c57f84d701360ccc03186b495ff187c00046b58b961ad49a890708667000c00080672042013c2e590b907a20ccc30f84d701362bfc59587370d321ad2595c6e90dde12ea57fc6f50df612ea26bc68f24d50cce001800100ce4084031804f0666135c572c68f0eab1d1435944d7809e0f4c000806300ce000c50b80c52042172c85c81eb070e026c89b8755004e409494f81592366072c18280d90d26166c0fa84d71027089450044d7844a289499b84d68eab40842e5823f0d6a1d545bc4333a04207ac1c383330d62026c89b911520e2416432b80fd004e08fc1594333942e16cc30d40038002019c50b90210b9607ac1c382f70666000c35a453ba21208844098cea89bb138429d400380ce000c00084dd142f17bc2fa913689bb408417b81eb275a16cc30f91e30655000e033902105ee018c02785cb03d600041c38027285e0ccc00186b486671ca404d8073188a4f3c355400380ce408482c8387009e018c0f5802705ee172c9f7830b0002031485c83d3226e08ac11f8cc703be076c0018aff20b2116419982910e86286c4df8a1713064414218814b143a05bc26e8a208667180c1c389e9134e2b941ab8b8116560ccc7f58b0f108e3d2c3838d2c86670d5c0b78b1f01420cca5c0c73d0a2e03a257fcb230522288a492cdbb04b6325a176cf41044236ea001d05908b20c2c53389c514ca297452c898b0e864414218814b14be05bc26e8a6280030f4c1e8804f070e501c176800100c6000c0138ebf024644dc9b58e4e9093013c2e590b9018a019c06c80f716f1000e000806700062de400193f50b9620ac17b804f21722bfc00080c500ce0bb4a03838701ee03640ed832b124a44dc533915904f608dc4248372924b09fc13b81228007000c57f8001018a019c1e883d3131a50ac8a683112841000e000806727ea000c07980f101da4fac0338b788007)))) (q (q (ReplayFast.packedGroup 6 0x7b40f5828503860d3447588d10e864c7418588c1053e38346ca82931146505409391d51d5616942df85e11fea4c2a29fc01f11c9116e99f836e8427084c44e843311fd0de60f681eb0422004c8914213803e0de4109889a86f3007c224843511f9092e6ca8da90576339a109c431112904ae35d850707b6453a03bc67710d5007e0f681eb050a49fc0de8729136e007c478856900ee14bc0954077936e07ac0f6927f0e520a140de801f0ad223c403b852502572fa446d40778026161c1cf89b703d607b493f8729050a06f42cc9151003e15a447880230a7e120409587730afa425403b88bc8257161c2ca81ed0c3a1c1c13940778a8e004c2c3839f136e07ac0f6927f0e521cbc14281c3037a16648a881ef069a007c2b484f711e21ccc84e81c7017a18942c78421099e42cc35f855b08b601dc1ed88cb112a23544558379025607440a5878710d501de0f581ed077e32d472f8ddf1c5a3e0c12580770426011c2b8455b91e222b444c88cd11f202740e8812b0ab51afe46b88af120623ec35f83db1149007e39490b703da14cc5f4801f11b71dcc8888122803f07b495a801e91b33d246de82c71d19234e362870c9193077c4224777890a07d41cf8f008e2b00ec3bb46e783ba14c40ce46e58dce1c5437248c3a0824e8245dc195010e457a459c4a9223122a624a848f1e0522162df85a5042e178243ccabb089224e243bc68b0b99147681588668a0b141428e851116c121861ad8aaa9003074c28a843f10f11ffe58790ef12911ff64bf89a68fd70054335867324e9174600185d102891f1e8ac81c322391f1613592168b271a1c2c947a7a81244da3c5c72f0e191dfe3478306827b1a1409e475ba01e323235ec72d0e1904f618b813c8c83324c1fa8c948c1b27e47978f1f07ea3d1a2cbc1df2181164e22d86308b1b075c9e6458586320c7c554455b829a0f6c5bb880089ff0fe479841f78b6207da276c6b11551119679183c51e810f0e42883c307923e5a215c5490a8e11921c5c17703a21dfa1c4c1e30b5617a492c81f8870f10fc0ec875a870b1c1c30c437b85b20b5c6b44257a46a095c7aa83ff1945097e8c1825f1eaa0ff465143599db60ae474a42e99cf60b1c786425787ee095a14dc2d91ee5097e1fa840f196d095e2088cb6845b16c47ff41a78e5a1c94357414fa21a3dcc6b4848f1fad009635680218e5a1c2a00ac8c3004a00541c583890042201c47188a911ea0d8446e887711dd00860128015115223d41b08373002a23d45ed81a711dd0056477801511c62e041c4838b0a52237c27b880711a60094454802111ce074c46d88330ef61ff4461401591de23741ed8021053600541168707004a22a447384ff03a6180c2c285930c4e1d0c46d861d029e20cc46987f70466105404a8272845b0094454814d0042239c27f81d3002a180c46e88850b0a164c1bd8385070e0e241c5829b07b63d5c7d58f8711de18743138743048e095c0a7855b0b4616f446986410d7a08cc3c58e630f4e08b2010c4ed0e8e077c2b488dd09da008447183db0e8e0ba200ac8dd09da00543a3802111c60f6c12f82e98a5e237c87b8385071223641c78f5484bf28f406d9178804314945c0401589da097c45d801500ce22ca00ac389070a008400a802504be02e4227909484bf239c01288a90a2a074c73988d311ba10942ab88330ef620c4410916911c62e0429488df1cae230a012c25f004a44d4473402589da2374012825f11de189c8a684210e86238212fcbdb09da097c47188f511de1cec46e8627004a03148bf88d3229a10840568385070e0e2451e84f70c160f6c3ff814f1f123d6c47383c5089a236212fc4ed03b6009405680c5070a16341c4838b0a9e2bfc982815703961cbc7238bdb05164fbc866886114d90096276825f11ea009445d88dd018a1614010859311de186c30682e904024e842ec916f0e66165c19a83030642026a12fc5850b26187427688dd004a22ec062802111de183c1ac836b116608048b74025804a22ec46e85850b2623bc12f861d0c1e0d661c4876d11c622ec1ed8f2f071209646f2425f91de00942c2859311ea186c46e88bb0c1a00841c4838b0856097c1ac88d3100e238c1ed84271f524e2465e442b89da2374010859307120e2c79787c5048a44dc397930508551f1646e838907162d8a2cbc8bb0042164c1c4838b0f8a370479782490b2e39323e2c389071609641ac8bdf1bc9165e5b1824488570f6c47142e9916622ea012c8bb116600842c9838907160094122880706d6238c27688f5117623742c28593070a0e1c477861b0c1a0ba40cc806708562362174c3892775009627688bb0b2e009489b872f0f8a0ba40aa92b28f8b16142c9819925be1dca174c4ed11a60e241c591370e5e4c1447180c5050a07ec394834f11922374461837120e61f143e387bb0fd60ba44798cef0ce2237c280916899df16142c9861d0e1133568de8d12975b06f45d642f785ee083a663c733050d32b670082c51d7531fe1fb8fa498e338046cc82bd1b59316e63f8cd4975b09141444b8187120e2c98b48a5a282468c42b4893891e3f62438c23304e513b64778893052622ec46e8627086a02fc1c2838909da239c22981d90e86229447088f517b6144c84a809510e1238646e838b2046454c47188d309f6053a452c7431126) (ReplayFast.packedGroup 6 0x32dc6f4476b8ed60ac265ec5fb07d532de07390c8985b1a84614c2dd184b0b1475c4c2198420b4415c8d089843346c1628e78982f0b141688e7a981f354c6f482c51d4d05760ae8c0982b2009a344c6af0d120ac2264c4c92335300609680fe97e74de41a34b6399aa2d8c66f4bef861e39d211fc23f02ba45f41444be78b6a00525f0c33520a92f3e3a3916a95fb109c57e4bc3895a3fc2097c4cf025e046a5d3c03905412e565ca8ba71ac2124c69b4ba7890e12246a04b959a7635b25c0c2dd1da52dfe1f483e70bf613c25bbc1c911ea0a825b5c3d309a1171e2e383ba8017002c5c04b5780162f8223bc00b08ed2d460058b7693a7002c9cf498780163fea29dc00b0a7520e60058838928f002c4a3496d8016261a199c00b0665201600588048ac7002c2b148e180162d423f6c00b0fd923760058d5e91af002c9c0487f80164d32041c00b0105193e005864e90bf002c9a047d980164e923eac00b26e11dae00591928ecf002c91147638016238207bc00b01ed1cde00588dc8e27002c8414551801643a22a7c00b10fd1536005871287bb002c46b42a18016410a118c00b2069072e00587368393002c0e541c58016193c9de41bf91e61aba087c00b02f6410a005c1c5001610141ee400b80160f045e7400b838a2f3c60783d317e630940058c17037e123c08781c90ece2e9a087c10f185906fe3b18c21172a06fc5bf8ba701b606545f3410f838a12342d187890fb21f543b5884f1801002e5e78c0f184a0f4c5f98b6b038a25b43b18c210a9a15442a7845921d62fbc85a8c2d172a2f0c01984990f12274c31f87d10fb21f5442f87af0ed6213c34f800b0542043c9288127039e2d5c11881409803071424c803302020e344b68763184215342a7845920ba427c25b934a93a707143b18c2121d642d461689d317852f3e2a68bce97cf07144b68763184215342a78539016e121412391028ecf07144b682170ecd07165f38cb7181e2e9c3b18c2117ce00ec0e28c25181216d41cd83c126762e544b68c32838b2f9c65b8c29181e0fc460081c508162dfa65bc54d18190f761ee8b7e996b1e4464ad02f25a50f762a783ed07b9274e2d689d29823162c33e4bd795420e8c54e4ab189564f4a4b6cc11178625b45ca80f117ae1d8c61081970f464bda4b6c96d185a0b745d3496d974e25b45f38bd70ec630843828c11095216dc33f864d178525b6612838d12da0f0499a8ab092db07246128217196a32543b18c2121d6305c247896d09b932d665a8bd6992b2f5c3b18c2126662e525ebcc950ec6308465e84ad17ae32dc5d34cbd98221d8c6108ba7197a06fc5ca8bc31f262dfa65ec2d717ad32de16b8b94992b30b45eb82d9174d304660882bf174d30466088c94996b1d8c61087050a9a153c0cc853c992b2f5c64a8b94994700348f24c958ec630849998ba7058e30b263cc03926a1274e16490c48a17142c28b84fd13a5317e50c83191335312601c81148ccf16bc163866695632ac45f94c3380622e6a4b6d34516fd258e4b1850f12d91636094858c9827089c2ec4c11858a2e9a5f1c5910b0618723b1c76318020fd45f38763180215345f18c0d87aa113a3b1d3270ec5302e2da861c97f3003497247638a9e42ac614841316fd1a1e29291788c631a1c318471b8ec60b7438d4bed801e41ea5f0c03723952f7e114807097b712945fa46918d2204bc2664bd18a26141c560450b93aa142c5604bbb85ba33fa5d9c4490e812e861698aa8971f11bc08884b29703015c9ad416182c21b44936847f06912dde46e819c96df23d40ce47b38f6641ca5b1cdc30592363a57fc0af014e188a536c08517651a4626591f10d220ac251ed28b03e50d0e2da907682c70d0c0b14a1f8e76182c9074a158e661ca435645e58a4615a40dd816e8bc70db40d14593808203cc252811a8adf17942b785e288ef170c951407780ee164a238c4710c9a03fa00ac01508ed0cce00a8332929b00544a649ff802a4f3a4fcc015143d26de00a91ec92ff005484d4949802a366a324c0150c91240e00a8bec91ff005484c46c9802a1b220afc01502bd23f600a8b6e91f7005493047bf802a1efa47cc015235523d600a91a891e7005499e48f1802a4592477c01513fd222600a888891d700548d848e7802a474a472c01524ed1a0600a86808187005406148e3802a49d2470c01520e9237e00a90d491bb00548e740ab802a02aa46dc01521ad1c4e00a871291af005485d48d5802a3dda468c0152151069600a81a48177005405d48cd802a4092311c0150c45232e00a901c804f0054013459b802a166a463d04107ce35f49ac48c198660b7463c48bd9892317a458c01500c64be407048af823e0dca456c369231122ae1a78a14914b15449a048a38d8a35ea2ccc03525e115c62cc8570845b00d4116489d82b64b0a44dc68925b51f1604287c486ff0f3c1bf489980522e3a44ac02917c1223e0148c1290d700a4608478780522eea38bc02917411b860148bf88d7f00a4605467780523032312c015003e444a005c5470015165628586e08b1f075c38b45718d2642ba2adc31d282914fe3a3918c86f300a45e8401f83d607b49d0801e842733c415d8d9c803f084c00f8452842714fc1bc89b704250de61bc89b7111d0de61bc88b124fe1ccc84e88c706f214fc0f7927f0e5e)) (q (ReplayFast.packedGroup 6 0x1cc46f8a150c9a19a49bd426181b206a402b805b00ce031400f8055010a1f143b188cb01ee09240c0819903924d9c07a930d1bfe09749cd826115360b4419ec2c51d010986033899b003e091c11385d915361ccc03988df021219643358aec84930214030857a8353015c123809b0bb20814100882b0352433c14e41a9848e026c2ec8201040a20ac89b80570b52016c03380c50422007c02a80db01b202143b188cb01c603dc0d4824902ca066447c93230f56266480c863327ca503c12e8bc5092a224a124c247013644dc0428061017106a6731901515e905e66288f7082831a9c35481ca80af05e402b82490452080c100820502820f04130898103510986123801f0d5a1d620bcc2490452091c00f86ad040a031450b89390d62015e1248229040207ec0a08057048e35fc29d888302f1015e1238261048e015400f82490d5a44dc0468229018a080c10081410782243437886fd0396433c19e80df0392015c453433d83960f042e387aa84b7270c12d82e19bf2372c1e28dd6849305041e09117044e050402a8247067a250c190924b121a1bc437e87070e060924024804f05c20a141b5833519461742124d24b07820154123806b1302004401c8775201a174482b82ad157a0cd41244775807200441e0828b0ed6072c0de80030ad2093422a83c2867b089c123809b050e01540448335067a0a2c06485d902820f040358039121a1bf438181cb064a492c49185d089b300dc5364179918205e4927812712a21ef43ba92f2828305042da9299116a05041e882470b6a13646d68055152a243456a870314592a561238205040220ac72681a9952a06a256ac01f050e243443b85f51bb902260448286916b091c04d8055028216d426c8dad121a1bc437e81cb1af622d400f8227064a0a1c34b86930d7317d42cd44d98282091c1304141848e050492686b9003e091c0628a17128608a4356820509b1250e12382271ba11ae60a08247249a091c04d81410bb20814100882b1286091c00f809b018a285c49c80551536433c57b86b90cc2197c5768af90dfa1c1c25881f50c9e00524a1c247003e026c2ec8205018a285c49c805b226e050402a80db01b24bb43b183351536051472482e4916b36ac12d8c8a8eb317d413e84d992721ac20a0c14109b2015448687030d611b9e00e813689b30154486870300aa019c113890d0e0e019400f86e709b212ec9dc84b101e626da373c247116a0a1a26cc53b048e0154486870727723ad4044836b023105063ac806709b208a410081408d73324412d8db2828307ec12380551afe14ec44181a9011a2304093924f0f7a1dd435c924b128636940a18141020224540ea86e7129d250e08481429183250c1498ad489b3091c04d8227050e015404483350516031c0e3801f00ca26dc3ac805f00ce35fc29d832524960c2434990c7118213646d2879b0975230602a8247129223042588111188b1c1c1ba48c180aa091c08c836b0c3d1d660338065003e091c46087590d5a4f7a3becdcb19d612546fb4759848e019403380550eb2007c113877d0a7642347698c45050d3b4e02a92ed06d6491c2d98eb49183091c032806701364f7a124c24904b62302726c01f0bea09fc726493d887a24f2768c5b52625311603988df1136311275ad24b00aa091c25d8da50212053c5f086a086771d9c0c4817d1231023619d808d253d1326565830f1335015e02b84c88187232c06180928c431884360859a9ceb157c0e54e63a59e266a72fcf371d91395e2e680ba9af714ec1238d7f13420c746bd46ad8c561ab23bed3d10ef91726820825685ef172417b4e4d9bba186a54ad40d0a760a4c4a1830f126914ee4878293134d026600c88fa80ab015404c82470a76374454a419f838606f40cf453b8132091c45a936b270e4dac01b88fb048e036489b92ed0a76056407a8ced0c3d392631b8af49c8f063c0c181c89bbf09846cf4dd1818a285c6ef4261942e302a02ac05504c236ea674c14f1b492af66748dd090f321e455e4891a26e285c4484e2d9a96339a356c7330e5201cc04d85ef188a27fc3564e13a26a114a706d36b270d370e02792e9137524e62d9894d1b86186a12cd12f0649015612e825900aa3d0a48cc1370391015648c85f5048e24e40628ddf00aa026448c8939048e3834486808525da007c06c8889119614ec07a8cec9c1b013415a40559272031448c85f5048e01546efc8910515015649c806700a90aae155859a80ab246404c8939048e036c02a4cef99de3cea02ac08525da09fc062801f006e036445881590a76233407a805519da4b2a6eec8f307b9374e3a286ae9ba312e46d24dc38dea217a49cc247013224e448c4dad9b3e107c9b54d9f807e02d248cc259123124e601b938e924b0b546e1491984923922476c8ed15ed244604180b484170f1c105490d848e187a130c2611bf5026604c8924921303c401348478b6e128c423410b92222464486810b121124660828109122524464888939020624626cec1c701fd366e05d870889a7188c2694d8f82be13c26bdc293154d358616882d51bf9357e07a81369a970b4416a8df08dbb1b7436d8fd09a83048c1454d3b81fe0d2c1574d37a516427a68ec6230999344e07a81c899ff37a47e282c71d4d33be16e8d2a99ab0b747a24cb79f8a354c7dd8cbf1f86) (q (ReplayFast.packedGroup 6 0x12dc25d852b09052fce5f9927a9d6b500448c414b8296484a6ccc2d905863662434c30510d223324a8c3ef1f4a33041fc8f6087df0fbc4a84e999336040c4ee4939891624e47b54e8184ee0cd413d4e699b52137476b4e4d84423bea003cef71e12322c0038daa9c970c6c508cc5f142123c643488f09b7f0c7458844099a9636fc2048c849c5b16dc99c4e199b56137476d4e0f991640b476d4e0d87ee3bba11dc01f04760d2a6edd405261d375e2de80069ba307d499c4dbf9a963b72200c401135536b64f38aa506a62b8a664c159015531de1569215055d20a69ab8d2d1b760b14745479d8f3a315a155c82919923efc2028f6c847708ec155834890c3218454b4ae998ee2ba2267c623099d326601193ac92473de44918f691729251e07b894692a3326486889509b1b1a343aa4d87a76629a26bdc0df01ae0722413c827039535de3b68a8a950f2a1c535492181c20ccc490488d911a0ab26afc8f325dd356e47991e2994b23cc4fd86e903950ce619c82ae811f023c1f34c9f8a2629aa639c33910fd0876397870e842b08546d08d77043a36fa10acc730446085470c445b88b60dd20fcc92d03f10e261c0838899333d848688ca498e7383c10b8ecc956f007c0d081a3007223d2285cf911e7e142c55b425598b209546c34c3184ca093c63940938382024c4664ad986be2732514c01d011e21421abc357139926a623f814e868f0d2c0ac876b068d09467258c9904a236f248cc8cd004e072407c8308913b009c987889c91af0074987440194520c4c56c43ef88120fbc2008c9e90a31c4c48c43c7a4f6283a1e1c85107863d3c1e38f6e8b0b235c9d1859a863f00cc618431b8b0a0c7c18d89a8863f0c7c5544b7380762dca1d9c69507650c7e18f89929a97455c77c8405191911e623c811e9a4b19c41cf4cb9846203dc25b4c719f1e3d941e28fcc85f331c471b413785f204da638d0c31c450ed61da802698b7007c01349eda7320ffc805435f86ba0d7c4f64c518d1a04da622c199188930ee17c8324985b1a641924a9581b22a525f9ce2d1a960b4c6ad4ad583520c2255ed311275a481a54ac0d30462232a2d8c5ad0b6241247034177a14a05da53cc33520ae2dfc300464f90be193c25b4a2390721872502c3f51f6127ee47986aa933339a47f1495187da32e2368c6d1275d15ee0c6857a8c3716cc896861a9243020c05c40f582b2072407a834c921b217c90e490b92420c3c48546e7802e1b9a39ac64f21c90bfe57c8a9b0cbe2bda148c9fb1dd1026e0ed819c811b1bcc362924110cd01ce5bf886680af037406a81c880ab015c046801f00aa091c9d4913727421ca4397807301360a442a742c98352072a153c72d06720c12148c8df11360dc41538bf280a30a1c1448051041d026600b809884b736cc6c682c919b907c68378452811b015c12393a9018a023402a829103b61cd4070800103e20bfc9ed84c703921c4c919825b003e018c4868ddb119907c612380572752031439a808d03e2254417fc057011a1cd412393a9018a0a440ed80e1009a0bfa39ac057048e02149c493a90522076c02a81810e2602a40378a050e6a11b400f80c5039223343118d5f032602344cc832318424f2c9f2940c940b091c02b93a90522076c062805503020724042801f01524e24466808d06520c549e580fb08d9258e062895185160c8ca04433d9b620cf4692490d8e8a03141ea805d2082219c38293b90d621aac17b828a85ff48cc2e442918522023480b4291848e021401b80b884b7096ca1a41f186520c5414e408d80aa243437886fd048e023402b9313275215fc03980c503960a2c0f8836f25da076c4a880e083e3091c02b93a9018a4c4c039828b00aa243437886fd039615fc3818707011a0cd41b581f10d1e153a0f8c24700ae4ea4062828b0396266419582ff052207c44f48c7112a214548bc8b2285ff091c02b93a9018a0a2c0e589990a9e0bfc0e481df1446258c06e89bf0142145462d4963944626641238a05145a11b44b191e0945b428c3d14a0585ca10f45124999941e0a44553496984fa0c224b1c515137d254687680df05fe07224a1c00107ad083e2a8820e8d23415c3484939892a2e52491cb9509323de241ec0ff004d1b2e396883d0be21b2c2cd4099801a0262413c8270d2a166a487ce99058a34fa350c6a1185a28146fe48f9828a000c1e482e49183126466743b38766173245ac96309f213f44b4489383ae243a441c9ff142920ae23b90b28f5b1eb46a747c59872310c1fb8c3a8eeb1dd424a84971dc51dd676e84991e211d662498d208d5b1a7c7ee46938932125c7b6463388ee0eea2eec36f06ea1bf43b5933e83531a5c349859a80af06a402b901684c310f4130443f803e18ac3148649277109763a2801f0d4e158c4ff41a98352097421f8247006e50249ef457b9b2202d409b80828a7717ec0e5443f848e06a401b82272851098621f895e84bb015c80b8247013638340d4c0570352405a124ca7927f506a60d480670492097493c86b084bb019c12382270bb201cc94c424980ae091c04d85d9040a080441580db0d6e2664785825d1b5506a602b9017035214ec02d8067018a007c02a80db01b202141248261033223e4991857a8ba31d242b5457b8bba3ed4428453b803e015412393a1226e0814100882b0e5e) (ReplayFast.packedGroup 6 0x1d6c7c183f5190d21de19584850fff0a5c3e247fd938e280a3e2c001114e1f12327c29703e9038600080e10c9e1a74767464f81c2193c3fe85cf052e1ffc0848d1e81c33cdc038864f0d62502407084850782007c00087fd0b9e4ea413b82370c9221dc44b87c49a47348c6d782c51cfd038679b80070c9e1ac400f93a91f3a192422980e112fd3e7635886710b95225e18c88969e6f193c038848507820a5c3e2cf091b56393476d47ad8f8a1eb41ff84111a65273e2d98f91139e1f32327c64f06561a740008ecf8ffa173c3ff81091a8f34e461f8d471aca33ac83f82212525193e19580010c9e007c9d48323087e050443b86491b4617f413b4877841a21da327c32b1b8a4ee425d84b71d9e1d24291931b0c9e120a767c453000d26564ca82769c9b015411084dc8ee7285c3b94ddb90721dca692c53b07c9344e118811a943738b4358467f8dda19fa4cbd3750b224ab24a9c8812741242e3548f9110b215a4227433f81be035c3478eb51af6106c159833f04f117de46691df0392054429e459581f2344a272c53b07d5135e2939262878f24542ca430d86320c344cb40e19f561d2407085891f2243b2070c5b30c3223542e289fc800f135c003895301c2024480e40e189ae17dc4a9400781c2001c26b85f30f8216d430e84e51e6e436c00f930f003a024462482730dfa1c0c4fd832b052e39341e344e589ca135a3bfcdc71f3a3152272cbed261d03862728001000e0f5c0388d83018a03840ed8c491aa61adc7e08de904420c42272c4d700020f5c6ed40078efe135c692803b1216165c2728d2516e63ed4003490b97da01a402688428eff349401d877f26fe11b40ef82970e26482c037477f9a4a139401d8069009a086402582971d9e1dfc50d8a0d086a242a692cd250b2e11b2692c4d720822fb49878bd300aa18dc13b896e89cb135c27294050bee01c2272c32b09ae0c8c34784e500c6250c69284d72082407613b8f4c9a4b1f0469291e28bef41041d3913689cb0cac191868f09ae2fb42fb874909ca15922fbcbed0bee135a3b9c671257d17de820930f0ee609dc131453b8bee14ea80cc9a90d41402e1548308997b32f49b087d88287040c0a14ffb80764482692c5b71a4a1f027faceaf0cb1328689692be958b32841fe8f52956b0ab41724ab3956611042138936956724fc2148ab4927b2b14559893c9fe3048c04c4fa785860b646ca4885910a383e2d2930a8f9b420495f42978636260c14b8a2689af254c2cb904b09ae16d401d87cd12a6007c7d38e0f0e8a185469289fa9f4f007c0919137142e273c981420f8fb2083a707c4d70b6a254c50b8618942319c435849cf9136237c4fe44d7a12a00041eb83c309ae25564c68a1889af00041eb93430072013400d83c312a61f349bf80c501c2076c4e7832305de083412f89550e5e048c13f834d1eb2135a4aac955226d273e1eb83c3044a2844707495580aa0bdc191896d05de296c50c89550f8e0bb49ab89ce86c70d8c5554eaf81e631223e6c7cd1d5e00ec000934307820cac003822508da3f046f48cbf1f163e8c83f85a50b7a0ff43c88fbf205e448440a85e09c9b39346d44eaf80020f5c1e1832b1c96383a60dc0f11d5d254e03880011fe200ec60d8fa70b9e1ff41e0895306560c740034c1b9fe200ec034804d0f9b00044c68c1b1f8238cc6f48cbf1f161f3483f447d88fa053a7f8c94300e13f6e74082b29f4f1d242b29121245a4ee47d386b09fb317f42fc81409f574ee43a486b1245a3e9e3ec83229f2b11244ad4595820616527c9c53509613e4634788389b471aa46d14f878c3e1d1451186aa8b0b44ec2c2474f997e3e8c1fe8fbe84c71d3c21e82628c87190c6a94f83a01e32127bcc617037d30e601a8c389eef10e42118a309ed74abc9b94f699c9e09da200d2570c1610027b1c745037d3d6e3998a0a9eb3226c4fc4f4f8c2e27f2366c3a707d20f9c36681409e9b048c89b44e5874e13940e54dcd846e37327a4cf4914013b3e026821914493b1676283f11d9d3d2652a831313150c7e7b78d6509323f92017c02f063d30e601680311871369e2de8da69e77121c7eb4a0b97da371447d49fd8e8a32924facfdd1eda0f147ca4225844a282a48ec9f5123a10cc4fe4de391be0a2a511c5b30dea288a332c57f0cc9001e7848ee70b7a001a440c04d018a22026e6c20d0b35137e2c884de9b8b004487849a9890a26a26d3c2212321316688181b298a7314c62c8dcd07fa313a62cc3f507f23162629cc531b8a103c6f14da38d4e20e43244c4b9b4e312c1fc8da297cf06ec0cd4a87803e2f9a3f5c01f0fd5005600f8014929b007c4a648fd803e23f2307c60f27a90fbe21083ee86bf0d7c5434a1f8a0e287a5c7c52b171d26de93f89b692ff16044bf48e3803e238a46dc01f11b50ce632a83389e6f17cc9e441d383a641e211fc0c7047d1a1e3a386869e6310d4899459980aa1662788c3d5222d3c0e270849d0b020fac00e85830901316e032805f18b51c7e39f871e8533015414c410d890a04322aac3550aa9239e00f88e6824701540914b57831e2d5a77dcedb1dda0fb477b4b5783062d5a1f9cc8b07e63bb2777c2d705b2349a774d0ad1ee233342028fc29da73b4c201941c9da73bcc1f68efc8477056411d4e099eda3dcc24b8d3899eb33d41628e089d9b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9bc8c040638036001c7f882b480bb057c27a401b8036083400380d301b201740318037003e086405289630d1e246210cc1230bb1083600d820d2812001c01b8a0a841f4d5c7648dbb05a234b2106c323000e2fb401b80b3003601a402593a900923714031868f061208348bf9330841b006c00380372772282a0c2c2d7104905660c681810391018e0038037009a01a406c80d303d6018c05580ad0036482c06d8159281243343f6820f11021d14119826f04d6410437193e7030a503444b84011419061680a875f05223b2a0acc323009a0bdc003803700d207ac03180ab0036036406980f70b2a08c405280ad2416036c17a8c0123be05641f38b7907ae0614106828923a214e4603826b0d6e16dc3af91e30d42142a106c20d25de12d491693e6830b0f5c21f93b90b6e301a031c007006e013403480d901a6036c09188b126d6000402a801b07ae377c03187ed1e920892031c007006e013403480db01a603640c283228037001c00d80d301b2017419383d5003e018c26380ad01560cac19483150462106410c8d1f202a0c4220cc26f12a50ca62ca920080c7006c003805d064e0f5403180ad06560ca418a8881046609bc1359041202a1d7c7628ec68653001c06c80d3003e02ac2ca80a5006e15c44348733226e193c6e6406380aa001c00d80d301b2017419383d5006e048c409936b1bbe018c112d015044a2822031c01f00c60ca200dc007006e01a4024804d064e0f545b993a9141618a414290a104de0cac00d8219062a40545188ef71dce106477645c58afe447a193c327000e036c4a143278b8a0c9c14b864917da001c01b80b314161ca45ab94388c93001c01b8069009a01249d4828504de086480a8a248b8b001c00091610656006a219c97716d210cc5a54425884a2a02271c595004d0cfe511861e830b07ac031c2f51241006e003803700d201340258f5b060d001e00d8007003e018c78883d5246601c4a028d8319463fc406f915502fa1cda031c00700c6037c06b801b0072344c0c2833f003600e49a181c500c50cfe0c280630036000402e833f0d62129c37b81c50036001c03180df01ae007c01c823116ee009c32486e6867f018c02e8007030a037c06b801f003600e41918b7705ea071621f85d8830b001c03180df01ae006c01c832b052e21dc08d80ef01da2f22031c01b00724d245058485087e0cac3ff401b800e018c1ea8185072e160c2db801b0d62071200dc00724663fc402583d51b06501400d807100764d0c788832b067e0c8a0c2c00700c6061450d81c5852e37420c2c00700c63c441ea807124663fc48aa80df0092012c6c19405003600ec9a1832b06461c4c347833f25de3ad43358657030a12d20b1c923172a125c49c40e18dd2154446a406380c603840b181c50d9a442c003844d00361714339832309c617644bf940910b224bc8aa46cd8e921d1c33d4673838a03840038063089a0004339867f052e229c3e28d1f044a2a6c08489848cff1d246444673800e1134a0280df0656242c36682568b8b0714070800700c611346c1801b02c6035c00081230bb20a242e287610646260c8768665138d171682091f10b8a1d244e782568b8b015419582250ff90716031854f0d6207122a7c32b06461d2434786aa89c7153c27185c50dd245522e2c1fb21da17142719147008a4552271c1fb21da17148a390ed0a9e15fc33f406380c6138c428816301c20c8c86694090bb243b42a7857f0b16434a031c00110a21a7427180e102c6351c00380df01ae015433988dd28121fb411280990512280411986812662018c60b8dab05c2317a46ec0e102c6214427180010d3a351c33986a914a60424643801f11b9321e02a898a94a7058c42884e3003e1dcc35488dd939e207e2e482768ee7015452f4673803e001c79b8a9f000247c43548a0f131a013417a8d7b0ce6360c54d82e104423dbc24792d11fa919ce03189cf02be023c12b44e389c6214419186b089c7038442886b1277219cc35084e28ce70bbc2ec44e38ce6214435893b901c2058c00091f1000e037c06b8a9b141e176454f82e105ea053c1108d7b11ba138c884467390a21ac418593b90d1e478c0708163000247c400f8055000e1084031805d103e1dcc3408673025a35ea428c16310a20c9c0e282970f8a07d44d98f0090a3058c00091f10656089414b8a0f0f8a347c6d58c1708fe3c0240fc05d00c61a8417886731af51dce5278a4b14a6207c4c44673a60e057c047825e838b0cac14b87c51e1a3b6c24c8d1e82c7321c3b9887701c21d248858523000e11346c194050036037c93280d700020714339866b093e1bdc4a98de310a2058c2a741c58e9212dc9dc931b0389321e0708877000e1dcc226868f0e92006c06b86b30d56083633586731bc6237c1068a030511271e02a8f49114e348c19e862f14ed260e54d88a7044a28323b9c9c710ee03846d78671190e12143b98f370f8a225e44b940d0802260a79bc225141d3b3e82b86a09b5f21dc4e386b0990f001c0708877138e113c06f80d70fda007c031805d0d62502401389b7003e1926106942f0c91061619b818506e5271e4e3844f000d280e7ec8648938f0384031805d003e001c06b80df064621dc34792ef1406271c21f86809407007407b85f70965271e34781231f0e172489b475ba01e) (ReplayFast.packedGroup 6 0x1bec4138477209d20ae37786fb104e20aa6a3c001044e013c1e9845726be1762684c6ef0df6209c23b83b692db1d1c88544838962241c241420d8c2a185c0d4820d12d932661e084509677236c8ae897280a7014c974857f1b11260ea0f832492cf0a1c4b993f70e6632624a0c1bd0ad515c62b8896708522cea49dc7e71276388249fc1871305241e48384ba927738fc2468e38926f0b24192491384de0a1a339c67305ae0afc684488d9226250449f893b126d0a0e4e982831119275646d920712e527464ea89d092e71894142496b84fe1a024b2c96512e6140c4b54d419e3a0fe47964959a53644aa4abc959088210f44ab4cb9a08209ca58fccb91d9925b64b68b1e9a531d249dc86ab245a0a2c346882a9a4f42cc145495f83ba4994837853112bd2fa65f48ae89a4b44dc1448d1788a206f491449d7a07200cc4eb4d0199de275c6e58f731ca22edc7aa49d789ba0e446f089d71b0933be67584dd1a7133662ec84509433410482d43ef94320fbc4a24cc783da081413f8ddc9287044c4a14cb397924112271c1ed04fa080c11a84e2993b029c649c0af004d2ba626f85cb15d21f32648c7a300af27dc07680ef00ad323e17782f693f32a7c570835313c10fbe14a8af480a74ba446d80530509098613083ee8cb327e405d8658991b14d42f14c898d4e1aa46ed4c85a25a2b541924c83838631ee0de819a972b331c5ca4c5f887e0a1a62ece1520ae12da626c28711b60a14399872f0c4a03c47134c17887e3006312828897db022c9874be79772046c46680f106112e5646d8285038e402c3124b27a0aa45ec7c9935095d3368c90e495fa0222c9c393932c92bb0b04673486190c22ba48e1486190c2470a27fd01320ae12ca213d10f18f62e541fc84ff058e3a1a1f7c3ef12ba109c4af4bb5976a443a48bc4dd1ebd1e2e394878a920b4a2c33348d7989a137464946bd8e4e1af2218c431122d18ee31d845090eb441c992429b88f6439446b8e34836721b40d9829b1b9506ce48281b307f20b647d94315862a0c9227fc4ff193921be43a886e9793062c0bf81c89773003c94a4bb589ba2f1469447b78b7e1eda5cacdb51d0a0b1c7904b79a3e6407c32a9224963f007c30b8b1e96ef2c4c32f8b10963f1c343978e568ca71b143294ab9a07216bc2d28f7c80ef140403b4987930e2c7a27ecabf09fa2ae25b9c4fb15712da61fe840f1e2d2d9692f8b1293a32aec28a89d0930f2d94249898696cb3cec7b94b6389f2143c56146cd8d9a2a92527c727149d2756286851b13a92d5e5e88ac6969711245b24b4782ae13ba32bc65708a607125a2c50d0a022b0251dca3b13c52c9e0d190e1223528ee990905491b328ec46c4b259e3613748874b198e4a15a2562c9e326da4152529c5b30c2a23941064a51896e415c17b48759f4e21d251dcd991c020afc75d42c394a2294c1618a3a94a73ae415f8dfc94a33d1474582c71b75246e48e891b086a27ca527c72d0e66209a4c3c4891ecd195e2f9828d130e0e9a324c6490cae37c416d8ce69313473478c8db90c92440a2fdc5fb214124460c389108d932aa45278a4124a2262227ac6c909e928c60cb9100945b3b5c2468ef49437286c16a82bd1a01286e69882bb1d21283605d870a90ff03c443f4a0b80221cd2504ceff192210147714a0180aa35022bdc0551b0d13262648a9a816b02dc05a80170af514ee29d90909183230461f477585b23b8a3acc7751a2e1d646934093838e024a4fec1bd0f7e06724e7caa5134a0c74592495192a2273c20784111e1d273e647840d1919271e363836e930b271404e892892ef40146498f1f08263c724aac97712aa10347064983822205ec005802692ef3b8478783f51de5258e29f8bb492c319b433a859a92b702bc05388f092ab3b741fd8ed492a7020c05949519dc23b742098c84847b02cc043823d0c01250e0888680861b0c34a0149399f8632fc2098fbe925b24b47ff49239da63b848c38ed692431c0430f44c588ce131469248138b6a204a485c7470e0e159246ec4dd1d850c4e1898e788a8315043ff48b19bfa37dc2448df291570fdc7d64897807e0e72440c2d91d8d21de0c98a2c90bf0b2c696485185720b4c75c43139dfe0b1c6d4430d861a264c1898a92902712a41cb45418a8236ec1678dfc8fff36ac76482d91e191ff62ca82b28c1f183c52844098812352c76b47ed8e6648623e2caf906c227723bfc0e501ce3ac2371c6e31a711b9e32283888dc7372c1628e9488331aa442f841886b72784589835b15c11b4e75582c51bd91b365718355164d1a8e6fd8d67058a3ada339ce89058a34aa32bc2d9163119266778db887df11045a241c587de25440e28ac48ae3109c220895a886710cc2b88973086a2d1a2b8c43108922582193cb0d064e2ee229cc6a31b95142e66c8c8318b9131e6f98ceb092237f220cc6d302811006178833703910c9e2188f94862b3d642e189fc862318547a742f791562d8a15ac7430e762d4a148d43b0efd089646f896c841b1bd437482c8838b103c659406383822f9a003c063041a001c00d807122e200dc9a181c4841b001c00d807101b60ad402783c30036001c01b934312a9018e00d800700c641341958007003601c41ef80db03ea1adca0c406380c60cac00d8071000e0ad402780db006e4d0c1e193a11c96)) (q (ReplayFast.packedGroup 6 0x41c15583c3044e01c413682870e5e0a140e1800106e60d3408380932742012490181c7037a1ca439982ab048e15b41088b3509a226a432b41078126089c038826d020d01c6113809300e200dc137897327420df2038c093055600041398235046601c411383c32502210c436435b9946480a038c227003e024c66c835b08a24ee4008801901be01c21bec0111c350d6e0838451069308d4465428195723812083d3a108a1038e04e838a8127038c049800100ce0aac003822700ca227400e87b50bde4afc26f872f0e521ccc00f83d7120e1754229829b0ad242dc4c381bd25c20a14136823306b621b2049c00101c617bc95f93b9012501c600e873300e209ca049c007044e038c2f782ab07ae4e34049810700ce22749e192e0820f038c2f78001000e089c155938d012609bc56b859d257e1ccc19291f100ca007c5f382110782091c44e812d110e26a46808cef10fa275c6e5409380020aac07185ef257e2b5c2ce828104da041c0038065044e1ccc00f83250126221c60d889c820f001c032822704221ccc00f83c1048e4f4c14280c70f6a071c2ea8325110e26a46808cef133e041c54f428185560f5c071806704e6114c003806500be089c399801f0ac208d4038c28100e106ce75784b081c7038c1368d85000d038e00380e30366089c143828b04de320a071c00703660df400084df0b96007c108822700ca0c841a4806707820a1c26f826f0bea18642ce80e304660aba071c2f7208213d425b8485048e26dc3e380e308de218444688d7013a2ed227ac2f70f8e21848e68a9e8693368c02241b3800e06cc1368d848367001c113828700ce00e4003800105560df411384df0642407c1a4821107ae091c13785f52082218c95f86190b3a4f0c94682c303662a7a1a4c21100ce0f0412389f702323124139848501de17d495f922d0692218427a437d800e089c3f1800109be48741be8007044e0aac1eb8067064a47c445088ef09be487425d801f050e25fc1199391278609bc46148ef89be11fc872847b003a3b94421828708a609bc40b88c390c221b2450c4b7029e2a7c143823316ca2ddc7a2437d8002137c90e800700ca017c1be8eaf12864a32431c05f00ce2adc0ee845286fb001c1138913000e089c431837d0fc632e2431c00700ca017c078868086fb001c113837d0fc709b4143437d800e089c10882ab0002137c03382730bea18642ce827307ae0df422944f59e3613746dd437d8782091c11981b306fa257c4308b2486fb0b0c54f41b38366218c3f18a0685570aac1be900c82bf057c27a437d800e089c15585ef00024afc9dc837d130622760328c5b10cb08d44b947b594320e9a1bec2ab009e1ed2155c007044e176400082ab009e172c1dd42ab80022fa4003837d044e0aac00088650782091c6948287051608cc130826d04de320c430898890cb00042e5837d000e01941138865136e502c6934865800e0194113928d16024fcc693437d86fa0c94991805304661d4409a4657922e37a22c2c01f13ee029c49f437d8002001c1138065136e0c94a0f85cb1a4d0c5669e82c51d2d0aae1e98007044e3362000c315055600041e0900d07860df432b844e86fb037c2c2431598260aae003822700020f0400f86150c2e0aac3a388650e5e32641e1804f08ee0ef41be831490cb000415586150c2e32641e0896707850aae1e086150c2e115c1e1804f130240341e089410555195e3a288a1277111f6470819a8003007c00087450c2a185c4fd86e904b901c648c8324800301c4000847d01b2161600387330b0911f6000886504de00dc0038981044e00644b9400190ca01c400086570e521ccc30a8617003e11f40ef80070b0b031400f822700c2016c9d08325046a246223ec45122c615942b6884b0e0206ec0de858515da22740358019196611f244ec011007211f232bc865000e113c113865711863e348954657844e255c44e826d0e0e0a140de81c70cad22762278273208244aa432c617000e089c032886504de24ea432cd0900020f5c038800700ca089c00f861711be24dc432826d1275219602f8065003e1cbc3948273050208d462d886511ca32ba432c61711be1cbc44e862b226a1ca447785690e1a06e40dd864d24aa2192477c7330c2e1c042b0900911de19624eac5a5249124ee5ca8324926f01944ea9207105708d462d420d8c2a185c378893680e301c4000801f10561d1c0038227041a0c92431c93b10c501c60388c139826001a038cd0912ae115c0389065044e0a1c421826f22553426000806708a60f5a55ec01f25c223fa000cabd0001329600f8310957b1d1430a86171136007c8dd8ca492cf1d1c2b28941803e3422033c067000d20ae30a86170de21bf449b45c3844e001a000c6150c2e0004113882b0b8640343a3801f1a1233644a0828a8b871d1c000804f0c2a185c03283d30aca007c4b38abd0b85259e1e986150c2e352a415c001044e259c80685d9201a20ac6a3c04f130120ae00f8d470002089c30a861720ca0a2c421882b0389259e00082270c2a185c032801f12ce09b437886fd0b8624da4b3c00100ca089c30a86171b0609bc6c485c38b86259a6c4c26f0002361611382869b07000400f80651a8e013c30a861704e6360c55ec733237608d455e87b49b0709cc00f86150c2e41040e28d4b8dde) (q (ReplayFast.packedGroup 6 0x44c088802690c7077447e42658a122722127c26518da093c1fa8c6e8f03048c044410782460a1a00dc01b020e20aa00dc781003631e416140f985620abc07c90e286af2a5c1ab8a448fff1d1c29288d28f03041c36dc041105514ce5a28b731575006e083861f0a66006c0c3803d1b22046c4228be314da468488d845304c221bc415401b803614cc08386db05ee20aa36dcd9117c6187c15991a100ca29b2299c1072752041c29986db1056187c35e90111ffa221c19245338db6041c30f853317c6446c3c0810717c603c430f878b00721ffc415c05514891ffe229826110da4c044db46db820e187c299801f02fe062c29a8bb90db601541618a448db703c439b454d9862094203bca43149629245268077148114ce2a683250a9a041c30f81a30a661f8c49e810700aa1b222a6c54d0656041c6418609840228022a6c107074a4ea229bc62511be0a221c5ce69145a3bfa083c0150716137c08386090a9a14dc0ee86db0b9e1ffc01e80a702f64c3c4158c67168e1c94837928c905707742b487291fee250c5fa90f5130e2a7a3ffc273200e08d41188c5a8db707740ca853104e62ee42e78c5b046209f411445378a9a22041c5893d0a6e2aac2298eff1d8e1b6c77c4537820e14dc2a68609032a062c29582730b9e08a413e88e08a6f153449e8107110218241c585cf15562f4429b84531df114de0ca853704e60444415454d8c120e2c26f81071ffa446c078901f046609cc912854d0e5a256a304c38b09be172c08387e3110218240ee87ff04de02bc55588632892060a431c531153e205e32e8f0c8fff205c0ee87e30346320c91c8531150e12046238a9e8c131f8c12383c1127a18242fa922708a60dea3f1c7e310c61ffc4928cde8fff0b3c1668cf28bc73bbc6d982db19b90e2e00a85e3020e454c30b801f1142173c1d291f30ffe09bc0ca803d189a153410280f307151ffe08391530bc6007c30b88a10b9e0e948f98881048e0f0413988b522622fd425290070ffe0e2a45acdab19163c3476d910309260fe478393291dd922862f1810722a648841d2801a8bc7041c45085330f16178c13780af030522864408541127a114c77b4881852e0e94867486d90da270416782d31b7121b64e088811b511f1e88d87c6820f041c00a85410b9d06a646e8da0820f00541d281a9002a041c436888d88a609845f9486d93ee21c49104107835224f455490cf002a041c304826f0466347c7648c8b132636b40b392511395182612382732582114c7758d1b1b52390c5db8efe820f433c3048485042200544fb8273046647cc08386d51e1a322c73d8dab005a2414955486385a20b2c1698d308c13433c00a86b4835306a400d43039cbe2aa450d860886030c0c18087bb8e4e32c20d4c015074a06a400a84df10c6041c3dd8bf690c70ac415792e110e1214e158823b055d041e00a8ffd04e62aa40838e5e8f773ff43cf87ba8f8f3ff43ddc8611cbe2aa20d4c1a90f8e1eea3ffc58b11c51f8e7868ec905b6347a3e3c0150ffd1eee2e781a9002a185c00f86b5108a19640de862b269d1ad608c8d148353005430b8615003e433c14b81a923b6080411a830700ca2332321c209060d0dee68d8eff1b522e0476b404180820dec45c8cea8b0b1eec8f3453d9aa63eec0738de9197e27547e043478b6a419c64643118be240fc1a382f3107101466f48fc50c863eea020cd2d19aa36ea00ac12d00821d240008585244e3e442f885b515ae0054136801f12fe089c02842a9995a35b2020c2610b0a0004020801508a61f0413682470d69057e4e8893d1e69005600085b502be18642fa8ad7002a0104139803f03074dac144819f0165057e00a812d0e8a48b438640158622000409680410b6a161456b861909be17c42fa80150e923e4419182a923a200fc24e9229068e06e429e4015800216d42c286190bea17c426f85cb0f8204b4020827323a200fc24e815f244a060c29e80010b6a18642fa84df0082007c2e78015191e236a29ec321055e238c6ce8c1682bf007c474815f0a79161600085b5025a007c30a8d5a8623000409682a923a209bc01f84530a624b8460b42a9800204b400f85b527720c4430c85f504e5005630c85cb09be25fc4298014825b04b41954225a002009a096c5850082007c00085b5064a08044bf9117113a18640d4812d061203f4154822509691ed63da802b006231523dacce7005a30f232cc747017632ba2cecfa51bd6399c7e58bb71aa9161682880008adb358c7f084911fa501060208006841b4d4410644f5840625aa155c2030d0102c645a896480830aac1368001008216d41cf801f0162186426f897f27f20c8427a901f041913d60888c16841b04541b980ef258902c630a86fd06da357c106811526a202c446f42ab800216d41558619003e01041cf85f512fe134613989f708cb04442a642ab803e000402085b5073e18546af933b0f162f6c1928465055603c44db42ab8d7a007c18482ab038206ec0e3858503420a82232c325200608241c5c6bd0cb10aae3c582aa869b3efc7e284891f750aae35e85cd0cb10006000800680e3119478d400180022fa4038410784662182049d203031205f43894071820e024c113807104da4e8414280492406071c143873305560d341b393b907860c94443905509a226a425b8aec869b) (ReplayFast.packedGroup 6 0x109657e8425151d14de2db929889fb19cc6ca895d1b7113e627c81d5129d13ee0c989f689f30fcc4d243b38e7a15720d9ccc51ab2059c79c40458fae0112079c0f3000e089c02e801f02460ecc0d984f90d1a1aa43c0854d093513e60d985b3000e089c079805d02460ecc30d86f5114a13f20d9c05d02460154079800700ca089c00f84f903660c8434686ab051626dc3a48263038e502c9f98b6b1236415c17241b3800e13e402a806500ba006c0d9853709f6369413184db238a33fa2b1d28d130d14de07983d3129514165478a91131e48ec52b44f980ba20aa235c01d08d6133a204d1f10d210836380818281e70174003822701e6048c3328d268367001c0a9822700ba006c38381b306d61e02079c3d700ba054c079820d0d4e288a106c007044e054c0798321041a226c02e8453226a046427c879b081113e63ff847b19d108363a2805d25de19c439984f911421e6c25884bb28723aba079c50500ba0834282815300ba060c4158da501e64062282c153000e01742298845037a06fe3048324836706cc0df44fd8d720a1a106c5b3041913ee485861e89f3306c3b5436386c62b6224dc123039510266d2882b1d9e058a079c1231b4a20ac4c380f308fe1cd437e82c287e7076444943bf91a62d4c2838b4c871702dc01e891086f72dfc277422f82fa0452106cbe30cf906fe25d81838e0e006a0afc6970ac5054e30f805d803e017403f87030c2a185c37e8183037e017403f81830dfa1c1c0a98f110aca09841c5415380ba09c403f87070306220446e407f80ba001c03f8153041a057c3e086b100ca22cc5b8827104c21d3a106cf1100fd054e00f8ae9002901fe003815f00ba09b41bd85b309be172c56b806500fe0f5c4a693f71802071c0db940b109101fe1bd92bf0b662b5c003805d00ca017c13687cd00fe250c106407f86f61f34242805d000e057c00083d3257e16cc2f3929b0d3a0844138826d048e0f0427d822f00fe054a117ca0705a233ba0a9c3bf02a6281c6d38f8480ff054c50385e118724d1c2de878f1cb240cc03f822e86f7057c00086b082bf32840af42df89163b620afc05d09f20b7c3e0827102be22041f9415f80ba13e416f83d102be09c477b8fc51bd20b4c1bd438b91023bda1bdc3c1197e37a47c5802d15ce369c7e042df89f2057c02e827106f60e2c440840905be282424d8523118d0e2e219893d12e2197c27e437b89be13e40af8007042201741388247078222041bd838b08124f7416f44fd999e10147b9449b8ae2197455586611659057e650805d09fa057c24d8f1104e22ee49e9930f11021d6a27dcc8b212e3b6a24dc45309fa057c02e84df000e3c441148203074a407c24d837320de1ca44a1449b80ba121413686d1264a0f04123805d000e08441388881093613ea0afc15f000113f627c8ca109fa14144408f0d1b560b7468f4505953e2aac440881689fb13e47888ca10976114c2919325090a001c27d86a1074a317227dc05d04e2091c1e08c5911023b6a27cc001244e44b400a44d198f23fd224dcc4b09ba3b8c1638e768863333c63e82c718ad08ee27d8b56835315142a4854b167d060e381801482bf40ac00a405d803e245c2d9805d0306001c11d9287003e060c48b85b300ba185437486f5039a001c440823b0cfa192c1088701048e0f040d48119226a114c130815f1cd106a600f8183122e16cc02e86150dd21bd40e68007110208ec33e864d21ce192c1088701048e019449283c10eee27e40d4425da26a046211dc615127e25820e6c9ff11e6158a0afc45304c2057a0c1c05d122e0004374861504ba16cc00f832514a64a1a0afcef91dae121c77a405d800e24ec48b85b30cb6007c1d2894103060e343e088471e2224fc11490cd2812017c032805d0d0222cc11d8b7109a201148e8864d04e609f40af8101046207342188f3f016213f47fc832711de10ca218c6cd086202c427e8ff909f22d92218c49b0d99057e0d1886111fa10c40af44d18fd609f43f5866b182e12bc0e181c7219a34ea0c1c007128224ec0328229127e245c2d9801f09be2b5c3e684d111c61ae429b81bd038e09cca05904f12a64f0c0c144d18b66137c3e686b909a110c648284310a0a0c9a4a0cca1122d24fe102822881a30754068493b97d2245a24dd21b1f7e126c193493783f609fc8a3492580be24940d1483d91ea20f2492cb2b11ea029c07f8c5a8caf354c32b8f5f091e3eea27dcbd109f62b0a3cfc3450f3e302248ecae710da2aa248dcbb9251a133a48bc01b002a1ac2489c9131576146456349138a1a144c55f49099d523cd415f8dea920f3d1479e84911a5914f629e8f32920b36f474682b91d9523f679a8d2b1b723a2416289d091df140c27c8b1c844b0a9411248dd9e0e322c2078eda91af112c892811f254917862d288c50bc113e627c850f169513f627e8b63158e140c56048d389f6144c5a745018a1a140428c8b608eeb0b2c3ba421b8c2a1bec7bc400984360022461c8e9157922e61e98f6a88f3007c6f1415b82b611e245ac01f12fd1b2e0f789088d7307b435c4337866e29e2061c06101851ab624b86ac811b1bc4046454d8e4a1b2a087c1b9021d13f627e8aba84ab1f8c9a88ffc84a3153412a82508863247448d8449123a10c448d48a1851602240e18cec86a30d741a889da910f)))) (q (q (ReplayFast.packedGroup 6 0x1802240d2a109c21644751848126d203da473c0db12490c3601d830c916f00d42d2805504424d1c8c788b6918b084400348b9806e47f2459c3ff1a9922ae4c092e30092012c723426584ca2712442c1c3037a0672434c1950e210f768cb821d07b9216604388b88e3312bc38c47cb8b4a015446292d48efb44d46bb477795560db44e6475593021c56026829a8c9f12a4995463782aa2de41a2422f81de08ba10bc217110918863f18aa88c2f057487146158e4e0bcc3b545f188ce148c93645d5a36e439a286c8b3093a282a234c5f10c410c36027830c8637015470792d4861b0f4403543078b4a32d4a22423980aa18dc53b410f99460124006810f030e1c4a112d065173d04c682a924318ed02f605e80c100a235e406080bd00a23b6c78580a7081a0fdc7838eed0a5a0f9a05ec0c106da02f48678745026200920a8ca9716ce2a8a098c0bd219e030418686690cde238c063836d003e237c91e87451b160f9c09881a50ea904c63619166817b0304028836d003e02f429a92370cea465c33882970262054410480bb0e1e089405780a708ca21a49e08026844b0db40608535232e014400f8c8d2022044c1828225164d05464ad9011060d02f65728543226a273c14b801f08d208e430a831b012a02b405389a1119a14341c788ed18b60e1c0a880bd1c8e07247e9818716050d964558fde86370304984423981820db42ea854306da4a341b2831b1052415407e8a3b08fe08e4439877723e10d9602891090c2e0c7a18dcaa900a2030494684690a860c6c1b6869f0c9e0d947a28d2d1e8610448df849507ee325c79f92a11e55193e3be8dfd0c2f14b44f1907124a90d962d182470daa05941b2461586da03042eac0af04f511a602880c11ee2422c1b6816508d1150e4cf8dbf153d11a678d831b048e1b546e582cb06cb07cc3ca87cb06c9038697d8c5a818344d41a3844f0182001c1a3805100022b340609135068e001c7c680510002185430b836d003e11a401c8bdf0346038442c891c88d30004035821b809a08a2060d135068e001c7c68051000218541b6801f015a23ac030805b21b6150c9c280c110b2086c3658ae708d103863a280e11ec50d1e033805c80a30db4028834700ba02b42ea933b11cd1756028834700ba02b4646905080a30db42ea805126124a740cf85b713a219b447180068bab40ac028c36d00a209ea23dc32b0c9d01461b680210baa421491b871120c2065405691350daa059438a804108f624f402845d5815a384a1dac5d508d60ed21a3c34722910086393802093af017413d434787be0d1a4e8c0af073d24b62d5892c9353007c00880191b222dba495c6c71c5d17e62c48581237e366a2eecd0707ee340a14dc229000d07fe12285890bf20f720d3c1a70e11023e855808f0339060e2da89d7030627440ff8ca3125507fe30f85b30b6a275c0c180f310561a8409184570e8e051c4d48da48307060c4eb84508307187c2d986b113ae060c4e880b703fe16d42c083e504bd07fe1e989fb0c3e1d1c2d986b113ae060c2b481b903fe4c3c0dd801b13a216d42c1829b16f6051a14dc61f03fe4c3c00e9041179a1bc414d91f116d61ccc2ee49fb93ae114a4f6c51b0a2a2a124ebc9d70433001c113821893af16cc4e5c6b11395274630f89d1226a255a4eac8eb000d274609f8452939701546c381f49353053c4d4905720aa41a44f149c9a0ae49b490249c1980e0e5a3a8c7510dbd01163818044931f1f6462849898cb61ac24c1c3db1e6125fe190868f23b125ae3479026835717cc0d5496780b6001a4b2c1951921008e89a935c8027004c011811a92bf3c44000495d9c3e330c711402f987200ba4abc067089d254e0338f8c89a71a34269485584ee4bec11c83728f4b21547f745c18b821e924a7cf651ea60fec7b0494d881a31fa4a5d2730bb1250e20183f71f010876394821c90ab250c42a8f709287103c2068ccc8bcb03dc75941fd8a46119c2f285690e5a07f24a0c1cb05e6274a49dc02d1ffd24ae0799202914b29dc495844914e9174e45285d31f2d249605b813f08ad05c60e8809d02e1246e02a9086922f48b4973407d824e073c39f807c9223077c84748fd8a5e1c4221bc43711f9108e21c84231501242e1fd8f54920b24146f382db19c9241616c82d71aa123f651c8a7691df445c00048d38b6a000221bc43708722a3a459c49d073d01de3508076877711341dd42658a2a0992457c35314b119ce25d8e470c462c7a1a8c3510ce60d5a3d2c0470f4922962de85c11c751c2e394872f0e15227e6db83f11b81226e3a3870a91274fb4358484991be050240bc477077916162c28a9a8fd7007c2dc8a0c8faf42f46e3421b8e02086a3e0cd1b1dae123c77a471b8e363b0470382c51ae516c62d88f7e8e6b0d7c17b87348eef07ac02c80268e6b37241ab47198b6e1c62368cedd11523482366c57f18211a5e2db91ae8d23394c7b74585913e27721b1c58510690d7e1af836286bb0d7452d460f80aa183a1aec35d13b91a062068a0486c70d8c522424b9842092a273c4e7011d19ce52c8353138919ae00082768cc327b462045e18bc2329c66b840d19a117862f08f7b081e3fa22f0c41308223dd21a8c35106ad172e93688ae8ae316942d0859f1c0d15767f682c71d7915367dc8de5058e3a92132c2651515) (ReplayFast.packedGroup 6 0x1514544880315150356226881b07ea0374615861f01aa124e422844e81ab035406e854b0926015453d449391c212645c9444d90360fd42a58545089a015453f43f59036123437083f51129123603383de87eb30ac1fa8493091a126443586bf214e22621fac13f0f0e0f8c3f990310fea1e6461593d90d7e0fd443586cf214e0de444c8033105e1c5a40dc61f2582015405b877d8a8e15143be47cd878a0eb209fc05504de1514532826f027e20823e3c59f131a41f2340c62f116d176e340890b1ee10d961b28f6c8887272c4ae433f8c3e0cfc6e9441d855a4ac4157438187023f3220cd08108310c66000827a851f009c23a8d8e84ff048c9b54131818a08042ec93d10e6604c20e7c0c50bb209fc142413180b6018448c40e98e76496a03ec01f01d20c644f08119266e019c20e899f039e015452f8b0f16221cfc2a18aed0bae0a3c03e8b09159e04d400380c50f8e370c098441d96222a7c33d8b130cbe35a218cc0e900aa297c5888543161e2a7c033800715da212420e85d70cf62c4c32f8f1481d31dcc0628b0f153e267c0748b0d0e86110c21093fb1066217418c89e1015a076c8bf800700b601844ea8ae1083a344c5b781c916262d9427b81210d76206c86582d504910c664cf8b0f0e864fec41a877118d62b3c18c8a1d04020c8441c43198632050a0a5c3530295110e58780c521b6046499b8067161a2bb42218d5281d31d240ef856903be031427b85db01d21f349dc83030511176e57d9135179e046499b8b0b118e0f6c6a640e9a4162bb43a48b0f16261a4c39d80e9274244dc7f185db143a089ca0440e995f608ac119904115c23ec407483db13c235d458549c7866a25022b6c1230511122e38889c70e1111e6102847884b7096c2458c251ad1122e1638bba87fb348461b83fd1a311226245856d1ad212246ae49cb939610142088e36939731a42018c6282df05bc2338d80937b01741ef474d892a1d324d9c2b905a2343c68183c51a09265e15c82d11a1d25ce15c82d11a05056e00e91bf0cfa056c1f5495f85a635a2498ca6f14e24cbc53940f981f2372223cd35508f1242601c8bae91e3237c89b487b952a001a438c00f003a0aaa191c00f06451ede2d287b690cb0d9c2dd4849803e453403088eb12be0c946bd8ebf11990d161b383449073411c194427f84fe08a23e3c36906910d2e376866f0cd221221a4c0c5003e0d2a194c0c5003e476c1008329069109ce139827500ba2602049c0931891145e10091db046a23c2279c1dd0a6243fc8cf8c9303450c8e00e886485570aac4db41d38d1a05ba0bbc6690cde1f1c19140cf8206145c1b0863503a6033c0bb41e58e0a0dd411981e481ff03fc279925490430c0c8c244df90423ea41fa8fc8857f242427e84df1bfe0afc749840d1d59106620c867a801340cc81480088e9b124c6b44605914a18144984641a26a113a1aec35d15350f8616582b7059a336a1a5c23305120a14101872f10e233241a5425184662cea127cc5304a2093c1f086408d272c4c3058b0e8bab3c6c2088f42868b08cc1a281c30ba919ce9e28daa8c9f080c4b945bb846609d22d6d2fb17ee09ea2cdcf771455125e34f8d68831f1934327416d894626ca0b3c1671a5e310c0b68d6a82d7063c04384e12542120475185910ce5039624c80e482cf125c0b5816719a5125e64d81691e8d122e2b6849709163f5a230ce090d2612547f040e58b5a039431f92ea80d3019c03443e196d235021dec59b017620e438743ab909e21ea1c4cf03093a0e7c0078011132d0e067d783ff023a332a02bc19500ae2f0a08ecfaf07ee3dbc021cfaf07e2010c7e040e7810a066413580b8808726d401f8043023a3592021c9b500aa4a747f280431faa127491740439bf23ebc231849107c218f407382dd0062078c1c0883b07121e3c2dd880b0e9a118402184bd07563e5c1e783bc936b3ebc1fd8fdc9323036c1ea88aa823b12ac0ca80570239253606d83d50b4f043c901446385ba169c31e849125fe118a4a3c9bd1321185e00f861690af07b446f482188062532235c01108d51f56033932289c71d1c27146158e66185226cc0db09b113e61908006805f0e3401743f387e613e2367c27118890cde36783368bef2f2c64245ef802217da1e3c361078d08f611e80b6862317bc188401380262f9a3e3c1ed1b9901fe30f844d00fd1de6220842916611c7674c8a9a8c1b19c4973459783be148c93e455184f60c0c139441da26a1072271c6c513691076056836d04f6272c13941618a4e0d9c0b04171817e05341ed81710ef21fe4410841d0e3a215a26fc71120561832181c9cb03be154403387c704da001c03091170002273c13f8303226a47045e78747108a035c4a387d5029e1f8c54f43038f8e019c88b89cf0002001c02d89cb04da09bc0ef855103da137c2cb80d70606275455b853108f90c0e358800700c208cc2718302939715444ab80670f8e23bc13686b112a624723e3c219262615444e5430390c21f1c1814a0183064c4a4fdc08523f524de46986188aa317d42d986190b6617d40f686f50aa2166c49b80670b6607b42fa855112c20e5c4e793128aa31bd437480670aa227ec88b89ce93f716cc98949cf80020a6a281caf308922bd2193c2dd1ef902c619384330a1e140c0588b43086a2d724add0cd2812)) (q (ReplayFast.packedGroup 6 0x4b40914021a26a01b401080a9018201dc09183210e8a035441580dd262616d407984570c920b941b589d281bb01b489a91a113a60ea203bc05504c5008605483210e8a03549dc91e300424404346836d06d60664296853513a6405c03b40d581aa026c054806d226a089c06e8711246e1c2c29680eb226248bc2c0904b261a0a3206ec0a901aa043c1138039020a065c19291e901ba004a087d1e3020b28c401040eb850e114c72740dd822226da06ac06d01aa037407980eb031205f408281c881d703ac03680dd01e60354901810517921e2c8f741058096480a075c0a901aa0c848f186bd0d1a14d40c5817f2572201206ec0d50b6a0144989856c81ab007c06a87bf17e903565f6913500da03cc59a8457038e00041c581c5032e1bbc37d882b093621bc0788614815302a403693a881530db405e80c10c720caa051c01f119901b6033864103b601b4860409b832621a2036c0c50136028c0ed800700da02b400f88cb01ee408c1f3859523fe016c03380a911a20ee419988eb152a0c0c95b916f0b02089c94c824b01aa066454d87ab18e2503431789b481ab3c1429a807d078613243e0409b815a3d32036d13512a5015e70484610e9a358a014c05514c9002e2ed8364800b05ac02b80050cee002c01b80db00da089c5d88ba500521fbc2cc4005800a2fc202bcbc702d6308c2d1800500162fc433b8ba507a6036c01a822300521fd43cc8fff03ee2efc12382cb172608945ea4029801619dc0028bf110b2026c5ff400f87a6351a002c00f001600dc0028029182a4a3c5c9400f801e00140058c150cee308c3e680d50fbe121424a87f100ae026e1fb83e3184e13645de40578016307c2408bfe801f2f9401485b7000a002c7f984a31829001601480050b6e4ce433b400597ca002c0148005091e121c33b8b9300ae307a002c0050fa21f6c00740058a8e152404d93c701ba117c22e80050ae60e441e0800b0cee2e4c5e0803d20c6043c365409b901a1f74007c7cd1845002e0b5800f00162fc404d8b93091e0354611409b805219dc09f80eb013615840828c14801700a433b809b027e03ac74e855f0ac2139c005863308ee0eec0da81c0820b138475185e481d7307c0b5840f16f9026e2a385450a962d0c5be809b02d610440d486770a96151422789b10782041461380eb005104165be80a102d60fe40078b8d020a040c8818b9c8137026c2a5854513e506a604d800f02d62df42a5854513e626c40d4840f020a2e5a0d4c00f02d60e342a58545035212cc59c41c182d60cb45be409b801e05ac1c68b7d0a96151c2a28b43027e104404d84e10a5614b459c837f183a2e6204dc6770a9615142a38b4302ae003c04d8452801f003c09fc16b027e2df2007c269001e07020b7c1fd0e4e05ba18bc4cb0f761332007c2690052003c25383170051003e01485f3076216cc13483c50c9637d494284e909d6007c41383a7083e2b5c00780c111ad0f160148269062d0ec62d986f50c310dfe8ca8028862f17cc2d988750c3109a6014816b16fa10440758c26838305ac5be8411081e30ba0b7c72502dd06d6380815282d72f940b58676835b149c1f3416b9c5a00a2075c5b318e9037632280eb085503561e280dd0f1100ce74e8e74805306b45be80330cee00a4242922e805319dc019922f02d619dc01980291856151c2a281b5093a2e4c6138c1f07f61b5c5ff80db1172230c5d2824702ca035441d41b582d612d433b8991006505ae33b894d00672f940b58033183d05ae014840d184d00ce5f281b50cee036c01983c1115500ce0148c270cee06d406d801f006e30ac4b28b930066184c1fb8c1517fe05ac46141b596fa06b633b848d082212340d68521183e104c24641ad97ca1afc1fa848d089a30ac0d68bfb27b220443cc84131806181c5c68269173906b65f286bf07ea12342268c2b06fe06d40d691c9076207042098c1f0a92151429486ce8383305426684cb062e070439684f10c0e2e4a1d8c37f076248c439381fc876300a4271848d012a152c2a490411682184413b8a7c86f3149c0ee8b1926cd06b62a585470a922cf41bf854b0a8e06b44d78c150c7a4f644088799099a132c0dd87270d2a15a4303831717062e2c016880f24220ec45c3821127de2e1218bd3d910221e641348ba4836b1f943f0879920624f642098379183209a43038b90835b490c2a3854516662b6c37b8b5f137212845f881ad0fca1f843cc903124224f645d141ad862e06b40da83b1241a493a367cb5b0c162d620d4c54b0a8a06a42338b388d7f0ffc24643f5891a11341fa452197ca0e241ff8bfe87eb0fd424291c88763152c2a483b0889b00a42268c26891b00a4613444d87aa0fd62088be486f32e745d4838917450cb62088c2680530de45f28029065a0fe45be432d97fe19dc2f9832d030618721d6c303226d0cb619683799e2219da196c001178e308c61580010d3e1ac42a58b048443007c479413f87f22ffa06ec32d075903563cb882d0a4100a606a8271048e04fc01480dd137a000411087870e2e225443688250f1e40dc1f192c10dc1088602e845081bb036c44780d50e2e30ac138837905b204fc3c380ad048e15141108bd90f1e40dc1f186e125524c846d6868710c10356960881b0c3e123406a80550efa037497a842f1711037646485470a92) (q (ReplayFast.packedGroup 6 0x2f6119882a81131544091406d8e8e2c1a008c70500221c0c036806701aa240419a84ff0cea193403188db05fa0222008c0110246001c04480c105e602f2060c70300da019c06680211212193406081ef0e0a1be42fc80110562272402a801d1b0e10bc19280fe81831c1437c87030dda19340f7866f01821f640449297056227244798335003a0f9c30040c18246004632683690566004484983690e0a28d438180c1118e219a060c06d00ce0332036c6ed0e061be438280fd0c1a19bc08787d9023e03ac3c180210232442c03689c5085e27b46b1406d80da1bb438180fd0df219bc08787d9023e09da036c6ed0e061be438280fd0c1a19bc08787d901d6442c44b812306d2030431d806c81d703f437c86ed021e1f64075870301aa033407e86ed021e1c1430680c110cd047e3268856821f03f433780210e0a1bb4381860d0c9a1be4809938b252e0ac482b89c9036e0da419a80110032205c1ce8783138a10bc1e5893081fb193407e810f0cfa0c9456e410f8c9a03f494b83350e0a1c0c0f7867509fe23c406a40fd81fa022417e82f3053503f6381812501aa0334087864d08361c1407e867508fe047c07582b3003a4d844334125824a193423d8062824b1be4382910b0c9a106c37681ef074a0bbc1788d7b02460da445a815f11ca030448189530ab1043e34c91f1201a022207fc3eb07f9030638286f90c9a0acc51a80c081ab193406a82af01fe022417e85b70df21bb40f782c9004222d41b740ff8b6e03f632681ef11bd035606a8011212603ac044864d08361c1406a80fd023e0a9400e8369066a16dc066802103de19c499c884b01fe0cdc52740ff8d3616241f5826104a609947e48fa507fe3302075c3690245035632682b1066a16dc06a864d11b503561b482fd02460222066c021019a0da405b40cd8c9a008446740c1803a0fac65e858102b502f617e8228810729845328a6912522ecc533406d9f1a1562031c01f11bd00860038021018202f406640218182008403187030e02020c03681c70716067a060c02100c61c04381900701820336041856c8183008403187030e02068c2d986e90dea0304326901302be1ae2060c0630bea008437486f50106007c8ff82450182072c4728bb8818317d42d987330c8e11e435c40bd8042018c2d986e90dea007c97685f5039a47fc32686b9040a057c1d74005800a2aba05ac005019902a6002884081131be437681ca80c700840318671010601546c3806d1afe20ac0548089226a0fcc32d8a651252299c4c584490ab61d0452a8a6120b2182410086df22724a1407e82870f92067a031c08300da44d402a80631b0e36944158d7f0e7229944948a67131611240924063815202240418021003e1d1433786691256018c36184790175018e0548745125600843378089010601b400f81cb02821f6438781a50d1a08a44e9804d00c600dc05a4063817a02a404480830042007c03180c111ea2dbc0de828921be090c07f88fa818302a401d87a4817b4ae40369203017a089c05e8bb901060084044801f00ca47148ff80c10cde1a9c0ff8286818346fc1228286817b08a4041802100da015449f8bb9257202a400f91350402252481180bd0e8a19bc39589ff07ba0cec13e83e712b502f66c3826318ca1412054c0a900da44d406a8453209502a6041806d17f2364401b898118b64e3c040856c80c7018c38293628113048c041c0bd01060144000806d226a0984229836d04ea4ca44ba4083811209640288001011200841b682750cde3f64041408980a200041b6821d00a20084036801f226a454c143828b033e1efc820917b08a609843b684df057e14cc7b04083998e05da010c083004202f40914083804202f40608083004202a48ec820122021af41b580888183020c01080eb018204163a281a6818303ac060836b004202f40369135219e04140c991f3053a098c36484530625041686780c106d6008405e808300da041415682af003a26a42c88bac820b008405e825b105503ae060836b004202f437e89d301d6433c036913508a60084036913526fa09843b68eeb0626015452340eb80421ac2060c021010601b438886bd0182374c00d40c1804202f4036913508aa0154415810510d9020e08780c101060084036913504c221b441540d58a5a231a060c0210179020e0369135032e0db4010888d10550086036913501aa03041b6836b021e008437f86f304c220ac091894105c90086060836d01d6020c01080d5015247a409681bd27f20a2a096c19d27f24f6a087c06d1c25041630288a5088a111c54740eb81820dac1b6802101524fe43c040c181060354060827b190603aa060c08301aa068c010806d226a04b400d90dd0181020e06a806d01060db41b58199020a02040879055027e12246d2413f9b3e12e2087c08306da0354036913500aa20ac13183a8820b020c1b680eb804206fc054408381061c44075932901aa01b489a86db00a2010449e845312e903ae041870b004202a406ed18b0649020e01080d5015201b409680dd01061bf40cf81be81bb0084036812d01aa44d4383801b124a030659a86491055020e010806d025a0354041819f0e1a1b1c976856c81070084036812d01aa44d41b586f1031a03040e58941010603cc4928b3505ca20aa041cd9f1876020a060c02100da) (ReplayFast.packedGroup 6 0x3cfc2038f3280df059c07a815d095612bc3888e5f094a00ec00f806f002e013c026821b1a3a08545198a3f146e28bc1d18f291e4e1b5c792406f81ea05742578e5f0956059c01d806f240605ac0b3801f01a6036454a80db0ec64bec3d887831521057601d81af073616dc0ae41af9a5a0f441ea8067078200ec7998f411b763c8c01885bd0636084487c912882d73cfc7a18413192d059e88b8f111e66019c02e807f00ed03d607a91c907a20f541e0803b1e823c8c2de8f33073e16dc2a0816a81eb059c08c816723920f5401d8d2d223203d20b3c16723920f54033941304c23cca0b5cdbb1e820bb43e54167a3920f441ea803b02ce47147998f231e8216f434b8d2d1b7600c41e080411735059e8e483d507a2019c1e08167269204642e182110ba600847998f411b761f2c33d82c282cf47241ea83d1078234b47998f231e8236ec41485bd1865057672f86b10c41052e2f585c08243019c94c406980d201ba07dc6e902d5027e04e809f1389030e02a821901860a74033843702ce06bc4c58a4503ae001c98e805b00c2299c3a18ad1106a20cc3b8877b01f600844e285150286040c0a5824914b2048409c815d1af60b2c9f240fb83ae299c568883310ba1d0c5358c9f0c1618d44e288eb01f608244c486e484130b341658249024235ec6f740fb81f63bf20d7c0c314c9059e10c8d87036d04e60d7813920a503ee8b9919d0242040c6bd88eb1389030e10c8f4d01f6001c061829d00c2019c2e4839924ca15ec0db40fb81f6030e7a6800700c2494c061837506be001c03081df054234b40b3820885430314150420980aa27120b3c1011e9a4104061837506be0a74003806100ce059c0818661128e0e6c2db8a2082cf040430781671e5e01542178523148d068e29891f481f7036c07d40f58f623faa061c7471cda0a743a380210346001c030931d00b60dbc0ae820908b60044245852f09c61b1c0ef80c30b02164447840c380ce4724003806100b605741f280c301ea035c84a4209800e01840108747057e232416486b104110b2603388c92392068c4fd9041053a1c1443341a3800e01840108747057e0a74033853f059e068c98689fb1192008414e8055085e1eb2104c055085e361c68f41a3800e016c030861700ce0a7416780210e8e0afc14d87830412068c326866d085e0b22167c399073616dc47e4209853a1e0c003805b00c2185c0108747057e082416488c9085d0b266968d1f07c20d5a104c74703be222c3fe41a380b6018430b8747057e1fac38581a30412274a0d1c8c90e6a068a15fc1df11160a82157cb7b15290a761818890851f0c0c2e193a084d3232c069859484cb19ec32e8d6883eb0b3c1668d6883cf235450a41b783ea079c99c829b1b56079c76d8f09036e3c2c3408ee707a64ba20dbc1e7036e079c0c288e719163b6c0c281f50c3a17cc84b41e783ce099476d41e783ea4a6402a818503ce06b41318ef683cf01fc78581ad1dee06141f881e711723bb2132c38d035a3bdc0c28efb080a22e464541ad80ce3c2477b818503ea06b411c418583ea099494c8067030909960fa8edb04ca322c6bc88dd07f23bb42f98185070a1542132cedb1b560994785801f04d2036c00380d301b2016c05280ab1e1241b454a80f71e023932134c26900ba4b8a134c0ad03090996301918101b606120f3cf0b191607d42058d7926723bda0d6d06d25323b6a0c2c26503ea061476d933900760e7c94c8ef724560d1c785840b07e2322c3c98eec830b09940d68f0b00ba0614645840520d5061602e824704de09c42d38dab1c8a3b2468f81850f1e40cc0f392c11dd906b61c6860307ee10346bc8eed1e0e021c0d688c284cb114c1308ef684a73b6c78583c11c3212149eb83f7081a019c7768f07090222ec780424f8da222a416f424b810e0174491414782aa246a08fc1470a5e092c2598845037643f408f807f0ce21d1c0b7824f23e21314005424fa19e0c944a890ab12a9092e42281bb21fa051c08f884b0a5e0f3c2518316828f212c297913502de01fc6488b7b07ce147442281bb21fa007c297874700fe366c1c985b8823f007c297874700fe047c0a3416f8a4605ba122c0211591090e2168328844b102c66542238846493210ec43917d5083620087fc83ff31cc0e541fd85b633c20fbc4d5212102a640e80a8839b4a642bf83b6837f008408c41bd849e361c3ad407d829e01f20dbc06708a601fe033801f00ba06f407985b503fa0734500807f083e302c33284690e8e072c0db81bf0f36248499d81a90a5e143418880550d1e107452f8735120d06fe3a381be839b019c02e81bd039a03ca0dec1f70d62019c02e81db0e8e06a42b481bd0ac907f6033802102a507de033805d03b61d1c0e087010ad206f650081bc83b7019c0a941cda0a2212c30f41c18e8e1c042b241bf8ad206f60de856c836f1a3461641a9841a054a0d3c03f016e02cc4de92fa834710bc696419d838627f20c5cc3d1a6a10446ac417f80761c540354177868209120b5c6f50395057e191884282b717b42e0413f863a2c12096cfc90db23f2a092cfbb1f8a12446a9411f8726366a02cd11500b20a3a024c8e900960122087cceb093237f207fc4ab095e1c2207ec4710cf103ae71e87e71f31035601080b6809301240ac40cd85a2257a060c4df129d))))) (q (q (q (ReplayFast.packedGroup 6 0x34c03380430262081402382890c5239bc867806b142a235413a406b8616433c4418372808f0c2c11492e9263a09bca0690cf099210e42698381184218bc5eb8f8e8087021c46180d320820e9c1444009800e002404381b7044e210a007c0d903de09a2004c04717ee021405b88e900124c7c1394009800e0024023804317ee021403a80b7048e08440658227023a01ac7db8e711c820e042f685c1001e3e5a065c11d1e25010e5fb80b7048e26f4186808500ea084402182270195010e0218f12819704747cf8fb71ce2056c720404781b60024003804701960c0c0738ef11dbd039e11393a081970e04035c11d1f6e0fb47bd404781b6019c1ef83811f1a43cc394811d0bb2089c78940098012011c03580db0786001c035804701860f047d0805b01a6171c3ea80d9006e029405580f7099d01ae02383c125c5011e035804717ee021405b824711d2002400380cb20ca09cc02e84fb12ea089c108800f0b4a21f42e98fff0f1e1e44814902f0f8e03aa065c04717ee02dc1238009000e0844065931f04a64192065cbf7010a23a413980b680d7011c5fb88e9016e002400380370842032c125806a819710840428211044e4194139805d09f6032c01a8403063616fc17c40cb81960fc471182a71a7d032e69982a71c39011e00380470196019c72440cb836e036c03382272742030c099826f04d63ce2023c0db01a6019c0048007006e180c02380cb1246100c20382271eae08e49d0813301ce3c5a065c05b00ce3bac7a982270d0226ec4a140478c06036406d800700b6034c033800907e201543178a7712460fdc47b89ad13e202ac11380f70462165470f8f5d1a6a3a4c2df803102061b9a004c0070012082c02380cb00ce034c02d80db01b249e4826858707e201543178a77015608c42ca82e51559032e004820b0bd2001c10880b717ee23a41238075010a0c3406583f1036e3e2c73282270b8238ca065c0372079011e01b83c1254e082c0048007039a036c0658211035a089c2e983f11f1638cc31780470531073602d83c1209a161c01b8399039a171c23582a18156030a105c2a100120afc03383df1f32019c1ef80db1f86019c10542bf801206dc5fb808500ea02dc4de8247000e084411381a720ca13ec1e083d5057e3e3c7148d49054f16fc15342bf8b7a0afc0ad8e6b054e33f215fce3719f20a9e018831a8013001c108800905420a9c05b8247137a3e247798227034e38c427d80471a9e00c43db42a780ce0f7c7d8400980120a861e8904d0afe4dca004c007006e00240f68757010a02e4059826b00ce2a540379279120a3e8c316821d15590026004814b818602da004c007048e052c03380db01b2029493c904d0b0e2a5413481b71cc2084411386a117b21e3c3c88009205e38ac96c8e248297091c003803717ee23a403a814b207a08447758e5d1f02089c2f585c11c55052e5fb8075048e180c2d28007042218b40db822704ea419427d83c102965114183878f1c4a002472a414b99f6350c0a58cf6853b127c6e7426385a2217a0dec61f0072008408a8021000e098c10080b717c6407c415801d01de33b494f856d17da046400e800704c608045f1901f01de33b494f8055004227144578205053a1604150902b0e0219c419281bc8543007c7fe865901050a7600f861d12c216d42134263824600e44db80f1114109265f084b0844715444eb421b838e25a2104c28b05ea07220ecc72d054e21fc18241d38232008484041af8afe162c3458892805730e4627802b19c104ce1a783490b09033e067813300aa1b540d7861b14ce175c3058fe2835f04cc32f805514ce175c7f24133819e03560618d7e819f030c06780d524ca04cc0bbc05514cd04ce36a83c10c16369430f8663071e3f9c5ee869081ab00a40bb873d000e048c02a941b12fe2952067c055138a03540bb80cf14c9035602a89c502060d8436a874906ea34b45bd811901aa24a487985972216187c4b283e70956198206acca30782032c901408381860154131813302ee030c00380831afe321c19081d7024e20ac1f9802906160154533874322ea493406a81671baa36940d78a610d1a074c02a92310f52298a0e9c3a114ba02fc3138c9f12f106be3a19376826705dc0618007010635fc643832103ae049c41583f300520c2c02a834f14ce1d0c8ba924d01aa059c1af891b1baa08fc6d2813314c216341d982c106c504ce003812300aa04cc96681d30742297453180bf0c4e3012099c321003e071c099862305160a244438395040a280c5284177818601544944083818600a41858055035e20ac0418167004203544e2924d190e040c933892881071a7436a874b01860c2c041800702460c943048201026a1a640638287039617f40bb40838d3a00a402a865f1252076404140d58246170c14380c3041203542298123050e0856820904a84133b4407941d780aa29520d7c73f14cd05ae86781b682cf0154535415d8d760a7c1aa8330824316dc09040f58b4e457c0888c5a80df059c07a806f00ce0f543d88f3304c248ac2d6805512dd01be037815d02ce05ac7999155043105ae03785c30842252c4a9415d82ce03d40ae84511e6648ac02a85ad04450576130844f1e6501be03786b10b6e4ce407a806f0d6212a45b8846d1e6501be0b380f502ba12ac03783d51e86) (ReplayFast.packedGroup 6 0x2d203ac2670db207a2007c10f1b950026013800900ce3d7c0079117239201d424e893880eb009c6f480271ebe019c88b92990b0216dc03a8d53004e3f0c7dd8fc52096118c26a83e4801f00240138f5f00ce41342c380ad12ce011c6f44009871a051c0568043001e009c056800702b61f5c004822882b7003c0568967004e07ac02387d6801f029400780ad12ce019c0038037004e0004181827101b6056c0298db9078616120a3c38d004e051c0008ee8828f009c1c681471ed2009c1e18007263a019c1d281c51cc606da0a3c29b00ce4ba209fc37310c234b2096c30b0d6104860a3835e81ef3a7427383e71afa3a8c0e48017003a0732058c8ed036d01ee2cf903b125901d60168f5f118a1c6403a80f700f501d638c8001248a12ac24284a51e6601547e2812100ea15c40588de91f7634dc0f940759bda04b403a82d9147904b67e78fc70e423ef2090c6dd025903de2e187190d621c6448e402d805a170c7af902b036e3f1457386b101ed03ee81586b080f71ac45738229144d00b67af802d20563f12016cf5f118a03ec09081e30b26000432d8fc11c663a9c6f48fc319fe16842df8ab11f760e0c31f865b1f7e0d3436b83fb0cce284c7d1885b005a202c3c68cbf00f6179c0fb4121800203c45588753127103ee32d86b115ce06dc07bcba11bd1039e4ca837481c300e436540df868e0382004c30b0011036e056805b263a011a06bcf3123ee42fa044c187273901861288860804f009c06d806100024072030c06101121ac203ec13f1539018601380db018609dc061800700c200041d681e7036d009e06180db01ae019c003806100fa0c0c0f6805b046a265401391c90346113a06bc303051d01f606b80df0042001c0618ba703da022402d8061046a009c07b807d01be019c24991c880fb12dc03e4089830a170c04480e701f6048400380db0186254412190ce830b048406d829b05420692044c08901ce03ec090800700b6018406d80d701be030c15385c3055e09dc0c2809104ad06162be802703de433c0c242af81b603ec061808901ce19ec2988994854f036c07d80c30afa0a9c04480e70cf6001c030829b064a255c298837310aa22244668d7a854f036c2a880c281cf039c150c0fb02420a3e06d85c8834b19ac06140e7800e039c3d340fb800e000498e81c51942022606b8007011219bc33480fa8113022433a866d000e035c07dc8e30185022600380db237e0a3c00085b30e061bd498e81a5011203ea147c0db0186001c030806722ee154438287a48427084c6d8426185a20ae4688424f80261e8a11ccd97057a37f210cc9cd12f60c3c4ec41f9939a25ec18e89ea83d316ac0fc414f849e347a079caf5086a251202ec2612142030200ac9d301d10006079828f000201740414001802a00045ee814f191200520a7c0150002053c14780f3000e128c24288130e320f7c2d98211166a14f46a98fc1197e3efc6f481ff0efe05a42d28c0f1789000607980010105078e0f181e91b290056079828f002a020a0a7c28f08ae03ce150858104720abc42582af054216cc2c08239054e1ffc4699135043216d407981191b4a47340a7835d1056278c47c42af8542234c0c142198542234c10c42a1855e086415082af262615b4157861f0e8e46e2153c2a7055f0d1c47742a78c3e1d1c38385650c3e1c1c4b682a188a23c4407940fb81f6243214cc3510d8e0d7a132c6d504c909fe1b0883e804b1d14012410b8232042c68f425b88a23da206cc277020d034e313874323f1011e06980d9015603dc02341e78e66145c86741c5875a285c31581e6832b00e48e2418788822682079c06701e5024e1be809282f718bc0bb40f58b56380a075c2850fda0a1a074c0e904b502de05b81c481d303a416980ea80d7074404e806a80171e9429d800a81370a5c0db4013800e004c10081950136498c19240138026026e0bd8453013500f65468aa6802706540c385690e4e498c13f80a702f6001c01e832501ea004a13fc09b129a008430f803d02f647f40ca800a82f7036c04dc193030e065404d919f003e05ec3898737193a09fa058cfc51bd20b64799409b8532061c01e928d1a26046c9f9809b004232a4062837d205642cc1eb409b9772007c43d803d0326471445f82a101360b0c43c409b85420a6401e928d0326471445f8195130e474404d922d26ce02c2150c03d251a064c8e2819510de0d3454f4299807a4a3401e91c5117e064c0ca8299004219ec1618a9f127a0d3214ccbb9003e21ea058c0b111b224f2144c275032609da139c5d5192d09be9ca81b684d3009c10189b684a714bc03f860c849721441744239926e187a006c00d0c9d05c6214817083eb10ec3bc402f83ea178a007c00f000d00ae017802a834707740d1420b937a02da024c967009107fe0088bca82db16dc0b64125824a32da0f7c01d0bdd05960b283c6839b263c0e541718a1205c20d6c08b1451056e00f879e826307b4501411d8ed60bf40ff40eb857a0b5466d40e99ad23ae415d825a814326cc170409f813e24cc050891e8197144c3d040b980ce445a042c37100420dba03ac5af0b563f42035c60b01d1011e003800906164c7403582af008d01ae185931d01b2016c06985950541011e02380a50185011e003800906164c7401b805b004e02e411480d901b6)) (q (ReplayFast.packedGroup 6 0x1760a5800d000207fa02cd33713f234b2006c00700b2020400687290e4e06040c6805d064a08241008085038e4ffc083405d84d6037202cc00d0e92020c13587291b0900360408199034602040c6800d0332174412880a7015e09ac009800108da01641138c5f050e2eac9dc40598182016c04785fb00b2210a006c0810042003433d81f10102008433d8251014e02bc0c0819900260634000856b04860564896862500ba16dc07e400d810209440cc818d001a04fc2b5808106ce415405380af04d6015401081810332004c0008325200601245ca884308da0dec2dc839301e6167209fc10f166e0202006c00d010200840cc8013031a000438d813f034742dc087413f85ca15ac0ef813f080e08f2006c08104a2029c1358021030206640c681a304b615ac7df823b12260dec237800d0405096e2b4810e84a302040cc90b70105090e05780a306490126024815282bf089c44e4053815a014c1e14081806e02cc040815f0b860a1211ec65f055101de5a494168013002403b417f801205fa04cc009013102260048088803f007c41e4235803e0ed2119c0090ae908ae004835a80bb002402e410b8012042a049c0090125087600f8268816f002405b41bd801206f204fc009013d069e00481a684270024493419d803e0672105c009041506a600481a8840b00242d34203803e327202cc01f00b106d600481b483ff00242d641fb803e13ca0f8c00903e107de0048acc83df007c1de41ed803e2b520f5c0090ea907a600483f283cf007c443401b8012006a0f1c00906f907860048bf683bf002421941cf803e17da0e6c01f1abd071600489f6836300244c241a5801208f20d1c0091565061e00f8b50830b007c57f41698012173a0b2c01f11fd057e004938282bb002448a415b801226820aac00911d1054e0048980829f00249e1414780124efa0a2c00925c104fe00489708177007c05d40b3801202ca099c00903c1049e0048934821f0024229410986be0a6438740f5867a098410940f38a020efa075c74306160a544df844701d627ac2eb875d0e3e20d43f489df01a60fdc1e640eb86422764a0d897a81b7002497140b98172270a068d13f04510326004830c818b00249014069806e01a2013c02708ad019e4cf8acf061e2a7a004c0670011030e72f84ec81730f2c0b489f4816b1d64968814e814b16dc0ff4075909a01d43ca8579075501de21080a501622cd421080a501620d1c03b40b180fe212c8a440ad80121142055c0b9014b054c88b40999056321c0848da480b70f0c1eb8014809716bc07a40478da6355a004c0c30012087400ac8c5002a012c0618099060609ec00a80990606012c06180a50b860024013914d003e057c2cd813300b6011c44f40a5802a030c00480a5039e166a052c099002a030c181801f004e4534026804727ca2bd204cc0a50029012e00a80c30132170c02540a58186009c89b872921e602aa04cc0c5004e0a14055826b1651012e54d899b002a030c013914d003e02641b9804b0012031408180ad03be24445948687000e2e9c8b880db04e202941f3873119e102b600a80c301573e340044099801203148ad823327423e3401381df165239bc02680aa80970024013914d13dd005600a8acb00962bdc3428af50e7e2514926899b03aa049c04c8a9b05462bb4056801500962a6c73180b0815b1cfc4a28af905fe0bac56f823300a6338c57785f115e210240b2834513b90266579850324a1012e00a8acb128a493402581fb016a2b7c056830b00022a6c4cd829f01320b9c57c92810f7a1ee43b287c3065e057411581b104ee2bac04a80f301a102b605a8adf002a2b2c4a2899b024e03244ee8a9b099202b2064c02115f20324579926515da005402580b515be14640ee874913362b2c54d928109920a0c14f810917de39f40cb8d1e819302d456f802115f21aec4a2899b03aa2bd42248a99019502d692683ef0096080c00a80b500022b3426480c90e3a480c68f40c984660d9c0aa917f0c6e31ea05ac0b5002a2bd42648451202902d69268a9b15d603cc11980150132219413b8af913ba1c743e28095082e2bcc68b9159087e2bd492688650e3a0464228940e8097493405a8001009608cc142827701922602025caf5002a2a6c05a809915f21cec4cd800106162bac31380f315962b7c025829f0d7627743918aef18ee03ac932845523ba3ab2075c015016a0c2c56f8af51536026457c873b15962bac31386bb0e462bbc63b899b0096277414f928101e62bb433181090aaa3ae43d98af30d5235d457840b584520fba00ac3ef0402043c92683ef040200540a2899b00422be457b89451536338c3a88aee802b49341f78201116a25144ee80eb15be266c2c2871d11da02d40948aef0dbe31e400a813e81d749341f7820104660a1414380eb23b603246b882a5000226047ed414584663184750410f86422f7a058c1b701330084000924d1ce60c2c4ee899b0097251456f80ad024e2b2a00aca9b249a007c0258099002a22b473983690c5623543f14015803e0e9411482051106005204cc02113ba2a6c926801f00020c841be8e7313360ab42c281031a5a0d2c0a2871b0c5e2bd200ac74513fe0052025c02125c602c4000924d1ce60004926832506fa080412d87cf2532012c04c85830e660b8a056c10306a6) (q (ReplayFast.packedGroup 6 0x1454f852b00c502160938aa7153a10d44c98aa527fa20d440c80d307b2001454f806302ae01fc2774005800a2a840938993154e2a7421a8085154a1d0c9fd80d310620f643fc93150742018c3b68aab00aa291404a8aa9027a2a4c921847308ea4dbc1598134812b02145528127132607545538a9d01a60f64031876d155610d402a8a4502ae1d0c9fd88310ff24c541d080051542121496684090376071c0c28095152e1aec061834f08f902561b38ee4810b018c29392630a4e44d4555865d090a19ec28c8fe0800b049c553800505262912002c005226a2aac0428aa3097a12140b08a970d760ddc553873b132604a454e862706f2116404a80a9098102560428aa3000a149c3419263155100160428aa31326049c5538a9d0c4e10d4552874301a64fec1ec883510621db440c87f915564c5414a809508b212fc4038005152d02565078a9d154e049c5528993086a2ff43188aa9165e2a4a042c4d500c501fe22c846724ba2a82031c127154e2a8c01e8a9d13061fec411885d00c601fc55580550256287c5228a97069e02f413c407f824e2a8c5538a9d13061fe441891b5154a1fec411877b07b600f489a89cd03a20274284814d02ea054403f882a80c7049c5518aa7153a260c3fc8831236a2a943fd88230fee1dec1ed803d088202540318aab226a27340a581d10a1205340ba815100ff0d3c2dd40638c16141c20a40098d8a049c0318aa90012094c54d4063807a2a9c362806d153a14a44c9816f15421a0c0949135024e02fc21a8627108a06e489385cb07b2116474d4009878200248e4806280130024031c02500a6003403180010782009c7744009801210ec0128053001a018c00083c100161d148f1922d220203fc24e80270249018e02980010012002c3a280630a5e44043554063878247240108119004a002c031800d087632fc26d809d12f9018e1e080ac80a7002c358400980aa00245228007024625fc0eb817700aa00943a2830f010a1b1c24d868d14c2130c52e4009804a0da40318009078200840058053154a3e3401380b50456078c55a40538782002c3e9932300fe0e340fa80ad013a212c029407f878201fa031c03d004201544e2800900c600941b4834f00161b54271877713b6279405a89d9043202648d240b5800e002c3a2896a8133482483940638042279a004c02100161d1400489cd13d21d0c075941b0d5e1a3c4ec4009800e11140058009025a06dc1908aa719762a4a004c44500420574081800902861dc441a85150aad00262a98009004a0d3c005830b020a13dc2ab883510661dc43bd8139027501660058104804b002c01280010c710096005803d0049002e06e867125121d1402c81410d8a1a9c01e806300150166003803d0cd219bc3388893044243340108059006e069202cc66f0ce202641cb805881330084338811900ca018c01e86690cde06bc849886721f609dc02a803d01322a0c53340598cde19a433888930d1e3634866806300b2008407c811903c602d426480b90431018e334866f00c619bc37587450396088434687d901fa03cc0728021000e1c14375870100ca01bc08781a50cc214942b081ad07cd03f605680f281f31d1423b937281e70394380870500b219c401081191a5a1ec408640e58cde19a403186710dd61d140e5868d0e0a03f433782210fb219a407c85ff1c22495407980e500b200845508aa3266e2d5207ec0f30e0219c4010875f266e2a0a079c671037d0396375874503961a2c0a087d90e0a19a433786710042039442981190d6a4cdc15b8d0a81cb19bc3758745039608843ec87050cd200841a8824101f1016602c874501ba05043ec86710042019c35a40dd8cd219bc03140598d8e1bb4338802102320162065c03d0d4503162428264816f1c9405b40b180260712055c0091e2202c405540c3887a032a05bc72f03b1027e0e1837a80af18240034053997e45c47af404d82b6042a022c1b7049608e201ec04500ae000402d803d1ffa024c074403d80b6011488b828100021ac402b8aa90ce6014c04f8055105605a405e83a504da084411480c303e6013401e878f0f2e1e542eb87af0ed2213c86780c51dbe3c5473f80e51a3d027e02d801480a7016c00a805b222e014a03fc0ad0785011602d807f008a002203fcca10b6600240ed927115ae349202bc00900ae01fc15880010ca21d84934800102d501fe0f1805b80fe002202bc05705f60bf400093b5000d015e000829a808b02b40e0401b82923c1a004c045004203740a580090036016c0d48055084a015c0c1861d0be6097a02bc14b000206dc65f80b7013e06ac40a4009808a008400d805b01ba00241a18f11041606a43a7401b8036037400086b10ce2187a022c0dd0c3d006e06e8773000e016c00080450d62019400d80f30352158c02b40f3800206dc1e0838d00123c448e883d11bd200b47e088151f161ed40668da6808b0374022805b036a037430f80dd00aa00844e280291e96321a022c0450379016e06e861f01ba008402d8f8d004e052c02a8015197e299c72d809e80b70004003822901ba009c19f868d227e016c2da8a11138103760038347004e000406e834702fe07dca048ca50d6216cc7c6895881bb00040b5800101830e9400340af8cd600042e440a7892e347a01ec03d048a1d7a047c00d04e9) (ReplayFast.packedGroup 6 0x44d4034804d0012149401980791a3e07e403e8171164100ce89a8069009a0024292809b1a3e07e403e8171000a0c744d14017814e44d40348017007a012c02e803d00d9005e0538073003a00242928561001a016404a803309ce0f9c616801680e70024012800d003a01a429287470ac203dc89a803d266e021a036d3370f59016601e825680970264004c04b001244d403a834703fd012e01e8009004a01a43a391350e221c3c8cb86cd0d8207bc2db8109029625da004c03d00ea00240258259011644d4025801d01021d1c03483250ad206ec02c8709245e023202cc83700220c240f687330b6e219c820828c809701a400e922f00b201b40db80690e8e02d4039804b0a8501ce0db807310e6433a05ac1b700e6004418090ce80e701cc02c816a813701a489a933680f301e455440738e8e32c43a38073060a004438480b7003601d2039c68f0402026a036c25d00d314bc034800b00e60c2c867829700da0044100830080db01a40058073052e433c1858845037600f433a852f00da465c32180ba80e701d442281b900d200f408f852f226a06dc0538073257602d40a2800d12c502d601e852f0f4901ce25981c516f601ca053c07507aa0072044c145022901d6056801c80d300f429787470e121b04451801d015a047c1ea848280971c243298162803b44d402583c1109604648b18809003a052c0aa814500ba01a41238053003606dc1088ffb053a022432b401d809620248b191351096046401e801d1ff6006c2a7822701b24c34825401d809620248b191351096046401e801d000e089c84a930d01b1007600d801d2129012e01e913501b6212c8e48ee88037006c33986b1036e33ac6b08aa88037016c00d804b00ea0f5435b4075863e18bc0bc404b803606dc06680550d622aa402d804b036e087c06681f30f2240bc1e0826f014e01d418f92d30d3e02cc7cd840307a6136a03ac05b0096087c1c683d5102a0fc403a869f016501d67f28faf0d5a12441c48fd48037016c0258055036e087c06681f30f2240bc3ca884f0782466405a80b9014e00c47f2805b04de06dc10f804b00aa07cc3ca884f0f2240bc1e09199016a3dbc1ea88150d6e0fc420380751f5e006c0378037044902e60db80cd09d902d61e080b30d3e15dc96e40b380b60f047f3862f25a63e6c1e88f72814f029c6b240a9864e34f204ecbd30522085c221406b828a045a01bc037033201aa048c323216e1c9c3948785050e0a2c10d80e1033e09ac4424043997e3e8c1ff8fc2803b008402180b30a52002c8df87050042027405486eb0e020fa400e809125fa112c998846d04f232fc27e821281674c34382870104ea002c1f291bf0a6a12a4256809d01521c14380814b00aa27142128cbf1ebe10440d940a9821e02763808705013314949868ea304ea15b204ac0951af901fe058805780ae01fc08c40958a4a043a03fc4af094e12b402b800110ce00e45bd811501de2dfa02bc05701060004009827b031205f4144807f022212b425788670122061a02bc07f022604442569265216e0c94394832b0556004c0ce805680ff008433d86a702020c2c01c928f025e01fc1a7819724c6020c1b3809508da19ec003832106160264591921b162e16344d3409983d2196c1858099154a2c544d290890ede2b4c0b98ae28133000404c92830a1e26aa04cd21b00020c2c2c692830a1e2c6a04ac101161e0ad4586899f08da1634584407f8026000403f827b004219ec091808309ae106203fc0210cf61a9c0ca86a91772004c000902b1dca139412b402f80aa09ec03f89c506c200bc04181670532226a017c255007200ba03fc27b0042001c091807f1d0600bc48d80f1007208fc10e407f84f6008402a808303ba471c090891b0336068411f80390a624e9c1f391c51ea21532022c27b005301545338045005200f40b3860b272e0354932807f02960dd40d88c9a808b020c0224085812a0052022c54100aa10940228085181a2fca042c045010a051c25d40858d6200f42bd810f2359011601e8877008a043c774404580aa10941c68c0d005900a60428029004200e49a88083008900a6042802900aa001c0918425010603a45f9802707aa08a425d8c1b0dfe0472042c0210e8e14bc01e848a805300f438884f711fa00940108055190e035401489c5084a0212028c051046502560b38c87019e20aa045c00b122d01fe1a7807e802f005c00e808b026e0722043cc3f1166359a004c00b001102160d8858e80fb01f44ce407f804a0d7a035c0870165018e6ec82c71d3d002602d8916800b00144e68009153e018c5528511153a049c05f809d070d018e0048a9f007a2a9c0358063155619ec32e860b1fcd018e0048a9f024e00144e68a9d007a2a9c21a80bf00c6146c29f834f266e038a035c03d00d62aac00584e300c501ae0048005007a2a9c99b81190c16359a004c009024e00144e68a9d154e02fc0318523154a1d0c4004009824e00144e6803d154e018c04e807f00122aac28f860b00d6334c54b8155028a059489e407f800a27340938a9d007a2a9c21a8aa5021e14547e480d707b218bc1c04005953a00f40938aa7086a001454f80211556025403f9265154a043c30585131f9101fe5548063012a02140028a9f13262a74553812720de1c94633936707b201fc9638f30812b)))) (q (q (ReplayFast.packedGroup 6 0xfdc016401f868e4bec13d832b064a0e541c981a700a2028c020802b1796073c103801e809f00340268347103d000e001804508221c6a026c347001a09dc1ea8214802307ec02e400f8022003a025c011098d012600888b0808f00443ce4045802222f201bc0110bbd00d60088d92806700449f44031802233aa017c0111b9500b60088de0805300446dd4027802237a2011c0111bf1007600881fd1c0d006e2b38b710376073a004c0111bf50006000827704fa13d43b3823101ce002409940118046007403f801b002200140db82cb05723a2a00ec023003a006c008800501623ff2011c011000a006c414401d8022001400e802300fe00f40db82cb00de09ca011c01b00220014107800104f6020c00480290109007600d8011000a3ff4000827b005e3d040bd8fe7058e3a3a00dc01100aa0014462801b003a00e48e2807f007a12142578027078206dc26e82cb1e3e00b47a0817b0c5e008c512402d84f605ec7a040278036007403f81eb0036007401c91c5095a12bc01e85e1003a00f4008827b00364a44809905900724714257807f002a001c0bd80d11331007600e801b002200b402a800500de0b5c05583d5281e299c111929d004e359a016c01d0a6e006a00ec005002200747a082d71ac90076002801104c600740db805b07820154462802d006218bc0198035045a13743c8902f0ade01ec34e80c4806700741e0805b000a004413181b7005a34e2018c01d00b6359a016c5a90022015400288c505ae51143c8902f1e8618bc5128b6d044e385a014c05b000a004413181b700aa09ec003808300ca017c004886302ce0134643401d803a00b400a8029079500b600a8011000a0b5c0388029809e054a00ec03d002209ec00e80830012021200ec011000a098c0db401b8022015400288c5003600e407891c5007a121401483c109ba007403782cb005e02c40db401d803600741278011000a06dc3ba80328053006c01c91c5040a007601e8011008a001200dc01100820012008c01b071a004401483d5005a0074558926f26ca11b200ec01b002200740028851036e003400d801100520e341ea802d0062089400d8011003a02ac2ae80048063004400d8029000a00741c683d5005a00c420584308063006c1c6801100520f5401683d10782007405580051fce142c6eb80628053024c008401d807602ac1c68005238a03c4257809307aa1d4c01680291fb61954328846d24561342008c01d001a0042015c16d0016211a008c01b003a00ac00880ab000a00dc1e083d507a200c40248d6f044a011a024c0ab281e23142d28049187e41fc2058791192a3512024cc431ab2375c6a440318156001416280311902025c75e4031800a0b140188055118a16949a38791205e01243178a25060e2db41138e0a80933ab496b8e9e806f006c29b802a802302ac052801109f2063c3b0929703c60f545b8800d1d02020a015c01d003602ac002802b0e3630a46b482c7006e003461a4037800a0b1c04b402b803a006c015800d07aa02ac02a8005006e299c10a827680570074006802a806f01dc16e940e8057006c01d80ab000a0e6494c80290b063a040f182b2803b00140db82b905a2342c00d8005036e03341688011031e14dc1ea801d004f354c2038d62803b001416880ab1acd006e02a88c5003a0f040138039005601fc00d84dd090a4f4c2b1401b8036009c015807f0a720012015c0270072006c00e83c100aa001446281b710a200ac26e8485006e064c0354037a52200e402d93e1023604645dc81d310ce1d9c04f83ea8057006c0254027804e0034003801d07820154462805b0036009c034802b0b523ffc3c8902f006e1374242822700921a7449787a480930f0402a88c50056016c2d48fff0f2240bc04e83d300a500de2d48005118a243c18a862f144a2db41138cf4804f006c00e805b000a06dc07a804905720b4420885dd081a30d401b8d0c8037007402d801b007247140788753004e170c02b9351032e092406c4027803a006c0788753007247140db80270182404a013c05b0b62001416988c500aa0f0424284dd195624ec3c8902f01663df200dc01d00b60f0402a88c5004e1374242801b001a016400880730cf50166460841102f1006e00e83c100aa2314013822d0f2240bc26e8485000a06dc00d82d1002219ec34e80590ade359202cc00505a2016c5414027804e00340364027803a01b402c801100b601cc33d800700ca01d40bb8e810cd64a5c48081e50322009a03ac05b0d2101ce27c86a90d4e4a5c19c8e810935016602d8059015e05da036c005036e0b4469c4059800a02a43178d3f05ba3f9a025c359000901260028973036d007600e804b0126003400286e30196100c20880ad197d00760248093009600f400280f5003a0164317939d036d01a635080048097078c02580690b8600343e4803d01b101a60f1804b0ec21f248ed80068097024c025800d007a024c02585c30b920362013c0110c9a0bcc33d85c5041a031c3128235054a413c1b9814f1201008e02f8c7901e2080a00ec1b703c600f400282d1004e1d2433f86b3003a008c26440279f1a009c0c54059932e348a029c5d321b21a92026c27f1389012e0db80cd000900ce1698f208047093405088a6803b1d843444017965e5032004c01d00121584011801700a6) (ReplayFast.packedGroup 4 0x16ec94b88288007000c004800f068e00aa001c0090006001c02f8017004e006c135801108d9006e1a3808e802f0d1c774400380020024002834700061a9c005800d04ea04c42e183d3087e1732005c009068e17243354003800e0c8425b8a51001a415c00140098002002407d8009068e01fc005811900260f542c9827b0d6e2ac40248b0e8017000400484ab01620f545b884ab068e0072004c0090002001c1a381b707aa1adc00b4009800200140038321068e0024012827b005200fc2e183d5004e006c00585b713a2018200dc34704f600040d3926508d900260008005000e0c841a3800907aa00ec849800b8d6e2c3c767804a801300040028347072600342e183d50012002c254801b003b11b449c4009801a09dc91693b90012271c3a4901b108611b402140098e36011420582e4800300041858880800306dc1958325068e002400e81190072004c13d800127a60244087846d004d007600e8009068e007c010867b001e00ae0198b0e803b00240028347009a09ec97d802900a22eac17b801d158a012c349401fa66e00c2004c347003e0024058827a801300341a3881f003e00e419583470b2612ac0588223045e0024088815e801309dc2e5930d008e002200fc005009e007c1a392fb04ea09ec19580df03c22e3c986802f0012)) (q (ReplayFast.packedGroup 2 0x1414d800708ca0222003c0010006001435884ad00120d1c3d2400580060024002811900260d1c18c93d30f49001600180b10002001c0018009068e01fc2dc93b9007221c415580050032079a002c66b132a08dc0e640038006001c1a381b705360804019940c8007002c002800100060d1c0038321001a) (q (ReplayFast.packedGroup 1 0x1600080ac8007009c01183c9005d00060008003000a001c14d80090072471458080ed16ea04640808347036e0a24033827d179200da003c0030072) (ReplayFast.packedGroup 0 0x3d000200cc0bb4001800a000400a80350192000400280030029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33139 : (runProg 6 (evenMask 217) (s33139,get4 s33139 0) p33139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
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
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h68 h76 h82 h87 h88 h90 h96 h102 h103 h108 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s33139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z948 87),(R (R Z5197 u32 32) u96 96),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u38 Z1935 38),(R (R Z6612 u44 44) u108 108),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2750,(R Z7289 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1171 87),(R (R Z5394 u103 103) u120 120),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2134,(R Z6968 u116 116),Z2134,Z2134⟩,⟨(R Z3017 u90 90),Z7576,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z459,(R (R Z4640 u103 103) u120 120),Z459,Z459⟩,⟨(R Z1388 u95 95),(R (R (R Z5728 u32 32) u96 96) u103 103),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u38 Z2353 38),Z7096,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3220,(R (R Z7673 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨Z705,(R Z4919 u76 76),Z705,Z705⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6095,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),(R Z7192 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,Z7769,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z983 24),(R (R Z5263 u32 32) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2030,(R (R Z6676 u44 44) u108 108),Z2030,Z2030⟩,⟨(R Z2804 u102 102),(R (R Z7357 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u38 Z267 38),Z4044,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1259,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1259,Z1259⟩,⟨Z2169,Z6994,Z2169,Z2169⟩,⟨(R Z3094 u44 44),Z7604,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z512,Z4771,Z512,Z512⟩,⟨Z1429,(R (R Z5745 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2371,Z7114,Z2371,Z2371⟩,⟨(R u63 Z3242 63),Z7696,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z721,(R (R (R Z5006 u32 32) u76 76) u96 96),Z721,Z721⟩,⟨Z1765,(R Z6207 u82 82),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R Z7227 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3505,Z7796,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1064 87),(R Z5327 u90 90),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u38 Z2046 38),(R Z6898 u116 116),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u49 Z2929 49),(R Z7395 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4378 u32 32) u90 90) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1294,(R Z5577 u90 90),Z1294,Z1294⟩,⟨(R Z2212 u44 44),Z7018,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),Z7632,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4825 u90 90),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1491,(R Z5827 u103 103),Z1491,Z1491⟩,⟨(R Z2400 u102 102),Z7136,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3270 63),(R (R (R Z7724 u44 44) u108 108) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5070 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,(R (R Z6431 u44 44) u108 108),Z1818,Z1818⟩,⟨(R u49 Z2610 49),(R Z7246 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R (R (R Z7824 u44 44) u108 108) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3854,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R u24 Z1091 24),(R (R Z5367 u32 32) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2107,Z6922,Z2107,Z2107⟩,⟨Z2981,(R (R Z7463 u44 44) u108 108),Z2981,Z2981⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4532 u32 32) u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1312,(R (R Z5656 u32 32) u96 96),Z1312,Z1312⟩,⟨Z2326,(R Z7043 u82 82),Z2326,Z2326⟩,⟨Z3200,Z7650,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),(R Z4882 u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,Z5865,Z1519,Z1519⟩,⟨Z2495,Z7162,Z2495,Z2495⟩,⟨Z3394,Z7750,Z3394,Z3394⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5141 u32 32) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1880 38),Z6543,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2671,(R (R (R Z7267 u44 44) u82 82) u108 108),Z2671,Z2671⟩,⟨Z3647,(R (R Z7845 u44 44) u108 108),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3696,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z952,(R Z5205 u120 120),Z952,Z952⟩,⟨(R u38 Z1939 38),Z6624,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u38 Z2763 38),Z7322,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3996 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5404,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2142,Z6975,Z2142,Z2142⟩,⟨(R u127 Z3045 127),Z7581,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z475,(R Z4733 u76 76),Z475,Z475⟩,⟨(R Z1393 u95 95),(R (R Z5732 u32 32) u96 96),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u38 Z2357 38),Z7100,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3224,(R (R (R Z7679 u44 44) u108 108) u116 116),Z3224,Z3224⟩⟩,⟨⟨Z709,(R (R Z4938 u76 76) u90 90),Z709,Z709⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6131,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),(R (R Z7199 u82 82) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,Z7774,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z5267 u32 32) u96 96),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z2034 38),(R (R Z6684 u44 44) u108 108),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7368,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z284,(R (R Z4148 u32 32) u96 96),Z284,Z284⟩,⟨Z1277,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1277,Z1277⟩,⟨Z2179,Z6999,Z2179,Z2179⟩,⟨Z3110,Z7614,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4788 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R (R Z5750 u32 32) u96 96) u120 120),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2380,Z7118,Z2380,Z2380⟩,⟨(R u127 Z3250 127),Z7704,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,(R Z6219 u82 82),Z1783,Z1783⟩,⟨(R u49 Z2547 49),(R Z7231 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3545,Z7801,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3800,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1077 24),(R Z5333 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2050,(R Z6904 u82 82),Z2050,Z2050⟩,⟨(R u113 Z2943 113),(R (R Z7439 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R (R Z4428 u32 32) u96 96),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1298,(R (R Z5585 u90 90) u120 120),Z1298,Z1298⟩,⟨Z2235,(R (R Z7027 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u127 Z3162 127),(R (R Z7638 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4852 u32 32) u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1496 u95 95),(R (R Z5835 u103 103) u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7143,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),Z7729,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5084,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1830,(R (R Z6476 u44 44) u108 108),Z1830,Z1830⟩,⟨(R u113 Z2635 113),(R Z7251 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3596,Z7828,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3863,(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨Z1095,(R (R Z5371 u32 32) u96 96),Z1095,Z1095⟩,⟨Z2112,Z6930,Z2112,Z2112⟩,⟨Z2992,(R Z7471 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4541 u32 32) u96 96) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1363,(R (R Z5662 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2338,(R Z7047 u82 82),Z2338,Z2338⟩,⟨Z3208,(R Z7657 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z689,Z4888,Z689,Z689⟩,⟨Z1535,(R Z5870 u120 120),Z1535,Z1535⟩,⟨(R Z2503 u108 108),(R (R Z7166 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3418,Z7755,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6555,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u49 Z2706 49),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3654,(R Z7849 u116 116),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3706,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R Z5225 u90 90),Z970,Z970⟩,⟨(R u38 Z1943 38),Z6639,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2773 38),(R (R Z7338 u44 44) u108 108),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4007 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1195 24),(R Z5415 u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2146,Z6981,Z2146,Z2146⟩,⟨(R u127 Z3056 127),Z7587,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z492,(R Z4744 u76 76),Z492,Z492⟩,⟨Z1398,(R (R Z5736 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2361,Z7105,Z2361,Z2361⟩,⟨Z3228,Z7684,Z3228,Z3228⟩⟩,⟨⟨Z713,(R Z4951 u76 76),Z713,Z713⟩,⟨Z1736,Z6147,Z1736,Z1736⟩,⟨(R u113 Z2534 113),(R Z7217 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,(R (R Z7782 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1048,(R (R Z5289 u103 103) u120 120),Z1048,Z1048⟩,⟨Z2038,(R Z6884 u82 82),Z2038,Z2038⟩,⟨(R u24 Z2874 24),Z7375,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z294,(R (R Z4210 u32 32) u96 96),Z294,Z294⟩,⟨(R Z1285 u90 90),(R (R Z5561 u90 90) u103 103),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2183 u108 108),Z7007,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7618 u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4796 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,(R (R Z5765 u103 103) u120 120),Z1470,Z1470⟩,⟨Z2387,Z7127,Z2387,Z2387⟩,⟨(R u127 Z3255 127),Z7711,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5032 u76 76) u103 103),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,(R (R Z6275 u44 44) u108 108),Z1791,Z1791⟩,⟨(R u49 Z2551 49),(R Z7236 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3564,(R (R Z7810 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1082,(R (R Z5337 u90 90) u120 120),Z1082,Z1082⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z6908 u82 82),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2953 113),(R (R Z7448 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z375 u4 4),(R (R Z4470 u32 32) u96 96),(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1302,(R (R Z5602 u32 32) u96 96),Z1302,Z1302⟩,⟨(R Z2240 u108 108),(R Z7031 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),Z7642,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4856 u32 32) u96 96) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1505,(R Z5847 u120 120),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7151,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,Z7739,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z760 15),(R Z5108 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u68 Z1848 68),Z6507,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2653,(R Z7255 u82 82),Z2653,Z2653⟩,⟨Z3632,Z7832,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u76 76),Z3874,(R (R u68 Z192 68) u76 76),(R (R u68 Z192 68) u76 76)⟩,⟨Z1122,Z5376,Z1122,Z1122⟩,⟨Z2119,Z6939,Z2119,Z2119⟩,⟨Z3003,(R Z7486 u116 116),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4546 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R (R Z5712 u32 32) u96 96),Z1370,Z1370⟩,⟨Z2344,(R Z7051 u82 82),Z2344,Z2344⟩,⟨Z3212,(R Z7664 u116 116),Z3212,Z3212⟩⟩,⟨⟨Z693,Z4899,Z693,Z693⟩,⟨(R (R Z1548 u90 90) u96 96),Z6043,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2510 49),(R Z7171 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3434,(R (R Z7761 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨Z875,(R Z5154 u120 120),Z875,Z875⟩,⟨(R u38 Z1927 38),(R (R Z6583 u44 44) u108 108),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2731 113),(R Z7277 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z975 24),(R (R Z5258 u32 32) u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1978,Z6659,Z1978,Z1978⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7350 u116 116),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z259,Z4022,Z259,Z259⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5522 u90 90),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2156,Z6988,Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z7595,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4761,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1408,(R (R Z5741 u32 32) u96 96),Z1408,Z1408⟩,⟨(R u38 Z2365 38),Z7110,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3235 63),Z7690,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z717,(R (R Z4988 u76 76) u120 120),Z717,Z717⟩,⟨(R Z1760 u102 102),Z6163,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2538 113),(R Z7223 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,(R (R Z7789 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3762,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1057,(R Z5304 u120 120),Z1057,Z1057⟩,⟨(R u38 Z2042 38),Z6891,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2880,(R (R Z7383 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4271 u32 32) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1290,(R Z5567 u90 90),Z1290,Z1290⟩,⟨Z2187,Z7012,Z2187,Z2187⟩,⟨(R u63 Z3127 63),(R (R Z7626 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z568,(R Z4819 u90 90),Z568,Z568⟩,⟨Z1480,(R Z5819 u103 103),Z1480,Z1480⟩,⟨(R Z2396 u102 102),(R (R Z7132 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3265 63),Z7716,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5047 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u103 103),Z6320,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7241 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3574,Z7817,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1087 24),(R (R Z5352 u32 32) u96 96),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2083,(R Z6913 u82 82),Z2083,Z2083⟩,⟨Z2961,(R (R Z7456 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u68 Z390 68),(R (R Z4516 u32 32) u96 96),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1306,(R (R Z5607 u32 32) u96 96),Z1306,Z1306⟩,⟨Z2315,Z7036,Z2315,Z2315⟩,⟨Z3195,Z7646,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),(R Z4865 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1509,(R Z5857 u120 120),Z1509,Z1509⟩,⟨(R Z2477 u44 44),Z7156,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3326,(R Z7745 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5116 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,Z6519,Z1871,Z1871⟩,⟨Z2665,(R Z7263 u82 82),Z2665,Z2665⟩,⟨Z3641,Z7838,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3879,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1126 u88 88),Z5380,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2128,Z6945,Z2128,Z2128⟩,⟨(R Z3013 u90 90),Z7571,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4622 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1377,(R (R Z5716 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2349,Z7066,Z2349,Z2349⟩,⟨Z3216,Z7669,Z3216,Z3216⟩⟩,⟨⟨Z697,(R Z4905 u76 76),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6071,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3451,Z7765,Z3451,Z3451⟩⟩,⟨⟨Z889,Z5176,Z889,Z889⟩,⟨(R u38 Z1931 38),Z6603,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2739 113),(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3690,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z949 87),Z5198,(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R u38 Z1936 38),Z6615,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2753,(R (R Z7290 u82 82) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1174 87),(R Z5396 u103 103),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2135,Z6969,Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z7577,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z471,(R Z4682 u120 120),Z471,Z471⟩,⟨(R Z1389 u95 95),(R (R (R (R Z5729 u32 32) u96 96) u103 103) u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2354,Z7097,Z2354,Z2354⟩,⟨Z3221,Z7674,Z3221,Z3221⟩⟩,⟨⟨Z706,(R (R (R Z4926 u32 32) u76 76) u96 96),Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6103 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),(R Z7195 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,Z7770,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,(R (R Z5264 u32 32) u96 96),Z985,Z985⟩,⟨(R u38 Z2031 38),(R (R (R Z6679 u44 44) u108 108) u116 116),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R Z2805 u102 102) u120 120),Z7360,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z275,(R (R (R Z4078 u32 32) u76 76) u96 96),Z275,Z275⟩,⟨Z1260,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1260,Z1260⟩,⟨Z2170,(R (R Z6996 u44 44) u108 108),Z2170,Z2170⟩,⟨(R Z3096 u44 44),(R (R Z7607 u44 44) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4773 u32 32) u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5747 u32 32) u96 96) u120 120),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2375,(R Z7115 u116 116),Z2375,Z2375⟩,⟨(R u63 Z3247 63),(R (R Z7700 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z722,(R (R (R Z5007 u32 32) u76 76) u96 96),Z722,Z722⟩,⟨Z1770,(R Z6211 u82 82),Z1770,Z1770⟩,⟨(R u49 Z2544 49),(R Z7228 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3517,(R (R Z7798 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨(R u87 Z1065 87),(R Z5328 u90 90),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2047,Z6899,Z2047,Z2047⟩,⟨(R u49 Z2930 49),Z7427,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1295,(R Z5580 u90 90),Z1295,Z1295⟩,⟨(R Z2214 u44 44),(R Z7019 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),Z7633,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z4827 u32 32) u96 96),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1493,(R Z5828 u103 103),Z1493,Z1493⟩,⟨Z2401,Z7137,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R (R Z7725 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5074 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1819,(R (R Z6432 u44 44) u108 108),Z1819,Z1819⟩,⟨(R u113 Z2632 113),(R Z7247 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3591,(R (R Z7825 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3858,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u24 Z1092 24),(R (R Z5368 u32 32) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2108,Z6925,Z2108,Z2108⟩,⟨Z2984,Z7464,Z2984,Z2984⟩⟩,⟨⟨Z406,(R (R Z4536 u32 32) u96 96),Z406,Z406⟩,⟨Z1314,(R (R Z5659 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2328,(R Z7044 u82 82),Z2328,Z2328⟩,⟨Z3201,Z7651,Z3201,Z3201⟩⟩,⟨⟨Z669,Z4884,Z669,Z669⟩,⟨Z1520,(R Z5866 u120 120),Z1520,Z1520⟩,⟨Z2496,(R (R Z7163 u44 44) u108 108),Z2496,Z2496⟩,⟨Z3395,(R Z7751 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5142 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,Z6548,Z1897,Z1897⟩,⟨Z2672,(R Z7268 u82 82),Z2672,Z2672⟩,⟨Z3649,(R (R (R Z7846 u44 44) u108 108) u116 116),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3697,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z960 87),Z5206,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u38 Z1940 38),Z6631,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u38 Z2767 38),Z7323,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z233 65),Z4000,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5408,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2143,(R (R Z6977 u44 44) u108 108),Z2143,Z2143⟩,⟨(R u127 Z3049 127),(R (R Z7583 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z478,(R Z4734 u76 76),Z478,Z478⟩,⟨Z1394,(R (R Z5733 u32 32) u96 96),Z1394,Z1394⟩,⟨Z2358,(R (R Z7102 u44 44) u108 108),Z2358,Z2358⟩,⟨Z3225,(R (R Z7680 u44 44) u108 108),Z3225,Z3225⟩⟩,⟨⟨Z710,(R (R (R Z4941 u32 32) u76 76) u96 96),Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6135,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),(R Z7200 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R (R Z7777 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5269 u103 103),Z1023,Z1023⟩,⟨Z2035,(R (R Z6687 u44 44) u108 108),Z2035,Z2035⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7370,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z285,(R Z4158 u103 103),Z285,Z285⟩,⟨Z1280,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1280,Z1280⟩,⟨Z2180,Z7000,Z2180,Z2180⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7615 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4789,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z5751 u32 32) u96 96) u120 120),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2381,Z7121,Z2381,Z2381⟩,⟨(R u127 Z3251 127),(R (R Z7707 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1785,(R Z6220 u82 82),Z1785,Z1785⟩,⟨(R u49 Z2548 49),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3546,Z7804,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3811,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1079 24),(R Z5334 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2055,(R Z6905 u82 82),Z2055,Z2055⟩,⟨(R u113 Z2946 113),Z7440,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,(R Z4438 u103 103),Z353,Z353⟩,⟨Z1299,(R (R Z5598 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2236 u108 108),(R (R (R Z7028 u44 44) u108 108) u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),Z7639,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4853 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1497 u95 95),(R (R Z5836 u103 103) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7144,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7730 u116 116),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5102 u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R (R Z1843 u4 4) u44 44),Z6496,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R u113 Z2636 113),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3602,Z7829,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z3866,(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨Z1110,(R (R Z5372 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2113,Z6934,Z2113,Z2113⟩,⟨Z2994,Z7472,Z2994,Z2994⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4542 u32 32) u96 96) u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1364,(R (R (R Z5709 u32 32) u96 96) u103 103),Z1364,Z1364⟩,⟨Z2339,(R (R (R Z7048 u44 44) u82 82) u108 108),Z2339,Z2339⟩,⟨Z3209,Z7660,Z3209,Z3209⟩⟩,⟨⟨Z690,Z4894,Z690,Z690⟩,⟨Z1536,(R (R Z5934 u44 44) u108 108),Z1536,Z1536⟩,⟨Z2504,Z7168,Z2504,Z2504⟩,⟨Z3420,Z7758,Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5146 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),Z6563,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2707 49),(R Z7274 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3658,Z7851,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z971 24),(R (R Z5232 u90 90) u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1944 38),(R Z6643 u116 116),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2775,(R Z7340 u116 116),Z2775,Z2775⟩⟩,⟨⟨Z244,(R (R Z4008 u32 32) u96 96),Z244,Z244⟩,⟨(R u24 Z1198 24),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2153,Z6982,Z2153,Z2153⟩,⟨(R u127 Z3057 127),Z7590,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z503,(R Z4754 u90 90),Z503,Z503⟩,⟨Z1402,(R (R Z5737 u32 32) u96 96),Z1402,Z1402⟩,⟨(R u38 Z2362 38),Z7106,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3229,(R Z7685 u116 116),Z3229,Z3229⟩⟩,⟨⟨Z714,(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),Z714,Z714⟩,⟨Z1752,(R (R Z6151 u44 44) u108 108),Z1752,Z1752⟩,⟨(R u113 Z2535 113),(R Z7218 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,Z7785,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1051 87),(R Z5290 u103 103),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2039,Z6886,Z2039,Z2039⟩,⟨(R u24 Z2875 24),(R (R Z7378 u44 44) u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4212 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1286 u90 90),(R (R Z5562 u90 90) u103 103),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2184 u108 108),Z7009,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7620 u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z556 79),Z4797,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,Z5779,Z1471,Z1471⟩,⟨Z2390,Z7129,Z2390,Z2390⟩,⟨(R u127 Z3257 127),(R (R Z7713 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1799,(R (R Z6276 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u113 Z2572 113),(R Z7237 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3566,(R (R Z7811 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1083,(R Z5339 u90 90),Z1083,Z1083⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z6909 u82 82),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2955 113),(R Z7450 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u68 Z380 68),(R (R Z4472 u32 32) u96 96),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1303,(R (R Z5604 u32 32) u96 96),Z1303,Z1303⟩,⟨Z2241,Z7032,Z2241,Z2241⟩,⟨Z3175,Z7643,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4857 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,Z5849,Z1506,Z1506⟩,⟨Z2454,(R (R Z7153 u44 44) u108 108),Z2454,Z2454⟩,⟨Z3320,Z7741,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),(R Z5110 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u68 Z1851 68),Z6511,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2655,(R Z7256 u82 82),Z2655,Z2655⟩,⟨Z3633,(R (R Z7833 u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u76 76),Z3875,(R (R u68 Z193 68) u76 76),(R (R u68 Z193 68) u76 76)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5377,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2121,Z6942,Z2121,Z2121⟩,⟨Z3005,Z7488,Z3005,Z3005⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4548 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,(R (R Z5713 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2345,(R Z7052 u82 82),Z2345,Z2345⟩,⟨Z3213,Z7665,Z3213,Z3213⟩⟩,⟨⟨Z694,Z4900,Z694,Z694⟩,⟨(R (R Z1549 u90 90) u96 96),Z6059,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2511 49),Z7172,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3436,(R (R Z7762 u44 44) u108 108),Z3436,Z3436⟩⟩,⟨⟨Z886,(R Z5168 u103 103),Z886,Z886⟩,⟨(R u38 Z1928 38),(R (R Z6584 u44 44) u108 108),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2732 113),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z977 24),(R (R (R Z5260 u32 32) u96 96) u103 103),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1998,Z6660,Z1998,Z1998⟩,⟨(R Z2801 u120 120),Z7351,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z261,Z4034,Z261,Z261⟩,⟨(R (R u24 (R Z1207 u23 23) 24) u32 32),(R (R (R Z5532 u32 32) u90 90) u96 96),(R (R u24 (R Z1207 u23 23) 24) u32 32),(R (R u24 (R Z1207 u23 23) 24) u32 32)⟩,⟨(R Z2162 u44 44),Z6990,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3068,Z7596,Z3068,Z3068⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4764,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1409,(R (R Z5742 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u38 Z2366 38),Z7111,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3237 63),(R (R Z7692 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z718,(R (R (R Z5002 u32 32) u76 76) u96 96),Z718,Z718⟩,⟨(R Z1761 u102 102),(R Z6196 u82 82),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2540 113),(R (R Z7224 u82 82) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,(R (R Z7790 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3763,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1058,(R Z5307 u120 120),Z1058,Z1058⟩,⟨(R u38 Z2043 38),Z6893,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2912,(R (R (R Z7389 u44 44) u108 108) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4272 u32 32) u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1291,(R Z5568 u90 90),Z1291,Z1291⟩,⟨(R Z2188 u108 108),(R Z7013 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3128 63),Z7629,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4821 u90 90),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1481,(R (R Z5820 u103 103) u120 120),Z1481,Z1481⟩,⟨Z2397,Z7133,Z2397,Z2397⟩,⟨(R u63 Z3266 63),Z7717,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5054 u76 76) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u103 103),Z6323,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2594,(R (R (R Z7243 u44 44) u82 82) u108 108),Z2594,Z2594⟩,⟨Z3575,(R (R Z7818 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3842,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u24 Z1088 24),(R (R Z5363 u32 32) u96 96),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2084,(R (R Z6914 u82 82) u116 116),Z2084,Z2084⟩,⟨Z2965,Z7459,Z2965,Z2965⟩⟩,⟨⟨(R u68 Z392 68),(R (R (R Z4522 u32 32) u96 96) u103 103),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1307,Z5643,Z1307,Z1307⟩,⟨Z2316,(R Z7040 u82 82),Z2316,Z2316⟩,⟨Z3196,(R (R Z7647 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z657 79),(R Z4876 u103 103),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z5859,Z1510,Z1510⟩,⟨Z2478,Z7157,Z2478,Z2478⟩,⟨Z3327,Z7746,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5127 u32 32) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1873 38),Z6536,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2666,(R Z7264 u82 82),Z2666,Z2666⟩,⟨Z3642,Z7839,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5390 u103 103),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2130,Z6960,Z2130,Z2130⟩,⟨(R Z3014 u90 90),(R (R Z7573 u44 44) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4626 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,(R (R (R Z5725 u32 32) u96 96) u103 103),Z1381,Z1381⟩,⟨(R u38 Z2350 38),Z7074,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3217,(R Z7670 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z702,(R (R (R Z4910 u32 32) u76 76) u96 96),Z702,Z702⟩,⟨Z1659,Z6079,Z1659,Z1659⟩,⟨(R u49 Z2522 49),(R (R Z7185 u82 82) u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3452,(R Z7766 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z917,Z5186,Z917,Z917⟩,⟨(R u38 Z1932 38),Z6607,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2743 113),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z950 87),(R Z5200 u103 103),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u38 Z1937 38),Z6616,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2756 38),(R (R Z7291 u82 82) u116 116),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3930 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5399,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2136,Z6972,Z2136,Z2136⟩,⟨(R u63 Z3025 63),Z7578,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z472,(R Z4710 u120 120),Z472,Z472⟩,⟨(R Z1390 u95 95),(R (R (R Z5730 u32 32) u96 96) u103 103),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2355,Z7098,Z2355,Z2355⟩,⟨Z3222,Z7677,Z3222,Z3222⟩⟩,⟨⟨Z707,(R Z4927 u76 76),Z707,Z707⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6107,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R (R Z7771 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z988 24),(R (R (R Z5265 u32 32) u96 96) u120 120),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z2032 38),(R (R (R Z6680 u44 44) u108 108) u116 116),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2806,Z7362,Z2806,Z2806⟩⟩,⟨⟨Z276,(R (R (R Z4080 u32 32) u76 76) u96 96),Z276,Z276⟩,⟨Z1273,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1273,Z1273⟩,⟨Z2171,Z6997,Z2171,Z2171⟩,⟨(R Z3097 u44 44),Z7610,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4781 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5748 u32 32) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2377,Z7116,Z2377,Z2377⟩,⟨(R u127 Z3248 127),Z7701,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,(R (R (R Z5008 u32 32) u76 76) u96 96),Z723,Z723⟩,⟨Z1771,(R (R (R Z6215 u44 44) u82 82) u108 108),Z1771,Z1771⟩,⟨(R u49 Z2545 49),(R Z7229 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3519,Z7799,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1074,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1074,Z1074⟩,⟨Z2048,Z6900,Z2048,Z2048⟩,⟨(R u49 Z2932 49),(R (R Z7429 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R (R Z4412 u90 90) u120 120),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1296,(R (R Z5581 u90 90) u120 120),Z1296,Z1296⟩,⟨Z2229,Z7020,Z2229,Z2229⟩,⟨(R u127 Z3153 127),Z7635,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R (R Z4849 u32 32) u96 96),Z618,Z618⟩,⟨(R Z1494 u95 95),(R (R Z5832 u103 103) u120 120),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7138,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z7726 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5077 u32 32) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1821,Z6464,Z1821,Z1821⟩,⟨(R u113 Z2633 113),(R Z7249 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3593,(R (R Z7826 u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3860,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨Z1093,(R (R Z5369 u32 32) u96 96),Z1093,Z1093⟩,⟨Z2109,(R (R Z6927 u44 44) u108 108),Z2109,Z2109⟩,⟨Z2989,(R (R Z7469 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4538 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R (R (R Z5660 u32 32) u96 96) u120 120),Z1341,Z1341⟩,⟨Z2329,(R Z7045 u82 82),Z2329,Z2329⟩,⟨Z3202,Z7653,Z3202,Z3202⟩⟩,⟨⟨Z671,Z4885,Z671,Z671⟩,⟨(R Z1526 u32 32),(R Z5867 u120 120),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R Z2501 u108 108),(R (R (R Z7164 u44 44) u108 108) u116 116),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3397,Z7752,Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5143 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1918 u102 102) u103 103),(R (R Z6551 u44 44) u108 108),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨Z2673,(R Z7270 u82 82),Z2673,Z2673⟩,⟨Z3651,(R (R (R Z7847 u44 44) u108 108) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3699,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z961 87),(R Z5222 u90 90),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u38 Z1941 38),(R (R Z6635 u44 44) u108 108),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2768,Z7325,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4005 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5411,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2144,Z6978,Z2144,Z2144⟩,⟨(R u127 Z3050 127),Z7584,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z483,(R (R Z4737 u76 76) u90 90),Z483,Z483⟩,⟨Z1396,(R (R Z5734 u32 32) u96 96),Z1396,Z1396⟩,⟨(R u38 Z2359 38),Z7103,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3226,(R (R Z7681 u44 44) u108 108),Z3226,Z3226⟩⟩,⟨⟨Z711,(R Z4945 u76 76),Z711,Z711⟩,⟨Z1712,Z6139,Z1712,Z1712⟩,⟨(R u113 Z2532 113),(R Z7215 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3467,(R Z7779 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3747,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1045 u23 23),(R Z5274 u120 120),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2036,(R (R Z6688 u44 44) u108 108),Z2036,Z2036⟩,⟨Z2871,Z7371,Z2871,Z2871⟩⟩,⟨⟨Z287,Z4162,Z287,Z287⟩,⟨(R Z1282 u90 90),(R (R Z5548 u90 90) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2181,(R (R Z7004 u44 44) u108 108),Z2181,Z2181⟩,⟨(R Z3119 u116 116),Z7616,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4791 u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,(R (R Z5752 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2384,(R (R Z7123 u44 44) u108 108),Z2384,Z2384⟩,⟨(R u127 Z3253 127),Z7708,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5018 u76 76) u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,Z6256,Z1786,Z1786⟩,⟨(R u49 Z2549 49),(R Z7234 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3547,(R (R Z7808 u44 44) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3813,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1080 24),(R Z5335 u90 90),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2074,(R Z6906 u82 82),Z2074,Z2074⟩,⟨(R u113 Z2947 113),Z7442,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4442,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1300,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1300,Z1300⟩,⟨(R Z2237 u108 108),(R (R Z7029 u44 44) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),(R Z7640 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4854 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1499 u95 95),Z5843,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7147 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,Z7732,Z3317,Z3317⟩⟩,⟨⟨Z758,(R (R (R Z5104 u32 32) u90 90) u96 96),Z758,Z758⟩,⟨(R (R Z1844 u4 4) u44 44),Z6503,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R Z2645 u116 116),(R Z7253 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3613,(R Z7830 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z190 68),Z3868,(R u68 Z190 68),(R u68 Z190 68)⟩,⟨Z1111,(R Z5374 u103 103),Z1111,Z1111⟩,⟨Z2115,Z6936,Z2115,Z2115⟩,⟨Z2997,(R (R (R Z7480 u44 44) u108 108) u116 116),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4543 u32 32) u96 96) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1366,(R (R Z5710 u32 32) u96 96),Z1366,Z1366⟩,⟨Z2342,(R Z7049 u82 82),Z2342,Z2342⟩,⟨Z3210,(R (R Z7662 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨Z691,Z4897,Z691,Z691⟩,⟨Z1546,Z6031,Z1546,Z1546⟩,⟨(R Z2505 u108 108),Z7169,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3432,(R (R Z7759 u44 44) u108 108),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5147 u32 32) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1925 38),Z6564,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2719 49),(R (R Z7275 u82 82) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3660,(R Z7852 u116 116),Z3660,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z972,(R (R Z5236 u32 32) u96 96),Z972,Z972⟩,⟨(R u38 Z1948 38),(R (R Z6655 u44 44) u108 108),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2788,Z7341,Z2788,Z2788⟩⟩,⟨⟨Z247,(R Z4018 u103 103),Z247,Z247⟩,⟨(R u24 Z1201 24),(R (R Z5518 u90 90) u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2154,Z6984,Z2154,Z2154⟩,⟨(R u127 Z3061 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4757 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1403,(R (R Z5739 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u38 Z2363 38),Z7107,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3232 63),(R Z7686 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,(R (R (R Z4976 u76 76) u90 90) u120 120),Z715,Z715⟩,⟨Z1753,(R (R Z6152 u44 44) u108 108),Z1753,Z1753⟩,⟨(R u113 Z2536 113),(R Z7220 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,(R (R Z7787 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1052 87),(R Z5295 u120 120),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2040,Z6888,Z2040,Z2040⟩,⟨(R u24 Z2877 24),(R Z7380 u116 116),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4269 u32 32) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1287,(R (R (R Z5563 u90 90) u103 103) u120 120),Z1287,Z1287⟩,⟨(R Z2185 u108 108),Z7010,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7623 u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,(R Z5783 u120 120),Z1478,Z1478⟩,⟨Z2393,Z7130,Z2393,Z2393⟩,⟨(R u127 Z3260 127),Z7714,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z5040 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1800,Z6280,Z1800,Z1800⟩,⟨(R u113 Z2573 113),(R Z7238 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3569,Z7813,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1084,(R (R Z5341 u32 32) u96 96),Z1084,Z1084⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6910 u82 82),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2956 113),Z7453,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z383,(R Z4482 u103 103),Z383,Z383⟩,⟨Z1304,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1304,Z1304⟩,⟨Z2295,Z7033,Z2295,Z2295⟩,⟨Z3177,Z7644,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4858 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,(R Z5850 u120 120),Z1507,Z1507⟩,⟨(R Z2475 u44 44),Z7154,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3322,(R (R Z7743 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z763 15),(R Z5111 u90 90),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u68 Z1857 68),(R (R Z6515 u44 44) u108 108),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2661,(R Z7258 u82 82),Z2661,Z2661⟩,⟨Z3637,(R (R (R Z7834 u44 44) u108 108) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z194,Z3876,Z194,Z194⟩,⟨(R (R Z1124 u82 82) u88 88),Z5378,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2122,(R Z6943 u116 116),Z2122,Z2122⟩,⟨Z3008,Z7567,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4552 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R (R (R Z5714 u32 32) u96 96) u120 120),Z1375,Z1375⟩,⟨Z2347,Z7058,Z2347,Z2347⟩,⟨Z3214,Z7667,Z3214,Z3214⟩⟩,⟨⟨Z695,(R Z4901 u120 120),Z695,Z695⟩,⟨(R (R Z1552 u90 90) u96 96),Z6063,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2514 49),(R Z7176 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3437,(R Z7763 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z887,(R (R Z5169 u103 103) u120 120),Z887,Z887⟩,⟨(R u38 Z1929 38),Z6588,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2733 113),(R Z7279 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,(R (R Z5261 u32 32) u96 96),Z979,Z979⟩,⟨Z2001,Z6667,Z2001,Z2001⟩,⟨(R (R Z2802 u102 102) u120 120),Z7354,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4038 u120 120),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1235,(R (R (R (R Z5534 u32 32) u90 90) u96 96) u103 103),Z1235,Z1235⟩,⟨Z2167,Z6991,Z2167,Z2167⟩,⟨Z3071,(R (R Z7600 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z510 u90 90),(R Z4765 u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1410,(R (R Z5743 u32 32) u96 96),Z1410,Z1410⟩,⟨Z2367,Z7112,Z2367,Z2367⟩,⟨(R u63 Z3238 63),Z7693,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,(R (R (R (R Z5004 u32 32) u76 76) u96 96) u103 103),Z719,Z719⟩,⟨Z1762,(R Z6203 u82 82),Z1762,Z1762⟩,⟨Z2541,(R Z7225 u82 82),Z2541,Z2541⟩,⟨Z3500,Z7792,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1059,(R Z5311 u120 120),Z1059,Z1059⟩,⟨(R u38 Z2044 38),Z6894,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2920 49),(R (R Z7390 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z300,Z4294,Z300,Z300⟩,⟨Z1292,(R (R Z5569 u90 90) u120 120),Z1292,Z1292⟩,⟨Z2189,Z7014,Z2189,Z2189⟩,⟨(R u63 Z3138 63),(R Z7630 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4822 u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1482,(R Z5823 u103 103),Z1482,Z1482⟩,⟨(R Z2398 u102 102),(R Z7134 u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3267 63),(R (R Z7718 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5055 u76 76) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1815,(R (R Z6331 u44 44) u108 108),Z1815,Z1815⟩,⟨(R u49 Z2597 49),(R Z7244 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3578,(R Z7820 u116 116),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3847,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u24 Z1089 24),(R (R (R Z5365 u32 32) u96 96) u103 103),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2104,(R Z6915 u82 82),Z2104,Z2104⟩,⟨Z2977,Z7461,Z2977,Z2977⟩⟩,⟨⟨Z394,(R (R (R Z4524 u32 32) u96 96) u103 103),Z394,Z394⟩,⟨Z1308,(R Z5650 u120 120),Z1308,Z1308⟩,⟨Z2318,(R Z7041 u82 82),Z2318,Z2318⟩,⟨Z3197,Z7648,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z658 79),(R Z4879 u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1517,(R Z5863 u120 120),Z1517,Z1517⟩,⟨(R Z2479 u44 44),(R (R Z7158 u44 44) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3331,Z7748,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5138 u32 32) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1874 38),Z6539,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2667,(R Z7265 u82 82),Z2667,Z2667⟩,⟨Z3644,(R (R (R Z7843 u44 44) u108 108) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3881,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u87 Z1167 87),(R Z5391 u103 103),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2131,(R (R Z6966 u44 44) u108 108),Z2131,Z2131⟩,⟨(R Z3015 u90 90),Z7574,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4634 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R (R (R Z5726 u32 32) u96 96) u103 103),Z1382,Z1382⟩,⟨Z2351,Z7080,Z2351,Z2351⟩,⟨Z3218,Z7671,Z3218,Z3218⟩⟩,⟨⟨Z703,(R Z4914 u76 76),Z703,Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6083 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z7190 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z7767 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z939 u23 23),(R Z5187 u120 120),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨(R u38 Z1933 38),Z6608,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2744 113),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3694,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z951,Z5202,Z951,Z951⟩,⟨(R u38 Z1938 38),Z6623,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2761 38),(R Z7292 u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3976 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5401,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2141,Z6974,Z2141,Z2141⟩,⟨(R u63 Z3037 63),Z7580,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z473,(R Z4724 u120 120),Z473,Z473⟩,⟨(R Z1392 u95 95),(R (R (R Z5731 u32 32) u96 96) u103 103),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u38 Z2356 38),Z7099,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3223,(R (R Z7678 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨Z708,(R (R Z4934 u76 76) u120 120),Z708,Z708⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6123,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),(R Z7198 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3462,Z7772,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R (R Z5266 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u38 Z2033 38),(R (R Z6683 u44 44) u108 108),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u63 Z2814 63),(R (R Z7365 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z281,(R (R Z4112 u76 76) u120 120),Z281,Z281⟩,⟨Z1274,(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),Z1274,Z1274⟩,⟨Z2172,(R Z6998 u116 116),Z2172,Z2172⟩,⟨Z3101,(R (R Z7613 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z518 15),(R Z4785 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5749 u32 32) u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2378,Z7117,Z2378,Z2378⟩,⟨(R u127 Z3249 127),Z7703,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1772,(R (R (R Z6216 u44 44) u82 82) u108 108),Z1772,Z1772⟩,⟨(R u49 Z2546 49),(R Z7230 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3525,(R Z7800 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1076,(R (R Z5332 u90 90) u103 103),Z1076,Z1076⟩,⟨Z2049,(R Z6902 u82 82),Z2049,Z2049⟩,⟨(R u113 Z2940 113),Z7432,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),(R (R Z4426 u32 32) u96 96),(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1297,(R Z5583 u90 90),Z1297,Z1297⟩,⟨Z2230,(R (R Z7022 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u127 Z3154 127),Z7636,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4851 u32 32) u96 96) u103 103),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1495 u95 95),(R Z5834 u103 103),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7140 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z7728,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5081,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1824,(R (R Z6475 u44 44) u108 108),Z1824,Z1824⟩,⟨(R u113 Z2634 113),(R Z7250 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3595,(R Z7827 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3861,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨Z1094,(R (R (R Z5370 u32 32) u96 96) u120 120),Z1094,Z1094⟩,⟨Z2110,(R Z6929 u116 116),Z2110,Z2110⟩,⟨Z2990,Z7470,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4540 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1362,(R (R Z5661 u32 32) u96 96),Z1362,Z1362⟩,⟨Z2330,(R Z7046 u82 82),Z2330,Z2330⟩,⟨Z3203,(R (R Z7655 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z688,(R Z4886 u120 120),Z688,Z688⟩,⟨Z1534,(R Z5869 u120 120),Z1534,Z1534⟩,⟨(R Z2502 u108 108),(R (R Z7165 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3417,(R (R Z7754 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5144 u32 32) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z6552 u44 44) u108 108),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2700,(R Z7271 u82 82),Z2700,Z2700⟩,⟨Z3652,(R (R Z7848 u44 44) u108 108),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3703,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,(R (R (R Z5224 u32 32) u90 90) u96 96),Z967,Z967⟩,⟨(R u38 Z1942 38),(R (R Z6636 u44 44) u108 108),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2769 38),Z7332,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4006 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1194 24),(R Z5412 u120 120),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2145,Z6980,Z2145,Z2145⟩,⟨(R u127 Z3051 127),Z7586,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z484,(R (R (R Z4740 u32 32) u76 76) u96 96),Z484,Z484⟩,⟨Z1397,(R (R (R Z5735 u32 32) u96 96) u120 120),Z1397,Z1397⟩,⟨Z2360,(R Z7104 u116 116),Z2360,Z2360⟩,⟨Z3227,Z7683,Z3227,Z3227⟩⟩,⟨⟨Z712,(R (R Z4949 u76 76) u120 120),Z712,Z712⟩,⟨(R u38 Z1723 38),Z6143,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2533 113),(R Z7216 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,Z7780,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u23 23),Z5275,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2037,Z6695,Z2037,Z2037⟩,⟨(R u24 Z2872 24),(R (R Z7372 u44 44) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z290,Z4166,Z290,Z290⟩,⟨(R Z1283 u90 90),(R Z5550 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2182,(R Z7006 u116 116),Z2182,Z2182⟩,⟨(R Z3120 u108 108),Z7617,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4795,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1469,(R Z5764 u103 103),Z1469,Z1469⟩,⟨Z2386,Z7126,Z2386,Z2386⟩,⟨(R u127 Z3254 127),Z7710,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5031 u76 76) u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1789,Z6264,Z1789,Z1789⟩,⟨(R u49 Z2550 49),(R (R Z7235 u82 82) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3553,(R (R (R Z7809 u44 44) u108 108) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3823,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1081,(R Z5336 u90 90),Z1081,Z1081⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R Z6907 u82 82),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2952 113),Z7446,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4460 u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1301,(R (R Z5601 u32 32) u96 96),Z1301,Z1301⟩,⟨(R Z2238 u108 108),(R (R Z7030 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),Z7641,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4855 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,Z5846,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7150,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R (R Z7736 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z759 15),(R Z5105 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1845,Z6504,Z1845,Z1845⟩,⟨Z2652,(R (R Z7254 u82 82) u116 116),Z2652,Z2652⟩,⟨Z3620,(R Z7831 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u76 76),Z3873,(R (R u68 Z191 68) u76 76),(R (R u68 Z191 68) u76 76)⟩,⟨Z1112,Z5375,Z1112,Z1112⟩,⟨Z2116,Z6938,Z2116,Z2116⟩,⟨Z3002,(R (R Z7481 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1369,(R (R Z5711 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2343,(R (R Z7050 u82 82) u116 116),Z2343,Z2343⟩,⟨Z3211,Z7663,Z3211,Z3211⟩⟩,⟨⟨Z692,(R Z4898 u120 120),Z692,Z692⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z6036 u82 82),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2509 49),(R Z7170 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3433,(R (R (R Z7760 u44 44) u108 108) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5149 u103 103),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1926 38),Z6572,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2727 113),(R Z7276 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z974,(R (R Z5247 u32 32) u96 96),Z974,Z974⟩,⟨(R u38 Z1950 38),(R (R Z6656 u44 44) u108 108),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2797,(R (R Z7348 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u38 Z256 38),(R Z4020 u103 103),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R u24 (R Z1203 u23 23) 24) u32 32),(R (R (R Z5521 u32 32) u90 90) u96 96),(R (R u24 (R Z1203 u23 23) 24) u32 32),(R (R u24 (R Z1203 u23 23) 24) u32 32)⟩,⟨Z2155,(R (R Z6987 u44 44) u108 108),Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R Z7594 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4760 u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1404,(R (R (R Z5740 u32 32) u96 96) u120 120),Z1404,Z1404⟩,⟨Z2364,Z7108,Z2364,Z2364⟩,⟨(R u63 Z3233 63),Z7689,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z716,(R (R (R Z4980 u32 32) u76 76) u96 96),Z716,Z716⟩,⟨(R Z1759 u102 102),Z6155,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2537 113),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R (R (R Z7788 u44 44) u108 108) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3761,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z1053 87),Z5301,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u38 Z2041 38),Z6889,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u24 Z2878 24),Z7381,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4270 u32 32) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1289,(R (R Z5565 u90 90) u103 103),Z1289,Z1289⟩,⟨(R Z2186 u108 108),(R (R Z7011 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3126 63),(R (R Z7625 u44 44) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4818 u90 90) u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1479,(R Z5786 u120 120),Z1479,Z1479⟩,⟨(R Z2395 u102 102),Z7131,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7715 u116 116),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5044 u76 76) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u103 103),Z6312,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2575 113),(R Z7240 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,(R Z7815 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1086,(R Z5349 u120 120),Z1086,Z1086⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z6912 u44 44) u82 82) u108 108),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u113 Z2958 113),Z7454,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u68 Z386 68),Z4490,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1305,(R (R Z5606 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2303,(R Z7034 u116 116),Z2303,Z2303⟩,⟨Z3194,Z7645,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z648 79),Z4864,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,Z5853,Z1508,Z1508⟩,⟨(R Z2476 u44 44),(R Z7155 u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3324,Z7744,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5112 u90 90) u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z6516 u44 44) u108 108),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2664,(R (R (R Z7260 u44 44) u82 82) u108 108),Z2664,Z2664⟩,⟨Z3639,(R (R Z7836 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3878,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5379 u120 120),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2125,Z6944,Z2125,Z2125⟩,⟨Z3012,Z7568,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z447 65),(R Z4578 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1376,(R (R Z5715 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2348,Z7060,Z2348,Z2348⟩,⟨Z3215,(R (R Z7668 u44 44) u108 108),Z3215,Z3215⟩⟩,⟨⟨Z696,(R Z4902 u120 120),Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6069,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2515 49),(R Z7177 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3439,Z7764,Z3439,Z3439⟩⟩,⟨⟨Z888,(R Z5175 u120 120),Z888,Z888⟩,⟨(R u38 Z1930 38),Z6593,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2738 113),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z981 24),(R (R Z5262 u32 32) u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2002,(R (R Z6675 u44 44) u108 108),Z2002,Z2002⟩,⟨(R (R Z2803 u102 102) u120 120),Z7355,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4040 u120 120),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1236,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1236,Z1236⟩,⟨Z2168,Z6993,Z2168,Z2168⟩,⟨Z3086,Z7603,Z3086,Z3086⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4766,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1414,(R (R (R Z5744 u32 32) u96 96) u120 120),Z1414,Z1414⟩,⟨(R u38 Z2368 38),(R (R Z7113 u44 44) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3241 63),Z7695,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z720,(R (R (R Z5005 u32 32) u76 76) u96 96),Z720,Z720⟩,⟨(R Z1763 u102 102),(R Z6204 u82 82),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2542 49),(R Z7226 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3501,(R Z7794 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1063 87),Z5312,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u38 Z2045 38),(R (R Z6896 u44 44) u108 108),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u49 Z2921 49),(R (R Z7391 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4302 u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1293,(R Z5571 u90 90),Z1293,Z1293⟩,⟨Z2203,(R (R Z7017 u44 44) u108 108),Z2203,Z2203⟩,⟨(R u63 Z3140 63),(R Z7631 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z4823 u90 90) u120 120),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1490,(R Z5824 u103 103),Z1490,Z1490⟩,⟨(R Z2399 u102 102),Z7135,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3269 63),(R (R Z7723 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5062 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1817 u103 103),Z6420,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2598 49),(R (R Z7245 u82 82) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3579,(R (R Z7823 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3848,(R u68 Z177 68),(R u68 Z177 68)⟩,⟨(R u24 Z1090 24),(R (R Z5366 u32 32) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2105,(R Z6916 u82 82),Z2105,Z2105⟩,⟨Z2978,Z7462,Z2978,Z2978⟩⟩,⟨⟨(R u68 Z397 68),(R (R Z4528 u32 32) u96 96),(R u68 Z397 68),(R u68 Z397 68)⟩,⟨Z1311,(R (R Z5653 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2319,(R Z7042 u82 82),Z2319,Z2319⟩,⟨Z3199,(R Z7649 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4880 u103 103) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1518,Z5864,Z1518,Z1518⟩,⟨Z2494,Z7159,Z2494,Z2494⟩,⟨Z3392,(R (R Z7749 u44 44) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5140 u32 32) u96 96) u103 103),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1879 38),Z6540,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2670,(R Z7266 u82 82),Z2670,Z2670⟩,⟨Z3645,(R (R Z7844 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1168 87),(R Z5393 u103 103),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2133,Z6967,Z2133,Z2133⟩,⟨(R Z3016 u90 90),(R Z7575 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z455,(R (R Z4638 u103 103) u120 120),Z455,Z455⟩,⟨Z1387,(R (R (R Z5727 u32 32) u96 96) u103 103),Z1387,Z1387⟩,⟨Z2352,Z7095,Z2352,Z2352⟩,⟨Z3219,Z7672,Z3219,Z3219⟩⟩,⟨⟨Z704,(R (R Z4918 u76 76) u120 120),Z704,Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6084 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),(R Z7191 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3455,Z7768,Z3455,Z3455⟩⟩,⟨⟨(R Z940 u23 23),(R Z5190 u120 120),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u38 Z1934 38),(R (R Z6611 u44 44) u108 108),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2745 113),(R Z7288 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3686⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33139 ok33139)
