import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s11470 : Store4 := (node (node (node (node (node (lf 57349) (lf 135804116066455) (lf 95667980976156) (lf 57349)) (node (lf 101715094462601) (lf 68727060930605) (lf 131953878499386) (lf 101715094462601)) (node (lf 59926403964941) (lf 2056439) (lf 13154902084) (lf 59926403964941)) (node (lf 139100905971869) (lf 3473729) (lf 12617121852) (lf 139100905971869))) (node (node (lf 110511187435657) (lf 16980386013) (lf 13825065000) (lf 110511187435657)) (node (lf 121508719730829) (lf 13577380161132323209296) (lf 14631403610) (lf 121508719730829)) (node (lf 1482805) (lf 17249050849) (lf 134149546344456) (lf 1482805)) (node (lf 565315) (lf 3293521) (lf 16375513176) (lf 565315))) (node (node (lf 13691486349) (lf 1827023) (lf 16107044908) (lf 13691486349)) (node (lf 1826971) (lf 2023639) (lf 1008892084880769052) (lf 1826971)) (node (lf 35737953542185) (lf 3391773) (lf 13288128532) (lf 35737953542185)) (node (lf 128106595147913) (lf 3482023) (lf 128106595147913) (lf 128106595147913))) (node (node (lf 3422724115) (lf 7315693637) (lf 119858847760436) (lf 3422724115)) (node (lf 10805780625) (lf 16980599003) (lf 6862999539014284247086) (lf 10805780625)) (node (lf 137451705688218) (lf 3457327) (lf 409642) (lf 137451705688218)) (node (lf 120960037978252) (lf 9664004112) (lf 120960037978252) (lf 120960037978252)))) (node (node (node (lf 4630585349) (lf 104576584825608357357895706) (lf 13691486236) (lf 4630585349)) (node (lf 1269787) (lf 13429788191944845590572) (lf 13825065024) (lf 1269787)) (node (lf 1351139265865949196) (lf 1958111) (lf 16376127604) (lf 1351139265865949196)) (node (lf 138551150149788) (lf 3178821) (lf 12617351228) (lf 138551150149788))) (node (node (lf 5033271307) (lf 139103322218653) (lf 16912449576) (lf 5033271307)) (node (lf 8117414157133615939724) (lf 7852679219) (lf 123159127523406) (lf 8117414157133615939724)) (node (lf 134702859493557) (lf 3211529) (lf 9395585036) (lf 134702859493557)) (node (lf 1459221259480481796) (lf 3473761) (lf 103358119952422) (lf 1459221259480481796))) (node (node (lf 5301985295) (lf 106390194929471084095471648) (lf 11677466670) (lf 5301985295)) (node (lf 2214830105) (lf 16577798329) (lf 837768490630152232) (lf 2214830105)) (node (lf 12416639129) (lf 3490079) (lf 7248412692) (lf 12416639129)) (node (lf 127556839309448) (lf 3277173) (lf 127556839309448) (lf 127556839309448))) (node (node (lf 10182836929063844724740) (lf 6912794663) (lf 12214337590) (lf 10182836929063844724740)) (node (lf 31338833174537) (lf 68727329366109) (lf 113263388508224) (lf 31338833174537)) (node (lf 68723839311931) (lf 3309875) (lf 655402) (lf 68723839311931)) (node (lf 1071978770998050958) (lf 9664200720) (lf 1071978770998050958) (lf 1071978770998050958)))) (node (node (node (lf 4764803079) (lf 53332555816989) (lf 131951865233436) (lf 4764803079)) (node (lf 12550643867) (lf 7584210991) (lf 16107044928) (lf 12550643867)) (node (lf 11142328850567594819598) (lf 8658067569) (lf 9127149576) (lf 11142328850567594819598)) (node (lf 516143) (lf 3342661) (lf 13288439878) (lf 516143))) (node (node (lf 24740957888517) (lf 139103053652125) (lf 12482723884) (lf 24740957888517)) (node (lf 270351) (lf 1675403390463279156) (lf 138553095848026) (lf 270351)) (node (lf 93696104730989123407757334) (lf 3326221) (lf 108861046964236) (lf 93696104730989123407757334)) (node (lf 13691846853) (lf 3342691) (lf 13691846853) (lf 13691846853))) (node (node (lf 1187857) (lf 140752589668512) (lf 123156980039726) (lf 1187857)) (node (lf 4362346521) (lf 140753999134904) (lf 131954818023464) (lf 4362346521)) (node (lf 33539064487979) (lf 3506473) (lf 12616957990) (lf 33539064487979)) (node (lf 13826097355) (lf 3187075) (lf 13826097355) (lf 13826097355))) (node (node (lf 5838921751) (lf 1621357445551800360) (lf 123157516910646) (lf 5838921751)) (node (lf 1333122668064743462) (lf 1153060609606975708) (lf 1564692) (lf 1333122668064743462)) (node (lf 35738221977645) (lf 3359035) (lf 16375513130) (lf 35738221977645)) (node (lf 62127843434513) (lf 98966247473176) (lf 62127843434513) (lf 62127843434513)))) (node (node (node (lf 9739988966106397196292) (lf 14832853197) (lf 12482723880) (lf 9739988966106397196292)) (node (lf 85837127663781805736280084) (lf 16040714415) (lf 14362935382) (lf 85837127663781805736280084)) (node (lf 1966254) (lf 8657969217) (lf 111059801817096) (lf 1966254)) (node (lf 11806208975238779568160) (lf 3195211) (lf 884816) (lf 11806208975238779568160))) (node (node (lf 112710479126669) (lf 778319) (lf 13825065004) (lf 112710479126669)) (node (lf 1319063) (lf 16980549813) (lf 702645109048705048) (lf 1319063)) (node (lf 1515577) (lf 3178773) (lf 9396125708) (lf 1515577)) (node (lf 118211393167559) (lf 3244397) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 10035389081661512728584) (lf 13060808272824844976194) (lf 102266661453876) (lf 10035389081661512728584)) (node (lf 6510092321) (lf 2056315) (lf 102258876825644) (lf 6510092321)) (node (lf 94905178124558541550600218) (lf 3391789) (lf 720934) (lf 94905178124558541550600218)) (node (lf 121509793800333) (lf 3416479) (lf 121509793800333) (lf 121509793800333))) (node (node (lf 117659959230615) (lf 7315742795) (lf 13691732026) (lf 117659959230615)) (node (lf 58827026571307) (lf 1056879) (lf 1564722) (lf 58827026571307)) (node (lf 68723570745373) (lf 3350935) (lf 12348686392) (lf 68723570745373)) (node (lf 14631485651) (lf 123155503644696) (lf 14631485651) (lf 14631485651))))) (node (node (node (node (lf 90117) (lf 1108007568553853078) (lf 100066027552796) (lf 90117)) (node (lf 87971199107208) (lf 68726792429613) (lf 138550948364346) (lf 87971199107208)) (node (lf 59927477723149) (lf 2056431) (lf 1564760) (lf 59927477723149)) (node (lf 103916332548252) (lf 3506497) (lf 12617187388) (lf 103916332548252))) (node (node (lf 10201727113) (lf 15101304989) (lf 14630469672) (lf 10201727113)) (node (lf 846764701413228684) (lf 16175194345) (lf 15034056800) (lf 846764701413228684)) (node (lf 31339638579221) (lf 2105585) (lf 828737101985267720) (lf 31339638579221)) (node (lf 581699) (lf 3490139) (lf 134155183489116) (lf 581699))) (node (node (lf 1171471) (lf 1843297) (lf 16912449580) (lf 1171471)) (node (lf 1237135) (lf 2023607) (lf 837755296893321244) (lf 1237135)) (node (lf 31339638497305) (lf 3490077) (lf 13556596756) (lf 31339638497305)) (node (lf 128106595131529) (lf 3506545) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 5570453523) (lf 7852564549) (lf 123157382692916) (lf 5570453523)) (node (lf 15100813465) (lf 16980598971) (lf 6863008549512073887796) (lf 15100813465)) (node (lf 1548349) (lf 3506479) (lf 12348489770) (lf 1548349)) (node (lf 44535523139655) (lf 9664036880) (lf 44535523139655) (lf 44535523139655)))) (node (node (node (lf 1409392645) (lf 9224371956933029609626) (lf 113260167282716) (lf 1409392645)) (node (lf 3959660571) (lf 13429788193594314358828) (lf 14362001472) (lf 3959660571)) (node (lf 1433647) (lf 1958079) (lf 76974940848136) (lf 1433647)) (node (lf 532543) (lf 3195205) (lf 127556503011396) (lf 532543))) (node (node (lf 5033517067) (lf 16980353229) (lf 11677319212) (lf 5033517067)) (node (lf 990895282651873420) (lf 7718199347) (lf 138552290541646) (lf 990895282651873420)) (node (lf 16376070325) (lf 3293449) (lf 9395650572) (lf 16376070325)) (node (lf 1459221259480481796) (lf 3490145) (lf 103361341259818) (lf 1459221259480481796))) (node (node (lf 11745239183) (lf 123709958095008) (lf 13423198254) (lf 11745239183)) (node (lf 2214830097) (lf 16443580601) (lf 13422297128) (lf 2214830097)) (node (lf 12416622745) (lf 3375401) (lf 344102) (lf 12416622745)) (node (lf 1663051) (lf 3309941) (lf 1663051) (lf 1663051))) (node (node (lf 10182836931262867980292) (lf 1908841) (lf 13423263798) (lf 10182836931262867980292)) (node (lf 57728185999399) (lf 114852675792889672658288700) (lf 123158993305664) (lf 57728185999399)) (node (lf 33539064438813) (lf 3326259) (lf 720938) (lf 33539064438813)) (node (lf 1071978770998018190) (lf 13422952464) (lf 1071978770998018190) (lf 1071978770998018190)))) (node (node (node (lf 4765048839) (lf 68725718605853) (lf 138548935098396) (lf 4765048839)) (node (lf 14698127515) (lf 7449731119) (lf 16912449600) (lf 14698127515)) (node (lf 130854635823246) (lf 8658067553) (lf 101164197019656) (lf 130854635823246)) (node (lf 1564859) (lf 3162439) (lf 127556905664586) (lf 1564859))) (node (node (lf 9887652990688889487364) (lf 794719) (lf 524332) (lf 9887652990688889487364)) (node (lf 221199) (lf 13724936101522781798452) (lf 131956428636256) (lf 221199)) (node (lf 104465954168982) (lf 3457297) (lf 9395896332) (lf 104465954168982)) (node (lf 1630279) (lf 3178857) (lf 1630279) (lf 1630279))) (node (node (lf 44531361882121) (lf 843877) (lf 131953073193006) (lf 44531361882121)) (node (lf 6509830169) (lf 135256306679992) (lf 113263388508200) (lf 6509830169)) (node (lf 32439015923739) (lf 3162411) (lf 13288128550) (lf 32439015923739)) (node (lf 14631403723) (lf 3219847) (lf 14631403723) (lf 14631403723))) (node (node (lf 12282175639) (lf 1621357445551783976) (lf 138550679928886) (lf 12282175639)) (node (lf 10920940896786378440712) (lf 1153060609606975676) (lf 1564710) (lf 10920940896786378440712)) (node (lf 35738221912093) (lf 3391803) (lf 12616958002) (lf 35738221912093)) (node (lf 1513271052884099088) (lf 100065759117336) (lf 1513271052884099088) (lf 1513271052884099088)))) (node (node (node (lf 9740061023700435124228) (lf 139103053766861) (lf 524328) (lf 9740061023700435124228)) (node (lf 85837127663781805736280076) (lf 1974385) (lf 15034024032) (lf 85837127663781805736280076)) (node (lf 16107552912) (lf 8657838145) (lf 9127460872) (lf 16107552912)) (node (lf 11806492703664705601592) (lf 3490127) (lf 16375513168) (lf 11806492703664705601592))) (node (node (lf 10470162573) (lf 1843423) (lf 14362001452) (lf 10470162573)) (node (lf 1319055) (lf 2007221) (lf 8264843990133075312664) (lf 1319055)) (node (lf 31339772813353) (lf 3277077) (lf 134149814779916) (lf 31339772813353)) (node (lf 13826064583) (lf 3342701) (lf 13826064583) (lf 13826064583))) (node (node (lf 9731956873) (lf 7315726437) (lf 12080119860) (lf 9731956873)) (node (lf 10805813401) (lf 8389615707) (lf 1135009369000722476) (lf 10805813401)) (node (lf 104466222637210) (lf 3457325) (lf 15570108454) (lf 104466222637210)) (node (lf 120960038027460) (lf 3539325) (lf 120960038027460) (lf 120960038027460))) (node (node (lf 1253401) (lf 7315742763) (lf 113262180548666) (lf 1253401)) (node (lf 10994736874783114616842) (lf 2105595) (lf 12819300408) (lf 10994736874783114616842)) (node (lf 103916399665309) (lf 3375425) (lf 12348751928) (lf 103916399665309)) (node (lf 16443482309) (lf 131951596797976) (lf 16443482309) (lf 16443482309))))) (node (node (node (node (lf 872488965) (lf 53332287348761) (lf 102265050841116) (lf 872488965)) (node (lf 101165808427158) (lf 13429788193594314408036) (lf 1638464) (lf 101165808427158)) (node (lf 1351112876580225036) (lf 2056415) (lf 15571083368) (lf 1351112876580225036)) (node (lf 138551150198964) (lf 3522881) (lf 120958896275516) (lf 138551150198964))) (node (node (lf 13423018121) (lf 139103322218701) (lf 15033172008) (lf 13423018121)) (node (lf 990879889489084556) (lf 17248952553) (lf 16107798640) (lf 990879889489084556)) (node (lf 33538661834773) (lf 17248952545) (lf 9395404812) (lf 33538661834773)) (node (lf 614467) (lf 3318163) (lf 15570141288) (lf 614467))) (node (node (lf 3154255887) (lf 53332555800657) (lf 98967723868206) (lf 3154255887)) (node (lf 1826967) (lf 16577650871) (lf 9297996768450533867548) (lf 1826967)) (node (lf 35737953443865) (lf 3522845) (lf 655380) (lf 35737953443865)) (node (lf 1044945627757707400) (lf 3539313) (lf 1044945627757707400) (lf 1044945627757707400))) (node (node (lf 29139004497941) (lf 7047274567) (lf 131953475846196) (lf 29139004497941)) (node (lf 15100813457) (lf 16846119099) (lf 1135009369000771642) (lf 15100813457)) (node (lf 35738222026797) (lf 3162419) (lf 12616957994) (lf 35738222026797)) (node (lf 100949364644900102929465358) (lf 95667175669776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)))) (node (node (node (lf 4630683653) (lf 1810525) (lf 119857237147676) (lf 4630683653)) (node (lf 6107144219) (lf 1957999) (lf 14630469696) (lf 6107144219)) (node (lf 25841409253391) (lf 9445859000902036996286) (lf 9126969352) (lf 25841409253391)) (node (lf 516155) (lf 3260741) (lf 13154222148) (lf 516155))) (node (node (lf 1155085) (lf 14832738461) (lf 12080021548) (lf 1155085)) (node (lf 990895282853224588) (lf 2007157) (lf 123159932829786) (lf 990895282853224588)) (node (lf 16376103093) (lf 3178765) (lf 101164465455116) (lf 16376103093)) (node (lf 1459221259480481796) (lf 3514795) (lf 107759387934788) (lf 1459221259480481796))) (node (node (lf 13892722831) (lf 1153045214564941984) (lf 13691633710) (lf 13892722831)) (node (lf 4362346525) (lf 17248886969) (lf 113263120072744) (lf 4362346525)) (node (lf 101717040857240) (lf 3424553) (lf 409638) (lf 101717040857240)) (node (lf 12175328513094792527882) (lf 3252619) (lf 12175328513094792527882) (lf 12175328513094792527882))) (node (node (lf 3691192343) (lf 1621357445551800420) (lf 117659958689846) (lf 3691192343)) (node (lf 57727112241161) (lf 114852675792889672121417788) (lf 131955086458944) (lf 57727112241161)) (node (lf 68723570860077) (lf 3359031) (lf 15570108458) (lf 68723570860077)) (node (lf 62128917192783) (lf 13691387920) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 1122313) (lf 68725987057693) (lf 360488) (lf 1122313)) (node (lf 14698373275) (lf 16175194319) (lf 1671368) (lf 14698373275)) (node (lf 16174669969) (lf 8658067521) (lf 103363220307976) (lf 16174669969)) (node (lf 1564855) (lf 3227975) (lf 13556875338) (lf 1564855))) (node (node (lf 9887652997286160605194) (lf 778331) (lf 1638444) (lf 9887652997286160605194)) (node (lf 86441664369572614215221262) (lf 1675407238955302964) (lf 138553498501216) (lf 86441664369572614215221262)) (node (lf 135252682408119) (lf 3490065) (lf 9395961868) (lf 135252682408119)) (node (lf 12027736546106338197510) (lf 3260777) (lf 12027736546106338197510) (lf 12027736546106338197510))) (node (node (lf 10035172900632860393480) (lf 876645) (lf 138550143057966) (lf 10035172900632860393480)) (node (lf 4362346513) (lf 140753999036600) (lf 123158993305640) (lf 4362346513)) (node (lf 67623924949035) (lf 3309867) (lf 13556596774) (lf 67623924949035)) (node (lf 14631420107) (lf 3375485) (lf 14631420107) (lf 14631420107))) (node (node (lf 14429659287) (lf 16175145161) (lf 12482773050) (lf 14429659287)) (node (lf 1333122668064743432) (lf 1153060609606779068) (lf 1826854) (lf 1333122668064743432)) (node (lf 68723839311917) (lf 3473723) (lf 655410) (lf 68723839311917)) (node (lf 12396716473473078771728) (lf 10201071640) (lf 12396716473473078771728) (lf 12396716473473078771728)))) (node (node (node (lf 9740061028098951421958) (lf 121510733389981) (lf 1638440) (lf 9740061028098951421958)) (node (lf 103914386186381) (lf 13577380161132323242088) (lf 16107765872) (lf 103914386186381)) (node (lf 1966224) (lf 2105597) (lf 127552476479496) (lf 1966224)) (node (lf 11806492703664705601568) (lf 3211601) (lf 15570108504) (lf 11806492703664705601568))) (node (node (lf 112160656195725) (lf 1827035) (lf 14630469676) (lf 112160656195725)) (node (lf 1269911) (lf 16980549813) (lf 1008889885857677336) (lf 1269911)) (node (lf 35737953558569) (lf 3293461) (lf 311316) (lf 35737953558569)) (node (lf 14362935495) (lf 3285391) (lf 14362935495) (lf 14362935495))) (node (node (lf 9731940489) (lf 7047258181) (lf 13423247412) (lf 9731940489)) (node (lf 10805813393) (lf 8389615675) (lf 131948912050220) (lf 10805813393)) (node (lf 137451705696443) (lf 3359023) (lf 884774) (lf 137451705696443)) (node (lf 112713499443340) (lf 3383707) (lf 112713499443340) (lf 112713499443340))) (node (node (lf 48929945329673) (lf 7181262891) (lf 119859250413626) (lf 48929945329673)) (node (lf 33538124898317) (lf 2105591) (lf 14966784056) (lf 33538124898317)) (node (lf 139100906021045) (lf 3408193) (lf 127555697705016) (lf 139100906021045)) (node (lf 14765670596) (lf 10469310492) (lf 14765670596) (lf 14765670596))))) (node (node (node (node (lf 1409359877) (lf 104576584825608357357961242) (lf 10469507100) (lf 1409359877)) (node (lf 828750302635278472) (lf 13429788193594314407980) (lf 1671232) (lf 828750302635278472)) (node (lf 11068532865973856059404) (lf 2023663) (lf 1564780) (lf 11068532865973856059404)) (node (lf 138551150198940) (lf 3547567) (lf 127555966140476) (lf 138551150198940))) (node (node (lf 2885787659) (lf 123709890863261) (lf 16107044904) (lf 2885787659)) (node (lf 990895282853224602) (lf 140753663541480) (lf 119860592590926) (lf 990895282853224602)) (node (lf 64324987412501) (lf 3187075) (lf 9395552268) (lf 64324987412501)) (node (lf 680003) (lf 3408225) (lf 16375513196) (lf 680003))) (node (node (lf 5301739535) (lf 106390194929471084095537184) (lf 102266258800686) (lf 5301739535)) (node (lf 8191210140627507527822) (lf 16577896681) (lf 1008892084880932892) (lf 8191210140627507527822)) (node (lf 12416639157) (lf 3359007) (lf 884756) (lf 12416639157)) (node (lf 127556839325832) (lf 3178869) (lf 127556839325832) (lf 127556839325832))) (node (node (lf 10182728842672787832836) (lf 7047274535) (lf 102266795671606) (lf 10182728842672787832836)) (node (lf 30239724216359) (lf 2072701) (lf 13691846720) (lf 30239724216359)) (node (lf 35738222026781) (lf 3227955) (lf 13288128554) (lf 35738222026781)) (node (lf 100949364644900102929432590) (lf 102264245534736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)))) (node (node (node (lf 2617319431) (lf 68725987057755) (lf 123155772080156) (lf 2617319431)) (node (lf 6107389979) (lf 7584211023) (lf 15033172032) (lf 6107389979)) (node (lf 11142328850567594852366) (lf 2105473) (lf 9127116808) (lf 11142328850567594852366)) (node (lf 516151) (lf 3293509) (lf 127556637229126) (lf 516151))) (node (node (lf 24740957921293) (lf 16980353181) (lf 12214255660) (lf 24740957921293)) (node (lf 270363) (lf 1675407238955417652) (lf 131956025983066) (lf 270363)) (node (lf 31339772796967) (lf 3293453) (lf 103363488743436) (lf 31339772796967)) (node (lf 13758963909) (lf 3162467) (lf 134148204101712) (lf 13758963909))) (node (node (lf 13892968591) (lf 1153045214564941984) (lf 119858445107246) (lf 13892968591)) (node (lf 6509830173) (lf 140753999134952) (lf 123158724870184) (lf 6509830173)) (node (lf 1531963) (lf 3457321) (lf 12348489766) (lf 1531963)) (node (lf 120410416455883) (lf 3449251) (lf 120410416455883) (lf 120410416455883))) (node (node (lf 5838675991) (lf 13282160193960349040680) (lf 119858981978166) (lf 5838675991)) (node (lf 57728185999369) (lf 139105067049149) (lf 138552156946556) (lf 57728185999369)) (node (lf 68723570860061) (lf 3424567) (lf 884778) (lf 68723570860061)) (node (lf 53331750412305) (lf 10200907800) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 22541666230281) (lf 139103322218715) (lf 11677319208) (lf 22541666230281)) (node (lf 1286173) (lf 16175194287) (lf 13826064462) (lf 1286173)) (node (lf 1425552) (lf 8657969249) (lf 108860778528776) (lf 1425552)) (node (lf 1564847) (lf 3162443) (lf 15570108496) (lf 1564847))) (node (node (lf 9887652997286160605188) (lf 778327) (lf 1671212) (lf 9887652997286160605188)) (node (lf 1319067) (lf 2072821) (lf 138554572243056) (lf 1319067)) (node (lf 135252682399894) (lf 3522833) (lf 127552744914956) (lf 135252682399894)) (node (lf 12027736550504384708614) (lf 3309929) (lf 12027736550504384708614) (lf 12027736550504384708614))) (node (node (lf 10035389081661512728588) (lf 942181) (lf 100067638165556) (lf 10035389081661512728588)) (node (lf 6509830161) (lf 140753864818872) (lf 131955086458920) (lf 6509830161)) (node (lf 94905178124558541550665754) (lf 3375405) (lf 655398) (lf 94905178124558541550665754)) (node (lf 112713566560397) (lf 3391869) (lf 112713566560397) (lf 112713566560397))) (node (node (lf 14429905047) (lf 16108036296) (lf 13423296570) (lf 14429905047)) (node (lf 32438747504683) (lf 1056891) (lf 1564714) (lf 32438747504683)) (node (lf 68723839311901) (lf 3506491) (lf 884786) (lf 68723839311901)) (node (lf 1513271053890756624) (lf 13423018008) (lf 1513271053890756624) (lf 1513271053890756624)))) (node (node (node (lf 9740061028098951421956) (lf 15101305037) (lf 1671208) (lf 9740061028098951421956)) (node (lf 121508719730843) (lf 13577380161132323242064) (lf 13826097230) (lf 121508719730843)) (node (lf 11289920815357093109778) (lf 17249050865) (lf 9127690248) (lf 11289920815357093109778)) (node (lf 11806492703664705568800) (lf 3244369) (lf 884824) (lf 11806492703664705568800))) (node (node (lf 13691388045) (lf 1827031) (lf 15033172012) (lf 13691388045)) (node (lf 1269903) (lf 7986667575) (lf 837755296490553372) (lf 1269903)) (node (lf 31339772715033) (lf 3326229) (lf 344084) (lf 31339772715033)) (node (lf 14362984647) (lf 3457393) (lf 14362984647) (lf 14362984647))) (node (node (lf 720655664502898824) (lf 7852630117) (lf 113261777895476) (lf 720655664502898824)) (node (lf 15100813469) (lf 8255135803) (lf 1080987063388209196) (lf 15100813469)) (node (lf 1126004373065261210) (lf 3408175) (lf 16375513126) (lf 1126004373065261210)) (node (lf 120960038027404) (lf 85771570872336) (lf 120960038027404) (lf 120960038027404))) (node (node (lf 48932092846101) (lf 68726792478765) (lf 123157785346106) (lf 48932092846101)) (node (lf 59927477723179) (lf 2105583) (lf 12819333180) (lf 59927477723179)) (node (lf 139100906021021) (lf 3440961) (lf 12348915768) (lf 139100906021021)) (node (lf 16376365252) (lf 10469343260) (lf 16376365252) (lf 16376365252))))))
set_option maxRecDepth 524288 in
private def p11470 : Prog := (q (q (ReplayFast.packedGroup 6 0x962031c0630556048a009c1e3002609a40da42d781420bca159c2f502520bc213cc0490be505fe024829302fd067e0cf825787820e020d6c5e505d506ae18a82db0bcd06a619182d4834b0c7c16b406980c20aa409380690b7e047a0cbc0b70b8d065619182cf02a30c1c1534029805200ca092c02904f2069203fc265002206d2035c0cd0be9019e27c850100ce01ac27884ff024a13cc0c98195032e13dc0a884e109c6039c264406b89e2048427f84f9025a01fc04b800d00c201ac19c833b06520e3427b8151023e095c0d64123823e0dac1a3407f89fe13dc0a8807f057a064c09184c502ea130a091c19302e605e4272407f832612fc26c82bd02ee136a033c4f90a0201fc27d84f1024600340308193032a060c0d4809707220cfc033807b029906a60d485068247064c090812909e21424030800d055206ac1e5833d00d6025c09181868357098c006819305660b9c0c38097079d048e28482a904c6003409082e7071e0aca03fc5c909e213e40308123035601fc28145c984c2141a137c01b0b9209ba12cc27b04b109f613e81a48c0b070c0d8418f84ca00440c742b185520ac2301c3190bc303542f0460185ba0bb22ffc325077101d60108075010502a601c80dd01510f461e8819e82af022c16e81568bfb0c4c10781b68bf70afc03881308bdf05e407b85ee874f033c0468211074e091a2eec1930122031a1e6c16501ee17721adc15906b6067216fc0d901ee059416f808f079a05641adc37306f905fe2dd810e82bf05fc0af435781b20f32083c0f702ca041c1ab835b06ba0e0408782f9033917b618b80d70bd917e616d82ec841701bc05a41cf839e082a19bc02f066d082e17d82ff041602fc0f44345868a026a2fbc039015517c60b985f48bd70394128424b81ca17c206fc0e5049502b606f83250159089e06f82270bd517d60ce809b06860e0a2f6c28f008e0cda1ddc08b02de17b20afc09102bd0a26144833186620eea2f9c293021d085e170821705e917c619082208bab05dc2ea45ef811617b616e81588bd70c9412745e9862a179e0ce82ed0bcb0ebc1be43c981b20f220f2c1cb03c9177e18c85de844b0c8411283b88bc701142f0c19d07a2015a2efc3d9077a0a7a1a2c34507b5177604782df02b1176e06e83a28bb306bc0e781da8baf02bc0ac45d5862a06722e9c093041507fe0d781fe8b9b089c06f824a8b8f02fc02f45bd811a084c16d82088b73083412545b781be088c12545b581b602922d9c0e507bb087c12743d9819a0f5e18c819c850f039414343d3835e07821e8c33507050426084835b07010f3618d819c874f0e9c04d43c9863606742db81b6878b0ccc02c43c3809a08f21e0c3b105410efe045809a877b0e141e243b981ca093a1d6c1b707560f0a1d2c2930221081e16d82068747024c01c80a4866f015c14f833707890e1e14a81ea86cb0a5415341a1808e0162004c1a100110ba600383648493097c174418b83160ee211dc0cb0b65088611d8220847306442e34233834216f2029c10100a5073611a85b8833f062c0cf410f8322043a0dbc2330491063e0d181b68263063c0984111832204420d2c1a50399066e0c5819a8333062c0cc41b5834606d2104c2350411079611c81e4870b0e1c1c24337870e0cda05ac3ad01690d0e1d6834287370eb41cd4379875a0e8a19ac3ad06690cc61bc833086d70de41b543a1874a0e82197c3a5065d0ec61e083be86c30f041b0435b87820d6a1a7c3c1069d0ebe1ec83d686e70f641b9435987b20d620c6c3dd03190dc61ee837086db0f741b6439f877a0f221cec3cd073d0d261e9839c84b30f441d78258868f0ec412c40b5869202d20c6c3470169055e0c6815682b306340ac4207846a081a0f3c23903cd091e1198246872f064c2e64251847609421a9c03906a508fe0c683968227065c08941eb848207aa09ac195026904de0ca813682c3064c0b0415d832605720adc19302b5080e11f820282670654099423d852a16d2105c23d0415092e11d824a849f08ec12745c1829201ca1e7c06b0b8206b21a6c3cf06990dbe1e7836e871f06b41c783ca849b0cf41e54221844209322e8c0cd02ce173e0458098868b0e1c1a245cb81b2172a2e6c2e302b901ce0ca8073026506ae0d0800d00d217040d545cb84660c6c12385b7033917261db832b874a0caa2e3c04502210d4e06e817f04620d4a0afc19305c6057a1a9c091015109461928250865b0d4c19645c586020bec16a438f874a0e3a043c0b7017a021a19ec3a50679170e15282a3061917061c8833f86f20cfa0d4c1a104c206a2029c02700a516fe1948338859b0b24166830c86cb01f4034432987a20d9200cc04d00bd002600481a900320ca41c545bd801206a22ddc37b06bb0f741ae43a7874e0d061ec83408b73023410443b9846603641dc82490b6f0e0c1d5c3ad07550ee606c819e872f0b7c0478156815b08ec111824c815702ac05b80ac86530f4c19442d785c60c32169c2d705fa0b4a029c00500a600ca174c2e9056506b60d081ac87270f341dc433b877a0cea145c39707a20cb2143c23b04a109561458255050d07a612081e8864f0c9c1c9435387a20d4a199c3c1066516d611e81cf03d106760c5819c8b6700bc02a45b18126074a286c5b10a1a0014292450d8a1a16c6003800b0a15) (q (ReplayFast.packedGroup 6 0xc4c1ed817702560ab416882eb089e0b742238095812a0b92033c177042a033c0b780670556111c227808905c903960be8396804f03340b3819d06f60dc41c1834301160144112845505ba0eec072806b0bd2174408080fb004e002c19740e581ca16e20d6c315035a066a172c2e502c10c3610a82ec833f0c640cf430986660e040cc42478626091a032c06509d90bce1de851e82df05bc2e742f1827613da177c17703f90b9e1a0837d06ad0b5e18a819a85a30b6c18a82ea859700bc03542c782720b161618134856b02440ad42b386020bec168429185021802071c32101c5036e06d80a6851709d400d428781b6177213dc21b03a9097614a81ba84ab0c1c17f82d4848309742c6825b0b1508861618136843f0b0416a41e9809a07a203bc2c500ed07ae0dc81ea8407084c1a24201857604aa0f2c383073607c4147804703ca011c0f88383066a015c01681de83fb0c54046821300d507e614081aa81bf087c06f41e9852a07a20f5c04d03d506c61ce8394834f0d241cc405f86460a9a00dc32300bd0016002801a8137032c0bc802f013504961718160818f03540ba819c8147032c19b409f80920e92033c17709d9017e16082ce805300a4145812480b3035400b83d100b1007e18e82f0800708a4173809705360144026805f022a007c1a9823d046212fc0c082b70006118c222845b08b2118416f842c8007136403384b9013e000c29281270a55027e0d385608007040412a83310005019e29d85a70ae2168c2d08101048a10fa00fc295063e0a9c026805f070e007c0fc829503d2090418f81bd00ce0374051809f0b620292051c5b10145027e177809f061a080406340678c0a019a02fc05d003f07e4026829503d2037402f833903fa090414a801f0362019a0fec301063e0a9c16382d705e107e614a81d3863e056613a82a6803f0c7c18682e103a5007616082028003007c000801c821f07e40fe40b381aa0672058c2b7067502be0b280f706320a44057810f016202cc1ad40af86be0d741b9837b02b202bc1eb417f82fe0d5a071c0e3044102a62ce80eb0ab10036006827a8127024c054400d86120032064c2630b11003628382bd02960c0c17f82f306aa00340b184e30566083409c8015060e0a1c06484f104d612ec15a42b9898e166215ac4e7056a0ae2006c5070019070e1f7843f040a10ea006c30706aa00340e184f0801b0bfc143835500420acc1068139002a0b9c0908303051a142413582cb05e6138c0b1805d065a003426384dd0866062c12b84c0865b0c0c17f82f309c603240b184bb09d20cb415ac19906fe0d3407a42638206098a006c5af0b5a00342a44103820603fc2944263849a14ba006c263001a0e3c15a43ad89aa167a185c30b0afd0d561838033054613c218bc053055d0a7e18b83ad053d0c2e2b181010a590ae626684d1099e07b415c4053877a014c25e42b98996062c26742618afe147c074855c849b0404081856480a70404185403384c20b9c02882b90232042c28684d309ae014c28585210a22097c0194053824213e412680fb00a60d542a284c30ae90ef61de850a849b158429f824d0ae113e609085250a76093429544d78a6a168412f80330ad513562b581010a69134e17381210b3e147c2a385770b4e093603082a90499131e29981010ad10cb619684d6877b0404288432d89aa07b4269405380a60cb407d42af89f2147a13ec3d7077a131a015c02b04f90936174824d055d0cbe1978354861714dc076852686130c2c1818309060e170c284c2bd060e0cea27cc55d01da1692130c2ff060613e40c084bb008103be077851d0a1e03ac28940ef84c203bc074855a84c3153c076857c84bb098412e85a48a0f0a6408c44c3867a130a27fc5150b0e03b42a844df82ce13fa26ec4dd0316137a281c5790a03146c074855685130a2428d44f185720cea25ec56d01da152a144c59701da155a13dc2ff060e12f2019c27b0202009c144803289770c0c17f82bd09e1032625d80c885670c0c17f82b284af0c6412b83d889ff022c03540c981a6032227dc2ff050d13b60468211055513ae2088211095d131e18c829e897b0ae4168429d86320a741de83d6817302e4061805e8977034c06880cd09750cbe19780328973151c093857681a7036406780d30971032625e80c9098d13a627684eb03da13a201bc1bb006d088e11185fe845308a42ff44f9857a0bca27bc0e70bf513ce0c182f489cb0c0c18384e489e308ac17844e5826e02f40b044e386060bfc0c082f289c3024c052407780ee04da26dc2ff060e0b3a26cc59b0a8a049c2ba44c9817a04da1dfc0cf02d60efa098c36f0261131611685b4868b02341a285f88987018417441a7824e14fa01bc081040500d604e8040800700dc0018034814703740514063834e018a25fc2310bed0f3e0f885ec879703542f14259842209620d2c193034903ee08080fa82af05bc0ab43c1819a17521c3c04d070d0e461c883c10906059c20943c182d205dc202439188ea124c0b78406871b06140c4836b81220582119c25d046503ee013827b01f50d1e120804d018d0cfe067831b0be1062e18d818a83cf011c0f8828f03cd0cee18e82ce8673037401c801885a70aec1694259811a0962155c0cf013109a606b81ef0bf90966067809a836b0adc0c4412384b6) (ReplayFast.packedGroup 6 0x1062021c027007e00f4021804f008e0c6c1ab85e1070600b41d58055052e10640898095017e108c09282690851015615c8440809f00c421040438636035c018804307920d5c027847b012a129c108820f0816057c255404f87020ec41c1839b066a083414781e50342079c1508015036609ac0e38494808700c40b1806908f610c402183cf01fe15a2021c0fd0ad100f601f803d084900fe01e8027007e0a5c0898043017e030c02a8059009e10fc24780d500ae0ccc1c08093096a049423f8165033204e409e813308e1015e02b8083805a0ae2027c05900aa009c01f82970226010c06b80830636013c0c581b70a020ea400a83c4809f0454018804f00760ae41ff8215086e110c21a8063835e018a027c20d052e044c18d8043009e02ec05f80a707de036c2f0802d0b69036e0b180da814f0ae401685e102c6029a041c027007e020c063c2750909020e14b805e80b3009c01f811507d60a5c02c4055804e00fc14b811500aa01641f5406383ba09ec0f04055804e00fc14b803d0062018c21f848f0936015404981d3096901560138031007e0a5c089804300c600f4251849b018e123c06a843f07060cd404183f9002e015401682f28107009c018803f052e044c05d80c300c600f4251849b0106031e01f8027007a123c06a82970226030c05d80bf0086045400a8023018e08b426280a7010a00b40b1813906120152063c027007a123c06a843f052e044c02180e5081e08ec1998381033a0c3c0ac4093862a031a031c1ef092e01661918158807f018c070803d004e128c049803f00b1024e2528031093e0a3c243809300b2036409c805d033e09ac14440e1807a009c01884a3093e07b425240938a06017402c4065891e0fd4102848a80c7047401e802700c60254032809301f612cc070810389220c6c25b84810882061c20880c9042a0b9207dc0270126025401e803101f603840c38103087210cc1ff8443087e07b410a83c88207009c0258113051a00f401882630502017424984ab096a104c27f81ed04d6095a049c163012503ee07d85890127039410e809281f702540c380e18072037403ac21d09c10196031821b004e012c089800d012a0c0c17f82f50bb6060a031c02701f6019401c803103aa018a032c0270096044c146803d01ca053c0818109019a05b425984af06ae06ac1c1849d096e0d0c006846500ca0fec0d7822b021e038403a416d819a009c0258113051a0c1c01e829d04d605b425681ab016212d20b6c28d019a0a7413585df004e00c40f684a70356136c15b84aa821300f401380310816103c20881ed0791040e081802d004e00c40ea820d03bd040e013804b02260a3401e8031020605b40b7843f081e04241ec416f8632036413e81ed048a102c1d384a6829f00f4013803109121244203848d091e07b410880cf053d03ee01380fb029d05b627584b2820700f408184b3082212bc046833f0881040e01e802700620c64081835707920e0c0f68343081609642534103895a040c20740fb80720394016803103aa05b40ed820d045603ea0b6c03901ca01740258113060e06bc13b80ef09fe02c40c4812909b5053e013803103aa012c08981df03ba07ec0d7827709b5019e0e18582807b009c01e80670096044c17f85b281f703ec24884330502124a07dc0fb082212dc0fe84ae81f70c6407d84130962040e046806a81f70a041ff81fd087903960b18069014610cc203816b08e9028e05183ff02ce10c2051c16502e6101203ec433092605b423a4067804e00f4033811c80d3056c0ae80bf0606044a033c297064a044c05d83dc807b009c01e804b09f6044a02cc2b9086d00f61f680270b6e00f402c84a5052e044c05d825080b3016418c848680b310240138031093e07c41478047086e00bc05181030c06121a027c14500b100c602782990225009e226844b004e08ac15b81fe804f00c42278027043a080c1484031804e1154018820f0b9a1142018c45508920c5407282a5033a0df41d782d1055a00c2031c22d03bd00c6013844b045a07fa013c455054a05c4072842b089210040c38095089e084c013845100620c940fc8452806310ac22480e5062a113c0468213059616cc1f24027880211540b88187012a113c0a78189085611240728315011a084c16583e502420a941e080270356172c1bf838306fa0e14080803104fe0a0c1a6834306f20ebc07d85610a96019c103816f0272018c034841704ce01f407a4203854a05c418882bd040602540c342bd862200ec0728449044a11441738311007608942288401005a05c40728259089e0b8404a821b03060af400f43118072045a152c44901b2033422885cd0801080e22a844f089200b4072842b04060a0422982a503fa1002152c44f08920c540b880e5014200e411383e508a202cc107837d075e0b4422582ad03fd080e2248315005a03941018401007206ac1078451044e046a0b8c11702e2039421580c9007211320b8c11901ca10ac0648041007600b4200802708aa08942288397088e017428a8449019a154420b84ff01d20a940cc838306860efc12c820d0621009e0728449062a07f42278095088e137c013821508a10396215844902ca05d40b8844708aa0394222431185ea0b8422742e5805a137a148c3d3089505be10982d082570c4414840fb842a))) (q (q (ReplayFast.packedGroup 6 0x90c0018045005e058c2e5820d01ba110c107843d074610da001c02f02c6009c01e804b0452000c01f80f7086610fc21c829300920134073842f008a172c1068435086e00e41e9404580ee17040e1403f8096057c23c823100720f4c23b403d804e042c08b815f005e06040b180270452000c01e8045007e10cc0bf8438807f00bc0af82290006060401e803f008b00bc0b1802708fe123c254814104f20d7c1ae837306f600cc0cc82f70bad00fe00180dd005e058c013803f091209e41af8359020a12140168063090d00fe0af802f02c6009c1ab837b06fa0d741ac8279020a11ec24f802d05be01d4253403d805e058c013846308b605fc22f402f804e00fc0178057009d00be025802f008e00e401f803d072e0112023c03d072e11e201fc04f005e00f4025803f00720e5c0238478809f00bc025803f007210da023c165090d00fe01780ab007a08bc017403b827204f41628466805f00bc203803f007a011c02782250075013e017808307fd00ee01783ff0076032201fc03d072e028a017c047007a092c017803d072e0f8c1f3803b007d00be0278051007a0e5c01d802f008b0324218402f80b201540278047005e023411a80270196011401e819100d2063405a806706f60d8c1bb842f0166066411f82f9025e08e2034c06b085e01dc21d806f00d101ae036806981c60fba02cc04700d200f41cb805908f901a602a802f008e00f402c843c805f014401d80cb004e01140178263020d019e0138045032206341bd82c703310166190821680ab014401e839708ea00ec01f8432809f013c0b3816b0865013e01e8397014611d2026c3570b760442023c055008e00f41cb80a30865011e02a843f07fe033c01e83970862022c027804b008e16a40aa83ff004e10cc1ab838306f60de41ae809f0872013402181e90396016421e823d086d016610881cc808f10cc20a8357008e0e0a02ac04f007a0e5c01380f708fe015401e8397004e03dc20280c9005a010402c835708e901662c0803d072e0e0c1a1825908fa0b8410d82f5063e073c24081ed08f5015601e8397004e03dc202817308e9013e02a803d072e013c2194055807a0e5c02a804f08e9015602a816b0ac9015601e8397080e013e0518564807f05ac064403d804e042c08b808f01be013c02a803d00b200fc013806900fa03dc033806a80fb101410a847e80d3101c10a848e80cf0164027805500fa023c01e806700d200fa047c04f00ce00fc041c041019101ae027803d00ce016401f85ab0502040c2594069804e0c54019837b06ba0dc413c83c308f617bc205404f80d600f423c803f004e00f423a8059062a0154106806702160324016803907ce046c1e5822708fe013c0f7847b0bb211da02ac03d007e009c085805500d601a4131831108f101ae01f806700ae009a02ac05500ce00fc0348263008208642c2406980ce162202ac03f00b2019c01e8069004e101c206840505b603dc1e6808f015e0ddc1ba837108220de41b0837b041209e402a81cb03d2102a034c03d00ce00fc013806900ae11f2034c03d00ce016401f802705b60234034847501ee17bc1bb837506e20d0c1bc836107aa026c104812b07d2072c24881e904f21222034c08d00ce016401f8315019a024c035403d80ce016401f809502b600f40488069010611bc20180cd042607f4049c24d0355020e04b815d05f6056c048809500b2020c10683b900fb024c10a807c8107056c0488083005a009c0348059062a0224033806b07fa039c2a84083807e01a402c831502b602dc0ae82fb05b2024404a806704c6020c2f482ed019a0f6c1fe8385027a0b5a041c315041a093c019837d075e020a04bc03f00d2016418a815b016e057417d82d901220254033803b00aa098c1be83af05da083412780838106024e206820f081d020e176830d00fb084c2564069807a11a40338551004e039c20d406780b200fc0ba817900fa0ad42034059807e124c02c816502e6120c15a841280b300fc01384290aa2039c239803d0906015e07b856480ab0c5405983c107bd012e013810b022d00fe01f804b004e042c1ff8117004e042c1118118807f012c01f8027021610cc221841507fe10c421f816901b20d5c1c1837b06ba010c08b8055013e10e41c38057037210d202bc057067210da02bc1bd0042019a02ac565008e054c2b9404f8906083c23e4033833a066c1ab80d10272109401983f8809700fc04b83910886013c2198431087e0c541e082dd011608541c1837b06fa0d0c1b883af0556012c0ab404f888600fc04b8391004e042c2198431062a0f0416e838306f60df41a18371075e055c02181170bfe08342e8804b85d6049c156812d0859011e013819101ce043421780770b8210ec1f782370415010e013810b023100fe221815b01220ffc01f8177086500fe013803f0aa2039c20a403f885e00f60ae815b06021322019c13d00e611c2018c1470589009e013803f007a00cc018804f03de0f82018c031022a10840f68426806700f401f802700860f8408a804b0226105420d8427051a0bfc18180d9008e10640b283c904fa08342638281083e017401c8429006613ca023c09500d20dac211816307fa08441e44043808600fc20d40438086009c01f803d009e011c18d841502ca020c2f04043807e009c021816300d2) (ReplayFast.packedGroup 6 0x96c02e8517053601442a9801d000e1502009c031002e01741c3829b00a2008c12d80150032004c012801d000e15140138542804b155c01385548047014428e8597002a006401285928033075c0e84015838a005200bc03106460a9c00b8539060e0b5401180c9003204a41674019860600641c64017802e00cc0188323054e0c0c183829b05aa098c016825b04ca09b41d983b5073e00dc1c6826504c6068c0948529024600a429d4037860e0c0c080838d05aa0484094857105621582019c031006d009601581e3004a15b200ec0ed0039008e07e856e8027014428d85170a32004c011402b83c607cc0d3802a8047017428740138026078c011403184ea005600a841c805b14dc080856c80530aa4295400d830e00340c1402783c6009603f8023836207ca00ec00f04ce09ba00dc2bb0369005e29885910202159a001c0030829002e139825304e1000e013810b022e005c00a8003027a10ca001c01500360074028800b002e00bc0b18027021604642198003005a0ffc00680cd03320dfc1bd836f06ba17ec04f843b007e10e2005c02f02c6009c0bd817d012a0ffc221843d086603341e0821305de06ac046838306f60d0c1bc835d013216f404f800b0051007600b801b002a00bc0b18027021610b409d8119022e10cc00183ff019a06641bf837b06de0d74178809f008a10ea00bc01b002a10bc018842d003a00cc03983ef0286010c01283e30046005c2914031802a00c4217402d805e000c0c340258006060c017401b804e039c00a842f00360b1400ec1490049006e00a802701ce10bc1628015004e039c0a3842e802b005400e814b004e006c073802d0086009c00d80e700960174077854f027a031a00dc01500e6012c00e801b0a9600e4010846a803700bc0b1802701ee119c01e817b012a100c237801b08d10076013810b022e005401d8073005e009c085801d008e010407b804908ce04640018189010e0492024c02701ce04ec2a74047803a005401d807300ba0c2c0a0813b08d1007600a803b00e6115c00e845a805b149c016855c807700bc013810b022e046400181830312049406082e3032600ec15182cc807700bc013810b022e04640018189006f0c7c1538019860e02c200ac04b0032009400a805d058a00ec1854015809600640128015006d010601c854a806f0984179830b01d2149c016c1010a9500560168019004a009c085802f0232000c0c18189008202540198125044a0054044801d08de100c2388211067d006600c80270216046401b80e7006209d4235403d805e119c0be8472806f00bc01b81290272009c085811700a2006408c80030536048413580f10a9615342ae85570a7a157c1a8834b01f203dc08080610552097c1d5835d0a4e047c04f805d06d20d9c194850f067a0e841c983c705d207d4142824901a6091a01bc0370a9e0b1400a801d028a0fca01bc0270216045c08c8003005e039c01b817d012a00cc00a83f3080611cc237814505de00b41854037804e039c16280368073158c0748510806f009c00a846707e603dc0a28562803300bc00c80370252009c08581950231006601b801901de008c013810b023217ac01e80a9058a019409e8038807b009c2bd854f0062039c01c4037806e0096013810b004a045a01bc037058a00ee01d83f30286115a01dc13f02760fc201cc3f308da0814238403781de008c02e830a804b009c085802500060462012c027021600bc08c814d0306062416184e5026e03140d2401b819a084c17781010355006603b801b029a03bc01280270216006200dc0270216006c07780250033006408c401b804e042c017812900360462019c133026a02f41808160803b009c073813d0a9d0056013846907ea039c09f854e8007000c00e8015004a00cc13a8323005e0a9c18184db02520122019c02504ea037401782c500b6006403c80330bba0b4c0c2403389fa13d40758504803309d416081a8802b007402e85c1003a008400a803d01ba000c0178163004e00cc1358019007204e4040814b059203d40c2834b069e064c048836d07020d1c1ab845d006e11a4178848a80730374042801d00420374001802f017a029401c8201030900e6106802f02c605ec1b5845d05b20acc156822d090a13bc0a081ac806700cc017808102960614024830500b60a1a019c5c10042009c01980e708d500ce013854f0a9603dc01985c506d500ce01d8474803b0074001832300660a9c077830302960122019c01d04ea00ca00ec03d003a09d40238039062d011e01e801d04ea0c8c1b2802f004e074415782a700a60c0c04e80a1008e05842e9848708f20b7c250401d807a007418b80390929007601e801d003101261c6802e803b125401c8339017206ec00e83ad07ee081424c4033892a00e40cb84c4803302b4023826b007a0374001802f004e12d4247803306fe0dec1a6835d003212a413c809f01ee039c23f847106d605ec1808463026e050405c801501e900661358027070e00640e08015004a170423880e7027a03ca023c047005d00ce0178163062a00ca023c0a1007217fc251403d807a02b421f403d805e058c01e804706ae10ca023c02700ee10bc073837b06ba027c022c439052a00fe0f58434807b00f40178163004e10ec21780e700e20afc2198357027a04c41bf403d8866)) (q (ReplayFast.packedGroup 3 0xc0c0b04005839206ea000c00700620c8c1b282a7000209740108010800300c4000829b00a20abc2d282f300160edc1958005001e1572002c0050a710046191825d037e087c1458011005d002617e8150800300c414d805100120c1c17f80130172014c1de8263005a002c1db832b000201ec12a82cf025208840a6401380120a5417f83070062001c12e8021037e098c12a82cf002304a403b814c801300c402f4007800e164400b8007070e0a6c0288009003215bc2cc802b0b290026018801700ba001c14d80510482147c00885a50b321634119800907120e2c1938349031e07dc102859e800f00c400b80130b1e) (ReplayFast.packedGroup 2 0x96010c001802f000200c419182a70012002c01883230002001c02e83650009002e006800b013a0042005c00b001e0612008c0310012000419182a7001a0624007c2cf02520952006c303001a028415b801e801b0c0c006800b006a076400d801e8017))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11470 : (runProg 5 (evenMask 217) (s11470,get4 s11470 0) p11470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h74 h81 h82 h84 h86 h88 h96 h104 h106 h108 h118 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u69 := (R u81 (R u65 Z29 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u15 := Z724
  have u79 := Z725
  have u17 := (R u81 Z811 81)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u81 Z2529 81) 113)
  have u115 := (R u113 (R u81 Z2533 81) 113)
  have u117 := (R u113 (R u81 Z2536 81) 113)
  have u121 := (R u113 (R u81 Z2538 81) 113)
  have u97 := (R u113 (R u81 Z2539 81) 113)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u89 := (R u113 (R u81 (R u65 Z857 65) 81) 113)
  have good : Claims4 f s11470 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2235,(R u81 Z4130 81),(R u1 Z3 1)⟩,⟨Z599,Z2768,(R u81 Z4502 81),Z599⟩,⟨Z1086,(R u127 Z3253 127),(R (R Z6194 u18 18) u82 82),Z1086⟩,⟨Z1545,Z3617,(R (R (R Z7241 u18 18) u82 82) u104 104),Z1545⟩⟩,⟨⟨Z185,(R u106 Z2386 106),(R (R u81 Z4222 81) u84 84),Z185⟩,⟨Z717,(R Z2884 u24 24),(R u81 (R Z4602 u38 38) 81),Z717⟩,⟨Z1288,(R u127 Z3293 127),(R (R Z6763 u18 18) u82 82),Z1288⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3694,(R (R (R Z7286 u18 18) u82 82) u108 108),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R u127 (R u79 Z2447 79) 127),(R (R u81 Z4302 81) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R u79 Z750 79),(R u127 (R u124 Z3050 124) 127),(R Z5084 u86 86),(R u79 Z750 79)⟩,⟨Z1405,Z3452,(R (R (R Z7044 u18 18) u74 74) u82 82),Z1405⟩,⟨Z1854,Z3830,Z1854,Z1854⟩⟩,⟨⟨(R u1 Z414 1),(R u49 Z2547 49),(R u81 Z4402 81),(R u1 Z414 1)⟩,⟨(R u79 Z789 79),(R u127 Z3153 127),Z5419,(R u79 Z789 79)⟩,⟨(R (R Z1499 u85 85) u89 89),Z3540,(R (R (R (R Z7189 u18 18) u82 82) u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R u81 Z3982 81) u84 84),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2319,(R u81 (R Z4154 u38 38) 81),(R u1 Z39 1)⟩,⟨Z618,(R Z2778 u38 38),(R (R u81 Z4522 81) u96 96),Z618⟩,⟨(R (R Z1102 u18 18) u24 24),(R u127 Z3260 127),(R (R Z6230 u18 18) u82 82),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R Z1552 u86 86) u96 96),Z3632,(R (R (R Z7246 u18 18) u82 82) u118 118),(R (R Z1552 u86 86) u96 96)⟩⟩,⟨⟨(R u1 Z201 1),Z2390,(R (R u81 Z4250 81) u84 84),(R u1 Z201 1)⟩,⟨Z721,(R u49 Z2921 49),(R u81 Z4634 81),Z721⟩,⟨Z1327,Z3352,(R (R (R Z6902 u18 18) u82 82) u85 85),Z1327⟩,⟨(R (R Z1735 u36 36) u38 38),Z3761,(R (R Z7321 u83 83) u89 89),(R (R Z1735 u36 36) u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z2478,(R (R u81 Z4326 81) u96 96),(R u15 Z320 15)⟩,⟨(R u15 Z759 15),(R u124 Z3106 124),(R Z5223 u84 84),(R u15 Z759 15)⟩,⟨(R u124 Z1430 124),Z3465,(R (R (R Z7156 u74 74) u104 104) u118 118),(R u124 Z1430 124)⟩,⟨(R (R Z1870 u104 104) u108 108),Z3847,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩⟩,⟨⟨(R Z483 u42 42),(R u49 Z2610 49),(R (R u81 Z4426 81) u96 96),(R Z483 u42 42)⟩,⟨Z978,Z3194,(R (R Z5717 u38 38) u96 96),Z978⟩,⟨Z1504,Z3560,(R (R (R (R Z7195 u18 18) u82 82) u85 85) u104 104),Z1504⟩,⟨(R Z2027 u104 104),(R (R u81 Z4006 81) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2352,(R u81 Z4178 81),(R u1 Z92 1)⟩,⟨(R u79 Z647 79),(R u63 Z2815 63),(R (R u81 Z4542 81) u96 96),(R u79 Z647 79)⟩,⟨(R Z1154 u24 24),(R u63 Z3266 63),(R (R (R Z6749 u18 18) u82 82) u85 85),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3641,(R (R (R Z7263 u18 18) u82 82) u118 118),(R u63 (R u15 Z1573 15) 63)⟩⟩,⟨⟨Z264,Z2394,(R (R u81 Z4266 81) u86 86),Z264⟩,⟨(R u15 Z728 15),(R (R Z2989 u42 42) u60 60),(R u81 Z4706 81),(R u15 Z728 15)⟩,⟨Z1366,Z3380,(R (R Z6908 u18 18) u82 82),Z1366⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3774,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z353,(R (R Z2505 u104 104) u108 108),(R u81 Z4354 81),Z353⟩,⟨(R u15 Z764 15),(R u124 (R Z3120 u108 108) 124),(R (R Z5274 u36 36) u84 84),(R u15 Z764 15)⟩,⟨Z1452,Z3514,(R (R (R Z7177 u18 18) u82 82) u83 83),Z1452⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z3866,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z2672 u36 36) u60 60),(R u81 Z4454 81),(R u15 Z531 15)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z3224 u118 118),(R (R (R Z6102 u18 18) u74 74) u82 82),(R (R Z992 u18 18) u24 24)⟩,⟨Z1511,Z3589,(R (R (R Z7201 u18 18) u82 82) u85 85),Z1511⟩,⟨Z2040,(R u81 Z4066 81),Z2040,Z2040⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u106 Z2379 106),(R (R u81 Z4206 81) u84 84),(R Z163 u36 36)⟩,⟨Z694,(R u127 Z2852 127),(R u81 (R Z4566 u36 36) 81),Z694⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R u63 Z3273 63),(R (R Z6756 u18 18) u82 82),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z1627 u24 24),Z3663,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),(R Z1627 u24 24)⟩⟩,⟨⟨Z288,(R u63 (R u15 Z2421 15) 63),(R (R u81 Z4282 81) u86 86),Z288⟩,⟨(R u79 Z743 79),(R u124 Z3004 124),(R Z4910 u96 96),(R u79 Z743 79)⟩,⟨Z1394,Z3412,(R (R (R Z6915 u18 18) u82 82) u118 118),Z1394⟩,⟨Z1796,Z3813,Z1796,Z1796⟩⟩,⟨⟨(R Z378 u24 24),(R u49 (R Z2524 u17 17) 49),(R u81 Z4374 81),(R Z378 u24 24)⟩,⟨(R u15 Z768 15),Z3124,(R (R Z5352 u86 86) u96 96),(R u15 Z768 15)⟩,⟨Z1471,Z3528,(R (R (R (R Z7183 u18 18) u82 82) u83 83) u108 108),Z1471⟩,⟨Z1968,Z3875,Z1968,Z1968⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u49 Z2706 49),(R u81 (R Z4478 u38 38) 81),(R (R Z562 u67 67) u73 73)⟩,⟨Z1027,(R u63 Z3234 63),(R (R (R Z6182 u18 18) u82 82) u89 89),Z1027⟩,⟨Z1520,Z3613,(R (R (R Z7231 u18 18) u82 82) u104 104),Z1520⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R u81 Z4106 81),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R Z2240 u108 108),(R u81 Z4138 81),(R u1 Z4 1)⟩,⟨(R (R Z613 u74 74) u108 108),Z2771,(R u81 Z4510 81),(R (R Z613 u74 74) u108 108)⟩,⟨Z1096,(R u127 Z3254 127),(R (R (R Z6214 u18 18) u82 82) u108 108),Z1096⟩,⟨(R (R Z1547 u86 86) u96 96),Z3618,(R (R (R Z7243 u18 18) u82 82) u108 108),(R (R Z1547 u86 86) u96 96)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R u106 Z2387 106),(R (R u81 Z4234 81) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,⟨(R Z718 u74 74),(R u88 Z2892 88),(R u81 (R Z4606 u38 38) 81),(R Z718 u74 74)⟩,⟨Z1291,(R u127 (R u124 Z3295 124) 127),(R Z6767 u83 83),Z1291⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3739,(R (R Z7289 u18 18) u82 82),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨Z300,Z2454,(R (R u81 Z4310 81) u86 86),Z300⟩,⟨(R u79 Z751 79),(R u127 (R u124 Z3051 124) 127),(R Z5127 u96 96),(R u79 Z751 79)⟩,⟨Z1408,Z3456,(R (R (R Z7045 u18 18) u74 74) u82 82),Z1408⟩,⟨Z1860,Z3831,Z1860,Z1860⟩⟩,⟨⟨(R u1 Z426 1),(R u49 Z2549 49),(R u81 Z4406 81),(R u1 Z426 1)⟩,⟨(R u79 Z791 79),(R u127 Z3154 127),Z5509,(R u79 Z791 79)⟩,⟨Z1500,Z3542,(R (R (R Z7190 u18 18) u82 82) u85 85),Z1500⟩,⟨Z1978,(R (R u81 Z3986 81) u86 86),Z1978,Z1978⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2345,(R u81 Z4158 81),(R u1 Z40 1)⟩,⟨(R u15 Z621 15),(R Z2779 u38 38),(R (R u81 Z4530 81) u96 96),(R u15 Z621 15)⟩,⟨Z1129,(R u127 Z3261 127),(R (R Z6714 u18 18) u82 82),Z1129⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3633,(R (R Z7254 u18 18) u82 82),(R u63 (R u15 Z1563 15) 63)⟩⟩,⟨⟨(R u1 Z213 1),(R u106 Z2391 106),(R (R u81 Z4254 81) u86 86),(R u1 Z213 1)⟩,⟨(R Z722 u74 74),(R u49 Z2932 49),(R u81 Z4646 81),(R Z722 u74 74)⟩,⟨(R (R (R Z1338 u74 74) u82 82) u89 89),Z3357,(R (R (R Z6904 u18 18) u82 82) u89 89),(R (R (R Z1338 u74 74) u82 82) u89 89)⟩,⟨(R (R Z1736 u36 36) u42 42),Z3762,(R (R Z7442 u85 85) u118 118),(R (R Z1736 u36 36) u42 42)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2502 u104 104) u108 108),(R u81 (R Z4330 u36 36) 81),(R u79 Z334 79)⟩,⟨(R u15 Z760 15),(R u124 Z3112 124),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u15 Z760 15)⟩,⟨(R u124 Z1436 124),Z3508,(R (R (R (R Z7173 u18 18) u82 82) u83 83) u85 85),(R u124 Z1436 124)⟩,⟨Z1871,Z3848,Z1871,Z1871⟩⟩,⟨⟨(R Z484 u42 42),Z2647,(R u81 (R Z4430 u36 36) 81),(R Z484 u42 42)⟩,⟨Z979,Z3200,(R (R Z5721 u38 38) u96 96),Z979⟩,⟨Z1508,Z3561,(R (R (R (R Z7197 u18 18) u82 82) u85 85) u108 108),Z1508⟩,⟨(R Z2028 u104 104),(R u81 (R Z4010 u36 36) 81),(R Z2028 u104 104),(R Z2028 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2358,(R u81 Z4186 81),(R u1 Z104 1)⟩,⟨(R u79 Z648 79),(R u63 Z2826 63),(R (R u81 Z4550 81) u96 96),(R u79 Z648 79)⟩,⟨(R (R Z1181 u83 83) u85 85),(R u63 Z3267 63),(R (R Z6752 u18 18) u82 82),(R (R Z1181 u83 83) u85 85)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3642,(R (R Z7269 u18 18) u82 82),(R u127 (R u79 Z1595 79) 127)⟩⟩,⟨⟨(R Z270 u38 38),(R u63 (R u15 Z2411 15) 63),(R (R (R u81 Z4270 81) u86 86) u96 96),(R Z270 u38 38)⟩,⟨(R u15 Z732 15),(R Z2990 u42 42),(R u81 Z4710 81),(R u15 Z732 15)⟩,⟨(R (R Z1388 u83 83) u89 89),Z3395,(R (R (R Z6910 u18 18) u82 82) u104 104),(R (R Z1388 u83 83) u89 89)⟩,⟨Z1765,Z3793,Z1765,Z1765⟩⟩,⟨⟨Z366,(R u49 Z2509 49),(R u81 Z4358 81),Z366⟩,⟨(R u15 Z765 15),(R u124 (R Z3121 u108 108) 124),(R (R Z5277 u38 38) u84 84),(R u15 Z765 15)⟩,⟨Z1464,Z3517,(R (R (R Z7179 u18 18) u82 82) u83 83),Z1464⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z3868,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z2673 u36 36) u60 60),(R u81 Z4466 81),(R u79 Z544 79)⟩,⟨(R Z995 u24 24),(R Z3225 u118 118),(R (R (R Z6170 u18 18) u82 82) u83 83),(R Z995 u24 24)⟩,⟨Z1514,Z3591,(R (R (R Z7216 u18 18) u82 82) u89 89),Z1514⟩,⟨(R (R Z2053 u36 36) u38 38),(R u81 Z4070 81),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2382,(R (R (R u81 Z4210 81) u84 84) u96 96),(R Z164 u36 36)⟩,⟨Z695,Z2859,(R u81 (R Z4574 u36 36) 81),Z695⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R u63 Z3274 63),(R (R (R Z6757 u18 18) u82 82) u104 104),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z1628 u24 24),Z3686,(R (R (R Z7277 u18 18) u82 82) u104 104),(R Z1628 u24 24)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),(R u127 (R u79 Z2437 79) 127),(R (R u81 Z4290 81) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,⟨(R u79 Z744 79),(R u124 (R u106 Z3007 106) 124),Z4917,(R u79 Z744 79)⟩,⟨Z1396,Z3417,(R (R Z6916 u18 18) u82 82),Z1396⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3817,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R u88 Z385 88),(R u49 Z2542 49),(R (R u81 Z4378 81) u96 96),(R u88 Z385 88)⟩,⟨(R u79 Z785 79),(R u63 Z3127 63),(R Z5362 u86 86),(R u79 Z785 79)⟩,⟨(R (R Z1494 u85 85) u89 89),Z3531,(R (R (R Z7185 u18 18) u82 82) u83 83),(R (R Z1494 u85 85) u89 89)⟩,⟨(R (R Z1971 u104 104) u118 118),Z3879,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩⟩,⟨⟨Z565,(R u49 Z2707 49),(R u81 Z4482 81),Z565⟩,⟨(R Z1046 u17 17),(R u127 Z3248 127),(R (R Z6186 u18 18) u82 82),(R Z1046 u17 17)⟩,⟨Z1532,Z3614,(R (R (R Z7233 u18 18) u82 82) u108 108),Z1532⟩,⟨(R u106 Z2179 106),(R u81 Z4110 81),(R u106 Z2179 106),(R u106 Z2179 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2249,(R u81 Z4142 81),(R u1 Z36 1)⟩,⟨(R (R Z614 u74 74) u108 108),(R Z2774 u38 38),(R (R u81 (R Z4514 u36 36) 81) u96 96),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1097 u18 18) u24 24),(R u127 Z3255 127),(R (R Z6224 u18 18) u82 82),(R (R Z1097 u18 18) u24 24)⟩,⟨(R (R Z1548 u86 86) u96 96),Z3619,(R (R Z7244 u18 18) u82 82),(R (R Z1548 u86 86) u96 96)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),Z2388,(R (R u81 Z4238 81) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,⟨(R Z719 u74 74),(R u88 Z2903 88),(R u81 (R Z4610 u38 38) 81),(R Z719 u74 74)⟩,⟨Z1294,(R u127 Z3298 127),(R (R (R Z6884 u18 18) u74 74) u82 82),Z1294⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3756,(R (R (R Z7290 u18 18) u82 82) u118 118),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u15 Z308 15),Z2465,(R u81 Z4314 81),(R u15 Z308 15)⟩,⟨(R u79 Z753 79),(R u127 Z3063 127),Z5137,(R u79 Z753 79)⟩,⟨Z1411,Z3458,(R (R (R (R Z7046 u18 18) u74 74) u82 82) u104 104),Z1411⟩,⟨(R Z1867 u104 104),Z3832,(R Z1867 u104 104),(R Z1867 u104 104)⟩⟩,⟨⟨Z471,(R u49 Z2597 49),(R u81 Z4410 81),Z471⟩,⟨(R u79 Z793 79),(R u127 Z3166 127),(R Z5662 u96 96),(R u79 Z793 79)⟩,⟨Z1502,Z3553,(R (R (R Z7191 u18 18) u82 82) u85 85),Z1502⟩,⟨Z2001,(R u81 Z3990 81),Z2001,Z2001⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2348,(R u81 Z4170 81),(R u1 Z44 1)⟩,⟨(R u15 Z622 15),Z2806,(R (R u81 Z4534 81) u96 96),(R u15 Z622 15)⟩,⟨Z1141,(R u127 Z3263 127),(R (R (R Z6731 u18 18) u74 74) u82 82),Z1141⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3637,(R (R (R Z7255 u18 18) u82 82) u118 118),(R u63 (R u15 Z1569 15) 63)⟩⟩,⟨⟨Z247,(R u106 Z2392 106),(R (R u81 Z4258 81) u86 86),Z247⟩,⟨(R Z723 u74 74),Z2965,(R u81 Z4694 81),(R Z723 u74 74)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u89 89),Z3372,(R (R Z6905 u18 18) u82 82),(R (R (R Z1339 u74 74) u82 82) u89 89)⟩,⟨(R (R Z1737 u38 38) u42 42),Z3763,(R (R Z7752 u104 104) u118 118),(R (R Z1737 u38 38) u42 42)⟩⟩,⟨⟨(R u79 Z335 79),(R Z2503 u108 108),(R u81 (R Z4334 u38 38) 81),(R u79 Z335 79)⟩,⟨(R u15 Z761 15),(R u124 Z3115 124),(R (R Z5269 u36 36) u84 84),(R u15 Z761 15)⟩,⟨(R (R Z1441 u84 84) u96 96),Z3510,(R (R (R (R Z7175 u18 18) u82 82) u83 83) u89 89),(R (R Z1441 u84 84) u96 96)⟩,⟨(R Z1894 u38 38),Z3854,(R Z1894 u38 38),(R Z1894 u38 38)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z2668 u36 36) u60 60),(R u81 Z4446 81),(R u15 Z518 15)⟩,⟨Z980,Z3201,(R (R Z5722 u38 38) u96 96),Z980⟩,⟨Z1509,Z3572,(R (R (R Z7199 u18 18) u82 82) u85 85),Z1509⟩,⟨Z2038,(R u81 (R Z4014 u38 38) 81),Z2038,Z2038⟩⟩⟩,⟨⟨⟨Z141,Z2364,(R (R (R u81 Z4190 81) u84 84) u86 86),Z141⟩,⟨(R u79 Z660 79),(R u127 Z2840 127),(R u81 (R (R Z4554 u36 36) u38 38) 81),(R u79 Z660 79)⟩,⟨(R u88 Z1218 88),(R u63 Z3268 63),(R (R Z6753 u18 18) u82 82),(R u88 Z1218 88)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z3645,(R (R (R Z7270 u18 18) u82 82) u118 118),(R u127 (R u79 Z1598 79) 127)⟩⟩,⟨⟨(R Z271 u38 38),(R u63 (R u15 Z2417 15) 63),(R (R u81 (R Z4274 u36 36) 81) u86 86),(R Z271 u38 38)⟩,⟨(R u15 Z741 15),(R (R Z2991 u42 42) u60 60),(R u81 Z4718 81),(R u15 Z741 15)⟩,⟨(R (R Z1389 u83 83) u89 89),Z3397,(R (R (R Z6912 u18 18) u82 82) u108 108),(R (R Z1389 u83 83) u89 89)⟩,⟨(R Z1788 u36 36),Z3797,(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩,⟨⟨(R Z374 u24 24),(R u49 Z2510 49),(R u81 Z4366 81),(R Z374 u24 24)⟩,⟨(R u15 Z766 15),(R u124 (R Z3122 u108 108) 124),(R (R Z5281 u38 38) u84 84),(R u15 Z766 15)⟩,⟨Z1465,Z3524,(R (R (R Z7180 u18 18) u82 82) u83 83),Z1465⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z3873,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩⟩,⟨⟨(R u79 Z545 79),(R u124 Z2690 124),(R (R u81 Z4470 81) u96 96),(R u79 Z545 79)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z3227 u118 118),(R (R (R Z6172 u18 18) u82 82) u83 83),(R (R Z996 u18 18) u24 24)⟩,⟨Z1515,Z3594,(R (R (R (R Z7220 u18 18) u82 82) u89 89) u104 104),Z1515⟩,⟨(R Z2054 u38 38),(R (R u81 Z4078 81) u96 96),(R Z2054 u38 38),(R Z2054 u38 38)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z2383,(R (R u81 (R Z4214 u36 36) 81) u84 84),(R Z166 u36 36)⟩,⟨Z705,(R Z2881 u24 24),(R u81 (R Z4578 u36 36) 81),Z705⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R u127 (R u124 Z3291 124) 127),(R (R Z6761 u18 18) u82 82),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z1630 u24 24),Z3690,(R (R (R Z7284 u18 18) u82 82) u108 108),(R Z1630 u24 24)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R u127 (R u79 Z2443 79) 127),(R (R u81 Z4294 81) u86 86),(R (R Z295 u66 66) u69 69)⟩,⟨(R u79 Z747 79),(R u106 Z3010 106),(R Z5008 u96 96),(R u79 Z747 79)⟩,⟨Z1399,Z3418,(R (R (R (R Z7037 u18 18) u74 74) u82 82) u83 83),Z1399⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3823,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R u88 Z391 88),(R u49 Z2544 49),(R u81 (R Z4382 u36 36) 81),(R u88 Z391 88)⟩,⟨(R u79 Z786 79),(R u63 Z3128 63),(R (R Z5370 u86 86) u96 96),(R u79 Z786 79)⟩,⟨(R (R Z1495 u85 85) u89 89),Z3536,(R (R (R (R Z7186 u18 18) u82 82) u83 83) u118 118),(R (R Z1495 u85 85) u89 89)⟩,⟨(R (R Z1973 u104 104) u118 118),Z3881,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩⟩,⟨⟨Z580,(R u49 Z2719 49),(R u81 Z4494 81),Z580⟩,⟨Z1084,(R u127 Z3249 127),(R (R Z6188 u18 18) u82 82),Z1084⟩,⟨Z1533,Z3615,(R (R Z7235 u18 18) u82 82),Z1533⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u81 Z4122 81) u84 84),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2318,(R (R u81 Z4146 81) u96 96),(R u1 Z37 1)⟩,⟨(R Z616 u108 108),(R Z2777 u38 38),(R (R u81 (R Z4518 u38 38) 81) u96 96),(R Z616 u108 108)⟩,⟨(R Z1100 u24 24),(R u127 Z3257 127),(R (R (R Z6226 u18 18) u82 82) u118 118),(R Z1100 u24 24)⟩,⟨(R (R Z1550 u86 86) u96 96),Z3620,(R (R Z7245 u18 18) u82 82),(R (R Z1550 u86 86) u96 96)⟩⟩,⟨⟨(R u1 Z200 1),Z2389,(R (R u81 Z4242 81) u84 84),(R u1 Z200 1)⟩,⟨(R Z720 u74 74),(R (R Z2906 u104 104) u118 118),(R u81 Z4630 81),(R Z720 u74 74)⟩,⟨Z1298,Z3318,(R (R (R Z6901 u18 18) u82 82) u83 83),Z1298⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3759,(R (R (R Z7292 u18 18) u82 82) u118 118),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u15 Z309 15),Z2477,(R u81 Z4322 81),(R u15 Z309 15)⟩,⟨(R u79 Z757 79),(R u124 Z3099 124),(R Z5144 u96 96),(R u79 Z757 79)⟩,⟨(R u124 Z1424 124),Z3460,(R (R (R (R Z7051 u18 18) u74 74) u82 82) u118 118),(R u124 Z1424 124)⟩,⟨(R (R Z1869 u104 104) u108 108),Z3842,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩⟩,⟨⟨(R Z481 u42 42),(R u49 Z2598 49),(R u81 Z4422 81),(R Z481 u42 42)⟩,⟨Z922,Z3177,(R (R (R Z5708 u36 36) u38 38) u96 96),Z922⟩,⟨Z1503,Z3557,(R (R (R Z7193 u18 18) u82 82) u85 85),Z1503⟩,⟨Z2002,(R u81 Z4002 81),Z2002,Z2002⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2351,(R u81 Z4174 81),(R u1 Z91 1)⟩,⟨(R u15 Z634 15),(R u63 Z2814 63),(R (R u81 Z4538 81) u96 96),(R u15 Z634 15)⟩,⟨(R Z1153 u24 24),Z3264,(R (R (R Z6748 u18 18) u82 82) u83 83),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3639,(R (R Z7262 u18 18) u82 82),(R u63 (R u15 Z1572 15) 63)⟩⟩,⟨⟨Z261,(R u106 Z2393 106),(R (R u81 Z4262 81) u86 86),Z261⟩,⟨(R u15 Z726 15),(R (R Z2988 u42 42) u60 60),(R u81 Z4698 81),(R u15 Z726 15)⟩,⟨Z1343,Z3378,(R (R Z6906 u18 18) u82 82),Z1343⟩,⟨(R u106 Z1749 106),Z3765,(R (R Z7832 u104 104) u118 118),(R u106 Z1749 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z2504 u104 104),(R u81 Z4350 81),(R u79 Z346 79)⟩,⟨(R u15 Z762 15),(R u124 (R Z3118 u108 108) 124),(R (R Z5273 u36 36) u84 84),(R u15 Z762 15)⟩,⟨Z1447,Z3512,(R (R (R Z7176 u18 18) u82 82) u83 83),Z1447⟩,⟨Z1899,Z3861,Z1899,Z1899⟩⟩,⟨⟨(R u15 Z519 15),(R Z2670 u36 36),(R u81 Z4450 81),(R u15 Z519 15)⟩,⟨Z990,Z3213,(R (R Z5760 u36 36) u38 38),Z990⟩,⟨Z1510,Z3575,(R (R (R (R Z7200 u18 18) u82 82) u85 85) u118 118),Z1510⟩,⟨Z2039,(R (R u81 Z4058 81) u86 86),Z2039,Z2039⟩⟩⟩,⟨⟨⟨Z158,Z2377,(R (R u81 Z4194 81) u84 84),Z158⟩,⟨Z671,(R u127 Z2841 127),(R u81 (R Z4558 u36 36) 81),Z671⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R u63 Z3272 63),(R (R Z6755 u18 18) u82 82),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3661,(R (R (R Z7275 u18 18) u82 82) u104 104),(R u127 (R u79 Z1599 79) 127)⟩⟩,⟨⟨(R Z273 u38 38),(R u63 (R u15 Z2420 15) 63),(R (R u81 (R Z4278 u38 38) 81) u86 86),(R Z273 u38 38)⟩,⟨(R u79 Z742 79),(R u124 (R u106 Z3003 106) 124),(R u81 Z4726 81),(R u79 Z742 79)⟩,⟨(R (R Z1393 u83 83) u89 89),Z3399,(R (R Z6914 u18 18) u82 82),(R (R Z1393 u83 83) u89 89)⟩,⟨(R Z1789 u36 36),Z3799,(R Z1789 u36 36),(R Z1789 u36 36)⟩⟩,⟨⟨(R Z377 u24 24),(R u49 Z2511 49),(R u81 Z4370 81),(R Z377 u24 24)⟩,⟨(R u15 Z767 15),(R u124 (R Z3123 u108 108) 124),(R (R Z5282 u38 38) u84 84),(R u15 Z767 15)⟩,⟨Z1470,Z3527,(R (R (R (R Z7181 u18 18) u82 82) u83 83) u104 104),Z1470⟩,⟨Z1957,Z3874,Z1957,Z1957⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z2696 u84 84) u114 114) u115 115),(R u81 (R Z4474 u36 36) 81),(R u79 Z557 79)⟩,⟨Z1025,(R u63 Z3232 63),(R (R (R Z6174 u18 18) u82 82) u85 85),Z1025⟩,⟨Z1516,Z3595,(R (R (R (R Z7225 u18 18) u82 82) u89 89) u118 118),Z1516⟩,⟨(R (R Z2056 u36 36) u38 38),(R u81 (R Z4082 u36 36) 81),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R u106 Z2385 106),(R (R u81 (R Z4218 u38 38) 81) u84 84),(R Z167 u36 36)⟩,⟨Z707,(R Z2883 u24 24),(R u81 (R Z4590 u38 38) 81),Z707⟩,⟨(R Z1260 u17 17),(R u127 Z3292 127),(R (R (R Z6762 u18 18) u82 82) u118 118),(R Z1260 u17 17)⟩,⟨(R Z1631 u24 24),Z3691,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),(R Z1631 u24 24)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R u127 (R u79 Z2446 79) 127),(R (R u81 Z4298 81) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R u79 Z748 79),(R u63 Z3037 63),(R Z5076 u86 86),(R u79 Z748 79)⟩,⟨Z1402,Z3420,(R (R (R (R Z7038 u18 18) u74 74) u82 82) u85 85),Z1402⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3829,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R Z401 u104 104),(R u49 Z2546 49),(R u81 Z4390 81),(R Z401 u104 104)⟩,⟨(R u79 Z788 79),(R u63 Z3140 63),(R Z5412 u86 86),(R u79 Z788 79)⟩,⟨(R Z1497 u85 85),Z3538,(R (R (R Z7187 u18 18) u82 82) u83 83),(R Z1497 u85 85)⟩,⟨(R (R Z1974 u104 104) u118 118),(R u81 Z3978 81),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩⟩,⟨⟨Z581,Z2762,(R u81 Z4498 81),Z581⟩,⟨Z1085,(R u127 Z3250 127),(R (R Z6190 u18 18) u82 82),Z1085⟩,⟨Z1536,Z3616,(R (R (R Z7236 u18 18) u82 82) u118 118),Z1536⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u81 Z4126 81) u86 86),(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11470 ok11470)
