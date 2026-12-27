import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s34146 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 57349) (lf 57349)) (node (lf 86441664369572614215221262) (lf 16912449560) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14027382921) (lf 891789698409218060) (lf 14027382921) (lf 14027382921)) (node (lf 16040943819) (lf 93468420816916) (lf 16040943819) (lf 16040943819))) (node (node (lf 11342520455) (lf 3490127) (lf 11342520455) (lf 11342520455)) (node (lf 15637749897) (lf 113260972589096) (lf 15637749897) (lf 15637749897)) (node (lf 16174948559) (lf 1826876) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011597586640) (lf 114360618450986) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10035389073414974177288) (lf 878301993364799516) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 33538661834773) (lf 1080966172666970164) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398278219) (lf 129749620613180) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515448) (lf 127558113624156) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 31337759301653) (lf 116557896908816) (lf 31337759301653) (lf 31337759301653)) (node (lf 1126004372998078634) (lf 138552693194836) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990851) (lf 114358336749576) (lf 1990851) (lf 1990851)) (node (lf 1007735) (lf 8707800062571324244042) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1204363) (lf 3195179) (lf 1204363) (lf 1204363)) (node (lf 1318945) (lf 10469408796) (lf 1318945) (lf 1318945)) (node (lf 981897982089117834) (lf 122605479100436) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104127639725) (lf 828743699323617300) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 1053944579064430763) (lf 94562295382060) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 133605361377491) (lf 14966997074) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 134152364916786) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155217544) (lf 1597504) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135802102669491) (lf 16912449588) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191345281055680184474) (lf 909835982755938374) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018041) (lf 936849882932019256) (lf 17249018041) (lf 17249018041))) (node (node (lf 85232590957988797898440714) (lf 1116978477548142616) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311925) (lf 105014769737770) (lf 68723839311925) (lf 68723839311925)) (node (lf 7449944167) (lf 6789068428839538032652) (lf 7449944167) (lf 7449944167)) (lf 2023663))) (node (node (node (lf 1220741) (lf 3277113) (lf 1220741) (lf 1220741)) (node (lf 125355869667460) (lf 9298113862040845713436) (lf 125355869667460) (lf 125355869667460)) (node (lf 5436383245) (lf 14966636582) (lf 5436383245) (lf 5436383245)) (node (lf 7449731119) (lf 8707773011286746021908) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049483) (lf 3482023) (lf 95118293049483) (lf 95118293049483)) (node (lf 129753983303820) (lf 1135001672419377196) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327672045637) (lf 1004411580500721714) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676557187076642734132) (lf 14764703804) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7748434236364146507923) (lf 79169132363792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 1116994970222854202) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766869) (lf 1062972121162809418) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846250171) (lf 8707800052675719594040) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 11677319192) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 9127583752) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 129751768203276) (lf 1908841) (lf 1908841)) (lf 17249018097))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531660455) (lf 11274715176) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131405666967751) (lf 1004411579963850794) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991999184976) (lf 114360350015526) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301723147) (lf 3391869) (lf 5301723147) (lf 5301723147)) (node (lf 32439150206995) (lf 1116988373153087534) (lf 32439150206995) (lf 32439150206995)) (node (lf 65426781003847) (lf 909832140437930040) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147479) (lf 134153707094086) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 774698305040252944) (lf 85771907383428) (lf 85771907383428)) (node (lf 136901614297257) (lf 16107044928) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827023) (lf 76974940848136) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 1098992666072973372) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 121506572181645) (lf 1116992771199516696) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 1044909887320743944) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 1062926485121630220) (lf 132506789388457) (lf 132506789388457)) (lf 3326217)))) (node (node (node (node (lf 548869) (lf 3359007) (lf 548869) (lf 548869)) (node (lf 1564833) (lf 774704901304713244) (lf 1564833) (lf 1564833)) (node (lf 1908945) (lf 990868890211549196) (lf 1908945) (lf 1908945)) (node (lf 15772246187) (lf 9932668948) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342585993) (lf 3342675) (lf 11342585993) (lf 11342585993)) (node (lf 90068884478223274941366282) (lf 116559507521576) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131955422773392) (lf 13289119814) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679219) (lf 129753781469226) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724190736521) (lf 954855485616750627) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325524332597) (lf 524340) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626072694811) (lf 111057050353732) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905775554793) (lf 134155988795496) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759285257) (lf 119856431841296) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026805) (lf 136353804124246) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852597349) (lf 129751499767816) (lf 7852597349) (lf 7852597349)) (node (lf 974943) (lf 8707854109065387671632) (lf 974943) (lf 974943)))) (node (node (node (lf 1089541) (lf 3391789) (lf 1089541) (lf 1089541)) (node (lf 2214797329) (lf 7822257242551085383708) (lf 2214797329) (lf 2214797329)) (node (lf 5436432453) (lf 1004411578487455764) (lf 5436432453) (lf 5436432453)) (node (lf 139104127590573) (lf 8117396136133673811988) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624369291) (lf 3342691) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 1135001672419278892) (lf 1417261) (lf 1417261)) (node (lf 8929206034056162730178) (lf 15570821224) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 66528306159669) (lf 111063023042616) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3422724115) (lf 14227767363) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 1080963973643763766) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 1004418178912763974) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 909828284765208632) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698127515) (lf 92363272028184) (lf 14698127515) (lf 14698127515)) (node (lf 33538661785629) (lf 12818571324) (lf 33538661785629) (lf 33538661785629)) (node (lf 7986798631) (lf 91268860657676) (lf 7986798631) (lf 7986798631)) (lf 1958079))) (node (node (node (lf 2617319431) (lf 3440955) (lf 2617319431) (lf 2617319431)) (node (lf 56628540203047) (lf 136349911810076) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315628101) (lf 122606687125542) (lf 7315628101) (lf 7315628101)) (node (lf 16175194319) (lf 9002956945263654748180) (lf 16175194319) (lf 16175194319))) (node (node (lf 95118293049477) (lf 3195253) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594852366) (lf 119858310889516) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14832804051) (lf 1004417078058942514) (lf 14832804051) (lf 14832804051)) (node (lf 139104933028069) (lf 13288128580) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 46731190542357) (lf 1134986279256260624) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524279136281) (lf 8855392020763685584954) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553297944788) (lf 1044949469739343952) (lf 138553297944788) (lf 138553297944788)) (node (lf 68727732084845) (lf 8707854095871248138296) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85835946946058649289785356) (lf 116553870114840) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11806492703664705601592) (lf 122604673794056) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282160193960349040680) (lf 828739301813977100) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3195139))) (node (node (node (lf 13745036271623) (lf 3260741) (lf 13745036271623) (lf 13745036271623)) (node (lf 1384489) (lf 7822239234749645635624) (lf 1384489) (lf 1384489)) (node (lf 131405532717199) (lf 1044940128319766570) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323209296) (lf 129753513033766) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731956871) (lf 3539325) (lf 9731956871) (lf 9731956871)) (node (lf 102816619585683) (lf 138550143057966) (lf 102816619585683) (lf 102816619585683)) (node (lf 14430134471) (lf 1004423675531460664) (lf 14430134471) (lf 14430134471)) (node (lf 16712130791) (lf 127556905664586) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 954842291477315600) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475176) (lf 116562057658446) (lf 136351858475176) (lf 136351858475176)) (node (lf 843843) (lf 7748299118475156291592) (lf 843843) (lf 843843)) (node (lf 141304224719069) (lf 1062960569982206020) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489084556) (lf 131948912050200) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027736546106338197510) (lf 666609717040283660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803241) (lf 1062926485121695756) (lf 136905372803241) (lf 136905372803241)) (lf 3490065)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 9150359765465805717532) (lf 1564827) (lf 1564827)) (node (lf 127557309087880) (lf 1062972117002059788) (lf 127557309087880) (lf 127557309087880)) (node (lf 8389501035) (lf 115458653700116) (lf 8389501035) (lf 8389501035))) (node (node (lf 5033271307) (lf 3490135) (lf 5033271307) (lf 5033271307)) (node (lf 129204361732267) (lf 9298122875837170237480) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020456222141603906) (lf 13556768842) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7718199347) (lf 101167015591986) (lf 7718199347) (lf 7718199347))) (node (node (lf 114908697043081) (lf 13087653934) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 13825065012) (lf 1499191) (lf 1499191)) (node (lf 138003542139091) (lf 122609640030276) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130745) (lf 9002839868166017318962) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330428900450345598984) (lf 9298239956233342550032) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064504365) (lf 138553095848026) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852564549) (lf 891787497708158984) (lf 7852564549) (lf 7852564549)) (node (lf 2105591) (lf 9003074085033454960744) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409392645) (lf 3195187) (lf 1409392645) (lf 1409392645)) (node (lf 10805805200) (lf 954848888547180572) (lf 10805805200) (lf 10805805200)) (node (lf 6241738821) (lf 945837291984273428) (lf 6241738821) (lf 6241738821)) (node (lf 1135039063399415980) (lf 909808493555908628) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1140957195) (lf 3309929) (lf 1140957195) (lf 1140957195)) (node (lf 59927477723149) (lf 837764092986343468) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056095482002) (lf 15838576735) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528305913909) (lf 127555697705016) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10403094675) (lf 14631329882) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 9150539923744552026166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369947) (lf 1062958370959122502) (lf 8389369947) (lf 8389369947)) (node (lf 8255135803) (lf 1044936275599589432) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111115) (lf 1134999473395925016) (lf 14698111115) (lf 14698111115)) (node (lf 95509714816837451367415836) (lf 129755190755423) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15638257863) (lf 9395732492) (lf 15638257863) (lf 15638257863)) (lf 8658067577))) (node (node (node (lf 4765048839) (lf 3244349) (lf 4765048839) (lf 4765048839)) (node (lf 96218610196615) (lf 774711499179786280) (lf 96218610196615) (lf 96218610196615)) (node (lf 12249124504285399777292) (lf 1004423674323501094) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16040911055) (lf 9003056024455457079316) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907479523466) (lf 3375481) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131403384938639) (lf 837765192095268910) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785941) (lf 1062947375842844722) (lf 121510330785941) (lf 121510330785941)) (node (lf 9298276040563618513108) (lf 14764703812) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 83417800140907063963435012) (lf 7822122127965194256400) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638497305) (lf 136351925076026) (lf 31339638497305) (lf 31339638497305)) (node (lf 1135028616763703452) (lf 1062964968028889170) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329366077) (lf 120952453627964) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663780156267462668) (lf 131948911951896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 891787499385962504) (lf 565315) (lf 565315)) (node (lf 136905372803303) (lf 8117396131735627300876) (lf 136905372803303) (lf 136905372803303)) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999369) (lf 7822257249148155150376) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297806) (lf 12819251250) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419347177) (lf 945847186716393510) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706443) (lf 3441023) (lf 13892706443) (lf 13892706443)) (node (lf 102266796662930) (lf 963870381587218484) (lf 102266796662930) (lf 102266796662930)) (node (lf 14430036119) (lf 1099000916973879352) (lf 14430036119) (lf 14430036119)) (node (lf 16577880247) (lf 120960238452816) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838921751) (lf 7822257235954015617040) (lf 5838921751) (lf 5838921751)) (node (lf 33539064422427) (lf 136353267253326) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925349) (lf 747672308961034248) (lf 1925349) (lf 1925349)) (node (lf 1153060609606975724) (lf 1044950569250865220) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 270359) (lf 14227767320) (lf 270359) (lf 270359)) (node (lf 13893165191) (lf 9396019212) (lf 13893165191) (lf 13893165191)) (node (lf 1925227) (lf 8117504218126684389388) (lf 1925227) (lf 1925227)) (lf 3277077)))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 1597573) (lf 1597573)) (node (lf 1826967) (lf 95667980976156) (lf 1826967) (lf 1826967)) (node (lf 99740291233317385788735498) (lf 9932890132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389500973) (lf 134150351650836) (lf 8389500973) (lf 8389500973))) (node (node (lf 5033517067) (lf 3440987) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 138549740404776) (lf 102816082649227) (lf 102816082649227)) (node (lf 102158438020456222074355730) (lf 13959422032) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662515) (lf 115460666966066) (lf 16443662515) (lf 16443662515))) (node (node (lf 7674566190327676371080) (lf 13087719478) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93696104730989123407855638) (lf 14362001460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 127550328922180) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712114409) (lf 8117504239017405317170) (lf 16712114409) (lf 16712114409))) (node (node (lf 3959660571) (lf 85765396856856) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 122604673818632) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443613413) (lf 9002956938666584981512) (lf 16443613413) (lf 16443613413)) (lf 2056439))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 11611218053) (lf 1134992876326354972) (lf 11611218053) (lf 11611218053)) (node (lf 6241738765) (lf 1062972117538930708) (lf 6241738765) (lf 6241738765)) (node (lf 7584211051) (lf 1062930883168206868) (lf 7584211051) (lf 7584211051))) (node (node (lf 3020038157) (lf 3285391) (lf 3020038157) (lf 3020038157)) (node (lf 11611234445) (lf 9297996777246626889772) (lf 11611234445) (lf 11611234445)) (node (lf 51132995624981) (lf 16376389748) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389300) (lf 13288128572) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161207443) (lf 16913031292) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 138550679928886) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241820701) (lf 990902975072010314) (lf 6241820701) (lf 6241820701)) (node (lf 16980598971) (lf 8117477220718175928376) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537051025429) (lf 11543085080) (lf 33537051025429) (lf 33537051025429)) (node (lf 516155) (lf 666607518017028104) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 114358605185036) (lf 16577781959) (lf 16577781959)) (lf 8658034753))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 127004935774343) (lf 9150368779262130241576) (lf 127004935774343) (lf 127004935774343)) (node (lf 100949364644900102929432590) (lf 12819185706) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 11140562982) (lf 1974385) (lf 1974385))) (node (node (lf 1140973579) (lf 3539321) (lf 1140973579) (lf 1140973579)) (node (lf 1071961176664227982) (lf 7822257252446690033710) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416725) (lf 122607895019576) (lf 16443416725) (lf 16443416725)) (node (lf 1135041812513980628) (lf 114362497499206) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 83418980840616371454885892) (lf 6346436645261274316816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023577) (lf 1117009263874179136) (lf 66524816023577) (lf 66524816023577)) (node (lf 778327) (lf 1062970465587028060) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419772) (lf 990902974870536252) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230797) (lf 100059853537304) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630403) (lf 945830694914506760) (lf 1630403) (lf 1630403)) (node (lf 136904835915945) (lf 76970377838604) (lf 136904835915945) (lf 136904835915945)) (lf 3178761))) (node (node (node (lf 9740061028098951421958) (lf 3260747) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 15637749927) (lf 11274813480) (lf 15637749927) (lf 15637749927)) (node (lf 7583965263) (lf 14966784056) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731837160) (lf 11408998442) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7600842263877932630150) (lf 13087408144) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376620322962) (lf 1135007169977434164) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 2040023) (lf 111057050353724) (lf 2040023) (lf 2040023)) (node (lf 9150697582724241866934) (lf 120960372670546) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 1080943082922835984) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 119860995244116) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 9127297032) (lf 1990887) (lf 1990887)) (node (lf 1153060609204256988) (lf 1062977062656868420) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 221199) (lf 14362001432) (lf 221199) (lf 221199)) (node (lf 127008023109831) (lf 1004403881369075724) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 91269397528596) (lf 16040960235) (lf 16040960235)) (lf 3424537))))) (node (node (node (node (node (lf 90117) (lf 3440925) (lf 90117) (lf 90117)) (node (lf 1319067) (lf 756690502795198492) (lf 1319067) (lf 1319067)) (node (lf 1908935) (lf 1004413776973873164) (lf 1908935) (lf 1908935)) (node (lf 16040943787) (lf 97866467393556) (lf 16040943787) (lf 16040943787))) (node (node (lf 92918464454789) (lf 3162451) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 9150512894450206359592) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14027448465) (lf 1564740) (lf 14027448465) (lf 14027448465)) (node (lf 1990771) (lf 115460130095146) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661512728588) (lf 963877533110681628) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299827) (lf 1135009369000722484) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626206978131) (lf 134155384815676) (lf 67626206978131) (lf 67626206978131)) (node (lf 13872496543863466164280) (lf 129757136912476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31337759301641) (lf 9298113855443775946768) (lf 31337759301641) (lf 31337759301641)) (node (lf 1126004372998078618) (lf 9298239993616737894484) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1089999768121016514) (lf 115457848393736) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1007727) (lf 8707854105766852788298) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597579) (lf 3244331) (lf 1597579) (lf 1597579)) (node (lf 2214830105) (lf 1080949679992504348) (lf 2214830105) (lf 2214830105)) (node (lf 1053955576127045770) (lf 81370236354580) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091621) (lf 828743699860488212) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 1053937981860438154) (lf 954857684640104492) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 120410953375891) (lf 14765514844) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 12348522552) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 13825064995) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 1135039055815114804) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675162) (lf 1004413780866187334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712016057) (lf 990893079265771576) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537361555) (lf 774711497837576216) (lf 10537361555) (lf 10537361555)) (node (lf 35738221912093) (lf 1826879) (lf 35738221912093) (lf 35738221912093)) (node (lf 7986815079) (lf 666609714691473420) (lf 7986815079) (lf 7986815079)) (lf 2023647))) (node (node (node (lf 1105927) (lf 3326265) (lf 1105927) (lf 1105927)) (node (lf 15302197380) (lf 117658213859356) (lf 15302197380) (lf 15302197380)) (node (lf 7315628113) (lf 1004400584578973734) (lf 7315628113) (lf 7315628113)) (node (lf 110620845065368920025317422) (lf 9002947938064399990804) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321394720901) (lf 3506545) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 113261241024556) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 909824987639660594) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028083) (lf 15570108476) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 954842291477086224) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 1135009369000771642) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733455517) (lf 1099000918181838922) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846119099) (lf 9002947957855609290808) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 100059182432280) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564847) (lf 14966390792) (lf 1564847) (lf 1564847)) (node (lf 66527500754985) (lf 134149814779916) (lf 66527500754985) (lf 66527500754985)) (lf 141304157634800))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 1035923583082487942) (lf 1134999473396023336) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131405666967695) (lf 909832139498405930) (lf 131405666967695) (lf 131405666967695)) (node (lf 13577380161132323242088) (lf 115459861659686) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723143) (lf 3416479) (lf 5301723143) (lf 5301723143)) (node (lf 92484965266054652776169490) (lf 113261375242286) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 47834326425623) (lf 936853738202202168) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147447) (lf 114362765934666) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848892909928580) (lf 94567664025616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416630952) (lf 16643981376) (lf 12416630952) (lf 12416630952)) (node (lf 843877) (lf 81372987424776) (lf 843877) (lf 843877)) (node (lf 139105067245789) (lf 1062970465587003452) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 720662262378037388) (lf 12482723864) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687948871) (lf 1062924286098661384) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712016101) (lf 909804095509397516) (lf 16712016101) (lf 16712016101)) (lf 3375377)))) (node (node (node (node (lf 155655) (lf 3408159) (lf 155655) (lf 155655)) (node (lf 1826977) (lf 774704902110019612) (lf 1826977) (lf 1826977)) (node (lf 1712265) (lf 1004423672578670604) (lf 1712265) (lf 1712265)) (node (lf 9224444023324234301610) (lf 108861583835156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 756683911430455428) (lf 3359063) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532266470469812234) (lf 9150539916047970631720) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 13288333382) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 134151828045866) (lf 7986896947) (lf 7986896947))) (node (node (lf 114908697059469) (lf 11274616867) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864341) (lf 131948912050228) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 114355585286212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130805) (lf 134156257230956) (lf 16712130805) (lf 16712130805))) (node (node (lf 84626873552489231146975240) (lf 131951059927056) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222026797) (lf 138552827412566) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258181) (lf 134149546344456) (lf 7047258181) (lf 7047258181)) (node (lf 909407) (lf 9003002014245277368400) (lf 909407) (lf 909407)))) (node (node (node (lf 872488965) (lf 3457325) (lf 872488965) (lf 872488965)) (node (lf 4362346521) (lf 102265050841116) (lf 4362346521) (lf 4362346521)) (node (lf 6241787979) (lf 909808494965243924) (lf 6241787979) (lf 6241787979)) (node (lf 1135039063399416036) (lf 9002839851673342902292) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624500363) (lf 3178857) (lf 13624500363) (lf 13624500363)) (node (lf 33538124898317) (lf 6863008545114027376684) (lf 33538124898317) (lf 33538124898317)) (node (lf 8043744303020015894674) (lf 15570108511) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727329415221) (lf 114361557975096) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5570207763) (lf 14228676692) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1116992771199598646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 990900776048754758) (lf 6241869909) (lf 6241869909)) (node (lf 8389615707) (lf 936849882932084792) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 954855485616750616) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810925) (lf 12818571332) (lf 68723570810925) (lf 68723570810925)) (node (lf 6912794663) (lf 93467883945996) (lf 6912794663) (lf 6912794663)) (lf 1827007))) (node (node (node (lf 4764803079) (lf 3506491) (lf 4764803079) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 138548935098396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241689613) (lf 1004411579695415334) (lf 6241689613) (lf 6241689613)) (node (lf 16175194287) (lf 8560280123490093989908) (lf 16175194287) (lf 16175194287))) (node (node (lf 6346382602072256233604) (lf 3277173) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96218744414351) (lf 131952938975276) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416787) (lf 1004418177570586674) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028053) (lf 13556596804) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29138736029701) (lf 6198808649475800924176) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737953542185) (lf 9298113878533520130106) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510666338460) (lf 1099000918584492112) (lf 121510666338460) (lf 121510666338460)) (node (lf 68727732084797) (lf 8707908139066776682552) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127537679366701088780) (lf 117653515960344) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 105012487815176) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196222757368004648) (lf 7453313345080875483148) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3219847))) (node (node (node (lf 22541666164743) (lf 3293509) (lf 22541666164743) (lf 22541666164743)) (node (lf 31338833174537) (lf 100066832859176) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532684431) (lf 1062942977796333610) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132188991568) (lf 134151559610406) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11745239183) (lf 3359103) (lf 11745239183) (lf 11745239183)) (node (lf 133603213631667) (lf 837769590141796404) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577650899) (lf 1044940129259290680) (lf 16577650899) (lf 16577650899)) (node (lf 16712130775) (lf 129755928952906) (lf 16712130775) (lf 16712130775))) (node (node (lf 116558702747780) (lf 9664102416) (lf 116558702747780) (lf 116558702747780)) (node (lf 16644513960) (lf 117661569302606) (lf 16644513960) (lf 16644513960)) (node (lf 843811) (lf 8117233999950018412552) (lf 843811) (lf 843811)) (node (lf 141304224653533) (lf 990906273405468740) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990878240020267148) (lf 136347495432216) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504384708614) (lf 1004384090159480844) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175145129) (lf 7674755338759085572108) (lf 16175145129) (lf 16175145129)) (lf 3522833)))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 1106053) (lf 1106053)) (node (lf 1826971) (lf 9297933718055750565916) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 1099000914021089292) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 120956211920916) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885804043) (lf 3539287) (lf 2885804043) (lf 2885804043)) (node (lf 102815948431499) (lf 119858042454056) (lf 102815948431499) (lf 102815948431499)) (node (lf 102157552558725185994768402) (lf 14966931530) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577896691) (lf 11945869362) (lf 16577896691) (lf 16577896691))) (node (node (lf 114909770817677) (lf 1597492) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339772796967) (lf 14227767348) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439131) (lf 120952655151172) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283625) (lf 936846584397135922) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428900450345582600) (lf 9298275985030361579536) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064504349) (lf 136355548954736) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906709733) (lf 945830694041976840) (lf 15906709733) (lf 15906709733)) (lf 2105583))) (node (node (node (lf 4630618117) (lf 3227955) (lf 4630618117) (lf 4630618117)) (node (lf 319523) (lf 10469507100) (lf 319523) (lf 319523)) (node (lf 7315480645) (lf 1004418175557320724) (lf 7315480645) (lf 7315480645)) (node (lf 1135037413930598572) (lf 945837291111743508) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1946263563) (lf 3342697) (lf 1946263563) (lf 1946263563)) (node (lf 1351139265865949226) (lf 7822257251347178405932) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 1744981) (lf 15839518828) (lf 1744981) (lf 1744981)) (node (lf 68727329300533) (lf 129754720993336) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12013707411) (lf 1135026965952036954) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 117659958689846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241869853) (lf 1062972120894373958) (lf 6241869853) (lf 6241869853)) (node (lf 16980599027) (lf 1062950674377506872) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698373275) (lf 94561490010136) (lf 14698373275) (lf 14698373275)) (node (lf 95509714830349899516968988) (lf 860264503768612872) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15638257831) (lf 9395798028) (lf 15638257831) (lf 15638257831)) (lf 8658067569))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 127005338443943) (lf 94569274638376) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 1044957720237375526) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 93469628776486) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907278172292) (lf 3424633) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 95661807009838) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 1062972119552196658) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982863588) (lf 15570108484) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 83418980732527781374738436) (lf 85771570872336) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524279119897) (lf 138550948364346) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553297895580) (lf 1062972121699680338) (lf 138553297895580) (lf 138553297895580)) (node (lf 68727329235005) (lf 129749620391996) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736230924) (lf 136347495333912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 1004411577682149384) (lf 581699) (lf 581699)) (node (lf 16175145191) (lf 8560117989505461846028) (lf 16175145191) (lf 16175145191)) (lf 3293443))) (node (node (node (lf 9739988966106397196292) (lf 3260743) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1333096278779019272) (lf 102265856147496) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 8781650092566125265038) (lf 11946156082) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057856721) (lf 1098969576328691750) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11745222791) (lf 3473791) (lf 11745222791) (lf 11745222791)) (node (lf 133053390700723) (lf 12214255668) (lf 133053390700723) (lf 133053390700723)) (node (lf 135804116164807) (lf 6375899196) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 127557308317776) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 102264245534736) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 138552290541646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990885) (lf 93467615510536) (lf 1990885) (lf 1990885)) (node (lf 1153060609606975708) (lf 1098993765584617540) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 270351) (lf 1080980466318344216) (lf 270351) (lf 270351)) (node (lf 15503909063) (lf 14966423564) (lf 15503909063) (lf 15503909063)) (node (lf 7449976939) (lf 8707800028486463782924) (lf 7449976939) (lf 7449976939)) (lf 3293461)))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 1138823) (lf 1138823)) (node (lf 1564815) (lf 819740897712701468) (lf 1564815) (lf 1564815)) (node (lf 129207314800843) (lf 14966489108) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630956) (lf 6789203541226405904404) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 9597722763) (lf 3539291) (lf 9597722763) (lf 9597722763)) (node (lf 129204361715851) (lf 9150666016837537234984) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410953392339) (lf 14966980688) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 120958225186866) (lf 16577880275) (lf 16577880275))) (node (node (lf 936828446616682632) (lf 13087752250) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407757334) (lf 14630469684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 129749620613188) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641238713) (lf 9002947954557074407474) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107144219) (lf 85766202163224) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 105012756471820) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941733) (lf 8707854069482969071624) (lf 1941733) (lf 1941733)) (lf 2056431))) (node (node (node (lf 1122437) (lf 3424567) (lf 1122437) (lf 1122437)) (node (lf 15369347241) (lf 113260167282716) (lf 15369347241) (lf 15369347241)) (node (lf 7315480589) (lf 1099000914557960212) (lf 7315480589) (lf 7315480589)) (node (lf 7584211047) (lf 1098959680724041748) (lf 7584211047) (lf 7584211047))) (node (node (lf 3020136461) (lf 3375473) (lf 3020136461) (lf 3020136461)) (node (lf 15906218155) (lf 954857684640202796) (lf 15906218155) (lf 15906218155)) (node (lf 64327135158341) (lf 122607492366386) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676557187077582258228) (lf 13556596796) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12013756563) (lf 702640708586242064) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813337) (lf 954865381221597242) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725718556701) (lf 1044946171204460618) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846315739) (lf 8707773031077955321912) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237069845) (lf 1135001672419213336) (lf 51129237069845) (lf 51129237069845)) (node (lf 516151) (lf 1004384089891045384) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 115458116829196) (lf 16577781927) (lf 16577781927)) (lf 8657969217))) (node (node (node (lf 11208351879) (lf 3473729) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 819747494782468136) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912858300615) (lf 105014769451050) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129856946281) (lf 11140628518) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140973575) (lf 3187075) (lf 1140973575) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 102266258800686) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206549) (lf 101161445654584) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982748884) (lf 115462009143366) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 83418980840616371656237060) (lf 92368640737296) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279021593) (lf 1135023662652096576) (lf 66524279021593) (lf 66524279021593)) (node (lf 778319) (lf 1062977068226936936) (lf 778319) (lf 778319)) (node (lf 114852675792889672658288700) (lf 1062960569982206012) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 954863182198259736) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663171) (lf 1004418174752014344) (lf 1663171) (lf 1663171)) (node (lf 15638257833) (lf 909804095509331980) (lf 15638257833) (lf 15638257833)) (lf 3211529))) (node (node (node (lf 9740061028098951421956) (lf 3490125) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 101716168335497) (lf 1116985074618204200) (lf 101716168335497) (lf 101716168335497)) (node (lf 5436465169) (lf 516156) (lf 5436465169) (lf 5436465169)) (node (lf 1085498367919587536) (lf 11409063978) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1187857) (lf 117660831105048) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 102258876825652) (lf 33538930286643) (lf 33538930286643)) (node (lf 2040021) (lf 122609103093820) (lf 2040021) (lf 2040021)) (node (lf 2039929) (lf 127557442535506) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 1116971880478670864) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 9150566961834990714964) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 9127362568) (lf 1892547) (lf 1892547)) (node (lf 1056887) (lf 1099005860212703300) (lf 1056887) (lf 1056887))) (node (node (lf 778267) (lf 14630469656) (lf 778267) (lf 778267)) (node (lf 8486466157489704943750) (lf 105012756250636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 747678906567671828) (lf 16846266603) (lf 16846266603)) (lf 3473689))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 155653) (lf 155653)) (node (lf 1319063) (lf 6715371533333206204444) (lf 1319063) (lf 1319063)) (node (lf 1630345) (lf 945832893937762316) (lf 1630345) (lf 1630345)) (node (lf 16846250187) (lf 101165002326036) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731907717) (lf 3195219) (lf 9731907717) (lf 9731907717)) (node (lf 1400875) (lf 9298086847040151207976) (lf 1400875) (lf 1400875)) (node (lf 132505178595473) (lf 778308) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986913395) (lf 120957688315946) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035389081661512728584) (lf 10469269532) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64324987412501) (lf 116553870213172) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278171) (lf 108858027065412) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872528070710259417144) (lf 134155183489116) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 18143619751945) (lf 117657408552976) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004372998013082) (lf 119861129461846) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876069) (lf 120955406614536) (lf 1876069) (lf 1876069)) (node (lf 1007711) (lf 8707908148962381332554) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 2214830097) (lf 1134992876326256668) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173196812426) (lf 122605479165972) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507057823917) (lf 7674674278363839266836) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578930204810) (lf 11543150636) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 133605092909203) (lf 14764728412) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 12348588088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 13826023502) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 954863182198341686) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029609626) (lf 1004417079401119814) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 1062950674377441336) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361547) (lf 92362466721816) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311917) (lf 1564767) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047274567) (lf 7305577262904345001996) (lf 7047274567) (lf 7047274567)) (lf 2023615))) (node (node (node (lf 1006706695) (lf 3359035) (lf 1006706695) (lf 1006706695)) (node (lf 15302230148) (lf 119857237147676) (lf 15302230148) (lf 15302230148)) (node (lf 6241787917) (lf 1004403883113906214) (lf 6241787917) (lf 6241787917)) (node (lf 16175194347) (lf 8117513229723985657876) (lf 16175194347) (lf 16175194347))) (node (node (lf 95117487743109) (lf 3539313) (lf 95117487743109) (lf 95117487743109)) (node (lf 61026049810471) (lf 116559775957036) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045589) (lf 1004413779524010034) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641320661) (lf 15838576700) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 29138736029715) (lf 9663873040) (lf 29138736029715) (lf 29138736029715)) (node (lf 31339772715033) (lf 113262180548666) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053766813) (lf 1004418179583852624) (lf 139103053766813) (lf 139103053766813)) (node (lf 9298289549712696230074) (lf 9002956965054864048184) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 102258474123288) (lf 51131384569877) (lf 51131384569877)) (node (lf 70922862567481) (lf 1004403881100640264) (lf 70922862567481) (lf 70922862567481)) (node (lf 66528037642281) (lf 6789203536828359393292) (lf 66528037642281) (lf 66528037642281)) (lf 3162371))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981128999046) (lf 6863008542915004121128) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 131405532717255) (lf 909820589593149482) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577312605488510992464) (lf 120957419880486) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5301985295) (lf 3441021) (lf 5301985295) (lf 5301985295)) (node (lf 92487031301390908245950482) (lf 116559910174766) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 1004417078461595704) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986667575) (lf 115462277578826) (lf 7986667575) (lf 7986667575))) (node (node (lf 116558702747794) (lf 837748699420852240) (lf 116558702747794) (lf 116558702747794)) (node (lf 16644513974) (lf 16912449600) (lf 16644513974) (lf 16644513974)) (node (lf 942181) (lf 666607515668217864) (lf 942181) (lf 942181)) (node (lf 139105067180253) (lf 936859778536783940) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117288054694580748428) (lf 116553870213144) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736550504854511682) (lf 1062972116733624328) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835899561) (lf 936825693676273676) (lf 136904835899561) (lf 136904835899561)) (lf 3408145)))) (node (node (node (node (lf 155659) (lf 3440927) (lf 155659) (lf 155659)) (node (lf 1269911) (lf 7822194192156302082076) (lf 1269911) (lf 1269911)) (node (lf 15638077577) (lf 1044912086343999500) (lf 15638077577) (lf 15638077577)) (node (lf 1941613) (lf 111060607123476) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3408215) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 9298113868637915480104) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033618231379) (lf 14966898758) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255332435) (lf 990885382684442666) (lf 8255332435) (lf 8255332435))) (node (node (lf 114908697059465) (lf 11274838056) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325524299797) (lf 136347495432244) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 122609505796164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554745) (lf 828760191998033970) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330428900450345598996) (lf 136349106503696) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026781) (lf 131956025983066) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 828737102253850632) (lf 7852630117) (lf 7852630117)) (node (lf 115457138689183988937637950) (lf 9003002015344788996178) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 1409359877) (lf 1409359877)) (node (lf 4362346513) (lf 8855274910680699322396) (lf 4362346513) (lf 4362346513)) (node (lf 7315529803) (lf 1004417076045676564) (lf 7315529803) (lf 7315529803)) (node (lf 9298240007368016167084) (lf 936830091722719252) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723179) (lf 7896026213243641315372) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929188018558074372242) (lf 15571083368) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727597867093) (lf 115461069619256) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570453523) (lf 981902379597906006) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 113261912113206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 1004423676470984774) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615675) (lf 945857082321043512) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 11274616856) (lf 14698111123) (lf 14698111123)) (node (lf 68723570810909) (lf 122608834625599) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040927463) (lf 97865930522636) (lf 16040927463) (lf 16040927463)) (lf 9445859000902036996286))) (node (node (node (lf 2617368583) (lf 3522875) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 774711498374479912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315431437) (lf 1004413778718703654) (lf 7315431437) (lf 7315431437)) (node (lf 16040943823) (lf 8707854076080038838292) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 3309941) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384971431) (lf 136350985551916) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916693) (lf 990889780932476978) (lf 14295916693) (lf 14295916693)) (node (lf 136905641205973) (lf 13959299140) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46732801155093) (lf 702640710196887568) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953542169) (lf 117660227125306) (lf 35737953542169) (lf 35737953542169)) (node (lf 1135028616763703452) (lf 1004423677276291154) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889558125) (lf 111055641018428) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736280084) (lf 119852807651352) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 74773166587912) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044840) (lf 7674674273965792755724) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3227907))) (node (node (node (lf 22541129293829) (lf 3342661) (lf 22541129293829) (lf 22541129293829)) (node (lf 57728185999399) (lf 9150404808059149271080) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092566125297862) (lf 1062972119015325738) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107241) (lf 8117396146029278461990) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892722831) (lf 3383707) (lf 13892722831) (lf 13892722831)) (node (lf 133602945163411) (lf 100059853537332) (lf 133602945163411) (lf 133602945163411)) (node (lf 14430134423) (lf 1062954527768805432) (lf 14430134423) (lf 14430134423)) (node (lf 16712130743) (lf 134153975529546) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 1134986279256490000) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 119860592590926) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 9002677715489687502856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527069) (lf 1062963868517138500) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489035404) (lf 138546787123224) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14430101703) (lf 1004393985764278284) (lf 14430101703) (lf 14430101703)) (node (lf 16712016041) (lf 8117477196528920117260) (lf 16712016041) (lf 16712016041)) (lf 3178773)))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 1138821) (lf 1138821)) (node (lf 1237135) (lf 783712100559470620) (lf 1237135) (lf 1237135)) (node (lf 6107553867) (lf 1004393986301149204) (lf 6107553867) (lf 6107553867)) (node (lf 68727060930605) (lf 127553281785876) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033287691) (lf 3359067) (lf 5033287691) (lf 5033287691)) (node (lf 129205167038635) (lf 131952670539816) (lf 129205167038635) (lf 129205167038635)) (node (lf 102158438002440724053245970) (lf 13959299135) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846332147) (lf 11945934898) (lf 16846332147) (lf 16846332147))) (node (node (lf 114909770817673) (lf 138546787147828) (lf 114909770817673) (lf 114909770817673)) (node (lf 65424633258023) (lf 1080980466318344244) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 122610311200836) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018101) (lf 1098976173398392882) (lf 17249018101) (lf 17249018101))) (node (node (lf 1269787) (lf 774704900767711256) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 138554572243056) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443580645) (lf 1098953083654275080) (lf 16443580645) (lf 16443580645)) (lf 2105567))) (node (node (node (lf 4630683653) (lf 3326259) (lf 4630683653) (lf 4630683653)) (node (lf 352291) (lf 1080949679992602652) (lf 352291) (lf 352291)) (node (lf 5033730061) (lf 990873288258060308) (lf 5033730061) (lf 5033730061)) (node (lf 1135039063399366828) (lf 990873288056537108) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 24740957921293) (lf 3244397) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532865973856059404) (lf 102266124582956) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132995625029) (lf 16376127604) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329169461) (lf 134152767569976) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 16107724912) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 119858981978166) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 1099000917913403462) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 1098979471933341752) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 94562295316504) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 630578720997998600) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 108861046964236) (lf 16040911047) (lf 16040911047)) (lf 8658067521))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 100616656707719) (lf 9297933724652820332584) (lf 100616656707719) (lf 100616656707719)) (node (lf 43435743043599) (lf 1062972118746890278) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 97867675353126) (lf 16040714415) (lf 16040714415))) (node (node (lf 774704907479523460) (lf 3449251) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1071961176664260774) (lf 11677368366) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443482325) (lf 1099000916571226162) (lf 16443482325) (lf 16443482325)) (node (lf 1135043461982863572) (lf 15838576708) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 83418980840616371656237074) (lf 8855139796094808195088) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953443865) (lf 13825065024) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826911) (lf 1099000918718709842) (lf 1826911) (lf 1826911)) (node (lf 68726792364093) (lf 909835981346619452) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 86322065875085) (lf 138546787024920) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 1004413776705437704) (lf 614467) (lf 614467)) (node (lf 132506789404841) (lf 8707691942095406694412) (lf 132506789404841) (lf 132506789404841)) (lf 3326211))) (node (node (node (lf 9740061023700435124228) (lf 3293511) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12416524455) (lf 9297996775047603634216) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092016033906830) (lf 14966734898) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347153) (lf 9002956955159259398182) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13892706439) (lf 3506559) (lf 13892706439) (lf 13892706439)) (node (lf 133053122240658) (lf 1080963973643681844) (lf 133053122240658) (lf 133053122240658)) (node (lf 9076798001593970114710) (lf 14965833788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 129756331606096) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 954842291477413904) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 117661971955796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 97865662087176) (lf 1876163) (lf 1876163)) (node (lf 1153060609606910172) (lf 1062970465587003460) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 778273) (lf 1117009263874179096) (lf 778273) (lf 778273)) (node (lf 14430036103) (lf 1004400582834143244) (lf 14430036103) (lf 14430036103)) (node (lf 7315742763) (lf 8707854071681992327180) (lf 7315742763) (lf 7315742763)) (lf 3326229)))) (node (node (node (node (lf 1204359) (lf 3424553) (lf 1204359) (lf 1204359)) (node (lf 1826959) (lf 85766202359836) (lf 1826959) (lf 1826959)) (node (lf 120410416439435) (lf 828743701672427540) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104396091627) (lf 801722101559345172) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 3178845) (lf 10403029131) (lf 10403029131)) (node (lf 129205167022219) (lf 9298275998224501112872) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605361361107) (lf 14094426194) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 127555295051826) (lf 16577880243) (lf 16577880243))) (node (node (lf 936836693155233932) (lf 524323) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101717107957927) (lf 16107044916) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407790235) (lf 129757338239044) (lf 138003407790235) (lf 138003407790235)) (node (lf 16712114361) (lf 101159633649720) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107127819) (lf 10469212184) (lf 6107127819) (lf 6107127819)) (node (lf 35738221977645) (lf 105013293342740) (lf 35738221977645) (lf 35738221977645)) (node (lf 2007269) (lf 6124985642184786214924) (lf 2007269) (lf 2007269)) (lf 2056415))) (node (node (node (lf 10000375941) (lf 3506487) (lf 10000375941) (lf 10000375941)) (node (lf 11544100996) (lf 116558702215196) (lf 11544100996) (lf 11544100996)) (node (lf 6241787973) (lf 1004396186532397094) (lf 6241787973) (lf 6241787973)) (node (lf 7584211023) (lf 8117459186528457113620) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720907) (lf 3408241) (lf 86321394720907) (lf 86321394720907)) (node (lf 130303739125901) (lf 11543248940) (lf 130303739125901) (lf 130303739125901)) (node (lf 46734814781461) (lf 97862910771250) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434528969722038816768052) (lf 13959299132) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161240211) (lf 756683904919994384) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 12482773050) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369885) (lf 1062960575552520266) (lf 8389369885) (lf 8389369885)) (node (lf 16846315707) (lf 7748569360841078079544) (lf 16846315707) (lf 16846315707))) (node (node (lf 33537319477269) (lf 95661001654296) (lf 33537319477269) (lf 33537319477269)) (node (lf 516143) (lf 1004393985495842824) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 120955675049996) (lf 15503777959) (lf 15503777959)) (lf 17249050873))) (node (node (node (lf 13355835527) (lf 3506497) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 92363272126504) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405666967755) (lf 122606955495466) (lf 131405666967755) (lf 131405666967755)) (node (lf 70926084186217) (lf 108862791794726) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154255887) (lf 3219847) (lf 3154255887) (lf 3154255887)) (node (lf 1466419) (lf 954858784151830574) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 122607895085112) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 120959567364166) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 9150341744470226436112) (lf 117108525670547) (lf 117108525670547)) (node (lf 94298575369917379513745432) (lf 14362001472) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1827035) (lf 1062977062656868447) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672121417788) (lf 990906273405468732) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682645) (lf 12214255640) (lf 121506840682645) (lf 121506840682645)) (node (lf 1728707) (lf 990866691188293640) (lf 1728707) (lf 1728707)) (node (lf 136905372803301) (lf 945832893065166860) (lf 136905372803301) (lf 136905372803301)) (lf 3260681))) (node (node (node (lf 92918464454791) (lf 3359055) (lf 92918464454791) (lf 92918464454791)) (node (lf 12416524425) (lf 1134999473396121640) (lf 12416524425) (lf 12416524425)) (node (lf 62127843434513) (lf 1564732) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731837136) (lf 108863060230186) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 44531361898505) (lf 1597464) (lf 44531361898505) (lf 44531361898505)) (node (lf 31339638579221) (lf 954865381221548084) (lf 31339638579221) (lf 31339638579221)) (node (lf 16644751572) (lf 120952655151164) (lf 16644751572) (lf 16644751572)) (node (lf 70926621122665) (lf 129756465823826) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 963870385950048390) (lf 1134986279256588304) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109979) (lf 131955623329876) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 108860778528776) (lf 1990891) (lf 1990891)) (node (lf 1056879) (lf 1099008059235991620) (lf 1056879) (lf 1056879))) (node (node (lf 188431) (lf 16107044888) (lf 188431) (lf 188431)) (node (lf 1712327) (lf 76972189843468) (lf 1712327) (lf 1712327)) (node (lf 15906726091) (lf 7748380189865518874644) (lf 15906726091) (lf 15906726091)) (lf 3490073))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 286725) (lf 286725)) (node (lf 1319055) (lf 92369446043676) (lf 1319055) (lf 1319055)) (node (lf 15637995657) (lf 1004418175020449804) (lf 15637995657) (lf 15637995657)) (node (lf 16846250155) (lf 9932603412) (lf 16846250155) (lf 16846250155))) (node (node (lf 11342520453) (lf 3277139) (lf 11342520453) (lf 11342520453)) (node (lf 32438747504683) (lf 7896161319033439420456) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174948497) (lf 1826884) (lf 16174948497) (lf 16174948497)) (node (lf 7852679251) (lf 127554758180906) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389081661512712200) (lf 13087506460) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 33538930286613) (lf 117653516058676) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033349713947) (lf 122608834625604) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872528070710125199416) (lf 129757942218856) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 31338296188949) (lf 9298122862643030704144) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227823600260169882) (lf 131955757547606) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 127552476479496) (lf 7315726437) (lf 7315726437)) (node (lf 974959) (lf 8117513262709334491216) (lf 974959) (lf 974959)))) (node (node (node (lf 873778601320824964) (lf 3326251) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 4362346525) (lf 100066027552796) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 891794096455729172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104396091565) (lf 7748461254658811691028) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476885643) (lf 3309923) (lf 11476885643) (lf 11476885643)) (node (lf 1053944579064422538) (lf 1080958476085526572) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 133605361344659) (lf 14967079004) (lf 133605361344659) (lf 133605361344659)) (node (lf 2007157) (lf 108863999754296) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 14227767331) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 12214337590) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 945864779774967878) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 1098979471933276216) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 819747494782369816) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311901) (lf 105015306608690) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 8117234002149041668108) (lf 7047274535) (lf 7047274535)) (lf 1958111))) (node (node (node (lf 1543577607) (lf 3391803) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 131951865233436) (lf 1368103) (lf 1368103)) (node (lf 7315529741) (lf 122606687060006) (lf 7315529741) (lf 7315529741)) (node (lf 16175194343) (lf 8560235087493820203028) (lf 16175194343) (lf 16175194343))) (node (node (lf 95118293082253) (lf 3178869) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026049777679) (lf 9298113870836938735660) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 936846585403932722) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 16375513148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 29139004497941) (lf 1116971880478343184) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136297) (lf 116560715481146) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053717661) (lf 990906273606893648) (lf 139103053717661) (lf 139103053717661)) (node (lf 2072701) (lf 8560280143281303289912) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 4295393304) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806208975238779568160) (lf 105012487749640) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196226605860044900) (lf 828739301277106188) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3187075))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 819747495453573160) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 113813078204559) (lf 945860936517435434) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242064) (lf 127554489745446) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731956875) (lf 3506557) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 136351119769646) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12618104422856248573974) (lf 1004418177973239864) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130803) (lf 120959835799626) (lf 16712130803) (lf 16712130803))) (node (node (lf 116558232961156) (lf 79169132593168) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858475176) (lf 1117024657037197376) (lf 136351858475176) (lf 136351858475176)) (node (lf 942183) (lf 666607516205088776) (lf 942183) (lf 942183)) (node (lf 141304224719085) (lf 990902974870536260) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990879889489084564) (lf 524312) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027664488512300269574) (lf 1099000913752653832) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712081641) (lf 990868890010025996) (lf 16712081641) (lf 16712081641)) (lf 3457297)))) (node (node (node (node (lf 286739) (lf 3473695) (lf 286739) (lf 286739)) (node (lf 1269903) (lf 94568469331996) (lf 1269903) (lf 1269903)) (node (lf 1908873) (lf 1062926485121916940) (lf 1908873) (lf 1908873)) (node (lf 7584194667) (lf 114359142055956) (lf 7584194667) (lf 7584194667))) (node (node (lf 2885787659) (lf 3424599) (lf 2885787659) (lf 2885787659)) (node (lf 96218878664843) (lf 117659019165736) (lf 96218878664843) (lf 96218878664843)) (node (lf 63228026216531) (lf 13557555274) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332403) (lf 8117504234619358806058) (lf 8255332403) (lf 8255332403))) (node (node (lf 88520417976457) (lf 13087637548) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716799950966136852) (lf 138546787123252) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510733439179) (lf 115455096930372) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130793) (lf 7674674294856513683506) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330428896601853558792) (lf 138548129792016) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 136354072559706) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 8117396129536604045320) (lf 7315693637) (lf 7315693637)) (node (lf 2105595) (lf 9003056058540317540434) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630585349) (lf 3162419) (lf 4630585349) (lf 4630585349)) (node (lf 10805813393) (lf 9150422815860589019164) (lf 10805813393) (lf 10805813393)) (node (lf 5436432397) (lf 945860935041040404) (lf 5436432397) (lf 5436432397)) (node (lf 1080994218402152620) (lf 1098959680723976212) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1155085) (lf 3260777) (lf 1155085) (lf 1155085)) (node (lf 59926403964941) (lf 100067101294636) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206032956583854226) (lf 15839256684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867061) (lf 120958627840056) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 116560447045686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 1044943972181205062) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255266907) (lf 990893079265837112) (lf 8255266907) (lf 8255266907))) (node (node (lf 12550627467) (lf 1116985074618007576) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 122609505796159) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577798375) (lf 101164465455116) (lf 16577798375) (lf 16577798375)) (lf 2105473))) (node (node (node (lf 4764852231) (lf 3178813) (lf 4764852231) (lf 4764852231)) (node (lf 100617059377319) (lf 6862963506918730334248) (lf 100617059377319) (lf 100617059377319)) (node (lf 7315628045) (lf 1004418176765280294) (lf 7315628045) (lf 7315628045)) (node (lf 16040943791) (lf 9003001981259928535060) (lf 16040943791) (lf 16040943791))) (node (node (lf 774698310208405636) (lf 3252619) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384971407) (lf 138550008840236) (lf 131403384971407) (lf 131403384971407)) (node (lf 134705007206611) (lf 1044940128856637490) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104664461525) (lf 14093533252) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46732801187861) (lf 702640711002193936) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023605) (lf 131953878499386) (lf 66524816023605) (lf 66524816023605)) (node (lf 138553297944732) (lf 1044950569250971730) (lf 138553297944732) (lf 138553297944732)) (node (lf 68727329366109) (lf 114354578554940) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736280076) (lf 426008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 122604673859592) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282196226605860028456) (lf 7748461250260765179916) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3260675))) (node (node (node (lf 22541666164741) (lf 3162439) (lf 22541666164741) (lf 22541666164741)) (node (lf 57727112241161) (lf 837761893963087912) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 1099000916034355242) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107217) (lf 891803990382575654) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11745222795) (lf 3408255) (lf 11745222795) (lf 11745222795)) (node (lf 133603213598867) (lf 954863182198259764) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577650887) (lf 1062972119954849848) (lf 16577650887) (lf 16577650887)) (node (lf 16577880279) (lf 115462680232016) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 100065222246416) (lf 5838675991) (lf 5838675991)) (node (lf 33539064487979) (lf 131955220676686) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 91268592222216) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131228) (lf 990907372917112900) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270363) (lf 13825064984) (lf 270363) (lf 270363)) (node (lf 15503843527) (lf 12818939916) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052579048063144) (lf 8707773006888699510796) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195157)))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 1564823) (lf 7822203199355556839452) (lf 1564823) (lf 1564823)) (node (lf 7181295691) (lf 12819005460) (lf 7181295691) (lf 7181295691)) (node (lf 7584194605) (lf 129752305074196) (lf 7584194605) (lf 7584194605))) (node (node (lf 5033385995) (lf 3391835) (lf 5033385995) (lf 5033385995)) (node (lf 129204227498123) (lf 136350717116456) (lf 129204227498123) (lf 129204227498123)) (node (lf 102158438020455122562727954) (lf 13960208464) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662547) (lf 114361155321906) (lf 16443662547) (lf 16443662547))) (node (node (lf 720655664502898824) (lf 981891933365026870) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855654) (lf 1135023662652096564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 127556167467076) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283577) (lf 990889780730953778) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946378251) (lf 783712100156669976) (lf 1946378251) (lf 1946378251)) (node (lf 33539064438813) (lf 9298276037806919712880) (lf 33539064438813) (lf 33539064438813)) (node (lf 1908965) (lf 8560181037701221892104) (lf 1908965) (lf 1908965)) (lf 2105535))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 417827) (lf 1116978477548437532) (lf 417827) (lf 417827)) (node (lf 7315628107) (lf 1062930883168428052) (lf 7315628107) (lf 7315628107)) (node (lf 1957999) (lf 1044916484390289428) (lf 1957999) (lf 1957999))) (node (node (lf 1946296333) (lf 3211631) (lf 1946296333) (lf 1946296333)) (node (lf 1351139265865949196) (lf 9150422824656682041388) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 64327672045651) (lf 16375513183) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 557116) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013723795) (lf 16644595832) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 131953610063926) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369941) (lf 1004418179181199434) (lf 8389369941) (lf 8389369941)) (node (lf 16980599003) (lf 7674755362948341383224) (lf 16980599003) (lf 16980599003))) (node (node (lf 1286173) (lf 954857684640038936) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 1004379691844468744) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 111060070252556) (lf 16040911015) (lf 16040911015)) (lf 8658034801))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 127005875314855) (lf 95668786282536) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929465358) (lf 1099000915765919782) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 101166210285606) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 1135002771930906670) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832803989) (lf 105015708975160) (lf 14832803989) (lf 14832803989)) (node (lf 1117027414004498644) (lf 16375513156) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 83418980840614172431630340) (lf 9297861653864642740240) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023593) (lf 14227767360) (lf 66524816023593) (lf 66524816023593)) (node (lf 778331) (lf 1044956066809110620) (lf 778331) (lf 778331)) (node (lf 114852675792889672658419804) (lf 936859778536783932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506572230805) (lf 837769590141796376) (lf 121506572230805) (lf 121506572230805)) (node (lf 680003) (lf 936823495659749384) (lf 680003) (lf 680003)) (node (lf 16712016103) (lf 9002839847275296391180) (lf 16712016103) (lf 16712016103)) (lf 3350935))) (node (node (node (lf 9740061028098481635332) (lf 3342663) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11342766217) (lf 954855485616947240) (lf 11342766217) (lf 11342766217)) (node (lf 1712209) (lf 12819300408) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014928) (lf 101166478721066) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13892968591) (lf 3539327) (lf 13892968591) (lf 13892968591)) (node (lf 133053390676114) (lf 1116992771199516724) (lf 133053390676114) (lf 133053390676114)) (node (lf 1761493) (lf 122608834625596) (lf 1761493) (lf 1761493)) (node (lf 16577650871) (lf 134154378182736) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 9664200720) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 9150548947436481200212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 101164197019656) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703836) (lf 1098999263142838340) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 221207) (lf 1135023662652096536) (lf 221207) (lf 221207)) (node (lf 15503777927) (lf 860288693293219852) (lf 15503777927) (lf 15503777927)) (node (lf 7181262891) (lf 8707908114877520871436) (lf 7181262891) (lf 7181262891)) (lf 3375385)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 8191210140627507527822) (lf 954848888547082268) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212802) (lf 1004403881905946644) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507057873069) (lf 7674647256766074994708) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 837765199746654346) (lf 837764092583641132) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120410819158163) (lf 14093639762) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 129754318340146) (lf 16846315731) (lf 16846315731))) (node (node (lf 936836693155233928) (lf 548928) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101717107957911) (lf 16643981364) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675210) (lf 134155384815684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018089) (lf 909828284765143096) (lf 17249018089) (lf 17249018089))) (node (node (lf 6107389979) (lf 1080949679992307736) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977629) (lf 122606687084582) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 81373255860236) (lf 1892455) (lf 1892455)) (lf 2056383))) (node (node (node (lf 1155205) (lf 3211577) (lf 1155205) (lf 1155205)) (node (lf 15302230184) (lf 8855392004271011168284) (lf 15302230184) (lf 15302230184)) (node (lf 7315529797) (lf 12819152934) (lf 7315529797) (lf 7315529797)) (node (lf 7584210991) (lf 8117477200926966628372) (lf 7584210991) (lf 7584210991))) (node (node (lf 95117487743115) (lf 3457393) (lf 95117487743115) (lf 95117487743115)) (node (lf 15906218125) (lf 1116987273641459756) (lf 15906218125) (lf 15906218125)) (node (lf 64327135158293) (lf 122607492431922) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676543674628493180980) (lf 14093533244) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161436819) (lf 79168327057424) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 1080966172667019322) (lf 35737953558569) (lf 35737953558569)) (node (lf 12839492372788973043740) (lf 1062960569982378058) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16846250203) (lf 8117504242315940200504) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129505521685) (lf 95661806960664) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564859) (lf 12818907144) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 127552744914956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 17249050865))) (node (node (node (lf 11208417415) (lf 3522881) (lf 11208417415) (lf 11208417415)) (node (lf 819750800968704134) (lf 954855485616848936) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912858300559) (lf 105014769516586) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 111061815083046) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301739535) (lf 3375485) (lf 5301739535) (lf 5301739535)) (node (lf 32439284441139) (lf 11677466670) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 1004411580903374904) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 129755660517446) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525670533) (lf 774698304234946576) (lf 117108525670533) (lf 117108525670533)) (node (lf 94300641405253634983526424) (lf 14630469696) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1827031) (lf 1099008066416705644) (lf 1827031) (lf 1827031)) (node (lf 114852675792886373586534460) (lf 1062963868517138492) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682637) (lf 1080963973643681816) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940565910645915652) (lf 1004423672310235144) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145189) (lf 990868890009960460) (lf 16175145189) (lf 16175145189)) (lf 3293449))) (node (node (node (lf 9731907719) (lf 3408207) (lf 9731907719) (lf 9731907719)) (node (lf 15637881001) (lf 7822347321140702724136) (lf 15637881001) (lf 15637881001)) (node (lf 7583965201) (lf 778300) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731804368) (lf 111062083518506) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 44531361882121) (lf 136352529055768) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 12482723892) (lf 64325255864371) (lf 64325255864371)) (node (lf 1794139) (lf 127556167467068) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 134154512400466) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13745439023113) (lf 113259361976336) (lf 13745439023113) (lf 13745439023113)) (node (lf 855786745484361882) (lf 136353669906516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925315) (lf 111059801817096) (lf 1925315) (lf 1925315)) (node (lf 1056863) (lf 8117504252211544850506) (lf 1056863) (lf 1056863))) (node (node (lf 778263) (lf 16643981336) (lf 778263) (lf 778263)) (node (lf 15638077639) (lf 122604942295052) (lf 15638077639) (lf 15638077639)) (node (lf 15906726059) (lf 9002758786880050085908) (lf 15906726059) (lf 15906726059)) (lf 3244315))))))
set_option maxRecDepth 524288 in
private def p34146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d0676b8e19097a3bfa256c13f09592afe6ee8da3097a376255bcb41157e0e3455b4b2b807e0afc1204383877e0e0a536c03b00ae022a413c853104d27ae4f58355068229b24f5ca7b068a2caa4f0c9e1135e0cfc4f5506f826a12ba836c01d011541ae2af84fca0d3015c13250678aba157c25450658b7616dc3d65063851a0e02172c23705c92d061cb83a3168141861ee81350959417e39c83829ff31efc7fc505d87ba12b2437c5a50096172c03b882d91621f7e44f87de8d1716cc13045a98cd221bc41643158b521a2c18a856d049a1f5c4544385877e0e1282dc3bf0e720e1282cc22f018e047216cc3c305b1415e2ce8244a0ab36ac6d882ad1b81414e2c585caa0a30b54825c6530c9e160a824c235011e0a2a6fad0492096379c2198df4a097412482584311bd1413e2c583dea09b09d41978266a09710dc824cdef1bda11246f14b0d888a11042178f6695ef35dc07f8dae93a73ed44e98b0d15da0d6457b4b0d86820d2458649d39f6a274c4e18343138d411e0208160a08b396c1378ed29eeb10e421a8f74a0870efc34a86990701410611a8099051521ae44f886aa07f167436947f3913e1fca81ec03f047940ee01f8244a073135436a503790da1fd642987f4a06b15c42b98744a06718fc1de80dd059140c63d9872b0c2614c43ae8667205f238447188bca05b1ed41e54007818e0304003805b004d40ae41787eca05340343de87aca04f0f642b0855f07f520be46d882e8243185c3098ace82370484103811aa04b0104121502381da0462810c13f09610c661dd8318a03f1f6c432501d8b2e090280dc3d900ba03dc1fd48df863a237a80cc0271f760bb41975017807e090280ac0a10841404e2af8635004e068c10f501191da20b2400c8e31001403e437887ca01b1cd43998582a00f03ac08f40d58c02195a068c0d1002a03527c0c0a108453db677a84331dc537ce6f98f6d200e3d926f9cf81086a10cc6f94f819f0211346f5500b8c0a107c39d8582a0131cdc2a28774a00f10ec2198de488e3158407b8470a00b028421250038e76127429150018a8a00227ffc5930bfa18ba7fec0eb02353fee01e87cb004d3fe632287ac9fef15741df87430f593fd636587729fe71a8c09f82f483db1a4c2c186e90dad07ae0f5820303d93fc618284c7025205627f7c5ab00a20faa3edc8dd0fb53fb6325867c9fd71ce43d64fe98f7e1dba7f3c7c710c522d646788b49fcb1d4435f47d18fa2232c35f4fe38dee05ec1974fe18ce219b43d64fdf8d421d0c17b4fdd897e04ac0ac47f191721fc2389c7090e261eb27edc16f0dc23f660c887051faf1ff445088d69f9713640b24fc98c9219f27e2c207040a0b643d083309f2f192c16c4871877605b4371831b0e0a20e447688d090431cdc291416b8b2e08fa0b2c16b002e059238fc70f0e3e1eb2340c3db104119ee33d87930d01208630480ab0845205e3a08380902b160c32b86950f591f2e098812f043d01b613a823c8007000c7e4802f005201b476a87798b36091207ecfc5102901b615f8ed48007037407e806d01be03ec06b80031f9111c632a84708eef0f0c16b44618ac2195423a400783aa076c060821f025e001a004c7770f1e1de2003c0cd004e07540ed8f968007001c017802d1c1200bc0148fd905520ae46418c871cf6000c41087cb102e21c47eb80091cb6118476481d503b603041ec8063043e04bc013481b8ac211c23ebc7d710353f0e40c8875913e21d2003c02f005a001c7ec8e08800f00bc003800105520ae47698e7b1f86000c41087cb102e092c2d58fca9fb300bc01480d5019e078405088bb9fa63b2a437c8ed11751f1e3e3886e9faf001c00085a704953f564378fc591b622aa542c7bf0ef1207e46d881e8007001c00185f505111186017802d0052001c0018ecd1c12396c7e282a9057e0ae476a8e7b0bea0a2440f88210f8e1f2c463887100123b242308a851dae03340148021014205a476584db1fa710dc7684a85857e3b542c38eb70ea20334010824304ea05a475284b30dfe0c2436044618b7a018c75b8ed5190608ec2ce82631dae0b5c3a887930f3611843b88a8490871f5c42148878fa2221a004c00900023f462d283e89f9f172c456c7cb11593f0e0178fc300523b4c72d827904853f363e588709f973b341ff8ec89f9300ac0178db29f8f237440b42d387860b4a7e2c02901a93f0e2cb8ed29f83236c40a48239066233c4114fbf8b4e172a7dec135099a05a23f3c8c10fcd18d60ba8179004d18c631a85710c613eee0bb8173004d3ee639b81a90a453ede33e85930cfd237e03182648db7211447688de879b0edc1e6408382660bd203ec07d0106009a36ac6db0ae61b527dacfb51f6e0d4c19e89d89f6f3ed4595833b13d53ed61a78337069a27827d9c39116753ec60998faf8d320bd27d6c205041a07a27d5cfab1e5e10d479c4fab8872112c7944fa9834a06a42124fa79f4e3cec2268f289f4f10ec21a8f329f4b11347a64fa38f2e1e540eb81dd043d3c3e7d18fa51e1e0c0c7a14fa586120bec78d4fa39e263c8417f8f60803f007c2bd82669f43081c10781e89bbf377c6f0844b1ec5377e22684491bbd3e7e18e83649f3b1e5c3c7829307093e6e762865f1d8523fe1a6834f11fd3e6602d8f9780be087a7cac03d02d13e4e15882ad1b55) (ReplayFast.packedGroup 6 0x10d4773511d8c0e0a9a88dc7410709446606e863f2031445e06e8102a22b1e6c1c25113833244463968376a21f17fc150510d8f6a0f34885c75d2213232c42b5107845a02e48785105849e0cc410a8f968c9f0b4c16c864f0549143639884150a19440e85a8190a2033eec19850ff8e86149a87ec64b21f717ac33f50f98c4a160a87bc0c5017e009a87ac0dd21e143ce01e80cca1e30f348638102a1df1cf40d582ef070d43b607590eb851a1dda874c8c50ccd439e40187f9031923a63ae8807900e23a2872c0890235438e2f5867aa1c303b408f48f391e6073a86fc19f0a19437602b8262880f03b4239867f080e047a86dc5b304c543662cd823ea1af06a429250d5841e0462869c19b0a6a1cac28650d1880a047a867c49b104143360d987430a491df61f6846e8cd705240e646658cd61df433250cb844e43263dd83cca18f1fa442e482b81d61dda15bc3cd056e20ac42d50c58076090a861c0eb2161430676884411b7942fe05080d2a17b10fc6d950bb8e6e1492462c85f118942e63e28862a16f00ec83150b58ffa2172859c48d0a1542c63258776a15f19543bb47eb820a1fac33450ad910e21a2855c88f09c942a646588a8a14f21ac40750738082418e2cb8242a0a33acc752844d1b5d413e1fd8410a09b014c02a821ea05b164c2f748a78402229a80cc1030cce1fae3f588c4a01719242394ff98036022a7fac59121153fc632486769fa3192433f4fc5807608f27bbc4bb1c113dd66df8f07055e3a1a4f0c4870cf523de32582d491eb04fc35182f691e702bc08d4007807a001a478d04d04c523be1e09018862b08cc18a48ed87864142438c34910e123ae2ab907291c710ec7ba48e1805e413a46ec7351ff1236e1e1906291ab3ddc4f048cf876e40b2460c2091f8922861e98fd0913f0f6c8054881806a3fc2430c7bd1fe90b8e11b82e2879f0edc1e742c9877a0b22145c23505150a2611a828888330f5420c43e587a60f921f5c3d307d50c6e1dd831a849b08cc126424b8466092a18bc3bb062d0dce1dc837285cf08dc17343cb876e0f2a1e4c3b707910f1e1db83c6892b0f5c24a43e787a60f9a1f4c3d307d112461eb849089330f5c24c449387ae124a286c5570a19115e2ad845690132184404485f90c2217a426c86110991fae43087ea8403228410048059142201243dc8a110f5214e45088808fd322843f447fd91421ff2008c85300211f8642987e0906b214c41a47d3913e1f4a45fc8c1117d20ae460882a906f235441b488f91aa223a465c8e311c1225e4718896908f238c423482991c620a2451c8ed11451f5647687d4912b23b444a488b91da222a43ec8ed10f921164768844907323b441c48b99172232a420c8b91081068646781a090a3233c428464391ba190a41fc8dd107d204e46d88128f8b236c3e2488391b6220a3c6c8f30f1922de47b878c915323bc3c648a791ea1e32452c8f10f19228e475878c8c8722dc321456d914a15b2409c8a30ad92046454856c901f229c2b6420190220802406c80f0401202640982008fff203410047d5901208020d0c7ff034100463ea80108fa71f4c00847cf8f9e00423e6c7cd00211f263e480108f8b1f14008437587720dd21bbc3b906ed142e2ab850a89cb156427244e78ab2139a22cc55b08b1125e1eb8496a0fb157483e507984f241e2838c3bf20e120862ae882094db09dc536505f877e417a837c3dd20dd237e2de88dea08317dc820501587b64052810c6a3204140161ed90049f030f6c7c04fef87a63fba801c55d20053e5e1e18f96902f0efc40b4fb98a8a3ee2036c04100d90b561e182d485b70f0c16d44758ac211d228fc55d0a3d109e1ed842688430f6c210441f87b6107a237c56108dd11b62b0846c88e71584239432d87820cb2198c3c106610cce1e0833289530f742544387877e0e1a1c0c3bf07010dfe1df837e89630f7425844ab87ba12aa27ac55f09e90cae1e0832a865f0f0419743fb87b20fea211c3db084510961ed8424895f0f7425745278aba149a291c55d0a4514862ae85208a4b15742924fa987b63ea27cec3d91f392cae2cd8b2aa0cf0f7483350a58b3a40927f1c3c11fc5428e08f805b04c51fe646a87f8a14307e40e442d784be09942db82d69017202c100509f806a0f7a84ec159213740dc1ef509989b21b5284bc12b13d542562bc86d2903b235440e48919142224241dc8d51075424e02d821ea123192c33c508f80e235da846c25f04c2004c2b78242a1171af4844c3df210f21ac4664dfb825227aa6eecdfb1bb9421626b8164a1071fcc46650818b7616cc392507f8c3a188c2c1507d836220827cec0630b7a0fea079c0f301de009a1efc3d107bd39c67098ec1038236f26fec1af1f3912b61ee84ac9bf737ec6fe84c71ce137ee25f84bb1bf541ee2b78240a0f316cc80e801304c941de113838d0332073283ac4bf1edd3dc626384bf1ee1201e4308806a0e7067c398848d0a1541c639c83809f1b191c322858291a723544694f779eee3e344d48343134d3e361ac834914cd3dde1ad834706ae276273ac5b30bdd2ade4178862945f393c7bb84bd1f1927ae1e8803502ae40dc1ef44ad8d4612b24f0c9eb13c1284655b8a37145e0e2c5084e73834a03040f14dff8f7e189c3b84ddd9bfe39d425e8e729b4730ec6aa84bd1a3d)) (q (ReplayFast.packedGroup 6 0x8dc017826920f60f7c259804b0b4a49741e8926f0df6482c43788ab03121f1c1f483eb08a6137c20b86d904b2007c04680210f8a059c82e812d185d007e3cb879f0eea0f041e1801f042e084401380cd03c24024254814084b30f041e1801f0f3e1ea43d5801b003a0964066905d0b063ee491e860a882f16943e383e908a60f041e185790d0615f413388131f02006c20b8d3d18c5356e6ad8beea0f716941e08865115a41ea6adc5a50782356c83dd0530df6274a6adc04b005e0f4445588b10fbe21ac939807507be062405884b3182e1f1409181669a2f0f041e180130472097a634cca91906345c13a8c7718d2345c13a8d5b20f61e5c1e087a520ae443e39289d2a0f700bc9208d1704ea09a40208c77182e497c6444d1787820f0c12f80131a2d356e9438bbe9a2f0f041e1907b04c131a668b8c6904ea31dc63482690fc222cc92a920b0df649ba68bc79707821e941e1856f0b3a098413a872519d7274c63b4ccf8aee18ca634c3c10786097c0098240938b4a2468b858f1ab6333c4e28c690576443a667c3c1078609d484649c5a51233ac92e8ccf138a33fa944c58b1905271617d89c4a50f09dc8f852858aee18aa941c5990da215f43155281887a328a93fc16f238e49f67eb818ca4f70cfc59852798bfa3e0293bc5990eda1b4293ac50f095137ee2638dfaa4e7012c03b5271896613f2937c3c113a549b637f8b1ea4d71db481c49c5877e0f041b78afb15d60d044e252698afa1b4a933c697026a134c82e526589660f7a931c01324c300740b3525f8096062403b525d877e0f041e182f305e215e492dc01d04cd496604f82a6a4af15dc2cf8f8108a60fa292ad2411911494e2a4850f09e9494637d84fca49f0efc1e1924d8c1202ac1534d3d8b4a0f4c3e38813114217dc2fa8453084634f28bed17d0b95492e2fa8812a4931fcc0ac524784ea4092922c88710e5490e7e687c8a4830f041e1923f8b7a018c133523d87820f0c20f84210aee48ee00d8266a47317f480252378036033291ad153039948ce2d283e4a463143c802522f898e0f7a916c6970da148ae1df83c1245304fc35182f8a44f17f43155225877e0f0c909510f877e0f0c887522382ae420c35e52218b360afc81d521f8782487638e8364a437165436b521983c23e5290bc76d0da9485627d8364a427027c14f52118df60d92907c5a5241b012c1f5520b8b4a414a904c4e920c1481e348812d092948162699203826a059a900c3bf07820bcc17891ff8ae6005c12151fd8d121af28fdca5f067e2c128fcc69720dd47de3cb83c10f4a0d8c39251f5807647ce2ce8242a3e30f041e191ef80ae097a8f6c63f0ccd402e242900aa3d70e8446751e987721cb44514839907221528f3c7bb21e308b487848b790be22da252c4a509e947963e085e90cf1449e35091268ebb1cb43ae5181804e03cc8c051e3816e08940e751e18eee0b6414882530b0544ae072912aa3bf1e443d08678a3bb1b840b784e6a3b706cc3a18522a3b3039c0748026a18f431c1e743758e5a0dd28ebc6f50665475637281710635474e0b786e109c923a61cd88e89ff7027c7fd51d1813e034a8e6d1cd0243048456551cf869205b4371831aa39b048430c8b94a39718543af51c982f613d28e3c6e10e012ab60b6816f15593e0e6fa88e31ece11347c14139827a04e410f51c589061a026efcddf1ea1470e009801b01a5470611583a10f6a0d341e551bf931a11ec5b851bd877e069c10f515b81ea19248ad51bb834e0e127dbc78f0e7a1d047db8582a373093c16d51b788f22dc28dac65501ee11ca843d0870d6d463e0b8918ea367027c8d8c5ff054546b68d6898ca35f069c82f51ad88fe2e4a8d5c6990dad46a611690330f76404442a83cea283069c8a051a782e21b94100883d063120364068102a337466c0d682f0a34b166436951a3809209328c8c6552321468610a8332a3373fcc8cd82f2a33f0ff423a50e7a1ce074a8cec2f71fbe1a8c291519b8d42148a8ccc1730655465e09982f0a32b03cc16c519387ba0f6c290519181ee0b628c7c6e50631463600e8160a31706b410f51898f1e1e4c8c3c525230b083c40d48e983321cb447481cea3071fe43ff4807900e1d6a065c03d019546061478776a2ff083c292517d915a15b28bcc24f05aa0b4c3d09178a2f7093c16c9179842a0cc2857c28d104b03dc85747d38fa620928bbc5cb115a21928bac9d31d4544a61df9128a2e700e48268026a2e34134045516f841e047a8b6c859079d45ae313867ca2d3086c40d51679002073a8b2c13302cd3db67b68ecca2c715c42be86d6a2c3167411f515f847a08fc00a8571054545161499144a2bb00ec3bc515b87e211ca8acc1490395455e0388104a2ab0f340e79153900a21728a8c0df0205453e04f914d807e033a8a5c5712075452630991189fdb1efc3138feca1d71e6c875514784b645161748026a287068c0d2807ca2830a3482d513f8186404a888c199222144f60d181a5004d44461cd9110901b1f9c406487f912e21fa89dc1a720b544e60d1815d03cd44de3c887990ee9441e3da83a5220d44d66de8db3086236da899c279214944c621a8ed4a25f1bbc3d6512d882a44ae3208456a2531cf41c191278d3a1eb2892c5ff2247166c31751218082091288fd11f089610e4765511f9da2) (q (ReplayFast.packedGroup 6 0x312c10c87a3065e167c998827720d14cc69958c150b4a169c66f8bbd198204a45e993310ac612cc91e8d06a663169c2d28cdf265630545e98189177a1e543d185c120d61c944e485a5259e34a4997c4bd1a0d2ef62d385630b3e157c2ae85611f3a409c2028c43177a007409481891a0e27ac25e84b30956313a996d027008601da5e9c55f0ac22f4c7ce8bbca6571704601c1431805337e2af856119be3e74622532984f641a2993c57d0ae618ca992c09f05454c8638e9320a6471f8443b532189b241aa98fc31d05e5492e60d8c039806492c0f0855d0a96135c601531d8ee2153a925cc6d17e5302e11a85872495300e6018c6d18154be61a68cb3831a42d41e54c0b8aba15845f98cb3194e10dc80a8c92980731b460192211815300e601843125f1300e961922118054c6626592cea62704b43488834a5f348845ff4c6da6264b0c63652f7899e4b3a636d31918d931866308f9d187941263a786b698db32b4636858b1a3931b6656931318724be46a992f318da34cc057855d0ac2107c2f885711a3a00cc824886307be12ec97b8d5ea09308d482482a9224134ce2af85610b4e1694699531b80420582824c3d7103e204c82486910d0e0db4669930b1abd4c662268c86a62f10ec659531582660582989cc87086a324a988c1b70a95171e2e38864a61f169c024826f049534ce6998f9d18a94c362ff82a4a5ab134496a4c298d32136c92e4c158abe15842d385a5182a3e746144d238abe15842d385a5189a3e746914d078abe15842d385a518923e746834d358abe158462b8f9d1a6934b62af85610b4e16946288f9d1a59171e45685c6a6171a64984c13305ed4c1e13e90c4a60b1674976c03b04894af62ae85612029444e46988a4a107070450f489980a216ac1f4484d8d0e420c7ee47cf910e1f3a285c55d1fba1afc0db92ec809b1a243fa859107a20c1444081290d7e1af4111819b257a0b9c17285350a160e6c0b68899113620ec4268809239e013488953038abe15542ae8561170a2db40b891d301c64c0644787fea5ff135c8354fdb86b63f6a97ec059204d1f463e88868999f15bc66752fb8b2227aa96bc55d25ad4b3610582130aba4b3297cc55f0aba1584210841f004215f425852f785824b7297ac55d0a914bce2ae856125e302ac3048426a5df1a6417b52ed8e8e153a975c4d50ee1038e07080e30f894ba64698704a5cf44243ac52e58b3a40ea971c55f0aba4b22970c33306c9420e84186bea5bf4b2426e52dd8082415a96dc7bb07914b66884875a980f166c8124bf58abe1574091812b0252301c5fa86a309614b5e3b68548a5ab157c2ae92caa5a704cc82352d18966131c25e8c13180e4b3e34b9066a59b078c2a552cb826a12aa946c68902520f7c431886d10d220bc3fa928ca5930f7481052c78b364312962c59b22414b0e2ae8561258317f420f51358e8606cc1c2511fa23e44d295fcd9f1c1a10d470452bd8d1e1cb417352bb890211ca7f5c7bf1fd540ae81582e6a1ab080c86a52b9861a07047ee52b78e6e147a95ac5ff0c5d4ace3798582a56317f421152af8aee098a956c60908494aae39b87aca55315240d48552a54f15242a992a58352149a951c5a500960fa2950c30d1fca070446687f31fb94a7e18e8264a53b1ce43b8529b8b4e468a94cc5a50b954a5e7e387c8a52b0c7417a51c98dee4722949c293035e0dfa948c02101a54a3e287906ea51b22e4945c2e711020e6c35f528998ce1c02943c021019d45561139154a4df04b43488496a4bb1db4924c5990db1443e00682e695430e3c5504cff8e3a1b5a66bc71d0da9319e42f88d8906b0b9c41a881098bf1ee462dc70111b2217c1e7404d8466024c0268010978f15c42be86d094370efc1e08aeb15da0e3450d4915825200d40ab902b05c91f5e3eb886c8d73159c1724249a11a32d492a908d24ba0f041df82f30afa0f0c1788021054e2f1c60b868302461834887922b0f3e1e5c3b8824918be319c9248c5a84930c2c2fa82490ea231f2124c01f04660f041e18ad7161e2be448a82490686204c46386b8978f495460b83bf07820bc4179857d0786008415386830246480492e908d221e48ac6418c9d098e0f44306801f04661e7c3cb87712492335c62d827d04fe17d45e38cff11c2169c8535249898e00d41df830d0ea23f945818b0f119a0e34924508d877e0f04846525da4ba32ba912c2b9244949769108beea4ab0efc1e09196a4831bfc508523d831227aa887d10f0b22320a887c3bf078232d4846c69905e541ee00d80cea03f005c01080cca03312f464e43698e460da27f2c4bf0d0e3f926adc4d702c534f6309901899131bfc35e4c69877e0f0c2ff925898c7169402585c900ea11f41f44bfb8b4a197c2e44bcb80ea20b42e44bb3976600bc0158bfa97672f2c0198bb2987f16942e449c58d2e417200fcc3f07820f0c4e2801e985f19cc7ff49c584f21a2a3d5d01f07bd105e01783df203e01d200fcc3f003e105c13a8c76882f0f041e1908c84b321d4407401f87820f0c00f908c811b09c4017886d10ca1f8445680770692414a00fd287177e4904644925d18e2320c01789c5195209a4634907b07be12cc02585a504760f4468b82371ab60afc15c808d003e03ec03a87d90fc2105c45986d70df6414a046c3350f2e0f043d2910e803f) (ReplayFast.packedGroup 6 0x281c285c14714c1123e98c8ca0828b0514070858b009a170492584e7006a0f7c43687e1007e054c2ce8095048648841348be524be33ba0a9c59d02a5051602681450b3a00fc0a9c27504850516026814518f209c404a8bc2828b03842c585c12496139c01a83df10da21943f088ad17f6326c63c925f08162f0a026c5c12496142c0a28c5702a61a0c02686fb0b3a1b5a026c56b1892162c27380e10b3e27ac0a9814518ae142c2e0856907be2194456804d189e157c2ae920b0b462ddc2478b7a8b4708643d1871d188a0cc419c89da8b3f051462b850b09ce038462485c10ad2162c1ef8865115a08643d185a320d61bec38e920b188a0cc41a28aee82a7051462b850b09ce038462485c10ad2162c1ef8865115a08643d1815320d61bec38e920b188a0cc413491fb15dd054e2738c490b8215a42c583df10c6220c2b5804d189e125c285886d0fea15742d18153036e14cc2cf854d18a1168e0a28c570a16139c0708c490b8215a42c583df10ca22b483586fb0e3a482c1a88c448b3f139c62485c10ad2162c1ef8863110615ac0268c4f092e051462b853318a2168c3b68c4d086631520a2c50b09ce31242e085690b160f7c43488b9009a313c34385c3028a1af2285c4e7189217042b4858b07be21a445c886d0fea0134627859f18a2135462b850b0b870c34623450b8d0e142a2d1c0e107a601ac97992c3187a302c62a459f989215742b08431189a4b0c80a8c55089e2fb2026cc490abe15741ee90211886139c07083d30b82162c2b4804d259e419c62b8683060a4944845404d87be21a445c886d0fea218c417855f0aba0f748108c43046e122c2b58b9f0aaa13242658c5118ae0c14344804c8ad7157c2ae812b0252313c9648c428ad300d4925450188f22a02273c5c10a02139c25981430abe15742b4859f098e368c2b58c568b3f12cc2af855d189234442b5c275095647fc83345698966061a273c501096603849678d11189e162c01a8569012a339c2738bda8ad312cc96784c31a9a167438e82750daa090c3b6803f1aa6142622692d08a0312cc0a180e10f2a082c10985c1097a12e425f8c491a3e34542ce80950a021c7413a85070daa090c2bc86990eda33d4009803f04c632fc1808bff03c6424458f81c11406171451145018a02161c96b8d1c8a0f167467f4501979e00b466e84e7a0d609c40c486fb10dd0c5e6748bdf037f00b492f41bb83c61dc42a641878f2a157c3d1872509f90136440908b13d60b940dd81bf009a4c0a0a2c6fb20d503862af8561191a3e74620406b8b82167c2d385a500d62f4c97e924b0b4e16940358bd301c2312c04a81871a69025613b91f480d7170492585a50b4e0c5c69a8d07005e03845d685a30ac6159c2aa855d098e0c141ef886310da21a444187f50fc222e428092e31a5201ac095849502a6125c0db819b0e96170c35b87470a6a153c696406b8b4e169418b8d3501c20c1428092e31a52341c0178563098e0f7c43188830ace051424b81850b4a169c68383171a6a038418684c7028a02545d6817f0aaa168c2b3802f0ac60f7c4318883060a14049718d29092a139c4498809111e219445685a10ad215ac0ce85070a121f1469188a5258601ac37e8d330cba173a280c55f0ac22ef204ac02f0ac60f7c43185690ad601143e28093012a348c9798c5c862f0c5c2d285a71a0e00bc5d685a30ac6159c2b4856b0abe15542b09321182a224425984d509960f7c6968d2910c604ac4418495092e14042828d2325e6296c0c2817f09ce224c40480450f8a024c6304a5b8b4e169444884cb1a521354696856709660c5c9908c150256341c017856307be218c44184970a0a125443687e10fea1c745d685a30aaa054c3a585c313fd224618b883d8e3a41aa3a5c07b00ee089402380452602139a18bc5c1249616942d38cdf04e2341c01780e10ac6167c1838189062e12cc1ef886d0fc24cb467b4317831216942d383171a6a341c9678d29097a27c218bc0e10b820c2c9254187861a33da0c0c71d09f9038668385a50b4e061c07084b3098e12f469a92cf1a5103860c380350b4a169c0c08335175a168c2b185670ad215ac2cf855f0aaa158418b8d350e3a0f7c431886d11061fd43a58f9d204e10140218bd3107a310c9718d290256125c24a89eb02b21f140cd816f09ce061499880e126011d2e0c380350ac606042d285a7062e34d438e83df10c620bc19a85a30ace167c625874b26522f4c41e8cc10d320bd400e827504c920f601a83df10c6220c417855f025227ac172817f063613f441e84cb112234a427384948e970c4418e8cc102520b9218bc187006a16942d381810b4616842b1856721161bf42e18c41006a0f7c43488b90d7e422c19a8bad0abe15542b08f9d04ea1d2c452883b20d2330418b831d14b541a601a83df10c620bc09482e5239e27aa3a5c5610abe3e743a58cf6975b157c2b08bad1f3a2e7a5deccc11f3a310a0c0c5a70b4a337c2b18bbd25c606045e981871a52341c09584bd247934a62af8561189e3e746944187a656306a0c0cbbd0b4a4cac60a85a719be341c97185a5080a34a4997906902562eb42d185630ace15a42b5855507be27ac431886d030e060444187f5092e12540ac84e70336224c40480e3266315845885069806a341a5dec5a70b4a337c9958c15177a)))) (q (q (ReplayFast.packedGroup 6 0xe8c0a48539039949f693e8704a1a3150c868535b8a5213729acc227073e0f2a9abc76d0c654d5689a854aa6a7103c08d53518af215f432b534f828e0e7c0e653378ab614343989336839b088c0e683caa69b052411583a70a76233c0e6c85910ba1fe440281cca69705b437192e8a6930d3458f53478f361e4c3b95345a02e090401d811aa6870cbc196817704c534561c08d1507054d067f184fc86330c643ff533f842a047a944c35923821abc944533d87fa13d299dc03d02c14ce63019324839b07340c65337912e22a299ac5ad0bdd4cce2fc862e8ad719442b553318f621ab43804fe59eb63f947a9532f869a32ca996c3ad1415434624e8b9e996708ac0a3839f196528363cd87930ee126de1ee86a30b05230612788c0921f243c2c149b383b2034a4cac3fd21a1064e0a685c50f6e1ac40c9477b941a26cc4db814f13291c1e250854a8e071c1c3bd8702a6570e3c39686ad0eb54ca607c821ea633028c151487f8a1a21fc07253138a4e083427a4a15829a052450a530389ee3e7295dc72d06e51d7e46988cb25751ad629b86b50ebd074605d81d0a5771abc95d53018992149a851d0dd21454bf62a290d6a5d349f438052d782f60cca968c5270992154a0b8c17109c9193e0d0864ea59f4b449678a22a5a3051c0a48b14a59f053451f4a0da59e283450452cf828e0524551529781224a5a95dc7590f021c0295cc48d09c94a861178a5aa537149428f81ad20b9497e27c8f9ca4a3152c3b941d1828e0742905c04b209230fa904c7cb02f947fe3d487a70f420ccc1bc821ea3f71b8c1a48704a3f30fb432b5183a30606328f4c13b043d3e9e7d38dd51b9210cc6e54fd7836606ac2574f8583223f5c3804df782f60cc20f8c79b0f261dd20f7cf851bee10d47bc418b828e062a0e8c1d103de074a0c9c70711ae1ff40c7c19303e2063a0e6c1f703990c6641d8318a0373e7480d82d2a31706ac03e511386b627a2468c0a1019d20e613e8fc48f9b06cc1c3445780c6098a0d0c0ef222503f62d3930f01fa17220a5c7b9045620e204bc22b231501a635787b101be156c114870111ae23443fe8853040247a4451818d0322115c09380970e56051c0a5806903421f328f0c7b10d5e1c028e7c5470edd472e371816d114d471e1a68a50a3671f5c6314875903221d47f751a78876115a41cd1cf10720f2a8c5c3cb22b74ba442c512d90be0f2a88bc6131551444e04f82d2a1eb169c2e450e78f96058285bc54701a1422e10a8116a09320b403a50278caa1222810c0ed203b120c08f500b828e088c8734a0d829a28327f5c1a70705376e07582d295730b3432b4a9f953e2ac655883a107122ae2558cab1072a2b02527ca5114aa0e3c5274dd99bb610cc6ec4fe5886a37827dcc09f019d3ede101820f022d353618f8d35826e0bd2550c385237606bc0694a9f95522a8454f4d33845e078a696c45d1f0129be53e839914dd34a6344812905cd348e117811687d704a41f54d15814e0a8a683c5730ade0c7494f801d05f133fe1eb9312909b12fc4264cf78b1648f2677d04b23c133a62ac91a699bf1e6c7db48ef8b0223ba644c589191133062c69048997f0c347f24c9b8b1a4a82646c7b3239531b611690f496f716b45bd4c638b16427a630c3bf1fd5317601892b881cb0394896450d833e143262ac22d222d2dde0bb8b7698a709bc94d4c518c924aea252c6ef0949313e266920891c30f444704c4d850242da5d6c03b1759312e15e91b289a7134c8fc4c4981da402a622c48122b5310e2ae8fb8809b01346294c418406083c08e4c3d8bea0a2260ac50f08492fee3e5816897f300e40b34bed8b5a16bc3d64bc98a862f2218cc6e306312f7e2cb828297a70a3489a4bc989362e7a5dec021002e044c0ef80cc975b0a0480e4b9f8352148a5ccc7a10f361a947c64b7b8bf2164c2c1405d80ba087a5bbc25506612a1e11780e9043d092e2d3824a94ff449c17b4a5b8ac203b410f49098456063247dc3d90b7a4032452c8fb0b052246113822d045624ea397c72f08921d2e2198f588e5f3d4421b8f4c8d1b15645c445c38b861a34582814713c91a360a78149138d170e4cd8a1d029a28c22d1c389071a28822cfc60901561514212456b8c9a160a2b4c6150f66199a22cc0df08fa18f422c45038d321b42273c09f054913862ae918a891f0d0c1a089fe87d71a2417243178d321b4a0a2cc87028a123c18b84e104e2162c02685c12496139c01a812b07d5138618b848f028a162c02685c12496139c01a812b09c20fae1ef886d0fea02545e48bb7060e0faa270c02f01c2162c27387ab24bd0c5e63c871d062e09a41b54317828a03842c5804d0b820c5c5fc924b012a09d42738035176e0f7c43688650fc222b42b4431781c201342e08c6d09ce138418b809517890fae0e08158862f01ac2c585c118da00c41ef8865115a172c2e487b70df621b43f088630f8e1a9c033804b2546318c1f584170c7a41ac8e380df09aa235c18b88530872115a270c0e100d6162c2e08c6d0062139c1ef8865115a172c2e4886d0fc2218c247812b028a1a9c02683d3012a09d42b48b990a06138426a844b17bd13863db855f0aaa158453f8a870c7a138488991c68a07220c34684970a061cbc5ef881309aa24222b4c06b0b961bec0a1820b042649cc83584d503ca) (ReplayFast.packedGroup 6 0x223c469890923a612fc38050b5a16a4fa2334c5d70cd1510e020823ca883189c84846698bc64032253c3ed236912163c38668880f192424287bf045e101a03dc4a70a4d01e603d800100f150fe31e90e88b7316e43d6543d9d5e3acc3a78eb4a8770e541d08b3aa87308b41e64fb3a18e040a55dcecd1de2130c7074ab395763ecc551838915653ece1ce838b15f92aee55d8fb3160939467288f7aa827504c7688f05098e384aa1bc4c31d9d50d623e91e6a2b7456c1e754339da23be425e8e12a5b30e843da92d9238150c6302841ea85f151c004542d8f361e3c33c45d58f361e3c2ea8678a857174c2ef900ca8533a9475784491d6517867cd8ebc8bbb17742e8900c8bab17542f0900ca84f051465650e98f7643a41e454258bd2056e3e0867e82ab056c0028154a8474aa46998552a7b7070c0e38e06a7574f6c9d54ee99da636fc21a8ee8997f163465f4c9b8062326a55cc60315714fee0f093faa78f08a49e353a18f6e4e82868c73b21a14bf639b92fc9bef1bdc6fb44578b7a115a696c6011a5912960ba84a4906b08dc41a514988fe45226f9c35506ae27d26f4cdf31bd210fc223842d1bc55086a10843f088e3722a10cdcd089a3caaa0fceb31d5610b4754541d9d563a942208daea837112c21e8dcca833103c33d4f69887a10ac7654def8c02107a6f4cde9085e11047b44de99bd210a46f753f98b2618ba1e3d0b5078d37ae2188dea9f1f14cc5bc451b8152146c0da4a1795b22b741c68a169ca33e3c25e8e50a113164401a84c721121b027bbcdc308823bda5a0d3f91eee2d02a0bc445282b112c7665413a82638642608e08a82713142618ed6a823121c08d540f86ae27faa06c0eb022d502e2db82608cc7198c9f45409871a2d12532c60305812816532838d14093d167a293e8a80f472427e45018a022a5255cc5b7157150166bb8eb104de395aa01c597266950062268d7a918b3b4c2198ee8872f2ad41cb4663918a198a864ca79140e0e8c52950979e8a432283ed38126653d1646293e29e5b41f49584e278b22425a711cea51d6610cc7544d999c4638ac25d8e269b2b04ac25e89ea9b2716dc1314d6d9e16131c70b4d699ad2131c25e8f449ad33cd425f8f2c9acf364c6b38d69097635b26c9cd93098e12f46cc4d939b2a12fc6c953ff9d563acc21f8ea4a7fb13d427e53fb807a13449d353f9968212fc2638ecea523005c94853f78d0e1afa9f5c38d27d54fd653c8a07071a29ca9f9c64d200a28d29bbc2cd26ed4fc623280d4a7df00d42638ff4a7771a8c9dd4397872e28ca67fc23506de33fa9f6c42d087e3b2a9eece79055e3b127c9c2ab1f263a229c4d3dd27110e5e59e839715794fae0cc91549c8b391425d8e34a7d31eec1e753e79b7e1bfc6e153e1a7c213f29f2cee31d9a10c477853e38f76199a7bbcf771c214f86989854a956b2ad4515838b141d198e3dd8662956b0e8c1c68ab498b71e041bb448f8f721bec371848f18b54f7e102821502313d667ac843d08563d327accf5908523d429eec22b044e26729edd3db071e0e9c51553db96a60e3452553d98ae60bda9ebc1350d492cfe0d68b3e893b12742a951f98b320c5a79bc4351e6d47ae2da91f8a3c347848f54f838c02117420f4df58a821dba471cdf51f06238c227844b1ed1478663391e0a7ab02dc47453d392fa0eb44b3406986a61b840b78068a7a323d48e4511180a20932335c53b0cd51b6e36d9110a7671ee49d953cf81be037457153cd806e03324b9c72d12e5074e0a381d2a66f14ac99b53cb88f62dba9e4d35127021b5a9e3c22b0446253a9e2c5f90c554f0e34c84d50dad4f063cd8793057e1dc29dfc6290b053cc67988026a1271ea43d393992126099a9ded01f26754eee09f84ae92f74eec9de897b06a625029dec34d069e251a9ddcb1f12ce0d6449f537fa6fe0e841d3894ca6ff255c1cf896c9967051c65981f726fd4ee61f88064a46f004c91b53b783d2135c0f153138f361e8498953b59e8638941868f20a7671ec45b24f4b8b3218aa798c7a90f4e04dc8f44dd39e96374c2268f30a31706bc8c553b18f760f2a9d7c27d04ee0cc29d6c7b907954eae5198b3d07362d929d4c4cb0a454e9e09a8162a74b13a420853a388224e762da83fa967f4e742934a3581da11ba511ca2316162cfc1c98a34a7431ee45b0539f88f228ea9cec525093e154a9cdc0e900c9025e3dc8096a733017c9b953978c060a9a9cac22f018e045a845c20521154e4e074817700c94e062b79380a723006c00982551f760192788c3011e214e3e7938e21060a3c329c6c79b0f261b1c3b8538b96ee23ba99fc205267d4e264f3822314654e1e0b78cb2a6b30afc08d41d3873e4d648a981d2a70b0b041c182a6945b04cc516538396c211e45aa53818ae2195a516ca2d23b14dfe113839f26b2454c0e44a2d8b020bd2511ca2d14460e345804a2d873e0e2451653738f521e6c3d3879326e54df63008422a6f71a6481f5379813a026c10f49b3813a26ca9bbc60305454dd6053821ea25b44b44495373a0ca099a9b8c5ad0b6e0a0a9b7c01304894db60ea80d2a6d7121c8715369933a053c4e7516f840645ba9b3c6011f014d9627b904ea6c700f406993618042058a9afc4d509922e620e6c7b906b2073236dc6db0eb94076076808920394d7630182a0839b)) (q (ReplayFast.packedGroup 6 0x2e1a5c4cb8917d232dc2018d19098234ec6ab51858ab211dc51a847f130945fe39b8526a2b711b4237879b22fd43fe28f85210f3646125cdcb89196e156c2ac8b6b17362dcc35684f916e142b60d990fe97372fa403a8b890ab64bf451d85590ab62dac4f7814909f22dc4a428b9a971301d402184771712156c2ab84f716d22de449583ed18d24c4c6a7c4a10ad52e262ac8b8916e934be684843d1a71343e214842b1a2531a6236881b09d20fe41078c050a4d319e989846c980b1cec39f8582974f192440d407580ea10f4642407580ea32925c4cbe909f627e45d38b8897a30fbc2394ba78ab22d743c481f50efe0d648ad4b9b8f1207d40ff877f24f9221e3c481f50efe0d643828c6727d121ce076847280eb01d45f48cb70ab22e9c2878fd91a5e51cc4398c490bce17ac4c28b89151e27e4a27835b173521ce65b8be9174e143c69788731a1e10fc2208d51180a0afc7ff4873996e2fa45d3850f1fb234bc2078bd11a9e21cc4439477097632125e8cd0518d22f426a7c55b0ab20f941f385630002012c8568bcc9a5f3f642ad85591a5e353c68c8591097642b4a3b8001248a0f9a7ecc40508062f8468c8d4f18d300bc606c59121592e9e9478075996e01d42ab84f709f22de45c786b116352e86054842497371e240fa81ff0efe3f62401c7a108ca13d2377c3350d6f0d247f18b3480eb13dc65b80750a1e1adc26384bb18621bbc2208c048ddf078484246b7a566010c5f4880300ea0f6c2aa843f08822e6c35b8c0d0dde35725cdc3bf17362ec4634824911132e845d38b4706de2ea235bc04307b6200c03a8441087e4acc28785550d6e354460286ef857e520235bc3db100601d465b8441087e1454a3b88890fea1adc60786ef0aa606dc0f08d01186e00d41868fdc8ddf143c6218591215a103c0178035210a2ee235bccb728ee220c463868700861bbc2c885551fc218ac5be87470ed611fc35b8bed130242b437d902d011200bc5e052b3996e010c5f4880300ea145428783db0ab615547c0843f0882303c6068b9b180a1bbc25d8fe10c5615045b44871802a4d8203ac50f256651e4959850f10e2200c1ed841d07da13e45f48043196e156c2ac84771a32343c682840f097e2f34611804b07ce21dc3f086ef09ea085431a8473007a4cd45fe826900e951e640183db17d2010c2ad84771f022dbc23f897f1a32103c20186ef27be13d2959c5151006010ca3c850f07b60fb46288215256613d2a3ccbe9008634645d583db0aaa3e045fe86ef28f121c628784f710e151e62238fe11a351bbe2d786ef0b0521c627c855b16d22fa465b877f16fe0fb44f891c9165e21c42ac8d0f1a0a51dc9228fee900717f4a3c850f0836200c8acc55b09ee2da2401d47b088e14a427c8cb70ab607ec0fa81ff16e21ab45b98c43147627bc0a4915910061fe40c6948586b22d52a3dcbe9196e35746a88d1b0b2242b4017840f17c551e62fe947909ee346c65b855716f2152c22084c7181e078461b5479a8f213dc2ab854b087e111c30b847f13122ff40638ac8a8f317f43028557171a13dc2a487bf0ee14e9e27484c90a1e30542be84a897d32fa421f8c84a51f155c2ac8b84980317f42c14be9990a11046428be9196e162460084bb215a51dc017888517c63f3491984051a61300660084291a7d300621e84131aa23564a3c850f0afa41bca3d8c3697d332dca428441087a0afc2148c910bfa16246048be9180a12ec8569477005e30044424be98a1e305400a8021014a02a45cd855509924a3c25584c709da2fa49d3821e980330047e69232a90b010c220842917e23244203c5fd0c5e18cc01f90bf01423e0420380ce980330042028bb4a907156c2ab8559170a0fb45b654818c5e18cc32487bf0e6e1eb4959c6ef256551fe2bb862e99130c2c64454758ab615645b5868d0c921f0433b4043990a010ca3a547d887e3562a3ac43d194951ce2ad855916d5010e2209475196e15d42b885850aaa51f4a3f84bb215a51dc014802f006a22147e69233087e10a42cd8c371a622ec45f18d3f03c2010c0508f81004e04bca39547f8b3614a42b8843f085251e2a3ec59b087e303aa3dc4c709924a3a69dc50f085234ea947c55716f141be268906e80b3134494740438ab61564021805907ce34c2856c4bb07be42b4a3b54799ab2303c69f92311aa151de2ab85590d0e1242a3ac597195551ce01b900508ce028428b821f021e0332a38c0a1004d4e9e0ee93a680eb03fc03a546f8136028440d52338ab61564919546d8aae15640958492a8d71f1c907546980960f9aa33c69105c9519615d91b080eb00ac03a408d8b4e0124431808d1f82468a30dc7510b1a186a86ed0c50ade4372a31c47d16210c66093812502520c62a30c6c30d9215aaa2fc3c10dda1eb287cc61f21f13f6e11480711fb54ab605592aca50f1bac3924f99802e4a1a504cf9904cd257e504895f01762532504c0b701722822a2bc64b1f2e515c16a4e41a24e0bca71cce4d1c7210c4720545d8d3e1a6c3d6545ba5621a04a2cc0ef0eed515e07782a4a8ab1a5434987aca8a7167436c5451a00a1d043048384a89f01c44fc544d845a0e2c1e6544b8dd21b9c2c154498f061d629dfc621277d511e3e0907f0dce1b0c39250c7857645e2082c22d218e0412a22c16f0dc21ee41e788590ff2) (q (ReplayFast.packedGroup 6 0x2e2a279c043010a1c54235847709e61efc36885990b2a19ea279c043010a1c5427987690f8513ce0fd8085008611dc8c4877d0b321d9c91341fb88ee0214279866b0aae15645c283350f261e441f684f703f627ec9dd86b68cd713cc02186a70f12155c0fa877f0e02236442f83cf16bd13ce04280430aae1c545c7448f8eb644249d6446b891e155c23b80850f221e4c02186970ab211ac5c2448f810a11dc3c7879300861a5c24791db173e148c10184f3041e11cc0fa877f0ab21df4306876707da26545ba8b8b14862d344c2853927a913ce02186c7275633cc21e8cfc891f010c26a808500861da424787150f85123e3e086d488cf11b4233881a88d70fb40fdcb9b08e50216021847703f619ac34b808507da34ea042c043091e11ac2ab84f30086123c26a841d008619ac34b858103f611ac35381f50efe11dc40387a90c921194234880316fa472410281790c6a11fc59789f1130213e40428b7f02320d2489f934b111328f40a38b12900f1a4c34c855528aa3fdc92788888cd707ec23b866b173a2ea42b58c690836160c379880707f12ea62358043091e135433581fb08ee16642ca8ff116fa491423f898101da0fb4208847300fe02148854b9d87ba0f6c1ec8c668cd7123c23580430aae13ce26a8b78891f155c24781fb08d613dc5bc448f83f611dc24790ff09d2456a247c1fb091e083c23488070f3213ac291448f83f611dc247879b07da11ca247c77d0aaa010c0fd848f08ee0fe4600448f8d2e148c1068211100651520fdc46b0086155c2ac8477170a24bc5ba81fb091e2e2c36387370d9e15ac8c3841b0b062f442ac846b16ea010c2478b8b0aae2e140fd8737041e4ea2247c559091e2e1c3a3847f130a03b4335855903f6123c3a38557170a010c20d8f4b0ef9123e0fd846b0ab22dd42ab8b85008611dc2478a43125e192427990d1035223cc3a386d30ba219fa479cc050b06106c292448f8ab2123c0fd868d8a7a33f20fdc46b0ab22dd42ab8b850a82150c5c58a43091e010c235855916ea155c5c285410a861a3432488f314862e2c29486a70f0a07ec0fa877f08ee1d6c473880523c6073c4c28441088e10bc6248fd11a3634242d88c0091e715645218b8b0aaa515458c83ad17511a362ac846b16ea155c5c28543148615045c580430a5224bc35387850efe11dc5c3861308fe1d5c4c288e701da2014335841b11e62a3c5ce868d0d8a1b34a25856b244e2eaa5cec5590b8a454c5ae48f383f607d42ac808916ba0e9c4794b37868623944699330966b111c2208d1a8a771a5434b8b9e88d711ac29d86fb24e12cce2a991da8ddf06cc3a183828a7711ac2ac853b13f119de6a884bd1a3514ee235868d0aae15645c280430a76290c58c814d0dde2e2c6219267173a19da377c55908d62c6437783a116b91bbe3a3855908d6010c2598b330db21bbc32493c5170e184c6804b338086156423b85990b2a51d45c38d010cbe32aa377c5551752515229dc5590a762d7233bc559125e155c5c285550e6e5184a2f87ad16661c3419d8c1c8a7705240db8559125e155c5c284b30f0a15540fd81f50efe14ec5c5873728c22c640b2834d173a307438687ac83a70d340e9453b8d4e14ec247c3ad074e2c1a235c46b091e155c27c8b8e891f11dc3bf81ff03ea155c3c4804308d60fb433b84b300861a9c2ab81f50dde2cd42478b5e8ddf1bec8e486970dad19de35385950822019c4fd8f8506a62c6a279c5990b2a19da235c6ef08d6201c275846b08ee1bbc40384f308da106c1ed86f30dd61bdc3cc821b0aaa010ca2a80ed041e12cc29192770b06010c353878903ea07fc3bf84770b2a19dc20891ad00ce2cdc23f896f1762251259bcb37176227f2279c79909e6119a403c21b042a155423b87ad07da13d428c846c88d71e84377821508d613d4021869707ba11a4922856a8ddf49f4377847707f20fb423784730086201c40186970a1e30043be4807883a0f6c39b8043041a13b431a85230eda201c21f8447007e2ff293ec6ef0966010c23b84f907da11bc6288473250649f2959c20503c549f620e83db09661df42878553100618d4403843f239a111c0648bfc8efb4acc3be518592b611fc54a510b883a0f6c31a80270946200a5d8c3491f092eae2aa92b324fa2eac21f8bb0900f354468d84bd088230dc01e8c0e8cd711dc40d910b248a19249e291848a7714ec403866aa56710f42218d1aa4fb1eb428a877da8fa344a377c4770efa4acc25980430d4e1e242ab81f503fe1dfc23b83db09f20fb493e8b8f13f611cc9dd856b0b2a104403386ef1f094c4e2ca86d087f319441fc8472a567010c35387890aae07d43bf869724fb13e41f689fb171e31448e48b8d166a0d2438088d910be4fa45af4c0187b6166460052458086166488591859a7e10a468d51538f1607d41ab8662a21710b421f8d08a047179c33f4fd9835a009a233c20f08ce149a6a7c22f20452fa688583ca910f454c1e5407587de1944239404397d2156c2ab855908ee01d40218b8516da353c274846d0c922e3427c89fb171e221c5af4d4f88ee01d42ad855700862db42ac8b85290634ee236846f0f422e6e10a84f4808701d45f48cb708ee2e6c0218fd908da11bc3cd8b89841e149a021cb9b00ea11dc5c4846d00ea2e6c5c483dd008619246a78559230a) (ReplayFast.packedGroup 6 0x2494a3b947d077224dc0c689310aae1cc493f892b1222524c47c878d115214ac06e847f0fce22fc44b866721be10ec081822911f928d651a8925125f51f449789311fab0ee449b818d24fe4cdc495492f8c7a24d248bcfd5253106360c68936914b162c63185a5214d06364978913031a23f2380c22f018e50320c6c16f06a61b8445289210f7208ac9c3891722da0d4c3fc88d3031a0c34380491784561ee41a983dd07964be442c814311a61c0435384dd0a8e241a480cfad066507461d481d0914b229449c48ffa2222382452c913114a23fc49048a5926e244c2c085750da61ec449088a50dc24a2447e48a58b0215d42bf857b120213dc452490187421abc3d883dd25124d6c11587811202123c8c9852909ba050c2988916a6b7009400c83dd036e4d3c0b0935aa9370d441ad8b1ea93303ac88551938a86464a9a5cd3318833edc2058c40925f13dc497527f87b20f7437086e3290124b62c4884c92030f641ee86e10dc6240248bc3d907ba49fc9a5892d2392245a411c6911045525e0768474a92b13fc2a754938c7a18fc4929477122152463da8756a1ff11fc87f5235a46a50e2a47c2130f594106376832c90630c4c5d488311f8e16aa411c12d06de0b9c4119040a91b069c1bf44998ab2155c24c546b84f20992888d46b10c516ae2d59110a9171c94a44c7990ee128d61ec83db146945fe1ed83dd22fd521e32483db07b2521aa38c3d907b651c2a43c48108d928d62418a34a0b303ac9ca840b20b1455e11491568fd71edc06f847d0c7a17143f554858f420b52a41c1b70a9d520648c91c9125d51f649b87b71269240e7c48f6b08663dfa480c9012392240a7edc7b70b8a3f6aa3dc3db07ba4adaa3cc0b51b6151de32a83d907b603dc23a5475841a08140f354718c9211b28c9c1a9232524ce29b852b1265118607b8460a8cf48840f5544fa5de23d409d88208ba315bc2bc85d11005512634f84a893db0d6c1ab89ec8a331eb428c9434a88b1dac3b287ac8db70e6c36d5435a8ba12ba9edc5110e894f562fc85fb0f594ca69bc9328a50b15bc94253a98b321a5c36c5375a096160c2ff8776933f4b3c4cf814f13a1047689e822f043e047405e8fbaa6c317e42ff882a965346449be8b28a4d315c49344b298d020b524efc9df16520d0419d8b0aa66b1b0c36485829653274419b89e895eb464434049df95ea277c1a68b28a6630a8c14f860707054c3613e91f4a5d31f04042524f8bfe493a96bc47b16a946262be9188a55f11ec54052ab81da039c211527d8f7e19fa938c0c110e1499e15c9324a21f1e443d0867e85170dbc887828aa49f4c3415080a305b149163b69226a44703ac16c52098f7e42428f6c47f23d90b9634482ff05c9426e84d81549f273e4c82a51e98dee4b5a8f1c48310e546b63a08386a3130a444765113889a3a52267c4cf2225461e212915b255d145630285150849456e95688250841454e052845f084144be28a9430a2331f1c95151138d2e143c257510b849e0b6287fc225016e44622d4c63f08fe16a4819500f871a432a7f8c3411e893f669e88fe29fa715c42be86d8934b24fc04489a489a7143c26942df85be3c327c8c55f225d3e1627586f89eef12cc0b294129a7b1ecc69e4f378ae618aa771c5990c5d373605d91549b33093c1b54d698d0e04ac9114d3b9cee3a441b78ea283e7185c9f14107845e079a080c10103e6041a242c7b710b2216c46988bf090a1c12404c3bb02da2022697cb7d16d211f44c04d0f93fa11e44f74cfd81be50d2634c6f106d60cc2633c4331fa531262c5841681cb403c0724c1d853e028c9ba4bd19ad236625d8cf771dad2eae9dd91c8975304b4a33442f975210bc76684351dc510be21784411d952ea66dc8db3085236da5cec5fd08492e6e11594449717482410f4b6f9d6e36c42208ebc96d72dac6e48dcd0852372a5b5cb6b1e5610bc7944b6b88823cda5a6c58f0b1616447c84b3586ae444a596c6170c322e0a472c5770ae217ba446c3c102e647a4403c6ed065d200e7c686788f131f2c5fc477d845608b44a2475fa7b6367c0e28db085cb169c189826d0b9622ac7e0882f049a002c172475b846a023c3e246b78f6a1854a2490e88d1b1ed41a788cf10b21d7c42b466b825612fc24bc687092d14ee01e91648a07037440644f3912e2232235c6cd0d8a160a1fcc3c30ca61eb20fac22f018e07a2042cf8d0cfd010e2ad808507f228ec0fa804288cf06c47ec41ff806e51c20fac5590ab62dac353878903ea07fc3bf84f709f22da45b889ef0292521497443f98ab602142ab8b6d08d615145b985430a52119c2ac8b6b00861a9c3c487850efe13e43688b710a0627bc2be86950d2e4a947c083f90eae23944698701066a0d247f18b2c87f3111c1fc446b808602142ad855716da14ec0d48467124a15645b5855509e61df423586f303d20824117897f08fe2dbc27b84f91f1a07ec95586d089e7010c042855b0aae2db429d81a908ce156c04289250aae2db4021877d1a1e11ac2bb8f811a5d11ae6028c010a490f963e383e488cf491402185990ae202147c084670086166459a4467981e0fe621f8bfc83f71f043df86d0810b010c04281fb08d61e4c3c7847709e6132c26a846723b6148c5cf877d07b6106c10785990ece19ac1fc85828cd74eac2ac8a430d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x16cca35544186762c9a84dd195180534de01a909a998b157c2ae8cc5259234daa1fc3fd0b7d49ee1ab927aa0cf1c648354ccb8d061a1c34490671995460e391836a833f067c8c1542b88fa2da2070c04901c14fce2be85730c5d4e469c88c930862321a9f2c12b19414e469619390a7c7012402580e0a77f2a643578a96a773004c83d53918aba158480a93911a3a113c5ff53918892112c608538b8dd21b9c3d090f923c945ae3df916aa70f11e4a1f4ff9802a3fe29bac03722e146562cb919485171a242c687510bea1afc463881f105e0a2a48bd20f04e2245a6b4c30b031235a29b6c12b097a12529afc1b30e8644d41c186091fe642b29adc531163514d6510853516354d3e2278ed4a1f7192424090faa3db1ecc30991eca6573f044568c5306224caa99bd1e906c94cd63098f44a0471f04811532ba422172a2dcc16d02de16e2974c219043a0192030c5950db10176030805c8bc7178c2eb8582a5331ecc357834f0eb2442496d528983661d0c8ed84ad070549fe05a90f08c1302ac30482a2a47348e421286050ee90f6e31e83daa46b03d401351e183fa06428ecc0c31a65472e06480c10c69465613f902480030004005815684b309641f451938e6e1dc28c5c09d26d9341e33c88758f421e4c39245cf84ea341c12145cd89a241822dcc8750b55158e2e785630b9913ce2da85b882e313cc0b85189869e478200cc01925d1460600c9374823b006408e517f80324cd28b9c019277d174600c85d0a2db00648ca515b80324622235c01908d507fe00c81fe91e700644794c0580323012401c0191005119e00c8466810b006404245d58032175289fc019227d44f600c913c8cd3006433445dd803217728aac019288d452600c944aa20300648805147803251828a2c019285543e600c90f89e630064798514380324512888c0192315442e00c9142a1ef00649c8456b803215aa86fc01926bd2e6600c8b9896f700645bd50dd80324602861c01923b133be00c8cee9ff700647fd504b8032412a66fc01919bd42d600c9146a14f00648b95093803243da83fc01920fd3e3600c8f8c91db006447640078032001a814c0192051404e00c901283db00640f6500d8032403240ac01910293eee00c8fba8c6b006431a407d803201f2013c019004d160e00c8582a0371a048ad8def28b112162e284849fdb1e6c33f4fd58422523a7c7c7b322913da611683ce91d71ed4475408d84d602326fac7371be936de3dc8db69dcf192c8854e71845a4fa20d6c27721b901ee0d6807a9933010c64c4d0b8086342a5ebc04317ad35260218d489a8f010c6a34cc78086331a079c01901e537761dd91ca9b9b4fcc4394db786b24e1a0e9c22b03a5025e1ac80969a7b1bc49c54ce9869a4d3a0c9c35b0325319e1dd8ce891df1bc44774c418a723e3a59bc5b721252afe07a93b882970d040a54a35904a406a49cc0ed103524de2a281f4926b051c703493390ba214c89549319d2e0dbc74048eb871e50e2279c4f311d524be23f8d3c831f01c40c7492b95ea376a492c65526f924861c1837f0c0e4c9248dc70b0e2a1eb248cc1e1014243ca489c66f0cea5152488c6e90b7d243e103820f03cd24269f28f691dce10a476848fd890223f2483c26f1bb91d7e3af8e7091fb179c324815a91f3149c29087370aa5226e44d83a1073e290244dcb17074e287a398cdb71d961134775472f845642d448445818b220f7a1eec04b18910f6e30b909686db102c20a4025845e4eda011c7c121210066011836d0e3a008c00c802509f6059c49583dd16810db61b68ea506da0f6c7548435086636bc2bfd2211d6505c6372817081cb18fc07293e286db0db447e45758f8217a439244158bda0a0a1b6c921069a244a0c6c6ed0661008e011836d0e62008c2ba8581031a1b5c1ed83dd1dca0f6c25d8eec86db0f6c765402380460f6c1ee836d215a246a1b6c36d290e24c420a892487b33eac6e8436d86da008c48d436d831a15d41ed83dd215a0db41ec857f0e5e152c8d591ae8e5f15fc1ec831107ba0f6c8568731031a16045a0854b010646ba2bfc3d907ba0f6c856818d0a910f661ee83db215a1cc40c685810aea0f64368893311f10f661ed911f0e6206342ba857f07b21cbc44d862f057a46ac838472f87ba0f6c856872e87b30f741ed90ad120d0db61b683d8920f1cbc47cc3dd1e0a3be425d8ed086db137c1b6489b87b6225e7818c671dcd0f661ee83d929011e363cc87728e5f14ac498450d833614cc1d18dcc80471cc449b80230a6e1434490927f0f624cac59b89188a1b0f641ee91c906d9008e011893887731cbc7ad8f5308623d8a1b6c18d09f9008e286836d28f614a48bf8195126e0ee4011836d188245fa286c36d07ba310c483402386da0f746218907126e14341b6947b0a5245fc0ca8921044e0e340118143246a23e2011c38d0e62008c1b6801907ba310c06688f907ba02dc55f4731831a24aa2bdc22b27d114363dc89208773248405787b9071a45521b6c931077224841b6848706da24dc3dc818d125614ac24088f908ee1efc2c085750afe15ec492850d10fe226c488885f289a243c204944086db24dc3dc818d125614ac1b685810aea008c2bf857b28e224942868fd51136190442f89111fda243c152944d218623e20b8c48d02e10ee651a8935125e) (ReplayFast.packedGroup 6 0x347c6aa812b19ed06160c28c030b2e0104121855f0bda13f20c2c091162605140268185289a157c2ae81870b2e41ac2f68243002e12ac5e88d67032e062425d8c24830b157c2ae81870b2e013483585ed0486005c2558145012227240c2819717a1061e0a2804d030d065e6aa8c331a222f6c0c484c713e10616048855f0aba27244e6848d139505160a28cbb195905169c88ca709aa01342e0924b030a337402685c1249606140cb9391194e4bdc688814504de1704925818927c600b403b87d91f82314c18987dd0fe2091c0489391194e157c2ae812b02a206ec0db85870a9a1db4669947109f906ee0c4814504de4f8c016806b00ee1f643f08fc11166314c2e5834313cd065e02685c124962f3c0c2c14500d64e4465392f70abe00d42c585cf030a2f145ed826d097a1f2427e4185806a01ac2af93e304de13f437d905311621f7c435807711c2062425e8ce6809b06ec134827f249609d40268c87195a162c01a83d1046601ac19a80912722329c2aa8bc317464f8c41e8cb9098e160420b886310da21a44328fc111061fd43f088b9115a092c62980770b96172431f80dd0dc606140bf86fb0dfa0c6483587c502b213240cb8ca1114e4fdc395849684270ae48a59324837706ec2b085092306492c656909b0122082c109942703c62ffc67a8a03179d06ee2b08509125a426c9c88ca7037613246378d1e8ac314244969183249632b484d879d0f2a00fc8f9944b1a3a33d43b88d1f0b0e1d440489391194e15742a78549036e13244268d108a1324b48c1924b195a02449c88ca70f3a1e542ae8561006a142401f91f30ee22edc25984c9202a153c0db8c8102b21fc443488e117ca10cc5ea4c81825204ac66284331aa531e615c903c97e704ac43687f5290605625dbd39125ea329a284c92d0a122f942268bb68a1324b42848c1117e610d46a04bf3925a2fcc84d8c7903774e44653879d0f2a082c109855d037531e62ae856123e6141c00a857d084d280e13781c1140514268c1924b0a12460c656924b17e632042af855d18f2048c2558ca098f3238443687f5006a02449c88ca70aba31e2640c03501224e44653855d025612f4470886d0fea31e6988815898eb04ac3ad4c3b8d0e302a5f9d09b125a4e4465384d5187524b68c1924b195a426c9c88ca70aba15849608b2b28962fcc4968c750966132463c88e110da1fd4640843519f5320604881c127ca056263cc43517a931d684d8b2b27224b34653492d8416084c0f18cad28962fcc67a81c101224e44653855d259a153c26a84c90e8e347c4968d1098df33d46128bff1a3a326c6884c578b2237ea61dd391194e1574105821303c61e543ce931c987315e436b49a981222f3c7fa8be6833b067463349a7a36616aa3e4c6fb22ee0f7a2e7d39109aa329a048c9a92722329c61c809125ee4b8c66a4091812226a463a40919872269c3ce82130aba158404883850b9e09fc2cb8243002a005c01f82f725de15f46098d1f084e10d46a145cf8f3a084c04883851872173c9258031187632b44d3909b0f9235546378be71a3e368c1eb812b046a023c9f190b911c130ee4d3827d261a4b1c68f844d1abd173e61c89a70b9e4c3465c45cf8f3a084c0488385187232b403589a721361f246aa8c1318de2f9c68f8da307ae00fc91088e10b9e357c4318c571f82302c13791a30d060c4417947c9934e4e4465386990b3a31e2048cc39134e426c61d8c8119721a64986859d284e33645f989a7261a09a45e19427195a01ac92592f327c6324c04883d50062091c10e87a705b208cc34c8ca102561f247e391a306220bd40109465262d3366119924b195a4bcc121944b002e0bd41888bc319422fcc64993e318a60f5c0959296990330e465c89a72722329c34c871b09aa486a63cd2ef05e6005c1218361278530ee01f89a70f4e087415c8245207a15c413a82d924cd30e661c830d190130e64d3909b1835308626a86d8934f269c63c49a993520c044d38303184230e463c4c21987630846014c39a722329c925871b2642135490b84091872309421f8c2c9353269c4d4830519b2340c41ed391194e135441e4cbba722419c6534c4d80264632610d19519e126a64d38cd91842465492549a7a722329c4d389a918ea311c60d83071901311e02084db22c926a617d8c80934f51ac623824728b2269c7da82ff06120cd402087a304320cc4626879d042626a465d4fb5866a51ac4d3804128b21e8c10c8c47048e0cc4626879d0426340c17d8cd5135304cc8cb83850526009c20192e8934f0cd43d18219188e091c198946b189a3ed4a3b8be7289a09ac4d38337135151de185830918413ed610c946b066a1e8c623824706623ed2a2cc3350f4608646238247066251ac0b58fb58bda3ed2623d46b28ee0c2c1848c2128b2311aa3dc01304c551dea358c5728b251dc61d546ba4960c2c183946b284e340aa35d24b061651aca3bc3071a0551ae92582fd060e167412383352722329c26a946b197651c69c88ca709aa16743d1821906621e9c3ce82130d32514c17a82f3002e0e141228243052a45fc1418405122151ae36b86991975518626b8bf8a0cf13548334dfb860a37ea070c271005a01dc0df80e0a89b33c4a268c3aa8b3165c13c9024a89b06245f3544ba89600d40178bbaa89730940168bcea88f)) (q (ReplayFast.packedGroup 6 0x341e3e08d06a207082410d81169fdb1e3c7f650e7802a15c412249f3a59e267c4f950d3a24215cc98450b98f3a40fa12fcbaf04bd06d684d87a70369079611781e4a16b0ca41908282a15b11543ca50a7925a238a84fc0411459426e089810b028941de94d84a8a0d71bd40c34cad818632b2833c41109f24e72389c7bd0e25335611e823f00263352832d2912675413632583c30f8245240c35037844a256a814c18708aa1bd41324ffb898625027f0c941098e28ba7dfc141004d3ed65848f6da882279a39ec5fb0e7a160a7accf910de6160a152c57d05493d561f985be9db71e8c26e4e4f89ee28d42084e49a2fe21d248bc6ff122d391626585069c831e8c71dc13920b938ce27d85528deb1bd437885829c4f119c2924dfb89de3e726d1c605030d36563868717030d357e92782d49aab17fc2c14d53828203ca6a5c3651a8b1c4439081869a87499c2b890169a834ccc16c4d258f2e1ea433c4d1fa2220e1268ec6330e66160a688d1490e490b9637f858905c934362df900c9a0720f43fb863299f750fc8064cf58df21fda678cfb71a65339e20884e909f93396204811a99bf1a046f44cdd81524ac21eac3d307aa3d5266cc87523c933562b7826499a7091c00f855d065220f42c14ccb8a9e154c6029300999313dc2748cc591f2152a644cf5919123d3a65dc247003e05147dd879499731ef43b84c6f8b3631ba656c265227a3eec0a241e7840e079a653c7990f1e1c92650c1df03b205122afc55f1fee15225fac0eb0786030c0d391af0aaa42d45d7863517e9326e2748f9c992716649ab4c899eb2322260dc6230f7e23743b08c1a85df0bbc2c14c899eba10c47ab4c87a2920c62640c7670f3911d62cf8475091131be9b0862e98c31e742c14c33802e2fb2616c4f907f52f2e02485a71795309666f8384983f11541334c1d8f4e033a60dc4550b0525362cc8632927f04cc01347558e9e1d54763493b9836253449f814f127525360a4814d1299306e4a18969028e254214ec2e9053a009a609c63509e9304605481449807119c2914bff980a147a5fdc1c50eaa28925fac13702f92c1e2bb82a695e31e7c29249cb960e272c1a08af097e70f4c1eb8eda97db157417a4beb980a14925f3c8f5219a4b225f2c1af0356009a5edc5cf23852f567b68bcfa7da3bac2148ed4978b0e8c5874bc38f8217a4848433ba26a4eea16fc33b05bd2eee038822906aa440c7384b8988361cfc5c48474976f0a640d791150eed2ebe02f805b02892e8e2c4922e97170ae49724a8789a24b2a53fc68726d9282613881be940716247df49eb88f22b0a4e6c591213d0fae18283ea9103131c44090370b0126be01081669353136c90c4947807222324a0c941128e39242608e32928f12d425b8e3a92833914727493d8e721dca381c0a70289089e2e2835b0e05062e113834d031524b621184210c0a148a284c1130a1101760d9838507061a044db90ac809b013402e491b809a45c2489c04d26e913ce02684f291bb013448948c9809a246a453c04d1c81223602690e6910f0134994483d809a4f5228cc04d0a31205602694348fef0134a22411d809a04723eac04d17151c7e026871e8f97013460e43f9809a0fe23c4c04d0f111f26026888c8f5b013453f47a7809a4de23d1c04d28b91e7602694548f2b01345044713809a517a35ec04d17f5173e0268a868ac301345f6455f809a31822aec04d224d155602691bc8a1301347fd4139809a04e2271c04d214d125e0269128892b0134826448d809a237222ac04d20c9001e026800686330134814421f809a1c4a10ec04d1fc108660268814832f01343e54187809a1eb20a2c04d043d0246113838d110e41da035c04d03aa439a027c589032e1af2026cc87009a10a46498c87009a110421f92c3257a3042026cc87009a02449c88ca70816013c37d84fb00d6351497b92d525c6352c0c38c2c80d7013c37d804d081e32b4035840b190e05146a5883d284e339413690531162492c43584bd18c5051602786fb009a103c64380910d0e4fbc925404f990e01342078cad0b1610142058d25175e019c0489391194e157c2aa92ff185a00d40a284fd0966135426483df1a963514431886d10d21a1c09587c711061fd445c8495092e056464493f709c6066c11181910fee22543ea90d3009e1154450420b89b606ee0f08164830f332c9f741858e3213f20a2c0912722329c6ca8d4525ee4b8c6a58c571991046634882e681c315cc2f7404d809a06149c884c9194d013602680e119ce4e44653855d0122051402680e119e20614259868719ba164426b944b0b0221a445c86bf0e8e2fcc60f40e1837614240c2848d030e12cc0a28119195a492c13880e1135e1f8437f886d11c2347a08cc187009a1e9c10c87950f46165c2048119165619f446a8e75066104660a2818509664e4465384c909ae14242b0848d030e08741058119063203fc49e894706ae250218cc09117d62ffc6098bf5063115860488c2d1a9635147138d0c8a1306149c88ca709ae12340c48c1a891b05145f38187030a12cc0489391194e132426b944b179e2f6c5dd859102561a1c4f589a906b60d6453c43198b2248f20ddc4fb0309065e7e788c8830f061427d9391194e061426484b3028a013404882190f462c7c4e9833104f232b492586ff17ce) (q (ReplayFast.packedGroup 6 0x5c83654a388ae16f451a549d863a1574a1a549b9dae3bb421a8dc28b8f162c2e383dea4ff1c3441e846aa31b3aa46d784351d4917de2fb825898df121c63745098216142288bc3a324fd35a625f8d6887b711e41ed428b86060a2a072c47901c93fc61158ff09473185c88b442b88ee10aa509ca391425085e10b918c974700d45d14881806a22028adc57122b528563db8a14a29f0ae48a74d438572350a5c4c64d17112ede0778bb680f71cec03d547d810e02040134455848e11527f8c63f1fe11ade1d286b6a5f308ac97c499f8966267a07ec26f01f9517e958842e9227077c0ec8912a86b189487c8f8d0b7d5066a2f853714954b36a2f8a3ca4f703e40a2507b806e41ec04542ef83560bba515ca2b28f90d1e93d8b25068e2d6294bcf611e9e131c7164e259e5638942638f42a17b1a64a1a43ada9360eb41d083a7144141d683a89e716120d4453c5075a0ea0d341a589aca0eb273c1aa8a609ff711247784fa59f760cba7b5cfa5293d2c367b5842b88562c327b9c4b91ff63dca545c92d17a927864f08dc1217a36e24f0c9e11d9a29de2268ef493c3111c2208ed4890f121c4f09297018a4b342ef8242945728ac21e84431e65278683a89e0890f121c83a9419023526ae5458a7706b226aa97fc66d0ce216cc97f5075a0ea5272a50c1c114393c86a3b8f20a93f29e454b83591359527694b8625259a121c862811a875b2c241d68a32a937292c5b2839f1641524e5ad83ad14614446202811a96e72e445b98ae910fe2d4a3d8d11116c9123e3d8848ea91f2c6c5888ad510fe2bfa5f5c5270b9a2faa7a0c35316b13cfe1a7834d13e928ae7a08f2b08923cfa222d361145611146e445e985260e1a2e8c5e90c4e17427dacfb5290f521c4e7833713b9521e1a0834d15e5520e1a08b2e9e7310cc79c54819e4a3c8421f8f1c85df0bbc1c2547d9e923cbc21f8f3ea8f704ec0a24a6994d226aaa3bcdc708823c72a38ccaf089a2fba4edc355067e276a5fbcced190611345fb546b8356426a619cc33048551963e0872494574d8479745a39456168c58483931679168e2d1839f15fd28ae51985a31455517e29c853d17012fa658489cf16422bfc115838f0f6a2fa2a2ecb81168e0e3c5ab52e78f6a4b9c4675459801251568c9854aa5a3301435242ef852a0bbc1c15075857e4a5a798c7a91e613dae7bf8f6b086a37c25ffc7a317fd3f8615c904328a51c6e2ee871b1bfd28be5178fe120ea25026f6d2d10a9d379e31a84e900c92c366f38b0d1bd94c061d08a54a52f4a5c9804f918c461efc83f900d1f2133662f48cd90ba25164a2545d18f7e34942e84cd98f7e19fca2a867a8ba3477c2e88cd9091a45faa2cc247003e1efc311861d18363442a2ac64722a904564dc8acd06b22af2086c115021a0512a26d3270031512e8ae828296a31efc123801f16a13d667ac8186a88b284c552532d8f821742980c4872601284e509932d15814c0633d9301171d4d16115868d87421a32980c08926024d1452954418f7e1dd2a1fc54b121150d634b8140a817192ca05542781521082a0dcbaf04c550462ef8582a81f02f40618026a7ef153c47153eb9656046a9a2c269090e4fac2ef9344a7d7121c13489e127cb166c9a253e388ae1042509c3a1073e284a1e6d2e7079947063dc83c884c3091c1308455803e1152884c7b50eb244248e0530185524b34980859b090e4d126f3cf6b161a379a9eec4670a412bc61088af0a7ab08340568fbaa72328e450e83a514491b462cc86d0a6f30e140d58bed07014dd63a185249bc70f047dd8027028a04ec1994ba188ce2e825cdc021256100663e0910f003216643924a6b935a29e41a08a6a94d329dc1a08a6888571114215843d1bc52a763dc93ea95232a4c2998a06951b2a744d88a7d151a2a441ac8b9aa6d714f45034fa5a9363e927aac6f31ea914962928527099241729b0d41b1e7e11046e84f319e62009c09c8b98a6af10a47545353877e0512994ceab1d524c862148ea4a603121c980867aa63b45fc3b853178aee0fea5e5c26f179508fe11f823d0ade51ea988c56f0af21b426b4c02d1ad14c061549297a59a405c94b4ba9956e2ea27a6c43f085a3d32737c04b009239ba97fc3c10b061bd42ae93429f4b503c4f34dd99bb210ec7d252f7847e08f42b8801508454bd67618d7904de396282acdaf1d660ac47514f939f264f7482a52cda59a48849b552f380ca44f25a8c25716a14ba662c82ad195d2f166df82b11e0d2e3e910811a875f0ebc5e24a39873a0ea41d58a3896a31874311900d20d52b9e5c78b7116a221fc57352e38f7e188c04242af9cf636cc1578ed4a5ab162c2c38ed4a59f430c69152cd81125042889cdad22263a7a4cbc10f132d4b0e37a832ea343164c3194f97a3423e5a8d9d1b316394af637a83329db71e7476d5297890e4d4a24ec49d0a9d492e539872d1531405e2cb9016942b1ec45ca49978212065c03e414f942a265c0a789bca47b165c890522f907a18ba8c5c03d231546f63cc91bc9bdb10a46f65081a1021c943768266a42f04e4258513f817a44fa8dec60b0de946ce4fe8147148d463609b8bec8f9b1d0c3e651778f7e19e28b8c59911ba1b628a5c5bf0b0518b62cc92690c5944a63d380d2a24f1e748d251158f464172888cb090d5e2d8a85ad0b517d9) (ReplayFast.packedGroup 6 0xe745314f339e723d2479989e69e930d4c1a68b629bab529c6ea844b089a3d226eacdd508923742505c1eb25ba00224b0ca0b016e2582a81d1bb226a50c2a80d05b226a509aa7fc4fd040a4edaa7ec5730489386e181830d1c353ce658f8b0906b2273a799c34f13fd2136186884c9e533ccc79484491e713cee3cc85be809b05740ea804d004d3cce7998f4908623ceaa7dc49f173d29761d583a514b953e636386cf0b0553ce06480c122013ca679784371e5152e63d380cca94f3ccc797844f1b91524e82083389be7112475749ab935637cc4f2835b16b150fe3d184a8a6271e7498953d9852a160a9e5cfbb273b028414b860a94d700fc8314339867229aa957d2af12b521363a8884ca6c302ec05c8950a69f10c47755321a8f60bd296bc27117890a6e14d82daa56711cc07a90da95ef2bdc75552898cbe158a940c6f50661252e05d80b91295485e32a80f705b547de88d858295db1bd419649c39daa3adc1588db28fd700bc03946c180e208a43f546bb8d82159435d44a78c2e3aca1a2c3db16e10cfe24184a686730ce41a289c7067e270a1a2c355068a2bb28fac13b0709268ea3d82f686970d2c4d14445888a4d8479551f188fe25aa8f7c56b08d946f626a8552a30f153c90b84dca0db28f45ab838d168d40d69f483cf27422e4a7fccaff071e2c8244dc89b29262c12586c3a117010e6e58694b916b60e6c59d4fc5967a0e545b24f8787120e845a94de588fe4f2a586d4b9074e0e345a547c9a5ae25da215c42b161a1f246f24c41988228f27bfc47916d12c9e5938b5f16ba05c459e4deb88f22c426e5cf871d1e3dfc4118f1893b70084a79814492371d9c3b0906a922719549ce4873a55a11c23e4c44b1bd5138610692b2823b11c47ce410fa06a4e046a24055881e015203fc4670a4d015602a807f023a4d3c270810f23ea47da087c109021e53e2270c4e1023a01549a78109021e01fc0888fc509f610148fa90c52126372c43a85710f9204e44398b411f02276c99444e1823a0d8c3768055269e0424087807f09c200dc7e280bf1bc5058e32f8f028117197c70b40558816047427d934f006e41b402a8163123607846419281192d015608e84f909f64d3c01b808b00aa41b42708913031a47d4862857305ea41745a089db136a2c4a489c40b023a13e427d84e1269e00dc0459237269e00dc045805506c60f0483689131ff2069c9449451121142566418c17196a22046384ff98dda0ccc9ec90c498d33af477b8e971d020a2c77a44e1823a4d3c01b80570116042408781111f8a424c27d840509c21f248f794a7236a0af43408bd489c34d3c01b80570116043c08491f1212602fc063811109c20ae4a5344e1864613848c3943e928f1e848de42e78ade425208ecf6b269e31a4084810f00fe04741b38c771d623a942c58fc5018e251c70280351d46424c091813928f652ec7568e9107be1a441808863105e0b9c63c8d3a98d3102c7b5811d06ce3aac752934f006e31dc7fc80cd122610f47574ba9975613f23d6c2f726a21eb208ec11d07820c449a78c6900fe043c08480c7128e0dac7b58eb11d4a38142c580351d46424c09c947b29763ab474883df06022ea296fc4f725bd3dce7038ec7060a3a4a754ce0f061a3bda634d34f006e022c02b8ff91f7641b41b58c690656440417b8799246e4d3c63c91ba823b0dac7b9807f269e04447b58eab02120f0401b811d264242fc75454f9832e503c4a3509d806a4272a7bc635080a13d2a3dc13728f553d69178630923700dc0ea81db1235535e1168f8ea0f724b44844fab9c0e3adc76388811d253dce83d934e945f065c0b34941945e25042628f729b971e943cb872487b33eac1ec94d70862372aa79c333035e4bbaa78c601083d53be2a987309c23382425a8e10a9d73ebc34c9353827604dc9a982f2a69f102ca7549d98c0210924dace051d6a0c1474847318e6236cc9a78ed08e631cc4224844b1b811cc6781844d1b790d46340843a86970d441a589b4887710ec398433986a20d2c19c89d8a8ab51542a954ed8f7a1c92a75d2c713c153a634c86d89b474d443ce46018c02368aa73c30d1e113b867709412a9cb0bb41994ee18a1e2d02705ce0b1dc20c3475c54e38a1e12aaa57d4af006a00cc6cf54638e3a40e27b2d2691e9537966f284391ec9471e58e946312d5268e8e389a29fa73f4c7a5534986b24d22a70c71306c5537e3648318a9bb181c3018d94a9b71db431654d987821bb441e527f8e2e49faa6bcfab1b9153563148d10a6d74dac54c54d38f7a3442a68c7bd0ee541ae1e0906aa2632ca4a60443b887644c46e054cf8d020b0221dc433087553369be842308421cfc6ca4ab7956e0faaa65ccdf058153263db90fea98f102c4f054c58a2a061a21dc43b1b65530e2a281ea84bb0a4412e4a69858229a492654c1a55a1bbc92652f19d8e381c2638eb694d31bbc97840e18af203824edca6913b62c941a289e4a97f3ad470284c71d4952f63858715107a3d2aa5dcea51c0a12f475654b9945229041c78a30a96f08240f154b5a95a3af2a59c56b08e552c682582d8a95f36cc0188e08a95b36e470781c1295548be2cc8767245d52ae7668e971dee220470754a98aa6504aa3fc56f28fd529e8f8805723de03ac16b425d84ba160aa52c6f522013cde2be8f36a0db)))) (q (q (ReplayFast.packedGroup 6 0xcd43a3862120e225443b2876b251e1bec38884f907aa09d41b08d0d0bee168ca6184ab004230547f892bf061a526a2fbcf731d8e381c8448eb687ab41c4244882508a60d8c121906b0026005c2b5845d1b261a9425585450b460f542fb528f86d6467e13a8b3c92a307ac3af9413162625447d551698b36067c0b289af0082491c0b3801d026604d459e87210e2213e46868411233e4a143159227278a0fec8b4883ca33f310c5ce842ea18345cc80686a49a1b12241fe8d0d0c56489c9e2883d1e2b086c7234d0d9a1a1d9435291730ad6244259ed33709f917de7638ec31af239e47498e591d723aec2c48e6f046a1a242d385f6956f3b1c7038ec31d6e3a4c2c48ab707bd0fde94993d4833f067c2cd862b244e4f142fd8b3d07ee54542178e47a33e12221fbd50d1a8a1f0c1b2818706420e041fb4b3d89ae447a1fbd3ab2181067e3148621033e1d9c59e921508220f04723419f833e3aa486085a320b606bc83884fb242a0dac11c8275251e104478a82e922e60fdc013528f8912168c838905b05d20c7c0d79352a18312cc7618d791d6e238427d921510c60dac1888fc104ea314c72c4ea98a8e07aa499cea91d79067e27d86290082491c9eb84d70f1a13340a1860d066a0d94a8e913b1886547c0cf8221844243047784221a82e36cc21e8db8833f11dc1fe84f712664a3c1109301033d547e6d88eb708963b023ebc7d718a554769699047025e0ccaa8dc26706c2098aa8cc59b008205940b381f5026a50fc2a451f9a3f24af293fd2851e6e49fc81f550daa1a31f295ed269257a0d926a9c2d3041e08546a95517a3025456107820703c553961b58365047209d4a42d48529c94b3e0ae815f259d4f5e16a88ed05a61e843cd80f302664f5aa89c9af02ce3eec0998332a9cb23b4169821529ca03caa88d0432349543e18f832106fa3f540a2550d877e4eaa6f2c79125c1262e6f2897f08f2262aa85c465082148d64c7847f172931d663a886281e303c491a49339266057c0f5550988ca4b02980cadb2a0d3c561759070967b1b1c2448f1524292b6e1c48ada833f25dc56f8b5d167a279c5af83bd01ba05bc0cf4adb95b64c045a75507963a4c0456a478d8f221e32448c8911e893cb679692c0973712a482e8b9b2535288e22a9172942f18fc8744951942e288c31f8950a10f16042c89086947f07740eb814492a3254451f839f07262cea4d7c015135d541628d91c8a7b71d9434f93da947f28fc518822d1e8925464ba8951071a25c2a53c3ed09f9512689a839aa87f4a149138342a877158481653d99e6e13e483046a18d4246ea7f8cb0915e62b544e78ff1163934363148d0c86fb05141be89a2a7ab3eec19953d389d250fa686c7730f3634329adc73728914d4e55f80269edf007494f4f678f464182746cf171d1a3dbc4118f669fbf3f7c5cf5321a8762d6c1c48b4a9ff33fe47e2cf871f89482e5ab920b071244ec5a34b0d961a2d5a7fccff91611278e89a93bb13c53f5e29c8a2093c70e041bf869f1fad27764ee89fb13c605c44fc53018c7e3d12295c52b0a722912979d35b164103960728b56a4532d5c8368b7d270e2da2905cb57073e28f28fbc739114d03965be8ae516f203945b451f18a562c6a28dd3bb226a23d209ec13d0a35140e1de85029f8702dc0804f719ee20bcc9a888a69ee30e149bc820f26a24c8278ac56b123539467e185aa9c8f1b1c3b084f322e51e963cc87a10f4a3d6271bd35305e90cee19d92289c5f13cc2c14c1da3e22c72570cfe309ee2ea2302c6051f0126fe5698ae106a626fa5acc1db18392cc60ef81d9110d2c967288f711c8e12ec71b4343980a149a19bcb2506860d3c19b8b30964b0d0c592833d16b12bbe4b180b7141d106e20d86f486872c7c582834315dd3876717830b05fe3872717ce2f05fa3c5224bc49727b235a26b2c035005e3592898d00d0ee11c0e6d88ebd01fe35e2051c0a30e0535a624b91f693eb1bfc2c48d68939327d44f2834f13913da67528daf08963aba79acf431bae110479a4f578812278228cc4eb0a3124ce7d693b71f424bca2e3cf5712661f042e390410dda1c9434c8f69226200641fe9434a26324cc7ab85c720821f0437687250d3216744014f6985061f043768f688b8f3d5c14189330f821bec32c913124161894313861f1a220ce463b8eb11d4a35dc72b802f0b4e171c91084b322e25072905cf57050624cc3e0867914ba0ce4a028a511d4544c67ab828321b23d5c14189330f82477c7b4d1610e4929465288a6094bb19143238e4894a329e41d08a98949b2974526930114a10f363da83cc955f2abc4dc4f5f8dde1522557cabd06822aba7abc5e712653d3e7638ec50e9e3b02692cf4f1eae10cc7af4933926634942f58f6b126534961418f6a926734948988f69283a11dc240920b0c4e501414184871d4a36bc15d88f7086a24ca905d1311ed250741fe9405050619647528d771d6236bc753858b0056482c05c8a529ed344c41418f68a2633494339913128394ece6d78e7705563a8a898c5eb1ed32cac69240ab815644c2692d0511ed20a0c33d848108ee477c6929405090e453c47b8e2308260284211848d12654dfe0f090f29ed310249ff494fa6fe4f4c4a74f49814a1092499c95b152e295c5408a79276624cc7b44f39842a4f5252eca5d14fa) (ReplayFast.packedGroup 6 0x264c91488170b463dca914c2f729ca44d43b592dea3ff287c5518969162a2c149b082250f760e8c15b49bd937a3fc28f8c60d049e48a2234c321063e0f042a5876b0fee53948f8851b226a0bdc4d18021027623e4234842295eb2bd430451f187820b3c8ff89a2859f0b3c98c417182e247c4589417196262bfc58d8b1902e22bca965d2212595541e4b1847f15954b2e2db92c525954d4e1278df6a59706dc2db93f30c6207aca6185470b36091495a801722764b1e25782f722332d045598faaa18f1bfc50149bf8af21bc49a145b781ca16da498c9311d7916de2db89bf0576166c31585fb23763ccc8634007848e007c00350c79ff23a8a860cbaf04c9420e88c88629fe3541c58445b781ca16dc15d88252a323ef67b590c713a531d620182828b6f0afc2db847717233ccca0e47a58f221e922dbc9bf05760afc5c882391f7a44ec31486211fe231d40b39203162604cc0978c4323e216dc96189d31d5d3fc675484fd16262d042748fd913a652fa7dec9bf172208e415f86290c42264c63a8167026604bc96189d32a0931d626b8f331ed12e4615f86290486301c00a94c3173a3dac8c645b78c1a1dac3b285451fe218a431086f51fc641ac19692cb0b6e43024dfc60d01ca26fc2cd82bf05764b1c6038b91132648a25c8c8251f7a12242088c7509ee3dac5c84fbd9cea038447649bf81ca26fc86390830462264c11c82bb057e08ec1e08c4d210a4c54823888d1f7a4664010813101f2095c477837f11e64d4c9d58b9d1b31547e37a85830ad6176c12b83ef0b7d52869e292271c8e206a4dec9bd12f5420e9c4860d01ca26fc8638c1d04760afc11c951f21063a8c6d78e052a0e5282a8fd315208e04bc96185fd210a447a4dfc0e50c1a0aec11c89bf2452264c306922913a64c54a8249bf904a12244c589d31d55264e4df8992aa3312244c58eaa91374eac44d89e317a1387670e938eaa130bd417782f28d7b010435e55059d463ad41818e90a1ff170c715508381ca18344bd8f6b218e26f44dfc9bf1c320c1c76349bf86120c2c70349bd963e420c3db8a1d21fe26fc1ac89bc943b28741ac8998a1072c2c1ac89d0972305944be89939d463ad41868e0492fb3a8c75a8daf1c0a3a94263908292af14f45c8494992ae25f44a48db713252ffe3c190e888db0fbc328846c815b06940564af18af22bc45ff54e587820c8441e54c98aa6152419d92a4a6ab46ec9aa54ad84de37e2a35c0210282127c212543791361c0c4c040f588e2115c07a5417a236205c101820f035e0c840328de2a7a337f401342cd84a20b3286ec25121b94d4e3c690c090473a8477f8e8b10463bb28f7cf37244e47bc4c5529f802e4a542bc929e97f300e45fc920302661a9299dc36517624f4427e447381e211ca99bc3bf05e1119e2338342851f0a3c789530192220c623c4c78903c5039607292cf84fa01520ffd01f03fd02260448054a57f0efca35529393ba4eaa877c8ed21de3c4a947d0f71bc501360ed804c972314cc5c8527f87da262a1fbc2eb07ed49ee0099062a3070d945d48b3c81cb49ec8c180e4a4f709fc0724fd7857644d27b0cfd716253c4e07982d2859b0b3486e4e2d9cc23bcc1378d809c17382c7168f61060a3c4a923c62122e653e434b869327f948a658f8ad514422c74a64896a9b470f041b14d999b623adc21a8eba896f3b3c76b84b71da1047608e84109b272094956846099e350cc25c943698833edc9678d3281cb0aec0724ba3a55a391a593c0c10192009a072c2bf01c92b6e107820309ee461a4eec03d26764c54098837e8a57485427d8d9888df4cec1ead3bd025e04c484d419f8a563102072c19f1f6e03941ea951919e2154c2cd9227223d03961ea859b033e046c881848301ca1c74283876729ca368a072c19f02360ff42418fb720b60f542cd84770c1a0cd42378cf1126e07d438090250082491c70f81670a5228c45d8813509f22e8c0728ff113ba2c9c1158ada97473b1c75b80e509763afa237c19f1f6e416c2d1846e946313f459e950506c911be1ea8165033e046c2418fb720b6183419a8ec71d6e381c263922887272c1459d839314610f560cf910307aa49fc0cf83d50236132c26a84831e5a447a1eac3d5033e3edc012859b250a18ac913911b19964eaca8f43d5833e3edc012811b2116416c1ea86210b3613ec90a83fd0dea0dac13a833311ea2fcc2d18ba287ab067c7db80250b36422c26b924725a61e341999214833f0f542cc819f0e3a46ac94740f588de11b407a8d92a2d348fc2084323975e0c8c93d4c75a94631d278dcccb223d390e020924727ad237e13a88de9c3f01048b24e0b9c16387c1868f1a9c170c041818e4298eb23b42bc8a3497630d8459e4b8991364eac4f1894087ab166c0cf916907aa146c63a8bb118ea166c1fe8b8897472e8c75c4b898c56489c2448b891a1b152488f4c7596822c4c63a898124161c0a63acb4107fa2fcc705920b174752bc7638e071b623b0c6bc8e791d6e3afc5d1804b18e925460f5875f2826226c7d543d58b360f544a88bb1a44e10ba4a8c3d5082245a40cf874720e24a3c37d87110bee52b42d181eb298630742178bb12a120c3460b87f687ab45a42cd83d5250a18ac91393c5102e391c107951519964eac3af8faa87ab122441283fd08ee45a42cd819f0c1a)) (q (ReplayFast.packedGroup 6 0xafc26b822087e725441f982d704ea135c2f580290cea19bc1fe8365057e187c31283c10dea5474a4e890087e70afc15d82d709ae254430f86250052180c11085eb0cea19bc1f94603a08e4b4c098812f25860dfc4e98bb087e70a0c26b860307e61a82301cab513a63da21f9c25719a50b5e16b802906d625442f582d70c4a4c1c01482bb04ea157c2088fed221e0afc11c84fd07e60fd427483ed21f21a9470f836507ee0bb401386030aa62504a1b460383d602b42a4860317f224ca301cee11625157e1fe8a3085af254401486031ed6015430f862505762cac12190250b8e004c68b855f129e545416b90b125fe2e822afcf6b0cea19bc1fe84fd0f4a3d642af889b1d45180e4a885eb005208e415d82bf0c06102c2028277221e50d4202840b09fa37dc68684a513a651f4387855308891c3e0f584e124a602b2301c9510c3e189401485c70c06443c7f684110b7a43e427e84e90d4a459438746038b8e091c00f86750cde0ff427e87a51eb235042af855324fe180c89a8ae1033e3be64e98f228c073f648ba455f83d613842af860309e935060b392031a8134364d7920329ed2546014832a85573be425d8f04805313ec01482ab00f7189c072402980f6254430f87c10bce01540148d0d0cfe1924833801b08462cac2154d0d8052343403d89510f8213e4155866f0c4a0d8c1e082bb1656090c0f5801724fe44544a08be9a59a3b02014c9510c4a1f042f3807b00aa00a433f864920ce004c121402992a2187c31287c10bce01ec155836307820c442948d0d22920cd4306866f07fa157c835949d0e4e180c5f4824300522d049908ab69a1b01ec603495181ca0aaa03dc2bf00f514b65bc8531170101ee03d82ab01ca187c31285ed0f8243ec1b082bb260e14b4a128fed20ce006c211842b26aa53244a88e0b17f31f247c38b6e92a352d42e6cb1108f625aa296c2ab01ca09d403d85ed0f824e2c33783fd286a14b40f5950d0aba2542296c5492552154c39d81e30412351203dc2ab01ca18942f687c1271614b415f807a8a5b4e2c3e090fb0bda50940428fed17f2419c11c926080f7039487d861f135e108c1fe823904ea059ca1a807b1a190aae2e682ab25be18842f185ed081214b434186fb132630747078ecd27de3bda4ded27126fd14b6314902485570aac29682bb057e07ac93f89bc8557301c7b084f90bda21d4653852d0b9a26bc0b28f3720c22e7c5ce823905760afc0b38fa10266206c4c58f0f05553d860b289af0bda21d4653852d0b9a0afc7d092008a5b1734296470f9682264c58945cd8c4a187c2f3914928c914b62a492a90a5a17342c9943f250a301479b8b7b0bda13e429284090e1e100c38f84ad002e00847d291ef0672338a2e6c5cd0a5a154c2a48ca710ea13e495284ad238e48842cd951529423d828e3ce47057e54522e6c553255215249428f370a5a17342c984f917d5173665384f90b9a4a92296c59b244d0aae29691c705554b7e65390c729a14b2e05294b29743104422b85c688e73cb45d0856b08e652cc10a946aa5330ba49e840adaa2a02b2941d4bd25053ce679c951f1e59288e36387610ece288a296cb13164214b458d527f82ca2e22900c4fb27b2391c5cf8b9ca18f18843b594d49fc33f849724c1b8c3a306a5edcbdb277101ae108806aa16b09b486341ffa46e07fa66cc6812a052ac63409500926f06a449b45d18ba23362145c2ad05150e461c88ab08c0717ec9ed429b8a8653ea077c0ef05350b3e30182ce995b08bc6564de78f2242d25f5cc0517d530ce0098de6836b044c0da4bf5817a2fd212cc3d304b11d0e9008c328033006433d405d8e860172035c20300d548e60509238a4530e8494c48a587a622928ffc7bd263944260d993749be34b8c33d4dcb87424422155cf5d1be23a3c1558dcaa3eb164c2ed85828d6328cc52386b114753d864c98f609e733ce494051f18e7a46ea536c40514da16fa8b4c3f108e5063e1ad818e9b431bd444841c78386071c0e28da0a1ff44f40f443afa88a0ebc9c84b43802a4c6a0d2c9af034a4eda1c8c39d07220eac5a14ff182be057401342f585ea47d41794f61a38e52d21d7c3af2889070e7108f230386371a4a7caf71276253c7104d41825e13d25d8d3ab1d451a8609986a0956b4b0c7f1820d29fd1a8604186a105e128468b48282937b264c7b08ec092fb49fc27e48919e720cba439cf2d085514ce2998a0e8d6318f444845b790e6485a195c5b7258a16dc19590d888d30bd4179813b20b50cae2db92cb01a226f4234832b13a60d944be432b8c1a16dc96589bd08d247fc2cd8245002e51fc318900d256a4ccc9f99389183a1ac4195833504ea0b547f846b18a360bdc9aa894088d326f42db859b0c5e091400b92b525964fcc23489d306ca0bd49c7881714222acc55a86b121fd11a6118859b0c5e17f406893f30c62264c13a8bb108d2447a4dec5b70b3618bc2fe92cb01a226f44e98365231926f62db859b2452307496593890c5e4ad4999860d23e2205c195833504ea357c7f8432b983a4e2430689bd049e0cac10a8d40a3e348a42db859b0c62091400b92b525964fcc17b905b041e30749c4860d23e235044de52298b6e166c3178245002e4ad496593f32452274c1b282f5271e205c2d15229a59616dc2cd86310c5e091400b92b527e6) (q (ReplayFast.packedGroup 6 0x4ac43b9850711ba2bc40f5819f19452b864b9842b16a20d9256dc42b0f7e188c30e876520d60d9255ad33717d9284627b897308561efc87d86230bd600a41228013142219bc9d14a1192e610ac3df86230bd609d42e6861d20d648522e6c7990f3633ec7f6442b805225cc2f585cd0f1e19d42088a11264e166c81d8633048a17f400b842b0a924aa495384e90a4928464b985eb0b9a19d42088791005213dc90a9327199e166c13a86331aaa09142fe8013002e0fec5d3820f042a0ccc88d82f68b9b00a499389730bd61734042c59b01091736014932714220ff43378ccf12e6166c13a8d5526760d942e6918294e3516c2fe923b0845284601489730bd64b145084a1d92d628745524a6d81a200f45ac4a11896628441b24a1d96424f3c8838b0894230c4499391a5199e166c81d86331aaa52bc2fd94e507023fe455b4521925a1482488c66f122241fa4e5c83d1c5d26fe9f9905c931b130425a8efe92e700a486c4951873a425a4a4cc011211246e9f986d6920f166499386d2913f2d0458940f9813603e237acd67120e2c92345c0290c61187e1378e628baf35841378da88b9b1f341908ff68a3f004c18bc01d22d1021e4a88973131d020625d8ecc80530c5c0148599010e18843b087670102147c7de85cd0dae1db41e18c810caa189c15f8489088917362cc8a230d8e0aec476451fa2fe45241fc4473807a059a236c2bf07b1087622a82668103021c18b821d057e00a43b387610c421db42cc80810bda1b2c8bf86c3229213e422a841506da29b48a38b9b10e502060438317043a0afc01486210eda166404091f504f21a6457689d3081211120d6ce911d460c047024081843a00a404382bb057e08e418b851f035a02043108627080a102c236876d0b32188436b869915da274c222446d8eda1664a7c84d90d8e132c79c89d308d23aac239846d1315147e3b387610c42166414182471446007c0f686d7030e1a649a087610ece0a0c22a923f2732491a18bc07b010d087615f82bb010e188431380290b32429407282430026005c3b680550ece1d842cc83170d9645fc36185d708aa13e482e821d1236451c2449066843b015419c8faf20e2087218bcf6b1ed1021e01480871eca13ec7e9421da80a34eca5d8a70810f00a44a48087043a17ac2f386710cda4c4c1e183c10d160b9e20785c6843b00a42cc861f010e1b549248695209a252410e87c121f61a6427c81ed27521a9c15d82bf0472410c173840b035a0cb418b851f0de90c5e3068529062e1734a438f6c8b9b272c2e68559113e26343968afe913f24c458143179ff23c82173c6d50f8243ec27c8283048e3e7400f91710821087604389490c3e00a42cc86d524921f0434a869900aa41344df82610b8d021e4a4861f0052132c26c84fb09aa13dc8d28695043a0b9c043851f062d127689e8fbe862f46943498599062e0aec15f82772a2207ac19693ab015a3be2173c029234a252430685c705760afc11c824703d6227c00f849d11ba2bda10ec02909f6469434a869305ce252402a85c7048e007c10e88dd17420aec727494980521c74014909900521c744a4498783c654324a4c0290daa13ec0148599234a25242f589871fda40e4508827523f20834a3a9003015928462cc831704ea47e4106947507064eac7604987805219d4337871d130d263656a8b0916222c6457983bd0f6a524432086e52151261e8938957878248524a8c94512ee4b644c7494f89f60daa4a4c0290e3a0daa44dd311245a0d0a056c957149614c45224029805202b4313832a8a3f148c601851f01523114211468da8324b32312c98108f62da216bc22913cd0af629e8a20815b00a44a882bd015a3dac1b58625057e3a8c9d582bb048644d400a854f173a0f6215ec0ad05ae00a44a882bd057e3dac1b5805509ee171c2228b6b09ae150c95694a30d190af615f82bc87e7057400342bd92a2120405682d700520af460381ea857b3dac1b5854325824632056c0ad04fa0fcc4a885eb015a102c7f6889b057a4f340ff809d1bda0e149d58c88913700a41f980ad1136102c1104901943a2c7a44dc54f1e660aec89a8bb087e702b413e889b07e6226c4a880ad0816101416b8543057e17ac887861f00521384a8a8c51083e4ca49d789d2913725442f580ad08163fb4202808701020b5c30f84d7099a3fc460180c11f42314437ac41f08551a36a8a8b6b18a24b0224ed38912d6263424e868d12ed12764a4898687e70afc0f540ad87e625442f582d70c3e189411c82bb057e02b4a86890104ea485437a849d1fda2dbc9d5913507ee2b6c1c2449d8c4a187c37a86750cde0ff444d85bf286a127476d4901815a0afc15d823912a20b5c27b8029113e0eb4751489f8bd60a0c30f862513a6095c87c8d3d113e10445b78f9d275637f487d489f8cea19bc240906b19a6227c6d040ad857e0aec1f989510bd60b5c30f862509c202b413a92150dea0ccc44d8fed23763fe45b7489b878219d433783fd293902b64a882bb07e60afca8a90b105ae07ac2a185eb005202b450884812582180a387cf1d1b8e10d478f460393a64632056c9510bd60a0c15d83f3057e0b5c0f585430472187c312802904ae43e48f88d3d015a107c2408f3315ee25ac9da8f350c060c34a3b46039f8a388224ec54f093a4b421f9c2d707e6) (ReplayFast.packedGroup 6 0x1c443908d1518de18c4a3f859b107a195a68ad455001234361d78a318d1a3b021a8c275090e0d449f9947f0b363554518435184ea0d445184cfb8236120c24380e505821a0467d872128aa238a67dc11b090e03941608239211609d41fe939b167a0d948a1933a99eb41242e54cd98e323226070921a990309d481e4c69a35e3d7a628d3f328fe33d2622c0610ec6087a61cd1e923ae0fea583c6ef160e0d0a600d05f160e44c25fcd1b717252fb69558bd48a3b3cbc7a88f1705f63a32054c45d015214747ea4bb38eda431a5d5ce15295a358a251c4a311f12e867038ebf097a3ada5cdcbab1fc52e6601f912888633b0475b84311d752dce17882f316df005ca7e4b5980c6009a5a6d39b1bc5195e32b8318967f02a4211451d8a3a1092594c56f18712c9639b929a854b4034a6840a7814e0de415289a28f4b1e9427a4af78d3211a2578d39f148d2bb63c8879925d644da48dc91b1b112b9e5a68ae71ef616347bc4ae78b0e16247be4ae19af2396402487eb9d6e35e46248ec2857b0af459047ab8fd600bc3d54adb807e034a0a0c4cb02812b26185926c950b145ca1344db8f221e6489b84db0ee129d684188e094932c2455283a3144128766ec8fe48fa316443e84a199bd62c72299c5331591284e849908a93d727ac5654a118f3e1dc24dfc79b229525ce8498116923f1df44b9822912ed247676a8f0b1d3e220470b47af952a184c54c46a59dae39ec74a828b1da914ae10a814101e10ef672a8e691cd60a2c729429b9d823c147818e9b05163a12043cef51d7a3a041568c6880d301a404284d7150a02144a785eb0cf60a6c034808724aa120426684d7010a485418f8a6d0266448496985711fbe107c21d429b810a253c2f5942d00d2021c0998481099a135c9698fdf05360ae480a91bb010a0bae7fc83b885370b0495688e2810f120423b894f00d2135c04392150bd6021489082750ae250b48ef8f971a2a28741c881e79d823b14077c4491d6d021e1fe85eb00d2133426b8085285a477c352823b1732485411c82752a3a16fc199858327963eb2034c4fb00d2021433d85eb06d501a690a840909f613dc0f38481010a50b48ef80ef00d203447cc829b010e1efc8e7408788ee021a14dc64b0a5600fc8b64087a02a03441b5808709ba51d45f3829a810f4ee406883c1066a14a40ec8b31063e2484043406981de021420491df242a0f0424080690f7e53c421d406981de021420491df09f60dac90a84f703ce1204034852b1dce3e5c96484dd2a2a153a034c477066a01a41758cd908750bae056854f075e377a034c2eb03d614a40348391291d0bae9d580ad00d103be0428409285a079c17580ef01a2150c86b80a122990bae3df8df481df485427b848105d6021423b848103ce13dc20483fd242a13ec48e87930f5e477ca16891f077a14aca2b80ef1f2e15f45948b3f05ed0ef621d86811f261cc419a93ab154a0dac134852909922b0c4b180df04ea0ef248fc54303d524768488679123a0bae377913505d20bac3409108923b4d747c98a9f0f633adc762844d1b6118b601f8242891f09bc78441e7810a1024a168dff010a102427d87b106d6477ca16836507fa102c27b848108ee0cd431680c101923eec48e848f09ba079c964829b84ea0cca0f3c1a90536009c0f390f6891f150c247491d8c9614ac15c82d4891f14a415c91bb010f3fe4034d48f16e62b9c357808700d21df48c48781091d01a65ae891f15be24744f3806916a91ec62048085285a37fc31689bf010a10243169237285a1ec4a168897015a00fc71347b1a46e13243d889bf8142261e01f80cc8f63153c01f807e8c5b0214240862c8b7302b476043bd97e60ef42dc80b7133916e687887b11b850ef62dc8a491496286451d8a43120a01a61de864100d116e60a380b7201636942dc8d9c92e71df44f3494987160e9453a443d887a3b52281c2290a0524ce3b88f3b2261246e6b98d791b160a2c6ba470381422f52358cf5d1f163e2478c828b1d1d18b61a882c08b9b4e7414b82c0885711242198e3e87531db4195408592e609f421586b112e6173427c84fb010a00a42cd8275258a40ec1228015002e26fc38e8b4113022c4c3818933156634bc5629191075246c489d8a3c8b9b00a404285cd0b3218b427b891a9287166448d462d8052021435885cd0c5a1d843b394db06ca13f41e086c7128613cc4a44943805202142e694db0d6225cc20885db129124465cd8f2c91bb093c8c846b19222166404280290e3a246c488871d08561db42cc808512e600a419a86c709b20d9481d84770c1a1ac446e951e8d6307ac3af86b092231734388842b010a166c48845f796822acc2fb4911805251fc3179333063217f478a48dd8bfa447a2e6c085065510ae042868a82b708ac1168942810b00a44b9842b0f8243ec2f580850c4623742e6815a91bb00a44b9842b010a1c4438e85eb07fa19bc31187470df609d4962903b260224445d98c830d0632d460b84c7210d17369b79066810b10ac4b987c10bd600a499385cd07fa02122e6c029085625cc3e085eb082219bc2cd87110c6617ec41e8fd504124b1481d8986875f284c1d7442b92e61734337842b0f7e43ec31180292076091400a945e8b9b28444b9842b0f7e43ec31185eb005219fc56d8ae10b9a4b1481d8245002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a648318a6b218a004c270836b258609942e34ded8c8a10248b5487fa28a37fc2f590a4864709fc43f425f8646097a6f5c9af054d3186594859d18c12636004877516521674806442b9c7210ac71a84371c6112de1b290f706d50aae25b898d055536860fa80c71b413796881809e9bc71e843d49347245e07c26efc71d2355376655e80bb146536961cf839d141d36867db910b00a93676a878e369b2315cc2b78f6f252930ee7f991db23350f5e1eb8c3a9ae313dc5cd4d69890e01a20cdc19b21653536123801f29bd34d611586e106b2317a694c63d08f24cd2686cf4510ba1fa442991a7020533ee2fe8ee299db439402a811a99c7015408f4c39899a480a619c343030d304e072863089a313449014bed890e343c1aa938297970cb434c8582960f19a465c4ab7a9263daa233c4670a9529ce3758c129463242493c8220945b338c21f8cec943b022487049b38cf21914996942d23fd09ee13d80549243061c19088a690ff09e414085c68e430c1469447118576449232bc4870109106e21a8d7e853f4cf427e410f94e62a0452b887f152502ae55b8eb7006a381a04fc0ab013e121c07292c48157027c14f841b015600240f0811a81570a7c08d80ab0e221c8404f841b03aa0784063803d053e08bc8038361090e4cfc08f8bdb14b6430c5168657026a24849ee810f04890a7e055809f083608bc4d9829f197200242a28735034a173e212843a853f027c05583610836173c4d9822f281a28c411784d7034a1c84388854926be0a7c08b8f930cae2a7c50e4a31883626cc0f4c22f1f6e07a24d9c41b045e02ac04f810b032e13ec23945cf883602ac1b0809f018e4e543808fb72116039c07685cf04760b040fa86810082427c9018c69160e0a9c2a487351971106e055809f09f605920d1c9cf04562c22055c0ab08363392055c41b0236027c05592c5013e068c4d7926304ea010449f8b3c8b730a8c14f86071fd5068e25980ab0836027c134836504ea3104a8e84db075e068a1a1c607054502ae24380e50836422c7db809f04ea0b04020823b068605944d7920322ca08bc0f4870101562c1c2a48de518010d0e620904725a60d0c26d85b886870b0405581351882422c7db836523ae0d0c9fb49479b86113476b45cf8b9e4e540738ff08b7354741b2446f928e0cca20dc41b232a027a20dd22108de027c01e841b20ca462c05e933f17b624fc7f8919e883711bc04f80c704ea08ec15c8165082200f498a8c4d267e0d94a8e8c3909b6106c949854f0b7111be04f803d0216044c237806b028a02f47dd8364813f09fc04f48f98f7a28348fb8cb88fd70e8c9c1478f845e43540f145b58b6a4fc22fbc65f17950d4624380e4836b0c7471b40a7863e029c0a2409f86a2488404f41a381f60ff43f58e6f1ae201446c8409f83460d4401f809f22de4cfc0da82450ade17dc11785cf14b64d922fbd0bf17a906d604f81a306a209d413480c704760ae40da85f68d3f03a40769317255517de8b784b301f617dc9d58ae08bef44d4a28837f070a1e643c7879b1ad216fc2a784e789ba13a45f341b5818e0ae48b7905b096609d413480fb1b39027e0d184b306a200fc13a826901f6042c08981b50bee09142b885730d3e4c94273809f24461e6c57083af034e15541c18fbb1a691a7e2b984b301f62b841d78ff9291a35342aa45f786a20ae406381b50226042c0d184b304ea09a407d8ae1275644d405f80c70a9e137409c90931866461c964869f070106d60d184b306a200fc13a826901f600242a381b51366034c04f905b072e2b820dac351017e068c13a803f0bee06d490a45f786a20ae405f8a0d0226042c01f827520b61ce483881ab1972379c1b283fd251d06d600485470a82044c0858fbb036a00745768de283470d4413a8269034645bc2fb8009020e23e48b78107001203ec15c927f19f517de0d1933f06a200fc13a82690bee28c4122857111f22fb465048f984d20ebc47c4a3181f6031c15c8551226a4eac75b8e0715c2131c76345f783460d4401f827504d2283491185f7048a15c42b9926722de416c99f8a3103be151452d8d0d15662d049d284a89a1b121c68692971a1e28640a68e0694630e5c47cc4871a1a4a5c7cd899f1c0d17de13a81a322de0d4413480c70572416c99f916f0a9651543c887bd06ca0ccc28d88f90b4603ec7708ae083470d442fb80091462068a686c0fb15c1068e01f82450ae615c468681071f52068c0d481a7095e250455984309463002406382b9171228c267dd41315c117de1a885f719f600fc4d9909b048a15cc089810b0aa615240db80bd0c6a3eec71d8e370dde446267dc0c70aa517de1a8803f1b4209142b9810b022626cc13a8a0d244615c4933905b1346426c3a38cfb1a5e1bec2fb4da186a20ae406382750a96515489a87bd19f534be2768e3a86a334bc24380e50c62121c69780e50b360d4462084b31f6e09d413480fb28fe4ad4570900d070a0e5a6cec5a315c1359e3a987551e1534ce78187511e0934be39883511a6609a413a80fb09662b8462083af1a5e10ea699c2c10236471421d4d2f82361504241842121ce107a68bc58d0b0e3c22126c5a7049934562d58d7c86a33edc699835099f70ff499d4c6f8fee152c27588f88caf1804955441b8836251a1a8c11b090e120c1fe8cfb06a2) (ReplayFast.packedGroup 6 0x376c940905b11aa50140874cff8112121ca1d8b2b220531d60448c75013e0afc8814c7581120a0c2048b8e8437086c63a8cfe868b4e0c1a28b9298eb022463a4cff87fa02249f5421b890e086c1fe80e527c9086e044809f0412086c4ca4957929e255c04f4ceb8aba3672608d47b064e30440134ce197ca416a4a4c949149d2fb65f6850099131e441908ab491b743ac46d4c1f8f7a51622fcc76d09aa324c9938ccf0bf249dc5fbc59917362322598d3b9166203421abd1bf0f920d5c9574b9b8bf634724e6c4c7139929d696e8a6589b2121c0b280c702823f4c1604a2d899a4182508c6ed29d917de13c927b21b503fe07f85f6923f121c014490f8cae0392035c27f20c5014e6268053002601ac0ed84948e7b09f404f43878e7a355466983868e670784004871d02a613649858b3c8bb709d41b544d19e0e362453a8ede85b33c046c28a751db9050629585db05b213440a094211baa3e9c2a385450ec61da47c1859d17ee15de0c388c922c607b20a0c4d10bb605046f98ea48283038429580c70bb60b64399840b018203242a385450ec61da40ec81df0aee243c6418140921f0b64063852b0bb61ccc070840b0a8e15143b1857703be07643b480c1019213442198ce10283243c27e916307fa18d45cd8141194242b42e3848908c63182487c6c90d8623247c6890e8aef34b480285770ae2458c3858d4d06da18b2399ca2b283e151c2a28763200a40548b1864d119228b464144d18a56176c75944618912123421142d988c2031c9a584610a5650bc07085af29da13f416c879700121ccc26880c709fa13d414f91108e670854508939488c314aca1780e10b5e53b427e82d90f7e1e5c00485db0e662994230829f040a08540bc85b1123e010480944618bb611847f98c1f136a3222672ce1b1e2238aa644c2d90f7e03842ed852b285e283400485af29da1e5c27e873314ca13b460f8477034632240578ca101ae25ac58e81030fce2c2442d93e89913545423a82c0983f14ac00484d180821342532c411142213d45328c1d1626389401c84d094cb00ec6a0899294230834102821523961e22399c3fd07da13a44c58f3d1e563d0c25d8b13276a387c787446181c214ac2d794ed285e13f416c87bf2002176c7f18d7127760ff41f6840508c2262c79e8f2b1e8612ec5898e1f27691186063811a85b314ac506942f0ee21ce439a8a1108c214ac3b887330e6a03842d794ed141a176c33c8a65183e08ec16c951f0911299629587710e661ce42ed95052612264a230c52b0ee21ccc39a873901c216bca769001141a50bc2ed82f30cf2284453280c1200a1184a828c1f963e2c7475885c514c1118650686790ee21ce439982f30e6a08ec898941f09120fbc23082a72a0a2ea669d8afe94cb14ac00485db0582167c7d34a11845e031c48f82c1054e503491189c984ee015248fc9af1ce5243e2b584889123167c21d478f921e1c267238bd48bb7176c7da45df880a0a0a2edc52b0bb650bc3658f328bb70f0429585db1ed613f47f1935302f61bdc5bb85df0a8a2ea41fe83ed0bca532a2efc5db1ed613f46fb82571fc614ac00491630d3216742c145db81c21ef437687250d92176c3b1900d0cd2095c85285de8cd31bb4a798fad0319177e31681ea8bb703843de86ed0e4a1b0c364852b20120f043ba81871f1a412c2b58def0bb62ae489d85df100e4bbc00e82c10bcb031c59845df864e177c06480c11f49177e448804109c1176e37694f3031a410470f84e08bb327242ec8f3f1e81176658f8359160916c68e584e08a5700a4063934b0052022401480c70a561dac2d8452b8a56498c0148701018e08bc31380e101ca188431481172116440c7d08765008240948b282832586307a295c029018e31021ffd04b272d0c5e0048a3f1f4628420aeca0d22ed050623092090911038620480e107fe0504004815d03c2031c14b85af0bbe09e413f94f313a6264c16ccc1d1d550a5e3de85d90bca44c20aec3ff02820024160859f062d05060a0852b1f5a3e840f583ff03e244dc07082c10bda09e413f82d906623ec48d7815d22c637aa0aec3ff0a5644dc070827f02823eb413c833104720a042ed81eb1b420b042f685df29f205744e98297004e2afca8c452b87fe05041608545255a05041ff8317881237a20a0c0e104fe03842f6878f09fa177c07085ed018e0ffc29591370cd253cc4e981f12a3203240a08409062d050629580c11fe251d438480c1019244f40138ff102811e3e07083ff0a5644dc2f691cb09ee165436b8697080613d23bec91f02051c2633483ff0a5644dc2ca80e10bb6403434c827f29e65422334c27901c117be3be83ce8a5703840f081d90ed2151c06485db0bda16542ef827904fe2e2c36b916303da2f2c34b86991aa633ac10c852b1942472c27e45b19f424e521ffc029018e022467240e181c2031c01480e107fe165431645af8f2252221ffc0e10bbe2c1c80088e5200a10245ea40e18b2e03848398ea883d302240f440e1881e41cc2ef9063002e16bc07085b10bde40341ff87bd0f1d16be2d78211296d16be2ef8c890e1207ac3b187690eda061c2b08a6522fd038607087bd0cd210243c740e189c2530c2ef85ef01c216bc25793fc90ff17d467f478f8f1e00a43b845df90fe45146ff85df0ba617ac2f38ded0b06)) (q (ReplayFast.packedGroup 6 0x4654761808304ea39642d382bf1d8a0ae473c86fb01de3b1c34493bd09661dcc01e81e1018201347608eb919820f4c60588c681df082c0774169851600f40b484d903050a2e1b8828b0182060c2138007057200f4057814105a24c2c1c7838d15a22c044b294d716050e361c68d3a871f2c3c5698b0b12ce271c1148f8e871b0e3c4ea835906822c7c57c8fbb100d0b46145818305720b421b8c183051613640a0803d240a078415f916511aa3f8417d93211d363a5425a8e9885a352341688fe08517078415f81e681df03bc7604183884e001c15f80af03063a8c7628ec705163a4c17f93bd03c20024760875512da2c8c5878ad708fe1eec636428b810608ec15c803d0a760a2c0998083007a465c17b8d3d01822d0a0c1c03d030645940c182bf05a250bc96942d18266020c01e82d1232e0bdc9d580c11a790b46041823b057200f4145d2d303aa030435083f3223652920c1c2b9030652344ee4183857e0ae4041828b110e109c0038773015e0b44259838d275607840ea81db01820fcc89c829b09c60a0c48d85c11ace2c0c4b68b23161e2b5c4ea83c50b5211fc0c1836f06e231cc281438da85e4ef2168c887057e0b4457e8b05071e0e3458b8a1f0a63078400442d1807a0b449d581e124060aaa168c2bf001207843cf428b9cee3acc75a8e910ea20a2c259852708c600249fd82d08a4f14c41bf44278572109c53393bc886321ac4708eb6884f10c415c803d010608ec9eb81a122b62094789813111da15e434b8527084e001c15f892d89122f52218c083057245e44128007057e00f413c827722ca0594901927103c207540a0892d086229cc4e986d505a23ad2539c82524be29cc244811c82d3407c0b44527980a149c48c852294cf076c0f0803d07e644e478948d58182076c0ea81e10ee600f446a4a6589ae21c2168ce771d663a447528ead09760a2a041d0a505720afc316857305a2020c9de81e1082a00241b183390e8b50f4231d5051a762c0a168c2bf05a21d147b584630ee600f49de81e103aa076c06083f311ab28bc90188d488c71d147b582d1062218b42c2907300aa429400382b9057e02bc6fb940514ca118c6bb8eb51d663ac472b8ea50ea2314c017881910d616bc9328a8c94cb53cca8e474585a21bb427d803d22ca49c47d242d1929e0dac376862d0ae615c42b790a505720afc3b9803d22ca0594239920324e2498ca8981e103aa076ca46812f032e23c4004882505a214843a28d4494b33a747838e8705163c224aecd7304e23a1a443d50505f60c2475044639af23a8c7618ec704e21bfc54d8a7b12ba3e6c3dd8c6d19fa29644128a82800f001c034c5970bd618b2003d3bd0182076c0ea846300d20afc3b9803d23be3e9400380550c5a171c2b790c0800f01a401e8463277a030415f91df1f4a29940ed81d503c20ae43b989d3110e001c09a88d5032d221e33d877311ee0a0c02984e3025e12044434a65a77a03040ed81d508c601a415f803d0f82179c33d91df1a0e008c33c8fa5214a28ae59b836c88c70afc8ca91df00d200f49de80c108c60fcc9ea921488c7076c0ea82bf232a477ca16867b0ee600f42398a2f24c604bc50287c10046061c2318886940b0d941b582752a2501a615f8a05232a50b409982b9007a411c8b291bb261601a2502c1330ee6411c0ea81db0182001c27185c6931b44dc0f8831891ab3ca4515845f125921fe3c887990f4215da3cfd01f24311dce43f8cb50f3e320c25d877327f632723cfc77303c202bc124803d244a1e7c6388c7d18b20a2c65782bf01a600846ad479f90fe32d23b9c0af049221fc91287970f3e1dcc1df8cb518e2328c62c8c7d0ea60dbc5a9487fa5ba2e2c852887f04fe299443f92dd057e1e5c26c87190daa2634070901f135121fe96e82bf171600f446a930d07823ec49028c7d18ee007c6548c7118b232bc64e92d50b4e0bec43f48d5a14a007c123921f0505205e00f83bf078231c463e8313140a299a387c0c71f951b769ea8333018a422a35ecb1d090e25aa298c3bf0406083c0d386bc873303ac67143919cd236a42268e5a87170e441cc8b0f15520e2c58143998e8e2a7c1cc83a515f5127e4b1847b1585105e2988a98882b069c350837e87bb163c20b4345813e0daa012c345244202247db8097244213dc0128be725a613721a2c0970bfa02ac2418b3f25823cb4558849f2339086e1fe8b4c821f1024055c089171d025e0558593012e121c27d82791ce902ae04480ab26b2150424192c10eca1dac04b8455015645cc3148621021e13ec2a38089057e0aec7db905b0906086c24389d31ed641ac12793508437168c38740ab8a8e1dac27d8097048e007c3b28455090e13dc2cd92b50c5e4ccc628831119a6205c055410f812e091c00f8089013e253a04bc487021e086c3b5854701124e241ee88d5082a2f7c14192b50c5e4ccc2e08fff292e2e641cb8c7d107a31d436e89eb1a1e4e0c04b834498eb02245cc839718e92e661df905b040608345cc8fb698eb102475e48d58112027c1df839718f90f7627d821b021e0dac1ee40ab8966135c1cb80aa87bb121ca3f84b3011203ec27d902d1ed650147538eb11aee0f74752410f84361dac3b2808918ea13ec67f841108ee1d943b58c7506a218a431084fb19fe1504294808909062cac15d908b1f6e) (q (ReplayFast.packedGroup 6 0x84460b82fd03c6286c63e41a1990600cc1628c7706d2162c00f82e5216a31c4458922b24aa21ac0d083de858b4b3c5df831519060b141c7808528e10e3e057877301a24b9412481b721290c561b4801f04de320c1e080fb24222052162c3691906007c1e082c501f64b3c1b28da3177e1bec1348814858b0b140428846858b0cd45d2801f06d2169c641858b0b820f441df87a90f2e0ed41e180af0ee648941248c1718b231c496782bf02522efc657867918fa012413785f506de0c0418a8afb106a2b444b28b010d1e0b14116865d116e4fa21b4cca918fa007c1df83c1071e02bc3b992250492305c62c8c7106d20c041b78c7706262baa1c7c813190651c41c78028902731f400f8247077e1ea4409924f19522124124801f077e0f0462c8bef18e21dcc1b78c1706d22eb463b8bbf062606244eb4849990610d42208c8f185e325a409c3bf0786211c057921304924ba4654801f077e0f041b48c5918e2204c63b4847a8e2320a1b4c27f06d12056024802f0b16169c67a481386260dbc555436987820da2404c697189d1f462cc8f8d11911eb627489c485ff0bfc8fe44638312118a03dc07b21b11e9e31682c08107020c06392d28f3f13546ef475d80821c7426c887f14091d6e76a827f14d6370422084091de91d3626385912519111e2238db281c713a40714749898e36ca377c6ef20e2153a371ced7087e3bda32dc4331dd9024e2c68689005a1d144e693ef0e9a1d24431809310c9190e22d8f808be700d426387448b4300fc15c91d0877735a424442c789920a6a100cd6909f9038e26494e300424e9a049c88118ae088c417872103320fac3448129046e131c01a83d101c60ddc2fa881301261e7c2d08ddc8127011404987c481c71b8c1dd816d025208dc01a83d11092212c423883b11a60804454906923f6038c2d0865b0be60b1c32146db83321d7447486db11ce1d6c02282008edf131c3b7479f901223648fd4031838200c4094868906de40ac0ac476f8b2204a4344928a8eab4bd457047458fa21602399ce07055a3802388c19520b51c0e82392d3025e201a187c147073e0c3a358c583201a20f43ba449f93d6121c24f43d587aa3e52352c5470a8a4eea350c7690aa5180e3b989968a5f08bc5fa43998732428a04bc76d012d014e3b98052833714bc0cd45e98ee629b2284c7730a1116a63d08c88835f06bc2f4453b890e1c42296c3c113b5149e3d08de68a33482c58645038a324452271c3bf26f1136e117913e88c70c2c97d44319ca22262213d10b1f6d0a8e05182a2882b50b43df876f0d8e200a1fbc94b141e02dc4ac43f3884a4b2c20f43d3805218ba1e3cf7f16f90f1655c8282838f027c1b141c3838e070c6e881c11c510e3e0449102871b4f541b2437d81d652c21b8c56b12710b460758cee831708ac1cf83c703150a6e918850f0afa454c2578bbd027100de01b88d0851717f42878c151f06008425788150ae61dac33a92268417012c921920e83cf03446d8405f848e007c91b805b00be32820edc4f70f7e43ec2438623010a13ec91086270bd609148ae80150b8e4ac47ce84110cde2d4430141a1a032305a0cbc6971a5d060e97986b082d33d3c6b38d32820711249a740cfa29e001e067800725ba48849de81e10012076c0ea8773020605140f3838b291a0c7c20a415b88923b02081c0070ee6085453640cf800e4b7491091210ae64ef40f08103207a2f7c0c18169007a30e40ad80cf09f626ba0c1c77303aa076c5d7803d291a10548dd893f064e026c1be4169a87a0024984846282b71dcc0ea81db175e078400489d3055617647f880a10f4e0c9c1dc948d0715040e910840b0e064884003903d247a1dcc205867b007a30e49de81d503b6125413b827d03c24b742718ff1127e4664a46810313be17841558ab2820700243a240d79d263b1c17f8ea2809b0aac296829a800f020c134800705720afc3b9803d015e05a419a919504ea09f40268183034205948b284732406076c293819701ae1ccc66b82ab0536082c0818b83162a0e543aa8ec48207040c56e89e516b625d431f8229125d040e0ad87bb079e21743f4810315c225a41d08982820711fc081420b95b22d2c5a48b3b12e218fc0ad892e834301344de4183809a020c0b4827504760ae415f8e4305aa06849bf81f119ad0136041816904fa09d48ca8269057e01346c48f071cd212cc2d392d51daa2384077c86326562192026c0ef010605a413a919505720afc026818305a2078478084491da5060e90a8168809b03bc0418169000e485413e8275232a08ec15c82bf0ee600f41b082d103c2076c06091391fe2013487b80f103060dc46c28d7d0892082c14541839f7612cc732838d03064f541de84db25790e362be90d1084a10dc72f43718ee60afc15c82d1018200f402683110b0e12cc8ca82330b4e314c40c8fc710d6238414581830d061a8c5f9820b0ada17d473e42d1aa3a136c949428b89660ae415f8773007a03049ea87910f42136c85c86a484170f8415c803d290a465415f877302660c8496981830d320fdca1787c30f59060e18f83212612505c4df91ba81df020c0b4827d04ea465415c8e591af203bc969818306221a820c1cec30966060a077c08302d209f46bc919504ea3a4c07783651d86396425983110307314c218881881df) (ReplayFast.packedGroup 6 0x52e23c4c01f0f1125d600f8f6692e3007c9e94969803e3dc24b3c01f147d140e00f850292cb007c6504959803e461a4a5c01f134524be00f89d891e3007ca3d44db803e136a476c01f29b923a600f8e3a8c03007c30048e7803e53c246dc01f2999236600f94f491ab007c7c8410d803e0432469c01f1eb1232600f90b88a4f007c29348c7803e44a245bc01f195922a600f909a914f007c6a548a5803e3652446c01f1835221e00f8c869103007c681484b803e2f6a279c01f09e5212600f88c8908f007c453483d803e223241ac01f10791fde00f87f68fab007c3ea47cb803e1f2a3d1c01f0f451e7600f879c8f2b007c3ca4817803e296a2b0c01f0ac1157600f855c8273007c09c4495803e1252246c01f0919204e00f88f08633007c18c421f803e087a10cc01f0431061e00f8186828b007c0a247a9803e39023cbc01f2051028e00f80a3054d11a623490708ee71d7c7c98a0e8e3f08b431e80df1a1a39c238dc48717d91c3e6c481891c2d1bd618083031c311b7600f871e8bff17fc29d80290c65180e301805487ab007c1ea46d3803e2fdca32428f802a0a3a347c35927591976160823b0c55190e0e98a188637216442a883b108a316c18d461f8052438a1dac275047608e41da45d78d921b0c16841ab81d606aa147c021051d16a686e916c8a431c6c4d944bf890e17ac01491de891f059470343bd803e158422a828285770a0c38e8210847b4eac1bf83ae80f701ec01841598582493421d408386223fca03dc26900a900c600f82690062411403d808302b236fc9108c79007e18b478392f523e615c42b98a59118a112421f8f81200a3c04716845f226a268c5de82f682b3020c0188269057650140ac8f07121e43620acc031089a4112041c03104d2411413781591756301c734852104d205645d590a50062301ca21826f208a01ec63c8083077a4bd20acc03104d2411403d88e110ce22d41378159091e08f46d4922118f240f473492f51ca60aa43a8830d0bea42242e2861a847b0564247803104d2411403d88e110da1fd4137844d086a112c7348e5f1cca166c2fe824325ea005462e8c1504790566018826905765014822807b11c221b43fa826f005e167431685d7097e398c09592f5038205641808e5508961e7c73244bf80620aeca0284a38d2e391203dc4b300620aeca0284a31756131c25e848f00f608f2251c03104d20104852848f097630e411e42bb84e209ac733423d8c3e3bea03dc6970a0d00c600f8d8704d235bc13694050062362c8f9803f0bae458400a8d7b047a362403d80e5088210d42258d811afe361433a866f0a2a3654893423d9b0e09a40188d8b097e47ca018c0310c863622018c01f1b0e1a9c2518bab047a00fc2eb8017002a09a46b7826d280a35ec26390d901ca0aec97a8d73061a00c46ba85a9088210d42258d811afe361433a866f2989190e6c386a709462eac11e84bf807e50042eb423d84d235bc6c38d7b098e08cc121823d0ae2166c6c484bf1ac20ae46b985f5087e10cc2248d811afe361491886431b0635f434388a4897f09a4121859b28023622251c2691b0e35ec2478041180e128c6c484bf0a4311342eb44bf980e510c15c80831235128e6bd84bb1872360a247cd8b091e39aa1fdc6990da63e348f2429384ea36441214255a2860954149438f803e0e3a1e1c13313510f0632491b525650efe13f816a8547007c15143a793aa0e9c4cc41ab851a1ddc3cd81aa876b0a3487743998c4e0572149c295052652921bfc28d06fe083c46d41ab851a2edc1c281ab0472009c1288f12858b07fc4f04087810e00fc0c190c3042a083c85e80ed0216039c28384d509962a2a043c01f007e01ac0c190c301d20424076810b041e027c81e8243018e15bc2b892ab010e10441fd84f7094633240cf8902810f007c04f8207073203a4076848708220fec28084e909ee1bd41e340819dde021c0408ef683070efc1e082c5007e430c10780eb076a0f04076810b01ce121c0638165096604cc10981351432135c004852103050f0638792dc877f007c1c7801f007e430c09981090216039c10383c0876b007c01f90c30266042408580e7040e0ed41df83c1813e510c121856f07320d8c1a286ed0db90efe00f83b5071f16743ae42c5803e081c01f90c3026603a408480ed01d6042c107903b247a0e3c16243b581d6084c01f90c3026629d406bc88701ad0e3e2b787951fc6413a1b4cef31d563bdc5648e0e862b3bcc2d28ed8859f131c04984631d65092608582491d7a3b1421f8eb684930aa41248c8101d6084c167801f190200fc861810901da03ac08580e7042a081c1078487207a4b9481d82790ade4e043ca83150822326c6fd8f9d09ee3e948b28b410bb10c564038ca70e260ba41c542cf9d660ab473b42c5821240f481d85970421092615481090216092420885972075092601f82a920ae0424201903d0423007c39e82828417007c1678c328413192c81341a1803e1db4941408f811e082a027c687097e013a00fc01f077e0f041628c77034209245f78c710ee648941898c1718b20bf463e836f15d506861b4801f058a31dc13685c1048e082410880af062a0a0c0d08cb5211a42940f18816862b068465a831525ba320c0578089005251c218ac01f058a31dc0d08cb5211a31c418980af0412)))) (q (q (ReplayFast.packedGroup 6 0x2732327c3fd1a6116de1fe8d2a8b5304445e0451f862e0f14607844918110b1e642851f19320b1c1eac1e109ae0f52163c51f1932102c64c8cb70b6e303416383fd0c9d0b1e65b85b7181a326432985a9058e30c22d4c4c7139a16a439488628ca732dc2db83c50cba131c32947298f8e0b9c5ec465d986e10cc615465399320f1465b83dd081223146ae464f878a32dc6138d271a62131c2d484331a4116de0178035177116a62ab84c90a1e2de228fcbf1062f326464285a907fa147c65b843500660f142268d3f1a620f7425984c7098230dc6ac81350a1e538c8a985490a9613b418b45a9878a10242268d5c8a3f32dc0198c0d078a11346a843c5a4422fc41e28c990a3e17f4891857b8ab6121c19f8481017225fa28fc51f086a3242297d3f92342174c3df907f0cda1e8a28fcd0b078a32dc2ac840907fa102c68c8d05179a162448b8cdb010a144604f90d889b7135c3d1897520de13ac2888186894319bc999448599da00a2228c5910b023fd443285671f9d109e2058bcc87e3102c5ee43c5878a00a21eec58107b73f9c91943c5a4422fc41e28c91086a32121e2c59b18fe3264243855b244e14ac2418ab1147650245aa43c18982131c61a439ba8da04ac3e7433f8ab6121c240802915850b9e2ad855928d10b6e01f898285a7120c01442cf8c622364a7642cd94722a9c30c8b2283df23140f742b596f61b7214cc22d1f650a3e20183c105cd04168f0810482eb3aac20483fd09fa102c7528eb11d4e137c47f8d76820f05d4849406f95ca01bc083805516ae03ac9ca89f102ca28f4589827b828e0e7c70341ab911227c2037c10715122b145ab81070356052c1478ae517020e9413d89f106aa15ec42b882910b2223c5c08615074a03ac0448483067e46d4238865516ea0f841f783f1082647740378a3d1a9e02bc05e88b7056a0a1416d406f93e20d542bd88571196217443d8805170218541d2814b090e06dc31892cd0aa6366c8868c8d03a202ec03787291fea1142147c29916ae06ac3dd828f13e228f45ba816f13e24cbc589428f89f20a3a15dd46f15b50a665ab8ac50356022411782990c2e0b3481082ba859b0d544f842bb82963d1431e8b6885330a3c3de808908ee046c05e8477045e041c24383c715ca03b432a91b50a3e0cfc1f787a9116e310c2db428f96ae041c0d5814b090e26ac81a8b7f09fa12141e3833f15c90946124811e8357121c5be414b845627c2083cb5715ca052c08381ab04ea022407582d30a7646442ce94b125ca091434b8d231f6e00544958cc5214d06ae04481ab01d609a407d8d7704a20b4c72b853b00923acc1ee8ea484a302240d5824f04a2511c6bb826901f63ac47528c4900963a9c1fe92e5023506ae04492e5281a0cd446089de820f052c5728b57051e33b45ab8ae502960224083936303560a3c04f81070532093c166848705760f1c04f833f095a381c7518ec71d6e3afc6bc812b08c50aee0d5828f013e041c14c824f059a326415d88250a76277c7488eb51c0a35dc4da8ea502520b3a166c9df1d550aee24383c6853303ac2d082d2851f041c0d5848709064e245628b7d04f70f6c5b44107835603ac08380891a46027c327824f04a208bca0788f1018644f426d87d51c3a2c4a083c22f01d6069c13d8251176e27748ec8107004e23c4634427b81d60b4c14c92230f36069c117838311e201f4691809f01862f7c12241ab835609ec15d41ab956606ac5db828f05770aec1ce83a5162d0aee56383a115450a3e11780eb0a5e46bc69188f100f906ae0d583a3158906ae507839d143d052e57281ab029509ee075922305a614ec50641ab835603ac15d839b04f6464491182d322b61e6c329853b141a47fc1478b8b0112121c1e284091ff90a3e91187a1051e279213dc24f059a09ec1b2871d038d0b3612981ab05760e6c0758089059a3ff4845823b047209e4677900d0afa0ff421384fd094a1e942d4869709421e4c92844279c92221a166c25104a606ac15d839b01d6424c16681130272044c05f80eb132a08ec2d0922119de40343bb81f10afa47fc49293e0859b0944044824f04a606ac15d839b288e45bc07582b9244220943bb841103e24d9c6648a34857703ac1178701018e109c3c4414b95ca4164044814b0bda052c57280eb047633bc37382bb04ea0b34a76855317d10b360a58ae501d608ec677857d057609d411c816504a20aa424385d71e961a5434c86970aa64b3460182cd0b42401428e874b1ec50b36075823b19de15f411c848721163edc85e82cd0cb90aee0a580890bda0aea0a5cb5715ca286c123824f029627c250dcae524460a3c3d08a1b13cb27941b24a1b8bb23a8a4f2c23b04721cf48d593d482972cbc0a58b7e93bf520c4f849dd93b200e401e8116912344dc2df86b085372244398401f803e0a6a0e3c01f038d1d7600f875c8d63007c35847d1803e1f42163c01f058d065e00f819690ff007c43f428b803e0a2a4edc01f2541276600f8a2e93af007c6084345803e0d124c6c01f1319179600f85e49397007c59849c7803e31822bbc01f0aed1cf600f873c84bf007c12f45f9803e17e2230c01f08c1027e00f809e91f3007c47c4921803e2482053c01f014d26fe00f8cea937b007c63749b3803e34ba4d4c01f1889268e00f89ca932f007ca0d4983803e) (ReplayFast.packedGroup 6 0x14c404087bd285e32e48c989af0e6a173a040c2cb0a623d5c04042d585aa46442448cde81030b2c2d7942f047e02041b2824f0082544a040c10905960574a178531135e0204a838f931c3e16e2040c2cb285e00241b281d70b5e01044d7920322ca3eec998829f01010b2e0848084847f08fc1659442847f0b2c86c8a0d047e0c5ca8a829b0eed0c5e165903c847f0b2c81e82cb22be3e4c0b5823f00f6294a165c10901c20e640a0852b06c60dac004942f141a16bc65c873905960cfc18b80c1019207640ef862d0ade265c03d93d5151223d45a0433f82820d8c295836b19720b2c070873500124004506839902120cfc06080c903b2077c8028fbb028a03dc496433f82120c5a165c7390a5616bca1780090a6207744d782c1008244744ec82cb2a250c5ea8a82c10b3e1c22153c993183907a65a08ac4826b33c470894328223329ca684109821204d406392e48213044408480088223488409a4109821204d40888547018602f408589650c6a3eec063922125ca071c2d784fd160e53b209ac109269607a42a285470112348c07580e7026a14ac0a082c1008245948d782a70ae2090c6f288ed22c504d68a992c5087504266768317018e0cfc1cd80c32186083c08490571d9a048c05e80c70782383c0f0813520f50f0677b8d81098e118c755809f20790e6e1178089023d0cfe1178a1c862f08bc50e822f19da031c044849f023e488412442e78b4a3972163c7610fa1079618e82608067132c3d64005993200141fe8c8a800b001464f8c851932102465581e5058e132c34b858b0b4a48cc3e388ab00660b1c36b862d0df609a42e541e58b3a0b1a047c0290bf1001600281e5011e308a0f2c1e528da22147e6800505cd07960028d0b058e12cc0478c2319e6079465e8699062e102c5e6850719b606244e74317858e0c1c2838cda85cf0b9c685408f800a342c24583e100660f5404783c1110a3f34173c2e7084d023e16385570ab232f47d8930b2392476c5c24005800a12d425e84b3011e07960f283c0811f3064019803d011e0f548b28ccc811f00cc1638cc70786351a002c00510c61f1c04740058aae15640f28493092200142b283de83cb22147e6808fa466023c17383c508122f5a047c40b081e3522021c02919f500ce2ab8043006629142ad8b6d19322fc424183f080672fc401980bb190a11340f2808f19320c5c19f8c370382340219fc33f058d0c5e5f88c85086a023c61581c119f100ce0218c990ab628ec019848312a500ce5f88c85008611342ad8a3b120a156452181e5011e326401983d1058e03ec058840107b60f741f6850f186e3544698867707360c5c0258d5d081a2f8a200c0430ab628ec2408c9883cb010c64c8bf103ca121c240855b147602dc4bf41e583ca0aa4163849919f610da0f2cc9903ca120c021808f190a2fc42ad9473147627bc8ac844b029230d20f2c04317e22bbc01484368087023c0f581e519320b1c021876d0989010e0f2808f193232145f882c70aae1564241848100862e1422683db186e117420085470ec61da45bc818709d619da200c5570ab22e1427b85488087079464c848109060f6c2a2854303ca3264240852917e2321422d850f089a023c64282c70d4e010c3c587850efe30dc6988677062e2df45c08661205e1d5a0f2c08f190a2fc42ad855716da100422681e50a1e150c2a28b6909a619dc61b44d399322fc42d482c683cb32642ad855716da06a40478bf1086e07942bd84888803155c2ad8b6d193232145f882c7086a113424c8d3f0a8615ec0d0408f990a2fc4163855b011e100421a844d093234fc61485990eda330c2a98c6919f2134c5a285ff06de3192269c08f09320b1c5f88c85086a113469f876d1932131624184810d1512666428bf1086a112c69c43db990a2fc41638435089a112c69f83dd1a71023e24c8c9917e20f6c1638c99011e116c26984c5190a2fc42268d311aa233441e088851f9a0b9c329408f858e134c64c84c517e2321401983d10ab61564340853f124611341ed840b081234c46a88cd118d635745f1812d011d16a62fe857b1e9514fe1fe8c98898b32645f882c70aae15647d8930b080212642699165002a1454262845d08b6120c8e48b85130a02dc52185450a3f212436a44c5950a108c340911a893332645f883db086f32145f8844d08963562200c4d9058d0fc605b898887bb1db4345433f8b320cfc92243db858e13642cc85fd0af63f4c31782d30052107c211893710e10f1691982e717c10f06348812d09310c5e1ed8c62858f0c5c65b82c70b520f141e08bfd1a2613140678c2287830f142d482c7062e32dc26083c1019e30221e2c5a9058e0fc428f80cf058e0fc41ee8cb70b6e0f1461a8449186d0fc62d482c7062e0f1465b855717fa346c689874f086e342405083f1113a14fc0db898687e31f1c64c83dd05ce0ff468243dd87ba1ca45e643dd858e326465b83dd09820fc21eec64f0b520b1c32e8bdd07ba033c61a43dd858e326465b8035080234ac1ee840d1aad1ca62058c988cbb32641e284490ca7102c5f1464f858e147a2d4c64f0b520c5c0448bb48b5316a464c464f858e321465b864f0ca613046524653805e326465b844907fa34ac1738fe70b01193e1e28cb08b6f194c3278c99089216da327cc99078a193a329c2e71fce)) (q (ReplayFast.packedGroup 6 0x15d20dad3d506c504362a989ad14c210ac0a68a88821351741dc403180622a22072c1db264d029e04080d0810f2bd421d407da7560ee200bc59d01021a640438203040a029c00b87630e724c2c17b931f00420df488e807d11520b043b9407d802e1d8c0538208802f06d400b80a70ed2082200bc0a7002e082c07286990f7a3e7c1b2836b0f261e440438203040a0434454820704fe01f41fe810880fb1ef4053801500f9082e00b80870406081445480a70d320bdc179931f00420c841be83ff249a082c0c34017810e080c10288a9014e1a641c282c105ee005c12241b5814e03963cf8774814f021c10184870d321d8429d838505ee005c0729056810f121c34c8317010e1d9c3b0853b062a25a419094e51346029c1c282f7002e0d4412240a7863a14ec243820f0276252c0538fb72726424c31740878d32021ca75894b036a0c8418f8739028a14b41bc80a71f6e047c01f821a814f347c02a4087810e029c07482c104921c741b2836b0472450a124c0a70582039c34c831707fe4474926892104171da447140a7841e029c82d820b11ea03b4073820f0f3e429a105c699041e029c82d82f7002e020410a88c6814f03b40738215014e1a6418b80810c120a8c3e588ed06ca0c841058769219a01f4085849f0a66240a03ec36505d20dac03e82fb0235029e34c831705520c8c30480a7049210ea053c0a729d50c8e154903b1f250c5e1be80eb03690c562b580ed137d0bee3cf88e309062ac216ac32310050a764d0899b069e2662084c4b70b7e0a742c1409395aa037414c4081812604248b080808127042404081530eda4b74a334005800a024a165c0050db50a86002880c853700143ff423f800a202a0f4c0051145054e0a9810901024b9450541dd9c2e130c78141719d56383c18a8d811db2483499181be82a7054c04087690ec6151c2ce857682a707c40b881dd0b5a02042ca81090caa451c326856b29f21a648d7935d03e2054c7c9811503d22a9413f81ac83bb02040eb86510c9a53e40a981dd0e6207a64d787930f421514497843a83bb02040eb81dd0d3216742b541dd8102054c27081d70ca2451c32a81090f42167497682450026077440992e083bb054c0eb86550ca21e8414184e11025075e0f8817182a61e4c3d0854511ce10ea0a9c10925ca0202084c1d7028214ac0708081021205c406480c10572054c89d81dd03e244dc0f48737289e22941c641e98b3a18b4134930d200a108491c84530f7a0d948b18311096607a422d820983da3bd421e8f0283db07b476684431da107b621f8ffa83d307a4268844905b107a672d84311d9107762a285470ed24014497870d22c5042604081d70a56042402080cf240a0b0462192ac83af0504040838f02e2030406481410a56038404081090b3a0ae40a981d706ca3eec23791ab0a8e10540f8878e83af05c406481410102054c2ce852b02121ef4361870d0a4224b40eb91470ec6061a0ebc7bd01c207c444883ef131905c60a0808109c23aa42ce871d06d646ac8b1836504ea07b419940f39c1238342198e1681e30bec1838e97188e383a040c17101e203cc0eb85470102387c06b40f181e6075c0f0854701e24b1489085711c3e46bc1508f931549075e07985470a8a02040eb81dd27e6264c5898b41095e005c3bc41dd83ae03cc0848081132630742d78a0d0a8e07a42cb94ed06d20ff40ee8aa52a2a11d47c941e9848a40ec00a80f30102414414d843b1f26145465c811483af08fc2f5815d01e608fc2f580810f7e151407887650b361874910877922ba004c00a8283043a2e74835866f085d03ce0799467001103ce0798008834b24fc7d240f3834a020411f810901e5069611f87bf0bd64d1c962867881e303c49a380f1047e06940eb85d51fd1075e0788081028206943df893d047e17440ed8d5f04a6235427e41a5810203c411f8109001203ce3c6832b0bda53b2078c23f01e203cc3df90fc81e703c40d28171021203cc6f4947f27e64b142cd951681e700fc7cc9221229e03cc5068776834b15142cf8825203505c6040814081e3151c2a2810901e21efc3de8489294e364a078c109047e08242a2808101e21d940b885d10c461874469854709f905c624483fd1b2503c6084823f0412151c2a280810b5e1dc494e917b0baa211c2448d9307da035c0b84081810208fc13f82cb02b90206165823f04ea09fc0d280810212075c24481e90476400411c8009285e28342d782d5229e03040ef83fd0b7e403418b80f108be182c2c184a509f90c5e13a827d251e229a16ac2c12a2a2e8a0f4c10903ae08fc13a848923220b2c040942f03ba0024506951503d23e4c3048e4683d308fc13a81a5010207a43528b3c83bb04240db803f229e234481d8f9922764bf42b992c683af0b2c11f827f15ce09d413e81a5010209a408481d703ba1b8c78541dd882225f47798ecd1cc2360407789cd1c1d03be2d380ee83af0b2ca1741a582120214391823f06c21ef40408109034a08ec8008521285e283447c913104ea24cc4b883ef0912262c705889e834b1ef494e8009047e0d845b985470a8a075c27c81a483af151c0408b4115663dcc58941a589562dbc2544081859616bc298823f02120204070823b058209d4004942f141a057402081dd03ae387c0d28a050f7a0b5460040818596) (q (ReplayFast.packedGroup 6 0x4363b2876b021a053c0ba86210c522ecc193809702821db4306938909fa234c0b2833f0c6e38144f9828b08ee3d12145c089082213f4044828b23d50c9e014817485170b0c1ac806e82eb02040a7876d02ea13ec04b832a82eb1db40ba92210e8e0c9c14590851c090c9e91081751b92053c086876b0eda0d44193832a86a3371c6eb8875250e136c2568e051b8a26d401a874c864f05d49108dc70a76278c1cb428b9bae371c6e48dcf061a1a1c2f941758eda053c3b5810d064e4a1c040832b0c1a025c2a59389210a38141a88175058601bc1b6847717a20a2c28989bd0c6e0cfc7a289f286db1db40a7876b021a0c9c94380810656025c1a88175058601bc842808906b3339c5e8435181120d3e24183ed082105d6040876d029e1dac0868327250e0cac04b908520fa1fdc2758bd1078e05d2193c0810eda0c9c27d8165132605947028ea303822882193c14f0eda0cac04b84fc829f188c086814f1f1a41fc6f887f70b76102c2e3414f890e1db43b28dff01020344311814f094250720a7c6830eda04343b587470cfe1e8c2ae840b029d04363b587650eda1d1c2b0810d1bfe19b430e907f081e14bc341855d029f35dc7528eb51d5a541401784bb0e8904363b6834f0656020430685c1012e0c9c0868165067e38144f983510c7e053c037433f82ca170c7024327869e17043b6860d0c6e0c9c1958097067d0d469c48662869f17043b286dd09f60c9c31b860d067f4e240b28e050b86198c4f943278b260384999432182ca1dec08a8e04863f0c241838e1881ff00ac2c380fe862f329c39f873b0bc50c5684993de85f73aec75b84331d890bce3de8df485e31ee43da8b9682c7058c78042eb882e2a4a16dca990a6e2a2216ad4e106d50b1e9c9817382e6284a12fc0810c6109561d4868a849325245378a4e84073f0441786b92345069e4e8861313a90696053863082b326dc961405b8d120c149f740078492121c040833504be016c05181a70052120425f942d034a44145bb823b047244f4101840b07fa3f6427e8007065e3e9410280c1276d001e19a828300524dec19388f502b20b0400385e509b9056615c8158840746ec12a8382834f028c103825e81470204124805b0146069c19a838b1d8e3b0c56486ff1c0e2c7c86980d6834f069412481a7285a097c19a91df220a46ec10986090875069e10181a7034a097c12480810cea19bc19a944b04ae4c9c2cd838685474f9c58f4203834e069412f83350492443c33d91052896095c6128c4b0c1210ba0d2c05b13a5028e02d83350102274c81f92e526f64b7434984e1065d016e040805b014615f42b98633090e00a402d40a380b6121c01480a300b6020466740a380b60cd412480190cde028c910825f21f21b4c376840b0506166c3bc80132a2e099a051c4fb066a0204124805b24421f040519287194e21d44ba859b1a2217f4064d2a7223d028e02d891f25b9016e3e0825f04920cd48ef932d1a0e19e4322846b0192016c5bb80a3135e08e40d240a3866a092412f805b0192341c33d8031010208ec1fd84e1100d016e12483350cf6097c1b68249066a341c04087c10cf2191412f942d2122032411d83fb0cf600c49b9801b00b6080c9c2405b84921f0433c864521224dcc02d9399019219ec018855501460b02064c2490f8219e484883351a0e097c151859d25da091406482828547092419a8d070cf600c412f808105460fec403912109c10a8e19a82490b3a341a12fc335049202047b587c104be477c9968d07212219e419c8645268611ac026425f890e00a419a8f6b0f82092404083390dda53644a69464849317ac2f38f6a847f27b44d8835914f9086e0b792b883d71d8c3b4818682bf08bc89c940f03d6057c87f4023890e00a42f38022843313546b4420da2ce08fa105c4810cae0a3a103c4870c3d07960fe915683af455430e86230af20b1ca6941b58ad20eac8178c8c82fb22ec76a4153895a37dc7f9410d8a7620aa084cef304e23602083c165045e277207cc48701da03ac10c40c980264dca03ed08b02f2041a032c7930f4220d49fc4031890e48840188bc300ca120427d84f900fa17ac7cc80d123ca477ca16815326ce4ce410380cf06c21c740be89cb282646ec084407d8062488424391e50f361914323864926ce032427d91ff0462154c8a782db041a0e1403e40c9a44200c48f2864903ae121c03280c101922f0c07c93670f361f048a780cf04760b548dd810d0e3a3cc40ef83bb28260422086d1e5178623bc9b9836c80cb102c91080310bd6121c91b91e50c92075c3cd81b7003a453c06791bb00ca0a0c1b0871d05e23fe47d54065a46e1e6c8a791bb03ae4d9c02f82ea806348842f380230f824cb48ef86790c8a00c43928a5d08d6102c2e3940b2686013634c945280631c742f3903d2442008c9968487006248dca8d807b277a1f0433c864926ce13ec9e0810c806348843e085e70cf219249b3942d23be40f401184870182032427c803121ae4a940d4854303be12b412f81b4806340f402a871d2442179c27c8081019203043e086790c924d9c8ef932d00460ff424384fb0a920d8c7dd821b003a498c2558941009a082c018404d81021524a16848700ca07948a7804c843702042a480c90182546c03d93d52a262a245f389408417016c07c4207a5ca) (ReplayFast.packedGroup 6 0x1cc007929514d639841408fef0992137c256400f80763bdc7668c571d2e1a8c0198d8108063b64025859107a202543f8802d09163254755830b08c609ac0aa800f024e049473082250b66160c2f880f11fea203c37d8e75051e041c1f380df016e0a82083c3e313dd03c602585670d0a48341f484e501be223c14d409590d200cc6c0802d012a3bdc071c5811d99025601d808d89961a5c027805b8e32486a029c59d0c5900ee01d805b1dee1354029822080b71a9c01d80331d9a000477981b91c1e135c77884491dea4884110403b8076383c02d860d13c2033c0c1810680b73bd4910803b1c1e00cc0008ef30b2e046c0149120807700ec0dc804e80773bbc01d808d00b600cc75580471c3e3a5c852826922663b347308403096a3b64778883101e23af2046c03b1dde0e3c02dc1bf1c1d00ee01d826900b60e3c707859d0c5a06f40e0405b807609a477780331b023aac08490a50e32383c766818900b61a6490d405b84d242947078eab1d2e0bf4348891506220d1a01dc03b1c1e0e3c755804f0e3216548998152807700ec027871924361a6474b83011d79013e019804780023bca01dceef025600cc6c0802d00763aac0c481570fde1f6c0238ef319ee3b32023c033080601160718d80807700cc0008ef304fe297a019d2cf1d5600cc7078ecd081e3bcc0278e9700763bdc37f805a80773aac0198e0f009e167401d8243012a080a019c08900663bdc06792dd090a2782019c40f1de601544e4827d1cc23aac172804f1d2d00067668d81005e17041e88c95082200cc470800110c621b4434882f11061fd445c80451c1e011c353811d0a52023474b94ab02521a24182805b18ae1c843b785f3000a1bf40bf822305950236470886d0fc2218c4418fc1066a00bc2e083d105ba237c0468e6100f63bbc11982c500924c3c095866b14fe31243e2807701ba08a40ce411d8b82104401980011d9a3604470886311060114707804710da1f847e08335005e3bc408e82dd11be0234730807b1dde0b14024930f0cd629fc624807701ba14141148c66823b3bc47078ecd1d2e1a2418283510be502367f988df0622314c73040479d9a3bdc02384d51d7a3bc40e281c100a7488410440479dee128c77785070d064db426f8180808b00cc0008045071e3bda022c0330002010461c8eef1d9a360447088691172162c343804709ae3bc41a886bf008a4c5474b83031d79011601980450001011e0b280458102011419f8208808b3b340f08db9023611340428ef4806717042088ecd0066383c02080451dee12ec61c8eee808b010425990a51012167470f816710fe3bbc3ae8021003a3e9425a8283247e3bc402280812109011661086d50d2a13e44898848806717042088d811d9a131c25e8ef71dde128c0198eab027e042474b8047008a0c4c73040019d9a36040178eab0b820424470886d0fea1f840298e0f031201dc1bc800080a717042088eab1b023b34470808d1cc216f4031886311060424017804100a63bdc96e88090b3a13647778e1f10fe3a5c903926f09be13fc0b38021025e204c51a811d052210920b3c4d902cd014e37f845106123af2027cecd009e383c099904728c23bc42258db9019e014ca07404f809e0152101c2031cc10b163eb88e0850336e4a0a8ef0838308842518eef0b3a1c7426a879f20723a5c75e80810602287c0dfc4bd1d9906f66dc81c11d7906e6777840f1dee06e4766859704fe18b46dc89cd10da1fd462e8ebc83733b3477784bd025636042318eaa81c749cc76c407984d2080c7308279008f3bcc6c08189005a3a5c17e83350252050c766858b19ee315c25e84b315763bdc7778697008a0c4402381711db2137c43792750df649dc5ea4047993613a491f927508e1011674b82fd02523b3467b84b302862aec0c48c571dee12f477786971d7a130c0168c95008a05443f687ef105e1f6c41f82e3037e01e41af89311db203ec37d927701c6453c6f44045831200b417e8129037a06e40e080450fb21f74417884105c60d7c54e835c808b01dc03c8045008e0a82101ce9705fa04a413483130502360401681890092080c3ec807685030a047798e97058a0b9477b42c58b820cd4123828306b23a5c18982691d9a269c16243598b3a09dc730827d1d560a0413484b31d9a12f4777869706b21bec36b43599d9a3bcc2c58e970626169c1ac88ab0b950d667e085ab058b101476c415396520cdc8b1887f1795013e13e8eab02a60a0413e814306da013c34c859d09aa308492e808101120b145ea404f8df609dc73082811de6169c13e8eab04d23bdc1858359009e3bba0a9c28104ee09f401d8ef106d21bec0a98ef706160d448448ecc82a7054c1bcc3071d79054e82b8ef102a63bc41bc866918764bca1bccebd038a4eac5128bfb0a6a3f5c77a415381021b2c75e8153038a3bbc25c8a1e86d3050c1b4937b01023af418381c512010db61b4859d27850d66264815286a31d4c75e433f810a0c9e2438c12854702dc05c8a0e8517025c3b6828b0546164c508832a85470a2c04b876b0eda0a8ca6c832a85470a2c04b83d28517043404080970eca1db42f581d71bfe076c068897b022a059405c8993054505d62f68a10812f025c086853b0eca1db405583fd08124d540ba8a111f6905d608684fd1fb2274a0a7c18d0671))))) (q (q (q (ReplayFast.packedGroup 6 0x33ec01d92e5223d011e0128487008e13ec7b281e10156011c27d80250996121c01d8483021e02245118f2d05063dac23640478552009424381e1015600ec1fe8483021e022429d80fb1fa61d9c0408761011a45cc22a8283012e2444592907709fa067c37d80c9008e0bd2064c1010a3a39b47a381a11b1d025e22a84870de63d5427c83f927910236012848701563f4c310876707fa166404485790d261b0c34b80f909fa0a7c252820502f10096012859b090e02349428089057e3edc913809718823c6a04bc0250b36121c046928501120afc7db8097244e3cdc88f854917d6508a04bc4f9004a0234243859b278a18ac2fd92270f86061c15f84f709d60322046c025011a0afc242408d83c2025c0128629021e02343de87250dd20a92046c025011a07840d483fd012e18842958629021e022429d89d31ed60a0c5bb8257057e08e4670917321163f6469e815909fa2d0c26e408d83c2025c9108f68804b121c31880810112121c3188107244207840d484fb015604444e9802501190446243848309ee18c40f0809727e614ec9d98a0f07b23cb451681c2820f043c0f08487020e18c404b8110820f121c31881e1012e14ec08383211eee48842ec93b283c3243c0448511121e0c9c3b084870eda378c45288d90a76005c1c08081021e022407d8943243a0e5c25983250ea9075624f87eb15e106c631f909683531e3404b85ae82f305e44b9419d8526004c94f418b833a38720bfcd251e9a3d6c2148f528047062c04082db0a52062c0bf8a9905d629e43da8a5100461e043938b9f1792122c5478a7912b650e44d6885902de42aa011ca9914a205fc0d48a790f6a256c0f381d5287221743f488530046078452b8c55087244ac0d841e194a229e411681e080471ed401141d5953205fc0d481e703aa294453c87b5076e256c1168a97293e233c42a81e90dc213dc54741e794a2298453c817f12b608b4957844311fa4efca4f92e683ab1e1c54c8a5114c205fc0d48a7912b608b40ea9189152d075653c87b512b60754011c619089e294c636802314ad075653c87b5045a075452b81e18046294c05c82b683ab19040d8c8fd150106a653c87b512b608b4486890b230a1ebc54a8a6114a250e484b885b0f0618e431d88bf24520f3433286ab0d6645f20bfca9905d60b6c0c58529090e2a543d989ad0f5e06a453c81b109f62a5c0bf885910ae223c46581d523b6492c3ac93bf14c106c60fa8a4c83174dac2948a070a722a445448a7903160e7c530418b935a29e40c5895b016e40dc0d88a95230a479c86581f910ba20140f041b18e6e079c3139440831726b41118487152a29e40c58a532192432c05d885d100a06c40ca81e18a1607220d8c487152a432c42c888f135a1cdc41081d510c22a5a0c5c9ad04461cdc0c588610a76121c54a8a790f7626b454b8f6b03c206c404482d322dd078653c882120b607549fa912c831729e44d6822303162a5c7b581e10362208485d81d50d02224c82d885f27ea05fa0d8ca81090e140454a8a790f7626b40d981b127ea0f2c42c885d111e214c0ea92b708261a049be912b1056295a0f0c08903163dac54b8a79135a121c39b8483206a216444781d522de148a0eac48b0936474c547419b83361e0410d41978ec615320a7cd9f0e92370a02dc14f1ed500f60cb81e1019e082c06781d5007a016a105c10b0411065e0cb808483ab033c26c81e103aa031c0af80bd0c06212c0bb809f09f60d9a101d221006219ea0ffc7211d2907161868e0283831bd47b941bf941220b461f41bd890e034401f848711a206f40409221285a3ee4550838b05f5029e24380a6837b17ac80b417586c205d2051c2a9014506e623c871e834309bc40a419d863e33920cbc0c7020d01ce3a08072831b1eec178418b8d960bca032c66d00c9060e2f5820a82ff08ac34740578996015a01cc215007105c61a6818a82030cd455b40a98c0202a2065c9a92435015e10a8196807308144d940198072103c0148057135e006202bc029081600e404284d7019e04ac222403988162d0c84280290196088200cc05500720214a25805708161014013812f187202047f8868b264e443c00c93fc81b70fdc9f38dae81b331e489a4003a1e204040fc80db01b2000c1bb837505120b843e9416784a2046a0abc7bd09f651620a9c34d270504ae04080a30c61047604481fe8213102c0004107890e097a078c9a1069a28da071c9471e1502569518ed2811b422c19740798ba65042039c2950701016e0b2822f13b1013e044898a808f0b1c0c640458dda440201dc4d5034100ce2c78fc11156185c87a4005860a0012007d03d25ca1cf2000c03b009e00ec00084c91c1e003c01980471d5601e425684e91db2137c6c08189005a09a402287d902e21f1c13c8fef1cc1011e007803304fe011a000c03300023bcc2cb82090442242415f8406809f010461c400f801e3b3402d804f1de213048528ef6809f016c01d93fb009e01cc01d8485085e17f4297407380b600ec9fd89e080b7013c766800f096600ec70784c71dee1a5c02d400f809e003c8398e0e801f00cc6c0800f03123aac02783bf0b2e18b47668db9023600a453b400f807602340198d81005a3bdc071886d0fc2218c3e380011de6165c4358ecd0076100c62b8ed9008a3a5c025813f0d46) (ReplayFast.packedGroup 6 0x291c05d850d03a207340e48b8d0a522df40ca90ce82f33ccc24186a70206009423b817925b6216442d8837117e063430b81f3270e285c332863716e22b8c2e28a8129320d94759418d82063ccc0328aa5137202041878a0e82f3040c032808102db3694524415f82ca3814090c16d0355040e4f38103028e121c5b08abd004a185c70b8abd090e2d8430b81031bb200948328dc0822f06640324103810201960128487031a04841668eb302422c840af848702420b340c68025011205e407590751f6a3ccc4e78b1d0dda45e403288c10206142408b4179834611dc07d8b09074a05e20afcaa502430634012812102be078430c8eb283c3121c5ca812102be063401284a682bf057c5b2834d1401057e24381e1069a41d47da8b6102be18dc31f949915bd057e0f0834d090e2d843d98f331f6a1bb483a818d16ee04841d5861908ee40c43338b5f118622f440288cb0d6a2d5c0af8a330a7a07420f0c9e702420eac30c818d08ee121c3da90751f6a3ccc3768b7713fa07842b49031212e22f44fd938911961ad44f8815f8a86057a0f0c6370c7e52644e04121824226e41a68abc83432b041a689ba8243063401281211d6506360d08aa5031a1c742418047090e06845658335004a022404f81c703c201ec18e800f2886070488941e183c229e20dac483286106860078487239a063437d8025011203ec6e080bb0eb6068413a806d033a458448e418d866a121c0fb91cd01120d14353836506d60cd423b848703f606d41d2818d0792215c46586b713fa2c749a28b92836b0cd40128089068a1a9c1b5836503f649a423b848716122d842418b550c7a06d429480aa83f711dc2438b9516ca2c841ce8a1721d22ba431b949883ef11dc2438acb02422a945678acd157a48a41d08bfe8243121c09041f5805e0f7a0f4c26921b1079e27d868c83433c1c6c48e6903423b520f0ca55135a2a041158d28838709749114119825a04620d8cc05180506660408164830b133443a928712e9060e020893e82fb11ec8a8417996121af40d88ad4828f28cc0a38b0881e3240414e835301e105c649285b482df451c18c416da6d205240a68a2082b3010441e41338ed240e2088c50f099e008421040b98102152a030c5b30b2e40346ff85b30b2e403473a80291971011e2048060807b177410f40038006020407b40039626011ca2e80f7168e27c40888003007a11cc099812f05be201c597400393e22c4c5ab8981008e2d1c5c0945d124e24a45be861300060aa405c86311bc104465898b571302011c5a38b8128ba04445be400391d6216c45f8855108a21743f4872d0f7608b423f861323da0f3484b86b30d5618e431d8003102202c4413828906ee0dcc0fb830525f104461a688eb10b622fc42a88450e5a08b47038111060a4aec14291ed1a522b944128b688223184c6e540f796fa26040238b47147a41b405b8b571302403c589885d100a066411681c9028e27c2023cb1316fa26045ab87bb13e20d342f788552022011c5729033050a146407b8a3d02ca24d207bcb7d13022d5c3dd89f116260d342f788552022011c5729033050a216c45f913b23da2e02023cb1316ae03dc1ce839f008e2b148a08a3c81ef2df45ab898113e22c4c1a680f703722da207bc9f116ae2c4c1a6811102da05bc3768b7d0f7626042f78857105203dc32a8bbb151246e4127836102b241041bd818682b30a34562828516fa1ef40ac8b80822304440b6c4f916e904464f88b2f02da2df45ab87bb13022c4c1a685ef10ae20a442e880510b220ec42a86e5231e4754123811102f228f40b28171028e0e7c0388e05151205f41da8ac482fb28f44c0822d222e4d84850417985ba2d5c3dd83b7235e2e04023817d16f22f4c0bc87cc82fb1cac0f4863d16d2485c8578179850a2b140acc615056504465be8981232250aa087c0850581040e30a870e82031ef414b948a81f31c7404f40cb89020002064c477090e18943248fc9030619fa055c08d1f021cc2014c0250051023644b810302f90196009801b04b64402030c403081e00040308065011a2f3c4f080c923c64cfc6e687a10a1e13d406580f909f602ac04f8f3327fd02ae0308403019203e427d91e30156500a07cc06100ca103c064840323c61e8499f8001011a2f3c4f08dcd0a1e13d4065916f0f26276ca2a40cb89aa0612064c00100c201940468bcf13c2028405580c909aa1c6406586d50102033411c80d08197135466c40c980c2019404689e114d601840328001011a2f3c4f08919015609fc153408d83060094080406584120094064406180c228c410440618002103c0328487004a046c5e7860526ce40547c086dd0afa239403080c70196027c9ff808d09ae264c50c40cb89aa032a030c065090e103c08d8001004a2f3c7c093670c0a1b74472857d01f213540308081020f00fc85f40f98002009404f93ff00f3121c68793492705019620780f90b26021401480650202174c33885c71736061c03c86f120f101e62f580790bfa2cac21741018052164ca3f93f304aa2e6c15a40f98002262c0008bcf225e27849b386dd1f0215f42b89015123217ac33e835727fe086431281fb1dc1032610489090052060c7ff40ab8bce17ac1b5828e812f00f48794085804a0212046c1651dc21762023cb0d162500960128487008e)) (q (ReplayFast.packedGroup 6 0x35401c806f003a43b40d7804102c24094098812f257e01ca01cc0d5015a001402d87a10f321e4401c806501121bb40e3833901ae01ec13090ed1761035e06a808900b61bb40e3800501b2035c53040d9800a016c3d0879100720364464859d0dda1d0a06cc0ad25a6001402d87a10f220094044801d0dda071c19c8847156a085c95f9050803b02b4002801d00720dac7b58e0502be3ad47528ead09ba27344318883292a19aa056c065011208bc06393951f6e039c07480ad000a0194044870100b61e640638fb7272a039c01280d90082476206cc24300e715c49c24005803a016c3cc879100ca022411c80d5013e08441de8073000a08bc06393950e02422c7db80e701d21e54840849d0dee3fc427e400580e6022406a809f01b23ccc0028ea480e7022402d87990f22035404f83bd0422019411d869d0652149c168925a800b022402d87990f22035404f83bd00ca08ec3d08039000a4eac11e849700e60e049338fb6800b0354044809f01b23ccc0808e05003a2f440128f271e4a36340028f0c8203016c03282390476035404487990f22027c1de80d91e6600e40b082ef1761036602d86ed1f6a016c3c886ed01120354108806504761b9c1688799013e0ef41338c4d1c0a13ec09040d580b61e843cc879100722124464401d81aa019400e80c700b61a6c3d087990f2200e415c903f020201bc27180d907021bdc964410180b61e84032801d057220ac34d84090202042c0898139017e031c06287990f22009404483bd0a4e0a0c11d83811976160c09e860a8203035402d87a10f2200e404488c90689035602d801d0216044c375869b09f623a200ec05b0d361e8401c806501120074075870121da1ddc91193ab052216ec2c1859d047601bc37681c706723a8a037c039275602241a28f6b1d45007602d84eb003a01bc01280d501120d147b584fd09923752037c02501aa022400e834500ca016c3cc8791077a040437b848309fa1324a67806e82031a6c7c2401d88120354012806501123edc02d869b0f321e4437686eb0dd2071c7f98101050608ec840801d20ba12c426488f314d21492080c0d50112016c37681c70dd61a6c01283391ed2132493a8fa681ab00e402d84cb0f421e6428f40ad8306078a03ed3ab1c0d016e02d80250876120c012806500b6533a037c02511c5016e02d806f00ca031c01c91bd004a120c055406f80b6019408580c702260564037807d1c0e00e40128089090e264c6bc8ec51d4606240d3407d80ca031c01c802500fa0194063803927562f4c933913480df019406380bf018a00e40128089038e3eec454806f275606cc03ec54f200a0232037c065018a02fc04481c71f7622a408580c70226056401c8e07024201bc29482bd015a13740d988f51ee501be032810b018e044c0ac8e07018a02fc04481c71f7622a40ca833500de051c4f3406f80ca042c063811302b2381c9c480af0072009424391b32762217440281cf1496184c762405b80ca042c063811302b200e402d85530d1a3b042b8857d0db22e2414a93aa80b7016c2be80650216031c08981590072009424382b909f61f0c30084f712b20bec89a93aa80b700e427d9268807300940378aed0072016c1b5827500f901be01c805b06d601bc00b919e80fb019401c805b06ca01bc00b808902960cca02dc06f0e3a00e601c805b1ed601f4032814100b600e47b5815f09aa01ba03ec0252851016e032814100de1b2c0af806f0d9201f401c8065004a02242438339228e052c3d38ab900b501f6037870b00ca050403786cb0d861b243de8039004a061c3d387350e6e1ce40cb807d03860ce40af407da4b24934471403980ca0504037802500fa1ef436486cb090600e42bb87350e6e065c055403980de01f43658065011217b40818101090608e414185d70d860504012848726e2035455c80390276045c0a5939882771b2c3648af7131a2ddc233411780de019403e85d701124dc424381010906035408b832f1f6900e601c89c5095a0074409410389f201f6080806f0b3a040c03e813b0dae1a5c14f413b89ee040e012806f09fa1354a14806501120404023848300de13f426a84cb0d8e08e42ce8283004a274c0a58b7704ae0cbc0d8900d29f21dd40f892990b9a0bdc210813b1152238a03ec065011201f2080c06f02021a4c012859d15da1b5a080c70b00df0404799806e820313ec0378335004a040c4e981010671040e0128081183e00942d7806f066a01940448f6b02960cbc14f88f5095a4eec8c98b771fc608e494c406f80de0634081414b82ee05ca081c103022f0094711410380de009408185410011040e0448f830206027c0da82d48207040c241901482070094828406f81020094044815f183e0d12032c06f02da01947998fb502ea41d2037c16d00ca00940cc8117020601ba054c0a9167d040e0408f770242152c77080f280df06640818477090e052c5628b1316fa05e40374117822e06660b6802500ca066426b800883330664702810300ca009424380811d663a948d9861708921eec55289b919d2283a0ccc16d031b02244ab41798c2e18fc4a8416d80ca05e404086cb02ca040c090816d1c0d05e63538179090e2b2c799810300ca27f458e8b93073a34d48e08b8710ba2014040848727422b2c0818b1d073a27f411580652366) (q (ReplayFast.packedGroup 6 0x740228039004a011c0428005075a178201cc03900c2121c07d8b871726291c5b08db70d7900e6012808901f2003a00ec487003a4e0c012800f00722bc403080af066a02441b08bf914324e846594091a42a009203cc0250112003c023809f003a121c081871d09fa0fb49c18079003a121c0128089001e027c023803902061c7427e83ed15e20f1c29c806102922fe41fa8335269a1ee40e68091172a127c5a78017018a2f9482f4079803a121c0128089001e027c023803902061c7427e83ed15e20f1c29c8bf900c202bc3db8643270501860128089001e011c04f801d000a121c687841107da0604243801d1a1e003c0028089004a011c20883ef013e01844ff8487003a343c0028089004a003c023841107da27e437089e72712027c353833518bd0186012800508d61c3438b86cd0d8a03a2022c089008e0d3a007c02506d60094391800f004a0d8c0308085000a01ec18e807906fe168c2f084fb008901e6030807b08ae040a007c025001e00e203ac025010a0074044800501cd0186011848700722a540578a79135a281c3dd81d314c1011624389f3091d00960308039007e01d42d08005008a034ca37879b15420284012839702fd011603a8487008a00745fc93a11a1e4e0c115807900c2127c01c803f01a62bc40ea80a1020210b478f4075845e009403a8061003a0224002848702ce40744f54045811201d400280eb045e17b420884f9008a1a7c08f404580ea001404480610bda13e401c80eb017a030c2088025003a121c0bf941f010203949c1849f1a1e3e741d28341008a2ce2072c0750bda00e4030800501c903ae03a85ed00720094030801d000a121c94891c3007e009c050817f03aa0396072893881d318041b840e7a67e45bc0b38817093d01d602380050112046c002808900ea00742088025090e14040738bcf27fe08247b5833908ca028428a87131c65039e0738075003a121c076850080eb01ec044800500ea03ac9f1407580ea039e11780e680eb04e40448075017f3b0c1388d7880eb018403a80e9075d01d67b5813880c3018401c80c5018e02fc15c8075075a0094002948080eb3ed409b8f33000a02248b7933f008a1c0c4038e3300ea373407a8b5905d201f209bc01d090e28640a98d0e81eb079c012801d090e20942fb816309f627ca03ad13511ea467429182ed09f6514c18b406182723ccc3de801d000a04ec19c871b0dda04dc076807501ea18048bf80610e4904ee27c8141004a022400285ed050610442de8f9d0476055c385816e8273009400293fe826f0224002832d066205dc09b83148263004c7e9412f8f82200a095ceaf1d4a3da4224857e822f004c8f2405186260144126411380260572053c0470256029c08b8207002645dc6968647097e12340408487246e50b43df811329f2152c11d823910061a5c03f412b8732029a08bc0130f7e029c8488d4322ee28342ce87a68227004c0f8804722ed042e1aa908e8213004c8ef410381120014208405b80b628ca03cc079003904061d180bb056d03a68b081a929d9039e0448005023d0396972887481b717845be40d9802600140d240d5802645da065c40f0816023a064d1352376153a056c0130581028e023808e812f458c4e3408f802619ea039c01321c5017613a819c8043004c3184019816e05f2009c59b002600a4042801902563a9404086330bfa4d5a00cc0210cda0064014801308ee02140eb944c8033121c0098477012e0084336841100321e4c02e80c90052191406884fd00e6023c6498220811f2d04383941280e7121c0098477012e0084336841100321e4c02e80c91be21b44a54405d805219b40098477012e01cc072859b1f190086014848701a2004c23b808520462e42009c0cb021202142e380290002004c33786750b36008444085bb0ce606f413484870cb2023c02e93270c6617f48c68ee92936162437f8563116222bc43588b9014612cc27b84d709f60bfca5786f90b02334c74a40a3800e154a02ec0850c3a075c0ed8b5101020434538854b1b3201747749241293500860148001002606f42cd86750cde447c2fe8cdd25824ac431988210042076c2814013800200a42cd81bd048200540098673010a4ac48c68ee904e235ec20d8d60802700a42cd8241002a004c0de8001005219cc04285c7090e4ac405181d70102223406d8a968147021433a866f0b8e4c9c66785ff0c66098c132918119a6083c8d682491b31025e01483fd0002021404b8ccf015a10142e3806301aa03642a99327185a1b447ce84f107fa326c2438625093e2d0405185e92839036604b9327010a02b406a8ccf080a171c0318c2d0da2326c24380d90556189206cc3fd0001035e2f5828281ab101498185c6815b101406b80d5015a1f043c880850b8e0fbc1f683fd0052025c2cd85ff0c6606f451a85fd247e2e9c1078215065e13f42738ccb02562daa06bc0ad0f8200a404b890681ab00a496240ad88060ff47e84097810a188c3df861d012e192420285c700c623ec87d8796812f021404b84050b8d025e313861d0f7e188c243808500c623ec7ce83fd1936234c325808108ae4dcc068828b10e501ce02a841080df0214141404f809e0002032c0a1012d016e5138341133900e604480050235007600080058812016c3d0879900ca009400280ad01b2) (ReplayFast.packedGroup 6 0x13f40ae8fd90676062c5d4409d80ca01cc00d8031037a0ae413a855e80cb006c06780cb0966019410c84b300ca01cc00d8031014e004c0ac8d6924d202aa032c06500de001c0954065803606f406b801300ca4b540398031014e017c03781b7000e2c9c7528e050246427481c899280df006c0de803f0572029c2f580ef0026031c097809d070a4eac17d401b8036004c0ac80e70d0223dc13a905100360564073868111ee093c07b89d280af169c173401b82b2039c009806525aa006c13486590d0209d40378057002a09142b8859d083e35a44d794af1dc20e4487a88b110d62b141ef82ae80af039c02b807307fa006c2f580ef00264df4211811724d21cc445380c923920802037c11101cd015e073801b0bd60354324937d014a042403987bf01520204061814507fa191c7c1806f02261c7490e8057280d039e009843a8037004c21d80cb01ae17ac08480ef00e6056407380810f7e174408f845511ce02a400d80a5043a030c0a2817b09fa01be3df801300de37d2073c10d0f823ccc073410d81ce001c06585eb01ae03bc0398159021a4df400d821d01ce029400a81090152239c3408013023613ec06189d7027208ec7c98114827317ac086816321be400a08dc01329dd044600994ce81cf004c82840c982b2143c0888d690a9101962f5801300ca36fc783844d1da501962f580e7014e004c783815900ca052c46240658bd6039c053801301de05646b48ed31d863c1c462844901421a0421080651e020324770945c81cf17ac758800702b217ac08d88c50d02039c11c8013058204be05080c6823717ac0098f0681cf06f407385eb0026001c6e940e782b217ac00980c503de1a04073813b018a17ac6df40e78bd6004c7ba40db978a3b0a03ec64d0c1501be24694f8809f046c0ac849e807b362c1868d628073020400c87bd09f600eca2c4019808e1b2401e82430072006436187bd0e161ac4027877508aa01ba027c71d0d92020401c803d048601f420888fb0bbd00f601d87bd0032005401f870b0eea1cdc49788e2807300e4424801901b61b2c04084f926b6059409a403988161b24361856b1f1a013a00cc6c30d9200f4040807d0032036c365808102ca381c4cf800102ca381c23f80e680331b24361812f0ad63e3400c808101b614a431b904b02ae00e40b3839f2706051c0a693cf0b462b7c0b681390fc61f9480888010592072c142871082db0064040812f0d921b0c2b58f8d02ae00e405b81679466291c51d834d037100e600c808100720e7c00e41578102267400c839f13cd00664e780811442027c36186c9025e3e3458e86c90d8604bc2b580db01021b2c8258b1115aa168c0ab87e30031055e808887d111622548198459050a0f8489a89e308d22c6c8e4819b163104be3b1884881b7036c42486cb0d861b247c68002807b3e3401e812e81b71b2c58980810d961ce40ab816702da1d843cd804724fa036a0abc16502ad05b6040807c82cf0e241cf8a28825f004c097405184da014200cc225003102a630080a882c7004c40141338e2a04ca09ec013256904360098678820702143ad4057840a015a07bc013178503be009942c81b309bc077403384de00ca05dc58d109902d6a4686ee80eb131c231405b898e34da007c09f0742003a021c45d2a1500ee0b1801300761db49108043223d00ee01d801309f6040a01dc029004200ec0408029018a004c02d8a3d00720a8c6de8db3223e130467d8dc280b7020401480c50076036405d8dbd010a36bc009853901ee176201dc0810052031400993f301b2021401d810d0eca04f43b582b5142201d4001805b016a36cc6e1814f097606146dd4075802604f4042802927e61d9415a803b1422043400e80750682018206cc0290026046c01480811372283c042800101b22b140a4813b081610246d78d611b3e36fc1388a53022a2abc96e817482c700a401041618caa4dca098c695194d022e0458e1480fb01f48de870b0e3a10240f5914714ba005a03ec16109f610241fe840b0e3a1c543858fcb0b3a01f409887750e6e067a0b0c4090e3a1c2c0b04131824204c40b0c01300520b3a098c6fb1c0a38f471a8d6b1c96393402585a50b1609c42e588ab085611343e386011b4e495c8bf407d9f961b6409086970f3a01f459981311f0610aa0afc03f018d05762d884f482b3120405140598a1e0164543857d09da30547a4896714c9022e045800082af170c1c98e0682a70204062414b8142236c9348f80800b001485b4065800a01920a3c005278d000e002800281ef001407b4141800a257a09ec00504a904ee0028aee80870014021405f800a017a067c005019d00de0028036827300143be4137800a391a08fc00508c1046e0029506820700141954101800a48d207dc005183903e6002896081eb00144c540ed800a1f22075c005229d03a600288d081cf001449d40e5800a3ee2069c00512f503460029236819b001480f40c7800a0332062c00501a1030e0028230817b00144b6409f800a25aa048c00512c50226002897880f300144ad4075800a25ba030c005128901160028954807300144a94025800a264200ec00512ed005e0028488801f263c002c0050112046c007822f018e01d2007c079003a003c0128089008e027c0428005008a45bc01c8061002e417c2d185e080c3)))) (q (q (ReplayFast.packedGroup 6 0x5c09b800fa71a15aa006c053057e007c006823b009a0ae401f80cf001e3adc17d8449025e3b040db854300c240142be8c211f55003e02982bf009a0ae40074035800e2c843098b1c801f001c00b8825006a11dc00f80af09f6069c58f8a1516124d24049800e806b033c01a8e0906020c3474a8ed709f64dea01ac03f019e001c00f8449002e114c259840908160ff416c803509aa0c3403e806101e500d626a803500f9014e00382bf003e013401f8001011e04bc21f81ed1d6e150c0ec810101f651443098395014900f600380fa804f001c00b400d800e014c02682b9007e0afc067801f00e600344c9862d14d601742c2807b152a01a400092cf004e00f41868e0901e611240308e12807b007c2598e791d6e3b0c72c8d6507be01fc2d3886307ae132475f4027819e264c96780cf1dae264c02e8e6b14d63c24763862d0b0a0134259803d01b22382006c073057e007c02682b9007e033c0068e0901e6112421f80271c2500360298073057e007c02682b9007e016c0068ed7006b10cc21f8eed004f0184000400d807e01cc15f801f00a600343a8806b004e0ae4026805f0182028402d80350a9d017e06381b700bd01ae035805d00f6298a02fc4b31d4a08fc35d88cd0fe605540c480551af500d60038e7b1d96026400f85f509fe44d45ea801708a6106443c88b9197e23d47674027857e007c0298073001a1d4415c804d00b6009c2a19135019a17cc34182f6804f00fc15c804d00e60afc029800d00b6007c21f800100c210cc01a80270182153a013c007018e06dc0ec81df002e02ec772813f2592009c31a849500be2afa030c0a10a2a04bc8dd854303be454c80288f112ca15f47dd82f880b7001c02a801f0966016c03a81ed08920ff403082d880eb3b446bd8ed3004601ec138805d1d49016e20481ec801b0afc00f804d05720aa4763808d1d863adc0ad803f00d63a8c73c80cf1c0e12cc20785291d6e31ec0578d79031216340fa807500b6218c006800b024a049c40f8c3d0f560374112820c811b0afc00f82b91cf23b1c0678e07009a3adc4e6843f10c6000403f84c91d7e0ff41eb85a51d7101fe0ad801e80fb3dcc0e081c51d4101ce026894f009a13ec029804d09660ae415f80cf00aa246c4c9862d0ae201940b484c900e60afc0b4801f009a0ae406782a9036e150c7d590050ea2208a039cb091ed6027c530810b074e3a8a026c04d010200fc09782bf057201cc0268bcf0102167401f8001025e01fa026c095057e2f540038073011a02542ce82b9007e0afc03e80c103b2077c00b854911362094026871d0e2a1c2c7d291f31456004a046c073011a033c04e409580e6013404682bf003e0ae401f80cf0552025404ec1350d2e514a04ac0a10a9202d4063850f036e2e8404e80a3012a0dbc052409d813a39ea052c007169d028e0528e94812b025404e80a306de029674c84bd1c05028e3098b52813b3a0c25e8e00812b39ec7048e951d9e0c041b781191066214430983b0811b023415f8095003d0236046803f010204ba046c08d057e027400f408d811e0afc039859d057200fc03fc08d00fb001c2a9854b0d421d8c00b80cd01a201fc03e89c50d2e15ac469409d81020256003809c80e7001c15f801f00e6020404a809d96fa184c5c0409580e6020415c80cf1682278c7fc92f0811f0afc5ea407380e60afc15c808f012a05a44fb8a41019e2d6c13d8b16812b0afc15c8073011e00fc097855128920bea047c03f025e0344670906d05f501ce003803f057e01cc50680c7025e026c045c13717a901ce06794a880df094c2c14069803e11dc32f8f9b29ce022a028cf93009d00c600383fd002e3b242298409012900be00f844d087601646dd401f805e033c4f0801f08163622017c02f003e3622017c05504d23b5470b840f1e0e4b5401a827d04ee3acc734840b080a000476f802f103221ac03483de805f169c01a80510b563a7c1888ff31dfa12f41ef886310ca1f1c456889921ea414c23e833d0692269200fc01f008e3c1a00fc007006201a476a84b3003e10ec39883fd1dbe005c025845308ba228443b87e1005e016477e84bb1e1604cc009402f9c2e35b425e8a091dfa128c759401f800e12cc01783d1019e03ac70b81dd1d1212f41fe82351dfa005c76f801f0a36114c0258eeb1d3e4a8c04c8129248501a62598ed513c22f5410480cf007e385c09784bd01023bf4287854880633b540178067006201a44f08bd50412033c01f80eb0142385c387812f0a2a3b1475981b7010207641c281031e0e518c4708f0b123a21b418688f50fea3f7477e4069800e01a476a4031800e3b54033803100d30ff420484d100c3114c00b403180c2001c000847f13f9006e8d18d1480271e7404b803928a5001e009800701cd004e0ac801b0d024bdc0568007800e102c034808e800f011c00d808f00620dac00385e70406001e00384b30036004c32c806f1aee3a94759858f03ea219c45a81bd05720aa473b8ea30bea186c0298eb480df006c7b54007800e029c2a980070026023401f812e800f004c0038ea51d6637cc05180071aee0564752802f00263acc0db80a7037638147518e231f02007c5e38ead01763ad2032c9d5017a01c4531401b8bd601cc07781090036029c0188065013a01bc0de82b9019e46ec36a800707fa) (q (ReplayFast.packedGroup 6 0x2d52024cb63006629e400e89e71fb613dc5ae403380fe020c53c808b00d201c41b58032807b1f9c7e1403780e611fc00e4001804e000201ac039000e045401d8e23020e4142009c03b002500b6016803500723cca01ac03b006a007a016c007154a00b403a803d013e2c243dd8e7100c200dc56a8049053207e40fe80df1622464441290af11ba091c1428aff15e60c6c01a80810b450126030809f006a02dc0408a20806f027c03a8b091ce221743f48007154a00dc01e91a918aa0a14057810e805b027c03a803d14c22c243dd89cf00e200b201bc037008300ec01fc00d20a100de0038aa48067002c6bb4021811e0d34076400b8042102c0054021881600040068021244200dc9f68ed4804310fc910801e802b05344dc400780420aa400380cf0076005400f804120aa01ac03684d722ca2cf2010c0070076007c067806b09ae001c70f833505524b74067803b002a007c03184fd1fc60cda005c03b13c1001e019803b138600cc01d82a9000e01441df80da800f00ec0038619003d001e01f8033295e162c00585c100920f7c431882f0552008413481e900f641541548cd50622015401f805d000e358c6c583eb1ae9001e003807d00c90126a5f8063010a007a010c58b006652bc00382a907be21944568021003e2784226861707fa30fc6da40338552488400f803f000e00cc7048ed71d6e0c3404b4033809e019c13a82a9107240ec2cb857104d2488400f803f00ee01bc6b18e151bf21ccc024803304960b0c10940778552362c7848e6b1d8e0124019824b055a0b0c9928e8a80df273443288ad10c60f44027806704ea0aa481d859704d2488400f800701d6025c1868ec31cb239e42d38a030d52302a033d22100a3007c01f800700163ad475189930ea22c8201fc03b000e0aa4972801520721cc2005c03b008e007c00582ad00ce00fc15480e901d639ec2198e7e8017002c00f8e071d7201bc20580511d6d01be76185871af202fc043400b80ce101403783fd080602fc005406f80ce007c1568405007e0aa41fe8403001603944ae4067803e019c03783fd13c1019e00f80771eae019c3d882b1298e3582033c01f00ce02540468ec2812b019c00f8bc5011b161c043c617037d01de70382b11b3d019e03392d7017d01be6da82b11d71005603b82a91f26167438a80470e3a4c148b08245050600549bb88490f3a181c037834280ef001c00f806309f60252035c60d0e61018e035860d00c6270c25d802f0e6101ae6e182b11d8d001e04082a9018a001c004c03b0e61001e00380810552031401d801f00121d1c84294af00ee370c6d9814f00d613243a286871b7501de00482a901020502035c6170145001e01d808105520314003843a80c7053c15892f0801300ec00480810552018c00280990c2e007a031c59d05524b9400c800902860204031808524d61d7c078813d2765018e15492e522c23e4c0318275010d018e15492e5003200240409055060e034ca3c80f080130aa403580770032018c702808105524b94004926b0ebe03c2004c2a900ee4b9400440779326018e04082a9010a018c00f8077011a1684399408d810a017c7034077810a0aa40318e07003e0ac43998b8b1b3d018e040838f00c501ae0408fcb00c700140b2404f801a40f2022c731010a3da2016c22b079e21643fc81048017488400f80cf001a011402980010822018c027806b1d4a35ec704802d0312023476b86ff13ea0c2c9448ecf116222cc64d87f30fbe210c03b835f00160c440a88161036e0aea046c00d25c901160298001050602740468b2b003e197c022408d80a60a0c04e80010076007c32f808d1da5014e0508d7b010a007c00080a50142014c03d8447001a3202029c085003e161c000865f013a09d4053800d019e396c04d92e52076382487a80fd1dae15c445582c3105e4c9473d828700a607fa053c085003e000432f809d04ea396c07f8db2814b3b4c050c08500d502362208dbe80d7007c028c43f0001013e0008045887e3b4a00bc0810089004e309801e800f005c040804700260474208804f0026150400c80a1000e07ac27784fc802700643b687690ec6005c027854100d6458c28b859d00261b5c34c805080d71074046800080a32494a60938500a20002027d2ad0eda006405291630a8e013c03582c0809f02942b892ad002e029c0278000814f1db419140a5814a1b3c05c40a5802e1d8c3b480b90d8e53e427983f280d702840354007800e05c2051c00716f9000e0038002813b001c54a409b800e2b2a04cc00713e5025e00382cc812b001c5964093800e1eba047c0071a1d023600380f48117001c59a4089800e4e82041c00701110116003804480ff001c5b34075800e2c72039c00716c10096003802480d3001c4f44017802e07ac3b68aed00d101ae0af82c080d31da400b8019012d005e003845d002d018601d801e80bf0134186800980b6007a002c03b00120014040805f003e1ec41588da501f1017e6e18db1061a0c0c6cf92d31b59016e704844d1b3d014e2d38fc107ae314c0418ece809b3b5c4c98085003e038c006803f01d2196a007c0eb128d003600682bf007e003c8f98a0d0102031c04d812f000e022a007c007057e00fc026800d0476020409780c70136014c00080f5001e206a029c007007e020409780c70136) (ReplayFast.packedGroup 4 0x6e27d80159e660104004801b0102003400a8029003e0096090805a803700b41b585db001a002c134836506220054014801f0daa013402f805b00a60ff476180571d6e27344318fc10036396200ac029002a00fa011c05f0f610056004800d002a007626a8044802b00b42ed800d001612cc014801f009a345c02f94af1d6e396400e858080230054008401d9d8603646bc40178076005c049801e802f26b40168081002602743dd8023140e074c05b807880230024702400f813626e4556872f1579002606780090076033c4f084d71c3e033c005803b003e011c21d9113004e01641fe823708a62fcc00e92d5001e35ec6d980311d9e3b2401588771f9a1a4409685a5009600442b680b10166183c30880170049003e01d8047003e033c00e92d509ae387c8898237001600bc22686911ac236d42d2804b254609643e3860f0bea22ac2e480a31b5609a425d90a5001d0076769844d1b7d004e00e803916ca004c039401d803a0b5c0248b5716c6001c00e8033006e29e401e89e700e23f6c1ad805116ba0fb402a8d7900ba235c3fe87e903ca064202ec9e7003a01c40c9835b1fb61b0451980890b8a2af411387050d5a1b7c5b283b301c2213c1f28d96807b279c0248b5716c6007453c803700e205240c7803d0ff5014600e89e70d82))) (q (ReplayFast.packedGroup 3 0x4048400d80020d2a005c001288500260009160800b00040b540038006001400083be800b000400280030016014c1fe800d06ca128c8e492e5066a007427e4005800200b4004804d0006021400f800d000e2b343578acf0102054c0028024801b00040018335000e00b41b084f909f626e4007814d1589000e0008007005a002400181150076264c972905080070004003802d09f6000c0088ac480070004016803b003e000c003809b0c260682001c001010200d2000c047001200b40118015001a00642ce801b29d21b6434b81ad026221240058003026a4a9c02180210001008e00a871d001b00a400680230059) (q (ReplayFast.packedGroup 1 0x240058011009e017c1e48859103a001400a807b048e09cc0018007002e0064038800e8003000404d4019800226e200ac00114a5004600090d8801f) (ReplayFast.packedGroup 0 0x18007005a003400980010f76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34146 : (runProg 6 (evenMask 217) (s34146,get4 s34146 0) p34146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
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
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h48 h76 h82 h88 h90 h94 h96 h98 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34146 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1851 100),Z6067,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2738 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3686,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u82 Z1012 82),(R (R Z5288 u48 48) u112 112),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u100 Z2062 100),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2911 u88 88),(R (R Z7404 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z376 u24 24),Z4140,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1294,(R Z5529 u90 90),Z1294,Z1294⟩,⟨Z2300,(R Z6527 u94 94),Z2300,Z2300⟩,⟨(R Z3094 u44 44),(R (R Z7561 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z568,(R (R Z4885 u48 48) u112 112),Z568,Z568⟩,⟨(R Z1495 u94 94),(R (R Z5849 u48 48) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2537 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3237 63),Z7801,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z758,(R (R (R Z5111 u48 48) u90 90) u112 112),Z758,Z758⟩,⟨(R Z1919 u102 102),(R Z6128 u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2788,(R Z7107 u94 94),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1071 u81 81),(R (R Z5329 u90 90) u96 96),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2121,(R (R Z6380 u24 24) u88 88),Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R (R Z7500 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4540 u48 48) u96 96) u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1371,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1371,Z1371⟩,⟨Z2343,Z6571,Z2343,Z2343⟩,⟨(R u108 Z3116 108),(R Z7636 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z643,(R Z4919 u76 76),Z643,Z643⟩,⟨Z1513,Z5895,Z1513,Z1513⟩,⟨(R u49 Z2595 49),Z6889,(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3585,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 (R Z913 u81 81) 82),Z5177,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u38 Z1937 38),(R (R Z6240 u24 24) u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u63 Z2826 63),Z7150,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z281,Z3830,Z281,Z281⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5372 u96 96),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2153,Z6416,Z2153,Z2153⟩,⟨Z2991,(R (R (R Z7518 u24 24) u88 88) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z455,(R (R Z4740 u76 76) u96 96),Z455,Z455⟩,⟨Z1400,(R Z5661 u96 96),Z1400,Z1400⟩,⟨Z2380,Z6624,Z2380,Z2380⟩,⟨(R u127 Z3165 127),Z7671,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,(R (R (R Z4962 u48 48) u76 76) u112 112),Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5975 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,(R (R Z6957 u24 24) u88 88),Z2647,Z2647⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z965 u81 81),(R (R (R Z5231 u48 48) u90 90) u112 112),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2009,Z6316,Z2009,Z2009⟩,⟨Z2880,(R (R Z7313 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R u15 Z315 15),Z3874,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1241,(R Z5462 u96 96),Z1241,Z1241⟩,⟨Z2203,Z6462,Z2203,Z2203⟩,⟨(R u63 Z3024 63),(R (R Z7538 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4788 u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1429,(R (R (R Z5747 u48 48) u96 96) u112 112),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6717 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3208,(R Z7717 u94 94),Z3208,Z3208⟩⟩,⟨⟨Z715,(R Z4989 u76 76),Z715,Z715⟩,⟨Z1765,Z6019,Z1765,Z1765⟩,⟨Z2686,(R Z6990 u94 94),Z2686,Z2686⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3460,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z745 79),(R Z5074 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z6087,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u113 Z2745 113),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3706,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1046,(R (R Z5294 u48 48) u112 112),Z1046,Z1046⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z6366 u24 24) u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u49 Z2921 49),(R (R Z7409 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z380,Z4225,Z380,Z380⟩,⟨Z1301,(R (R (R (R Z5538 u48 48) u90 90) u96 96) u112 112),Z1301,Z1301⟩,⟨Z2314,(R Z6539 u98 98),Z2314,Z2314⟩,⟨Z3099,(R (R Z7565 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z579,(R (R Z4894 u48 48) u112 112),Z579,Z579⟩,⟨Z1501,(R (R Z5858 u48 48) u112 112),Z1501,Z1501⟩,⟨(R u49 Z2543 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3242 63),Z7828,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨Z35,Z3528,Z35,Z35⟩,⟨(R u15 Z763 15),Z5131,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1925 38),Z6136,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2797,Z7114,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z238 65),Z3774,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1076,(R Z5339 u90 90),Z1076,Z1076⟩,⟨Z2130,(R (R Z6390 u24 24) u88 88),Z2130,Z2130⟩,⟨Z2969,(R (R Z7504 u24 24) u88 88),Z2969,Z2969⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4659 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R Z5605 u96 96),Z1382,Z1382⟩,⟨Z2348,Z6580,Z2348,Z2348⟩,⟨(R u63 Z3125 63),(R Z7644 u98 98),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4926 u76 76) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1517,(R Z5911 u94 94),Z1517,Z1517⟩,⟨(R u49 Z2609 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,(R u127 Z3261 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z935,(R (R Z5188 u48 48) u112 112),Z935,Z935⟩,⟨(R u38 Z1941 38),(R Z6256 u98 98),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2840 127),Z7162,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z290,Z3843,Z290,Z290⟩,⟨(R Z1153 u24 24),(R (R Z5408 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2163 108),Z6424,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3002,(R (R (R Z7522 u24 24) u88 88) u98 98),Z3002,Z3002⟩⟩,⟨⟨Z472,(R Z4750 u76 76),Z472,Z472⟩,⟨Z1404,Z5690,Z1404,Z1404⟩,⟨(R (R Z2395 u102 102) u112 112),Z6643,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3182,Z7683,Z3182,Z3182⟩⟩,⟨⟨Z692,(R (R Z4972 u76 76) u90 90),Z692,Z692⟩,⟨(R Z1628 u24 24),(R Z5988 u94 94),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2670 u36 36),(R Z6972 u98 98),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3319⟩⟩,⟨⟨⟨Z146,Z3637,Z146,Z146⟩,⟨Z970,Z5240,Z970,Z970⟩,⟨Z2019,Z6338,Z2019,Z2019⟩,⟨(R Z2884 u24 24),(R (R Z7318 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3879,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1273,(R (R Z5505 u48 48) u112 112),Z1273,Z1273⟩,⟨(R u108 Z2217 108),Z6480,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3049 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4819 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5819 u48 48) u112 112),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2516 49),Z6742,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3215,(R Z7746 u98 98),Z3215,Z3215⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5009 u76 76) u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1788 u36 36),Z6031,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2691,(R Z6999 u98 98),Z2691,Z2691⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z5086,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 (R Z1867 u98 98) 100),Z6096,(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,⟨(R u38 Z2761 38),(R (R Z7089 u24 24) u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3722,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1053,Z5302,Z1053,Z1053⟩,⟨Z2104,(R (R Z6371 u24 24) u88 88),Z2104,Z2104⟩,⟨(R u49 Z2932 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z392,(R (R Z4356 u48 48) u112 112),Z392,Z392⟩,⟨Z1341,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1341,Z1341⟩,⟨Z2327,(R Z6548 u98 98),Z2327,Z2327⟩,⟨(R u108 Z3107 108),Z7577,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z590 u44 44),Z4902,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1505,(R (R Z5865 u48 48) u112 112),Z1505,Z1505⟩,⟨(R u49 Z2549 49),(R Z6830 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3249 127),Z7852,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3555,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5141 u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u38 Z1929 38),Z6147,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2803 u102 102),(R Z7129 u98 98),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u38 Z251 38),Z3799,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1096,(R Z5352 u96 96),Z1096,Z1096⟩,⟨Z2135,(R (R Z6395 u24 24) u88 88),Z2135,Z2135⟩,⟨Z2981,(R (R Z7509 u24 24) u88 88),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4696 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,Z5636,Z1392,Z1392⟩,⟨(R u38 Z2356 38),Z6595,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3140 63),(R Z7649 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4936 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1525,Z5947,Z1525,Z1525⟩,⟨(R u113 Z2623 113),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3601,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z949,(R Z5197 u96 96),Z949,Z949⟩,⟨(R u38 Z1949 38),Z6280,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u127 Z2849 127),Z7171,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z297 u102 102),Z3858,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1174,(R Z5419 u90 90),Z1174,Z1174⟩,⟨Z2169,Z6443,Z2169,Z2169⟩,⟨Z3012,(R (R (R Z7527 u24 24) u88 88) u98 98),Z3012,Z3012⟩⟩,⟨⟨Z480,Z4761,Z480,Z480⟩,⟨Z1408,(R (R Z5703 u48 48) u112 112),Z1408,Z1408⟩,⟨(R Z2399 u102 102),Z6667,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3195,(R (R Z7693 u94 94) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z696,(R (R Z4976 u76 76) u90 90),Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5995,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2678,Z6978,Z2678,Z2678⟩,Z3324⟩⟩,⟨⟨⟨Z158,Z3644,Z158,Z158⟩,⟨Z990,Z5251,Z990,Z990⟩,⟨Z2027,(R (R Z6350 u24 24) u88 88),Z2027,Z2027⟩,⟨Z2896,(R Z7356 u98 98),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z341 79),Z3883,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5515 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 Z2224 108),Z6492,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3057 127),(R (R Z7548 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4842,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1455,(R (R Z5833 u48 48) u112 112),Z1455,Z1455⟩,⟨(R u113 Z2526 113),(R Z6768 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R Z3225 u94 94),(R Z7756 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5038 u48 48) u76 76) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1798 100),(R (R Z6047 u24 24) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2700,Z7018,Z2700,Z2700⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),(R (R Z5098 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1897,(R (R Z6115 u24 24) u88 88),Z1897,Z1897⟩,⟨(R u38 Z2773 38),(R (R Z7094 u24 24) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,(R (R Z5309 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2109,(R (R Z6375 u24 24) u88 88),Z2109,Z2109⟩,⟨(R u113 Z2947 113),(R (R Z7495 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z401,(R (R Z4456 u48 48) u112 112),Z401,Z401⟩,⟨Z1364,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1364,Z1364⟩,⟨Z2338,(R Z6559 u98 98),Z2338,Z2338⟩,⟨(R u108 Z3111 108),Z7614,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4907 u76 76) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1509,Z5874,Z1509,Z1509⟩,⟨(R u113 Z2572 113),Z6873,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3253 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z902 82),(R Z5147 u96 96),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u38 Z1933 38),Z6164,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2808 63),(R Z7135 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u38 Z263 38),Z3823,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u82 Z1108 82),Z5362,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2143,(R (R Z6400 u24 24) u88 88),Z2143,Z2143⟩,⟨Z2987,(R (R (R Z7513 u24 24) u88 88) u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4720 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,(R (R Z5649 u48 48) u112 112),Z1396,Z1396⟩,⟨(R u38 Z2366 38),Z6615,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3154 127),Z7663,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z677,(R (R (R Z4948 u48 48) u76 76) u112 112),Z677,Z677⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5959,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z6952 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z953,Z5220,Z953,Z953⟩,⟨Z2002,(R (R Z6294 u24 24) u88 88),Z2002,Z2002⟩,⟨Z2859,(R (R (R Z7309 u24 24) u88 88) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z302 15),Z3864,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1180 u88 88),Z5447,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2178 108),(R Z6452 u94 94),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3016 u90 90),(R (R Z7532 u24 24) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z484,Z4768,Z484,Z484⟩,⟨Z1413,(R Z5736 u96 96),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6695,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3199,(R Z7708 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z706,(R (R Z4980 u76 76) u96 96),Z706,Z706⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6007,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2682,(R (R Z6982 u94 94) u98 98),Z2682,Z2682⟩,Z3351⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3666,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u82 Z1000 82),(R (R (R Z5264 u48 48) u96 96) u112 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u38 Z2033 38),(R (R Z6356 u24 24) u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2907 u88 88),(R (R (R Z7400 u24 24) u88 88) u94 94),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z349,(R (R Z4036 u48 48) u112 112),Z349,Z349⟩,⟨(R Z1287 u81 81),(R Z5520 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6503 u94 94),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3068,(R (R Z7553 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),(R Z4856 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R (R Z5843 u48 48) u112 112),Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3229 u94 94),(R Z7766 u98 98),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1808,Z6056,Z1808,Z1808⟩,⟨(R u113 Z2727 113),(R (R Z7054 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z5059 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z6072,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2739 113),(R (R Z7082 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z179,Z3697,Z179,Z179⟩,⟨(R Z1021 u88 88),Z5290,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u100 Z2063 100),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2912,(R (R Z7405 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z377 u24 24),Z4168,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1295,(R Z5531 u90 90),Z1295,Z1295⟩,⟨Z2301,(R Z6532 u94 94),Z2301,Z2301⟩,⟨(R Z3095 u44 44),(R (R Z7562 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z573,Z4888,Z573,Z573⟩,⟨(R Z1496 u94 94),Z5851,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z6800 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3238 63),Z7813,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3521,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z759 15),(R Z5112 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1920 u102 102),(R Z6131 u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2790,(R Z7108 u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1072 u81 81),(R Z5333 u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2122,(R (R Z6386 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u113 Z2958 113),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,(R (R Z4633 u48 48) u112 112),Z406,Z406⟩,⟨Z1375,(R Z5585 u90 90),Z1375,Z1375⟩,⟨Z2344,Z6572,Z2344,Z2344⟩,⟨(R u108 Z3117 108),(R Z7639 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4921 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1514,(R (R Z5898 u24 24) u88 88),Z1514,Z1514⟩,⟨(R u49 Z2596 49),(R Z6890 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3258 127)⟩⟩,⟨⟨⟨Z88,Z3587,Z88,Z88⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5179 u48 48) u112 112),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u38 Z1938 38),Z6244,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2829,Z7157,Z2829,Z2829⟩⟩,⟨⟨Z284,Z3831,Z284,Z284⟩,⟨Z1129,(R (R Z5393 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2154,Z6419,Z2154,Z2154⟩,⟨Z2992,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z459,(R Z4744 u76 76),Z459,Z459⟩,⟨Z1401,(R Z5662 u96 96),Z1401,Z1401⟩,⟨Z2381,Z6628,Z2381,Z2381⟩,⟨(R u127 Z3166 127),Z7672,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,(R (R Z4966 u76 76) u90 90),Z689,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5976 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2656,(R (R Z6958 u24 24) u88 88),Z2656,Z2656⟩,(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z966 u81 81),(R Z5234 u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2013,Z6318,Z2013,Z2013⟩,⟨(R Z2881 u24 24),(R (R Z7314 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z318 15),Z3875,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1256,(R (R Z5484 u48 48) u112 112),Z1256,Z1256⟩,⟨Z2204,Z6466,Z2204,Z2204⟩,⟨(R u63 Z3025 63),(R (R Z7539 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4795 u48 48) u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z5748 u48 48) u96 96) u112 112),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2509 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3209,(R Z7728 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R Z718 u94 94),(R (R (R Z4998 u48 48) u76 76) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1782,Z6023,Z1782,Z1782⟩,⟨(R u100 Z2687 100),(R Z6993 u98 98),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3462,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),(R Z5077 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6088,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2750,(R (R Z7086 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R Z188 u76 76),Z3716,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1048,Z5296,Z1048,Z1048⟩,⟨Z2083,(R (R Z6367 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u49 Z2927 49),(R (R Z7410 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z383,(R (R Z4237 u48 48) u112 112),Z383,Z383⟩,⟨Z1304,(R (R Z5539 u90 90) u96 96),Z1304,Z1304⟩,⟨Z2318,(R Z6543 u98 98),Z2318,Z2318⟩,⟨(R u108 Z3100 108),(R (R Z7566 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z586,(R (R Z4898 u48 48) u112 112),Z586,Z586⟩,⟨Z1502,(R (R Z5859 u48 48) u112 112),Z1502,Z1502⟩,⟨(R u49 Z2544 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3244 63),Z7829,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z764 15),(R (R Z5134 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1926 38),Z6139,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R Z2800 u102 102),Z7117,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1084,Z5340,Z1084,Z1084⟩,⟨Z2131,(R (R Z6391 u24 24) u88 88),Z2131,Z2131⟩,⟨Z2972,(R (R Z7505 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4660 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,(R Z5606 u96 96),Z1388,Z1388⟩,⟨(R u38 Z2353 38),Z6587,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3127 63),(R Z7645 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4930 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1518,(R Z5915 u98 98),Z1518,Z1518⟩,⟨(R u49 Z2610 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3262 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z940,(R (R Z5189 u48 48) u112 112),Z940,Z940⟩,⟨(R u38 Z1942 38),Z6260,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2841 127),Z7167,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z294,Z3847,Z294,Z294⟩,⟨Z1167,(R (R Z5412 u48 48) u112 112),Z1167,Z1167⟩,⟨(R u108 Z2165 108),Z6428,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3003,(R (R (R Z7523 u24 24) u88 88) u98 98),Z3003,Z3003⟩⟩,⟨⟨Z473,Z4751,Z473,Z473⟩,⟨Z1405,Z5692,Z1405,Z1405⟩,⟨(R (R Z2396 u102 102) u112 112),Z6652,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3184,Z7685,Z3184,Z3184⟩⟩,⟨⟨Z693,(R (R Z4973 u76 76) u90 90),Z693,Z693⟩,⟨Z1629,(R Z5990 u98 98),Z1629,Z1629⟩,⟨(R Z2671 u36 36),Z6974,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3320⟩⟩,⟨⟨⟨Z149,Z3639,Z149,Z149⟩,⟨Z978,(R (R Z5243 u48 48) u112 112),Z978,Z978⟩,⟨Z2022,Z6343,Z2022,Z2022⟩,⟨(R Z2885 u24 24),(R (R Z7319 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3880,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1274,(R Z5509 u90 90),Z1274,Z1274⟩,⟨(R u108 Z2218 108),Z6482,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3050 127),(R (R Z7544 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z4822 u48 48) u90 90) u112 112),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5824 u48 48) u112 112),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2517 49),Z6744,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3217,(R Z7750 u98 98),Z3217,Z3217⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5010 u76 76) u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1789 u36 36),Z6032,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2692 100),Z7009,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z5087,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,Z6100,Z1871,Z1871⟩,⟨(R u38 Z2767 38),(R (R Z7091 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z206 1),Z3724,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1057,(R (R Z5303 u48 48) u112 112),Z1057,Z1057⟩,⟨Z2105,(R (R Z6372 u24 24) u88 88),Z2105,Z2105⟩,⟨(R u113 Z2940 113),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z394,(R (R (R Z4408 u48 48) u90 90) u112 112),Z394,Z394⟩,⟨Z1343,(R (R (R Z5568 u48 48) u90 90) u112 112),Z1343,Z1343⟩,⟨Z2328,(R Z6555 u98 98),Z2328,Z2328⟩,⟨Z3108,(R Z7581 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R Z591 u44 44),Z4903,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1506,(R (R Z5869 u48 48) u112 112),Z1506,Z1506⟩,⟨(R u113 Z2568 113),(R Z6842 u98 98),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3250 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3557,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5144 u48 48) u96 96) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1930 38),Z6148,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2804 u102 102),(R Z7131 u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u38 Z256 38),Z3800,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R (R Z1098 u18 18) u24 24),Z5356,(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2136,(R (R Z6396 u24 24) u88 88),Z2136,Z2136⟩,⟨Z2983,(R (R Z7510 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z440 65),Z4708,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R (R Z5639 u48 48) u112 112),Z1393,Z1393⟩,⟨(R u38 Z2357 38),Z6596,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3151 127),(R Z7650 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4938 u76 76) u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1526,Z5954,Z1526,Z1526⟩,⟨(R u113 Z2624 113),(R (R (R Z6949 u24 24) u88 88) u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z950,(R (R Z5204 u48 48) u112 112),Z950,Z950⟩,⟨Z1977,Z6284,Z1977,Z1977⟩,⟨(R u127 Z2850 127),(R (R Z7293 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3860,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1176 u88 88),(R (R Z5420 u90 90) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2172,Z6444,Z2172,Z2172⟩,⟨(R Z3013 u90 90),(R (R (R Z7528 u24 24) u88 88) u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z481,(R (R Z4764 u48 48) u112 112),Z481,Z481⟩,⟨Z1410,(R (R Z5704 u48 48) u112 112),Z1410,Z1410⟩,⟨(R (R Z2400 u102 102) u112 112),Z6668,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3196,(R (R Z7695 u94 94) u98 98),Z3196,Z3196⟩⟩,⟨⟨Z697,(R (R Z4977 u76 76) u90 90),Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5996,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2679 100),Z6979,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3325⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3647,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z5254 u48 48) u112 112),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2028,(R (R Z6351 u24 24) u88 88),Z2028,Z2028⟩,⟨Z2897,(R Z7361 u98 98),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z343 79),Z3884,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5517 u48 48) u90 90) u112 112),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2229,(R (R Z6495 u94 94) u98 98),Z2229,Z2229⟩,⟨(R u127 Z3061 127),(R (R Z7549 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4845 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1469,(R (R Z5834 u48 48) u112 112),Z1469,Z1469⟩,⟨(R u113 Z2527 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3226 u94 94),(R Z7758 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5039 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1799 100),(R (R Z6048 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2701 49),Z7020,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R Z5102 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1911,(R (R Z6116 u24 24) u88 88),Z1911,Z1911⟩,⟨Z2775,Z7095,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z3741,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1065,Z5310,Z1065,Z1065⟩,⟨Z2110,(R (R Z6376 u24 24) u88 88),Z2110,Z2110⟩,⟨(R u113 Z2952 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4500 u48 48) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1366,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1366,Z1366⟩,⟨Z2339,(R Z6563 u98 98),Z2339,Z2339⟩,⟨Z3112,Z7617,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4910 u76 76) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,Z5879,Z1510,Z1510⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6879,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3575,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z903 82),(R (R Z5168 u48 48) u112 112),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u38 Z1934 38),Z6168,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2811 63),(R Z7136 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u38 Z267 38),Z3826,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u82 Z1109 82),(R Z5366 u96 96),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2144,(R Z6408 u94 94),Z2144,Z2144⟩,⟨Z2988,(R (R (R Z7514 u24 24) u88 88) u94 94),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z449 65),(R Z4733 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1397,(R Z5656 u96 96),Z1397,Z1397⟩,⟨Z2367,Z6619,Z2367,Z2367⟩,⟨(R u127 Z3162 127),Z7665,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z678,(R Z4951 u76 76),Z678,Z678⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5960,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z960,(R Z5222 u90 90),Z960,Z960⟩,⟨Z2004,(R Z6306 u94 94),Z2004,Z2004⟩,⟨Z2860,(R (R (R Z7310 u24 24) u88 88) u98 98),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z305 15),Z3866,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1181,(R (R Z5450 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2181,(R Z6455 u98 98),Z2181,Z2181⟩,⟨(R Z3017 u90 90),(R (R Z7533 u24 24) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z485,(R (R Z4780 u48 48) u112 112),Z485,Z485⟩,⟨Z1414,(R Z5737 u96 96),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6702,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3200,(R Z7710 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z708,(R Z4984 u76 76),Z708,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6008,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2683 100),(R Z6984 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3352⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3677,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1004,(R Z5266 u96 96),Z1004,Z1004⟩,⟨(R u38 Z2034 38),(R (R (R Z6357 u24 24) u88 88) u94 94),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2908 u88 88),(R (R (R Z7401 u24 24) u88 88) u98 98),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z353,(R Z4100 u76 76),Z353,Z353⟩,⟨Z1289,(R (R Z5521 u90 90) u96 96),Z1289,Z1289⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6504 u94 94),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3071,(R (R Z7554 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),(R Z4857 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,Z5845,Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3233 63),(R Z7767 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1817,(R Z6062 u98 98),Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R Z7058 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),Z5060,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z6079,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2743 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3699,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1023,Z5291,Z1023,Z1023⟩,⟨Z2066,(R (R (R Z6363 u24 24) u88 88) u98 98),Z2066,Z2066⟩,⟨(R u49 Z2914 49),(R (R Z7407 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4173 u48 48) u112 112),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1298,(R (R Z5535 u90 90) u96 96),Z1298,Z1298⟩,⟨Z2302,(R Z6535 u98 98),Z2302,Z2302⟩,⟨(R Z3096 u44 44),(R (R Z7563 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z576,(R (R Z4890 u48 48) u112 112),Z576,Z576⟩,⟨(R Z1497 u94 94),(R (R Z5853 u48 48) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2541,(R (R Z6802 u24 24) u88 88),Z2541,Z2541⟩,⟨(R u63 Z3239 63),Z7815,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R Z5114 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1922 u102 102),(R Z6132 u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2792,Z7111,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1074 u81 81),(R (R (R Z5336 u48 48) u90 90) u112 112),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2125,(R (R Z6387 u24 24) u88 88),Z2125,Z2125⟩,⟨Z2961,(R (R (R Z7502 u24 24) u88 88) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4636 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,(R Z5601 u96 96),Z1376,Z1376⟩,⟨Z2345,Z6576,Z2345,Z2345⟩,⟨Z3119,(R Z7641 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4923 u76 76) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1515,(R (R Z5899 u24 24) u88 88),Z1515,Z1515⟩,⟨(R u49 Z2597 49),Z6892,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3259 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z5183 u48 48) u112 112),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u38 Z1939 38),Z6248,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u127 Z2834 127),Z7159,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z285,Z3832,Z285,Z285⟩,⟨Z1142,(R (R Z5399 u48 48) u112 112),Z1142,Z1142⟩,⟨Z2155,Z6420,Z2155,Z2155⟩,⟨Z2994,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2994,Z2994⟩⟩,⟨⟨Z462,(R (R (R Z4747 u48 48) u76 76) u112 112),Z462,Z462⟩,⟨Z1402,(R (R Z5683 u48 48) u112 112),Z1402,Z1402⟩,⟨Z2384,Z6632,Z2384,Z2384⟩,⟨Z3175,Z7677,Z3175,Z3175⟩⟩,⟨⟨Z690,(R (R Z4967 u76 76) u90 90),Z690,Z690⟩,⟨Z1619,Z5984,Z1619,Z1619⟩,⟨Z2665,Z6959,Z2665,Z2665⟩,Z3317⟩⟩,⟨⟨⟨Z139,Z3633,Z139,Z139⟩,⟨(R Z967 u81 81),Z5235,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2015,Z6319,Z2015,Z2015⟩,⟨(R Z2882 u24 24),(R (R Z7316 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3876,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1259,(R (R Z5490 u48 48) u112 112),Z1259,Z1259⟩,⟨(R Z2212 u44 44),Z6468,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z7540 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4814 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z5749 u48 48) u96 96) u112 112),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2511 49),(R Z6737 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3211,(R Z7741 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z719,(R (R Z5005 u76 76) u96 96),Z719,Z719⟩,⟨(R Z1786 u36 36),Z6024,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2688,(R Z6994 u98 98),Z2688,Z2688⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z5081,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1863 100),Z6091,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2753,(R (R Z7087 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z194,Z3718,Z194,Z194⟩,⟨Z1051,Z5297,Z1051,Z1051⟩,⟨Z2084,(R (R Z6368 u24 24) u88 88),Z2084,Z2084⟩,⟨(R u49 Z2929 49),(R Z7449 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z386,(R (R Z4239 u48 48) u112 112),Z386,Z386⟩,⟨Z1307,(R (R Z5540 u90 90) u96 96),Z1307,Z1307⟩,⟨Z2319,(R Z6544 u98 98),Z2319,Z2319⟩,⟨Z3101,(R Z7567 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4899 u48 48) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1503,(R (R Z5863 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2546 49),(R Z6818 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3247 63),Z7839,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),Z5135,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1927 38),Z6144,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2801,(R Z7121 u94 94),Z2801,Z2801⟩⟩,⟨⟨Z244,Z3794,Z244,Z244⟩,⟨Z1085,Z5346,Z1085,Z1085⟩,⟨Z2133,(R (R Z6392 u24 24) u88 88),Z2133,Z2133⟩,⟨Z2977,(R (R Z7506 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z426 1),Z4676,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R (R Z5628 u48 48) u112 112),Z1389,Z1389⟩,⟨Z2354,Z6588,Z2354,Z2354⟩,⟨(R u63 Z3128 63),(R Z7646 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4933 u48 48) u76 76) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1519,Z5918,Z1519,Z1519⟩,⟨(R u113 Z2621 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3263 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3596,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z941,(R Z5194 u90 90),Z941,Z941⟩,⟨(R u38 Z1943 38),Z6264,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2846 127),Z7168,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3848,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1168,(R (R Z5413 u48 48) u112 112),Z1168,Z1168⟩,⟨(R u108 Z2166 108),Z6435,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3005,(R (R (R Z7524 u24 24) u88 88) u98 98),Z3005,Z3005⟩⟩,⟨⟨Z475,(R Z4754 u90 90),Z475,Z475⟩,⟨Z1406,(R (R Z5694 u48 48) u112 112),Z1406,Z1406⟩,⟨(R Z2397 u112 112),Z6660,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3188,(R (R Z7689 u94 94) u98 98),Z3188,Z3188⟩⟩,⟨⟨Z694,(R (R Z4974 u76 76) u90 90),Z694,Z694⟩,⟨(R Z1630 u24 24),(R Z5991 u98 98),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2672 u36 36),Z6975,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3321⟩⟩,⟨⟨⟨Z153,Z3641,Z153,Z153⟩,⟨Z979,Z5245,Z979,Z979⟩,⟨Z2024,Z6344,Z2024,Z2024⟩,⟨Z2886,Z7339,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z335 79),Z3881,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1277,(R (R Z5510 u90 90) u96 96),Z1277,Z1277⟩,⟨(R u108 Z2219 108),Z6486,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3051 127),(R (R Z7545 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4825 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1447,(R (R Z5828 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6747,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3220,(R Z7752 u98 98),Z3220,Z3220⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5011 u76 76) u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1796 100),Z6040,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2693 100),Z7012,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z5088 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1873 38),Z6108,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2768,(R (R Z7092 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z207 1),Z3733,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1058,(R (R Z5307 u48 48) u112 112),Z1058,Z1058⟩,⟨Z2107,(R (R Z6373 u24 24) u88 88),Z2107,Z2107⟩,⟨(R u113 Z2943 113),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z397,(R Z4419 u90 90),Z397,Z397⟩,⟨Z1356,(R Z5569 u90 90),Z1356,Z1356⟩,⟨Z2329,(R Z6556 u98 98),Z2329,Z2329⟩,⟨(R u108 Z3109 108),(R Z7587 u94 94),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z618,(R Z4905 u76 76),Z618,Z618⟩,⟨Z1507,(R (R Z5870 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2569 113),(R Z6847 u98 98),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3251 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3561,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5145 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1931 38),Z6155,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2805 u102 102),(R Z7133 u98 98),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z261,Z3813,Z261,Z261⟩,⟨(R Z1100 u24 24),(R (R Z5359 u48 48) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2141,(R (R Z6398 u24 24) u88 88),Z2141,Z2141⟩,⟨Z2984,(R (R Z7511 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4712 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R (R Z5643 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2358,Z6600,Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R Z7651 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z669,(R (R Z4941 u76 76) u96 96),Z669,Z669⟩,⟨Z1553,Z5955,Z1553,Z1553⟩,⟨(R u113 Z2632 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z951,Z5207,Z951,Z951⟩,⟨Z1990,Z6288,Z1990,Z1990⟩,⟨(R u127 Z2852 127),(R (R Z7307 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z299 u102 102),Z3861,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1177 u88 88),(R (R (R Z5427 u48 48) u90 90) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2174 108),Z6448,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R Z3014 u90 90),(R (R (R Z7529 u24 24) u88 88) u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z482,Z4765,Z482,Z482⟩,⟨Z1411,(R (R (R Z5728 u48 48) u96 96) u112 112),Z1411,Z1411⟩,⟨Z2401,Z6672,Z2401,Z2401⟩,⟨Z3197,(R Z7697 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z702,(R (R Z4978 u76 76) u90 90),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6000,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2680,Z6980,Z2680,Z2680⟩,Z3327⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3649,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u82 Z998 82),Z5257,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2029,(R (R Z6352 u24 24) u88 88),Z2029,Z2029⟩,⟨Z2899,Z7387,Z2899,Z2899⟩⟩,⟨⟨(R u79 Z344 79),Z3885,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5518 u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2241,(R (R Z6496 u94 94) u98 98),Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R (R Z7550 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4852 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R (R Z5839 u48 48) u112 112),Z1470,Z1470⟩,⟨(R u113 Z2528 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3227 u94 94),(R Z7764 u98 98),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5040 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1800 100),Z6052,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2707 49),Z7032,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3510,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R (R Z5104 u90 90) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1912,Z6123,Z1912,Z1912⟩,⟨Z2781,(R Z7096 u94 94),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z225 65),Z3742,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1069,Z5312,Z1069,Z1069⟩,⟨Z2115,(R (R Z6378 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u113 Z2953 113),(R (R Z7498 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4537 u48 48) u96 96) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1369,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1369,Z1369⟩,⟨Z2341,(R Z6564 u98 98),Z2341,Z2341⟩,⟨(R u108 Z3113 108),(R (R Z7633 u94 94) u98 98),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1511,Z5883,Z1511,Z1511⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6885,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z5174 u48 48) u112 112),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u38 Z1935 38),Z6236,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u63 Z2814 63),Z7141,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z275,Z3827,Z275,Z275⟩,⟨Z1112,(R (R (R Z5369 u48 48) u96 96) u112 112),Z1112,Z1112⟩,⟨Z2145,(R Z6411 u98 98),Z2145,Z2145⟩,⟨Z2989,(R (R (R Z7515 u24 24) u88 88) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z450 65),(R Z4734 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,(R (R (R Z5659 u48 48) u96 96) u112 112),Z1398,Z1398⟩,⟨(R u38 Z2368 38),Z6622,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3163 127),Z7667,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z683,(R (R Z4952 u76 76) u90 90),Z683,Z683⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5968,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z961,(R (R Z5224 u90 90) u96 96),Z961,Z961⟩,⟨Z2006,(R Z6308 u94 94),Z2006,Z2006⟩,⟨Z2870,(R (R Z7311 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z308 15),Z3868,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1235,(R Z5457 u96 96),Z1235,Z1235⟩,⟨(R Z2187 u98 98),(R Z6456 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3018,(R (R Z7535 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z492,Z4782,Z492,Z492⟩,⟨Z1415,(R (R (R Z5739 u48 48) u96 96) u112 112),Z1415,Z1415⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6703,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3201,(R Z7714 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z710,(R (R (R Z4987 u48 48) u76 76) u112 112),Z710,Z710⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6015,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2684,(R Z6986 u94 94),Z2684,Z2684⟩,Z3355⟩⟩,⟨⟨⟨Z173,Z3680,Z173,Z173⟩,⟨(R u82 Z1010 82),(R Z5267 u96 96),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2040,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2040,Z2040⟩,⟨(R Z2909 u88 88),(R (R Z7402 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z360,(R (R (R Z4108 u48 48) u76 76) u112 112),Z360,Z360⟩,⟨Z1291,(R Z5525 u90 90),Z1291,Z1291⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z6519 u94 94),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨Z3082,(R (R Z7555 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨(R Z562 u76 76),(R Z4858 u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1492,(R (R Z5847 u48 48) u112 112),Z1492,Z1492⟩,⟨(R u113 Z2534 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3234 63),(R Z7768 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z6063 u98 98),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u113 Z2732 113),Z7062,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z744 79),(R (R Z5069 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1854 100),Z6080,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2744 113),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3703,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1025,Z5292,Z1025,Z1025⟩,⟨(R u100 Z2075 100),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u49 Z2920 49),(R (R Z7408 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4176 u48 48) u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1300,(R (R Z5536 u90 90) u96 96),Z1300,Z1300⟩,⟨Z2313,(R Z6536 u98 98),Z2313,Z2313⟩,⟨(R Z3097 u44 44),(R (R Z7564 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z577,Z4893,Z577,Z577⟩,⟨Z1499,(R (R Z5857 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u49 Z2542 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3241 63),Z7819,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3525,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z761 15),(R (R Z5123 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,Z6135,Z1923,Z1923⟩,⟨Z2794,Z7112,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1075 u81 81),(R Z5337 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2128,(R (R Z6388 u24 24) u88 88),Z2128,Z2128⟩,⟨Z2965,(R (R Z7503 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4657 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1381,(R (R (R Z5604 u48 48) u96 96) u112 112),Z1381,Z1381⟩,⟨Z2347,Z6579,Z2347,Z2347⟩,⟨Z3124,(R Z7642 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),(R Z4924 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1516,Z5903,Z1516,Z1516⟩,⟨(R u49 Z2598 49),Z6897,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z917,(R (R Z5187 u48 48) u112 112),Z917,Z917⟩,⟨(R u38 Z1940 38),(R Z6252 u94 94),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u127 Z2837 127),Z7160,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z287,Z3842,Z287,Z287⟩,⟨Z1148,Z5402,Z1148,Z1148⟩,⟨Z2156,Z6423,Z2156,Z2156⟩,⟨Z2997,(R (R (R Z7521 u24 24) u88 88) u94 94),Z2997,Z2997⟩⟩,⟨⟨Z471,(R Z4749 u76 76),Z471,Z471⟩,⟨Z1403,(R (R Z5689 u48 48) u112 112),Z1403,Z1403⟩,⟨Z2393,Z6639,Z2393,Z2393⟩,⟨Z3177,Z7682,Z3177,Z3177⟩⟩,⟨⟨Z691,(R (R (R Z4968 u76 76) u90 90) u96 96),Z691,Z691⟩,⟨(R Z1627 u24 24),(R Z5986 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2668 u36 36),(R Z6971 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3318⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,⟨(R Z969 u81 81),(R Z5236 u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2016,Z6326,Z2016,Z2016⟩,⟨(R Z2883 u24 24),(R (R Z7317 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3878,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1260,(R (R Z5504 u48 48) u112 112),Z1260,Z1260⟩,⟨(R Z2214 u44 44),Z6472,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3045 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4815 u90 90) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5750 u96 96),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2515 49),(R Z6738 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3214,(R Z7744 u98 98),Z3214,Z3214⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R (R Z5008 u48 48) u76 76) u96 96) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1787 u36 36),Z6028,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2690 100),(R Z6997 u98 98),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3464,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z748 79),(R (R Z5084 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6095,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u38 Z2756 38),(R (R Z7088 u24 24) u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3719,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1052,(R (R Z5299 u48 48) u112 112),Z1052,Z1052⟩,⟨Z2095,(R (R Z6370 u24 24) u88 88),Z2095,Z2095⟩,⟨(R u49 Z2930 49),Z7470,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z390,(R (R Z4300 u48 48) u112 112),Z390,Z390⟩,⟨(R Z1314 u18 18),(R (R Z5541 u90 90) u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2326,(R Z6547 u98 98),Z2326,Z2326⟩,⟨(R u108 Z3105 108),Z7571,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4900 u48 48) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1504,(R (R Z5864 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2547 49),Z6825,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3248 127),Z7841,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3553,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),Z5136,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1928 38),Z6146,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2802 u102 102),(R Z7127 u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z247,Z3797,Z247,Z247⟩,⟨Z1086,(R (R Z5348 u48 48) u112 112),Z1086,Z1086⟩,⟨Z2134,(R (R Z6394 u24 24) u88 88),Z2134,Z2134⟩,⟨Z2978,(R (R Z7508 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4680 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R (R Z5634 u48 48) u112 112),Z1390,Z1390⟩,⟨Z2355,Z6591,Z2355,Z2355⟩,⟨(R u63 Z3138 63),(R Z7648 u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4935 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1520,Z5926,Z1520,Z1520⟩,⟨(R u113 Z2622 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z948,Z5196,Z948,Z948⟩,⟨(R u38 Z1944 38),Z6272,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2847 127),Z7169,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3854,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1171,(R (R Z5414 u48 48) u112 112),Z1171,Z1171⟩,⟨Z2168,Z6438,Z2168,Z2168⟩,⟨Z3008,(R (R (R Z7525 u24 24) u88 88) u98 98),Z3008,Z3008⟩⟩,⟨⟨Z478,(R Z4757 u96 96),Z478,Z478⟩,⟨Z1407,(R (R Z5702 u48 48) u112 112),Z1407,Z1407⟩,⟨(R (R Z2398 u102 102) u112 112),Z6663,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3194,(R (R Z7690 u94 94) u98 98),Z3194,Z3194⟩⟩,⟨⟨Z695,(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),Z695,Z695⟩,⟨(R Z1631 u24 24),(R Z5992 u98 98),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2673 u36 36),Z6976,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3323⟩⟩,⟨⟨⟨Z155,Z3642,Z155,Z155⟩,⟨Z980,(R Z5247 u96 96),Z980,Z980⟩,⟨Z2025,Z6348,Z2025,Z2025⟩,⟨Z2888,(R Z7344 u94 94),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z340 79),Z3882,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1280,(R Z5514 u90 90),Z1280,Z1280⟩,⟨(R u108 Z2223 108),Z6488,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3056 127),(R (R Z7546 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4834 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1452,(R (R Z5832 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2525 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3224,(R Z7755 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u100 Z1797 100),(R (R Z6046 u24 24) u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2695,Z7014,Z2695,Z2695⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z5095,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1874 38),(R (R Z6114 u24 24) u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u38 Z2769 38),(R (R Z7093 u24 24) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3735,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1059,(R (R Z5308 u48 48) u112 112),Z1059,Z1059⟩,⟨Z2108,(R (R Z6374 u24 24) u88 88),Z2108,Z2108⟩,⟨(R u113 Z2946 113),(R (R Z7494 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4452,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1363,(R Z5571 u90 90),Z1363,Z1363⟩,⟨Z2330,(R Z6558 u98 98),Z2330,Z2330⟩,⟨Z3110,(R Z7593 u98 98),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z620 15),(R Z4906 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1508,Z5872,Z1508,Z1508⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6853,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u127 Z3252 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5146 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1932 38),Z6163,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2806,(R Z7134 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u38 Z262 38),Z3820,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R (R Z1102 u18 18) u24 24),Z5361,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2142,(R (R Z6399 u24 24) u88 88),Z2142,Z2142⟩,⟨Z2986,(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4716 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,(R (R Z5647 u48 48) u112 112),Z1395,Z1395⟩,⟨(R u38 Z2365 38),Z6608,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3153 127),Z7660,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z671,(R Z4945 u76 76),Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5956,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z952,(R (R Z5218 u48 48) u112 112),Z952,Z952⟩,⟨Z2001,Z6292,Z2001,Z2001⟩,⟨Z2855,(R (R Z7308 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨(R Z1179 u88 88),(R Z5430 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2175 108),(R Z6450 u94 94),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3015 u90 90),(R (R (R Z7530 u24 24) u88 88) u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z483,Z4767,Z483,Z483⟩,⟨Z1412,(R (R (R Z5734 u48 48) u96 96) u112 112),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6691,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3198,(R Z7705 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z704,(R Z4979 u76 76),Z704,Z704⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6003,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2681 100),Z6981,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3328⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3651,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u82 Z999 82),(R Z5261 u96 96),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2030,(R (R Z6354 u24 24) u88 88),Z2030,Z2030⟩,⟨Z2906,(R (R Z7399 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5519 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6500 u94 94),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3063 127),(R (R Z7551 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4855 u48 48) u96 96) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,Z5841,Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3228 u94 94),(R Z7765 u98 98),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z731 15),(R Z5041 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1801 100),Z6054,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2719 49),Z7034,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z757 79),(R Z5108 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1918 u102 102),Z6124,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2783,Z7100,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1070 u81 81),(R Z5328 u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2116,(R (R Z6379 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u113 Z2955 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4539 u48 48) u96 96) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1370,(R (R (R Z5582 u48 48) u90 90) u112 112),Z1370,Z1370⟩,⟨Z2342,(R Z6568 u98 98),Z2342,Z2342⟩,⟨(R u108 Z3114 108),(R Z7635 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4918 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1512,Z5890,Z1512,Z1512⟩,⟨Z2594,(R (R Z6887 u24 24) u88 88),Z2594,Z2594⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3582,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),Z5175,(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R u38 Z1936 38),(R (R Z6238 u24 24) u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u63 Z2815 63),Z7148,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z276,Z3829,Z276,Z276⟩,⟨(R u82 Z1121 82),(R Z5371 u96 96),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2146,(R Z6412 u98 98),Z2146,Z2146⟩,⟨Z2990,(R (R (R Z7516 u24 24) u88 88) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4737 u76 76) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,(R Z5660 u96 96),Z1399,Z1399⟩,⟨(R Z2371 u48 48),Z6623,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨(R u127 Z3164 127),Z7669,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z684,(R (R Z4955 u76 76) u96 96),Z684,Z684⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5974 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R (R Z6956 u24 24) u88 88),Z2645,Z2645⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z964 u81 81),(R Z5228 u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2007,(R Z6310 u98 98),Z2007,Z2007⟩,⟨Z2871,(R (R Z7312 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z309 15),Z3873,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1236,(R (R (R Z5460 u48 48) u96 96) u112 112),Z1236,Z1236⟩,⟨Z2189,Z6460,Z2189,Z2189⟩,⟨(R u63 Z3023 63),(R (R Z7537 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z503,(R Z4785 u90 90),Z503,Z503⟩,⟨Z1418,(R (R (R Z5743 u48 48) u96 96) u112 112),Z1418,Z1418⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6712,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3203,(R Z7716 u94 94),Z3203,Z3203⟩⟩,⟨⟨Z712,(R Z4988 u76 76),Z712,Z712⟩,⟨(R Z1736 u36 36),Z6016,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2685 100),(R Z6988 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3357⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3682,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u82 Z1011 82),Z5285,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u38 Z2046 38),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R Z2910 u88 88),(R (R Z7403 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z366,(R Z4116 u76 76),Z366,Z366⟩,⟨Z1292,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1292,Z1292⟩,⟨Z2295,(R Z6522 u94 94),Z2295,Z2295⟩,⟨Z3086,(R (R Z7556 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z567,(R (R Z4879 u48 48) u112 112),Z567,Z567⟩,⟨(R Z1494 u94 94),(R (R Z5848 u48 48) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3235 63),Z7799,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1850 100),(R Z6064 u98 98),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2733 113),Z7067,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3445⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34146 ok34146)
