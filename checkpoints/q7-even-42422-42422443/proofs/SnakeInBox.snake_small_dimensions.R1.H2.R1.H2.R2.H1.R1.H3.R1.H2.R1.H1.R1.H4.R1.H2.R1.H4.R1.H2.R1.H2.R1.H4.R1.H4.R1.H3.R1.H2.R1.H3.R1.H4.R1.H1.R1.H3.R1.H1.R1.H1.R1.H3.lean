import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s11104 : Store4 := (node (node (node (node (node (lf 155653) (lf 64327672045651) (lf 3482023) (lf 1044916484390486036)) (node (lf 9463480452) (lf 7047274567) (lf 16643981340) (lf 1098993770953605202)) (node (lf 778255) (lf 13724918087124272316500) (lf 90166329573412) (lf 778255)) (node (lf 65424633258023) (lf 3178773) (lf 666609714423037964) (lf 65424633258023))) (node (node (lf 2483101701) (lf 104576584825608357357961242) (lf 3506557) (lf 7453376408669798318116)) (node (lf 5570453523) (lf 13282196222757368004680) (lf 14630469690) (lf 5570453523)) (node (lf 1466531) (lf 66528440393785) (lf 1098989367538212938) (lf 1466531)) (node (lf 516143) (lf 3195173) (lf 945832893065134092) (lf 516143))) (node (node (lf 9597689991) (lf 778331) (lf 229392) (lf 107763548487722)) (node (lf 1237015) (lf 9224444023324234301610) (lf 16643981424) (lf 1237015)) (node (lf 1351817) (lf 16846315739) (lf 9002677715489687502856) (lf 1351817)) (node (lf 12027736542807803314182) (lf 3506491) (lf 1098955282677727244) (lf 12027736542807803314182))) (node (node (lf 10268778629) (lf 7315726437) (lf 83571205439512) (lf 1062964968028782648)) (node (lf 10268893333) (lf 1657395039200706664) (lf 1062924286098661384) (lf 10268893333)) (node (lf 12282388627) (lf 8658034801) (lf 74772965163016) (lf 12282388627)) (node (lf 1958091) (lf 3408215) (lf 81370034929684) (lf 1958091)))) (node (node (node (lf 1106053) (lf 1761367) (lf 3277173) (lf 9003074038853966594068)) (node (lf 1140973579) (lf 16577798375) (lf 119855089664028) (lf 1062977068562481256)) (node (lf 1237135) (lf 2023543) (lf 108864805265478) (lf 1237135)) (node (lf 135252212596886) (lf 3326229) (lf 7748299120674179547148) (lf 135252212596886))) (node (node (lf 9463472261) (lf 137453652033738) (lf 3506559) (lf 9002902910864219226148)) (node (lf 12013756563) (lf 7449976939) (lf 917576) (lf 12013756563)) (node (lf 1315106069256880132) (lf 13872528070710259515496) (lf 1099005860212703327) (lf 1315106069256880132)) (node (lf 1614019) (lf 3326245) (lf 891820487754694668) (lf 1614019))) (node (node (lf 13355835527) (lf 942187) (lf 475152) (lf 9003056036550084984874)) (node (lf 10268893331) (lf 13429788191944845590604) (lf 5637767240) (lf 10268893331)) (node (lf 58827831894059) (lf 14020102025499227553884) (lf 7453223270889304653832) (lf 58827831894059)) (node (lf 57729259986953) (lf 3162439) (lf 738671706507608084) (lf 57729259986953))) (node (node (lf 9597722763) (lf 7315693605) (lf 10201169944) (lf 134148203970616)) (node (lf 1269787) (lf 7986896947) (lf 107761535541260) (lf 1269787)) (node (lf 1466517) (lf 3285391) (lf 945863683014803464) (lf 1466517)) (node (lf 1958031) (lf 3514795) (lf 909834886801080340) (lf 1958031)))) (node (node (node (lf 1138823) (lf 14430134423) (lf 3424633) (lf 1062939679261130788)) (node (lf 1171591) (lf 16040911015) (lf 622638) (lf 8707908146763358076998)) (node (lf 2214797329) (lf 16712130803) (lf 127556503011391) (lf 2214797329)) (node (lf 171531867463734) (lf 3391773) (lf 9002677717688710758412) (lf 171531867463734))) (node (node (lf 13221601413) (lf 51133398294557) (lf 1335324) (lf 1098968476817260580)) (node (lf 46731190542357) (lf 16040960235) (lf 14362001484) (lf 46731190542357)) (node (lf 1876133) (lf 136905775554793) (lf 630578718380752904) (lf 1876133)) (node (lf 15302435010) (lf 3359023) (lf 1044942875085570060) (lf 15302435010))) (node (node (lf 1122313) (lf 1990885) (lf 14362001424) (lf 115461874925624)) (node (lf 12282159251) (lf 1941738) (lf 8322187340) (lf 12282159251)) (node (lf 15704875170) (lf 909407) (lf 9002749773083725561864) (lf 15704875170)) (node (lf 99740291233316286277107722) (lf 3375433) (lf 738671708923527188) (lf 99740291233316286277107722))) (node (node (lf 11476885643) (lf 15638241477) (lf 10201563160) (lf 108864805240902)) (node (lf 14698111123) (lf 16577880243) (lf 1098955282677751820) (lf 14698111123)) (node (lf 2007189) (lf 3211529) (lf 1098986070345678856) (lf 2007189)) (node (lf 63228026183699) (lf 3211625) (lf 1062957274131955732) (lf 63228026183699)))) (node (node (node (lf 7158066364012550996100) (lf 2039961) (lf 3187075) (lf 107763146129444)) (node (lf 1224996691971784712) (lf 9076870068535266164902) (lf 117659958689846) (lf 1099008059235991644)) (node (lf 417827) (lf 16577781943) (lf 108858027245638) (lf 417827)) (node (lf 11585104751532957909018) (lf 3440927) (lf 8707601870102859120652) (lf 11585104751532957909018))) (node (node (lf 1006706695) (lf 51132995575837) (lf 1335408) (lf 882798996593393702)) (node (lf 10182981046451145187332) (lf 16040943787) (lf 1015884) (lf 10182981046451145187332)) (node (lf 1035927981061849222) (lf 136905708437736) (lf 666607515399782408) (lf 1035927981061849222)) (node (lf 1630279) (lf 3211577) (lf 945832893736435724) (lf 1630279))) (node (node (lf 9739988966106397196292) (lf 1990891) (lf 5637767184) (lf 134153572876344)) (node (lf 31337759301641) (lf 13577380161132323242088) (lf 630578720997998600) (lf 31337759301641)) (node (lf 11142328850567594819598) (lf 2023663) (lf 882803392626704392) (lf 11142328850567594819598)) (node (lf 51132458688525) (lf 3342667) (lf 882798995385434132) (lf 51132458688525))) (node (node (lf 42333143932939) (lf 16443547845) (lf 622620) (lf 1062960575888064586)) (node (lf 10478164982626875818004) (lf 2007157) (lf 909808494965243924) (lf 10478164982626875818004)) (node (lf 31339772796951) (lf 3440913) (lf 8707908112678497615880) (lf 31339772796951)) (node (lf 1089990970954113218) (lf 3285391) (lf 9002902902068126203924) (lf 1089990970954113218))))) (node (node (node (node (lf 90119) (lf 51132995624981) (lf 3506545) (lf 1062930883168403476)) (node (lf 1155210) (lf 7986798631) (lf 1015836) (lf 127556503011420)) (node (lf 86441664369572614215221262) (lf 13724936101522781798484) (lf 1062939679261450276) (lf 86441664369572614215221262)) (node (lf 135801968320663) (lf 3195157) (lf 882786900220477452) (lf 135801968320663))) (node (node (lf 1409392645) (lf 138003407855819) (lf 3539325) (lf 891802892347424804)) (node (lf 14161191059) (lf 16712016103) (lf 16643981370) (lf 14161191059)) (node (lf 1351717) (lf 66528440295481) (lf 1062964968028889170) (lf 1351717)) (node (lf 581699) (lf 3227941) (lf 76971988418572) (lf 581699))) (node (node (lf 10134560903) (lf 778327) (lf 8321728528) (lf 891820489767960618)) (node (lf 3691192343) (lf 68727060930637) (lf 1015920) (lf 3691192343)) (node (lf 1908901) (lf 16846250203) (lf 738665109437841416) (lf 1908901)) (node (lf 98531217821732469624815622) (lf 3522875) (lf 8707908114877520871436) (lf 98531217821732469624815622))) (node (node (lf 83572078723204) (lf 7852597349) (lf 100065759117336) (lf 1098993765584617528)) (node (lf 10268893321) (lf 1990771) (lf 1098953083654496264) (lf 10268893321)) (node (lf 16308953267) (lf 3162371) (lf 1062924286098341896) (lf 16308953267)) (node (lf 1663119) (lf 3391835) (lf 1044916484390191124) (lf 1663119)))) (node (node (node (lf 1138821) (lf 12618104422856248672278) (lf 3309941) (lf 891802890870915108)) (node (lf 3154255887) (lf 15638257863) (lf 8322416668) (lf 1099005865581510760)) (node (lf 10335993998) (lf 8121147479) (lf 111063828521034) (lf 10335993998)) (node (lf 135252212498582) (lf 3408153) (lf 666609716838957068) (lf 135252212498582))) (node (node (lf 10000343173) (lf 137453651968154) (lf 3539327) (lf 8560199067492894195748)) (node (lf 14161240211) (lf 8255283307) (lf 16643981384) (lf 14161240211)) (node (lf 1315106069256880132) (lf 13872496543863466164280) (lf 1099008059235991647) (lf 1315106069256880132)) (node (lf 1630403) (lf 3162407) (lf 909834886264209420) (lf 1630403))) (node (node (lf 11208417415) (lf 106994141370981130044981282) (lf 589840) (lf 1044932977064607794)) (node (lf 10268893319) (lf 13429788193594314358860) (lf 136347495530568) (lf 10268893319)) (node (lf 10994736874783047434250) (lf 1056887) (lf 738665111853760520) (lf 10994736874783047434250)) (node (lf 180326886875206) (lf 3211591) (lf 882795696850501652) (lf 180326886875206))) (node (node (lf 10403029131) (lf 7852564517) (lf 10201235480) (lf 1099005860212703288)) (node (lf 3959660571) (lf 7718199347) (lf 891789698409218060) (lf 3959660571)) (node (lf 2007219) (lf 3293443) (lf 107761267081224) (lf 2007219)) (node (lf 130855441318030) (lf 3162467) (lf 945863683820109844) (lf 130855441318030)))) (node (node (node (lf 1204359) (lf 135804116066455) (lf 3449251) (lf 1098968476816965668)) (node (lf 9346855575561) (lf 16577781959) (lf 688174) (lf 1098989367538188362)) (node (lf 303139) (lf 16712130791) (lf 127556503011423) (lf 303139)) (node (lf 171531867463704) (lf 3490077) (lf 738667308461096972) (lf 171531867463704))) (node (node (lf 13221666949) (lf 51133398229021) (lf 1335342) (lf 8707908128071660404772)) (node (lf 10182981046451145187346) (lf 16846266603) (lf 14630469708) (lf 10182981046451145187346)) (node (lf 1368103) (lf 16712130805) (lf 882782501905465352) (lf 1368103)) (node (lf 13222035588) (lf 3408175) (lf 1062957273595084812) (lf 13222035588))) (node (node (lf 40133315338247) (lf 1876163) (lf 917520) (lf 13154091064)) (node (lf 14429905047) (lf 15906717924) (lf 117656066375756) (lf 14429905047)) (node (lf 128654337392778) (lf 115457138689183988937637950) (lf 882796795556839432) (lf 128654337392778)) (node (lf 15772377291) (lf 3162443) (lf 8560027921910960783380) (lf 15772377291))) (node (node (lf 13624369291) (lf 15638241445) (lf 83571205586968) (lf 1062958376864809030)) (node (lf 14698111115) (lf 16846315731) (lf 738671709124853780) (lf 14698111115)) (node (lf 134152365310100) (lf 3293449) (lf 945830694713180168) (lf 134152365310100)) (node (lf 102158438020456222141603906) (lf 3178861) (lf 1098986071150985236) (lf 102158438020456222141603906)))) (node (node (node (lf 1089541) (lf 16644751512) (lf 3219847) (lf 1044942876696182820)) (node (lf 1543675923) (lf 1908841) (lf 12214829110) (lf 9003074085033454960744)) (node (lf 1351843) (lf 16577650871) (lf 1062958370959122502) (lf 1351843)) (node (lf 11585104751532957843482) (lf 3473695) (lf 9002749775282748817420) (lf 11585104751532957843482))) (node (node (lf 2617319431) (lf 68725718556701) (lf 1335420) (lf 1062957275339915302)) (node (lf 10268876947) (lf 16846250187) (lf 917588) (lf 10268876947)) (node (lf 1368229) (lf 2056315) (lf 882786899952041992) (lf 1368229)) (node (lf 56630687899719) (lf 3277113) (lf 9002956940865608237068) (lf 56630687899719))) (node (node (lf 9740205138888510980100) (lf 1925315) (lf 136347495530512) (lf 108857825738808)) (node (lf 31337759285257) (lf 1657386792662171752) (lf 666607518017028104) (lf 31337759285257)) (node (lf 1466419) (lf 16779231470) (lf 107761266786312) (lf 1466419)) (node (lf 59928551710733) (lf 3162451) (lf 107762072092692) (lf 59928551710733))) (node (node (lf 42333143965709) (lf 15369543845) (lf 688156) (lf 115461875007570)) (node (lf 10478164982626875817996) (lf 68727597867109) (lf 945837291984273428) (lf 10478164982626875817996)) (node (lf 65424767508531) (lf 3457297) (lf 9003056017858387312648) (lf 65424767508531)) (node (lf 981902380672499858) (lf 3375473) (lf 909808494763917332) (lf 981902380672499858))))) (node (node (node (node (lf 155655) (lf 64327135158293) (lf 3539313) (lf 8707908119275567382548)) (node (lf 9463480452) (lf 6912794663) (lf 8321875996) (lf 129755526299740)) (node (lf 1269911) (lf 16712114405) (lf 1098968476817285156) (lf 1269911)) (node (lf 100617260679318) (lf 3277077) (lf 7305577262904345001996) (lf 100617260679318))) (node (node (lf 2483134469) (lf 138003407855771) (lf 3359103) (lf 8560181053094384680996)) (node (lf 12013723795) (lf 16712016101) (lf 622664) (lf 12013723795)) (node (lf 160531180961796) (lf 70926621122617) (lf 127550328922204) (lf 160531180961796)) (node (lf 614467) (lf 3260709) (lf 1044912086343680012) (lf 614467))) (node (node (lf 11208302727) (lf 876645) (lf 376848) (lf 1044942877098836010)) (node (lf 5838675991) (lf 13429734148749317144652) (lf 16644014200) (lf 5838675991)) (node (lf 1908873) (lf 68727329366109) (lf 882795696045195272) (lf 1908873)) (node (lf 12027736550504384708614) (lf 3350935) (lf 9003056020057410568204) (lf 12027736550504384708614))) (node (node (lf 2885787659) (lf 7047258149) (lf 10201022488) (lf 127550328897592)) (node (lf 10268876937) (lf 7852679251) (lf 666609717040283660) (lf 10268876937)) (node (lf 1089971177395601554) (lf 3187075) (lf 1098953083654176776) (lf 1089971177395601554)) (node (lf 1958087) (lf 3293533) (lf 1062930883168108564) (lf 1958087)))) (node (node (node (lf 1204357) (lf 14430134471) (lf 3342709) (lf 90166127951908)) (node (lf 3154239499) (lf 15638257831) (lf 475182) (lf 1099008064604766316)) (node (lf 2214830105) (lf 8121147447) (lf 115461875032146) (lf 2214830105)) (node (lf 66524279136281) (lf 3424537) (lf 8559955859918876213260) (lf 66524279136281))) (node (node (lf 13221568645) (lf 1126020317460381850) (lf 1335312) (lf 9002920925262728740900)) (node (lf 14161436819) (lf 7315742795) (lf 1015880) (lf 14161436819)) (node (lf 1315106069256880132) (lf 13872528070710259417144) (lf 5460866824533992112136) (lf 1315106069256880132)) (node (lf 1663171) (lf 3326247) (lf 945863683283238924) (lf 1663171))) (node (node (lf 13355901063) (lf 1892581) (lf 622608) (lf 1062957276145221682)) (node (lf 12282175639) (lf 15906717924) (lf 8322121800) (lf 12282175639)) (node (lf 10994736881380117200906) (lf 1056879) (lf 8560027915313891016712) (lf 10994736881380117200906)) (node (lf 12175256454401242972170) (lf 3293511) (lf 7305649324896429572116) (lf 12175256454401242972170))) (node (node (lf 11476787339) (lf 15906709733) (lf 10201464856) (lf 1099008059235991608)) (node (lf 6107144219) (lf 16443662547) (lf 945832893937762316) (lf 6107144219)) (node (lf 1351829) (lf 3326211) (lf 1044942874817134600) (lf 1351829)) (node (lf 1728595) (lf 3309923) (lf 107762072387604) (lf 1728595)))) (node (node (node (lf 1204363) (lf 2040023) (lf 3473785) (lf 891820489365307428)) (node (lf 18143082815497) (lf 16577781927) (lf 1015854) (lf 8707908148962381332554)) (node (lf 319523) (lf 16712130743) (lf 129755526299743) (lf 319523)) (node (lf 32439015923739) (lf 3522845) (lf 882795696313630732) (lf 32439015923739))) (node (node (lf 13221798021) (lf 68725718605853) (lf 1335372) (lf 9003056033251550101540)) (node (lf 10182981044251920580612) (lf 15906726091) (lf 917580) (lf 10182981044251920580612)) (node (lf 10847144912192639614982) (lf 16712130793) (lf 9002641686692668473352) (lf 10847144912192639614982)) (node (lf 125357547602052) (lf 3506479) (lf 1098986070614114316) (lf 125357547602052))) (node (node (lf 40133852209159) (lf 1925351) (lf 16643981328) (lf 127556503011384)) (node (lf 7896026202252887867526) (lf 1941732) (lf 119855089664076) (lf 7896026202252887867526)) (node (lf 128654337392778) (lf 2056439) (lf 765686707202113544) (lf 128654337392778)) (node (lf 1053962173196812426) (lf 3195211) (lf 8707601874500905631764) (lf 1053962173196812426))) (node (node (lf 13624500363) (lf 16443613413) (lf 376860) (lf 1098987173883838534)) (node (lf 51129237069837) (lf 16846315699) (lf 107762072412180) (lf 51129237069837)) (node (lf 1499191) (lf 3244301) (lf 9002956938666584981512) (lf 1499191)) (node (lf 102158438002440724053245970) (lf 3244397) (lf 891794096254402580) (lf 102158438002440724053245970)))) (node (node (node (lf 872488965) (lf 1794139) (lf 3375485) (lf 1062957275205697572)) (node (lf 1812111379) (lf 62129454243913) (lf 589882) (lf 1812111379)) (node (lf 1368227) (lf 9150697582724241866934) (lf 1098987168514957382) (lf 1368227)) (node (lf 516155) (lf 3490079) (lf 882798994848563212) (lf 516155))) (node (node (lf 4764803079) (lf 68725718491165) (lf 5637767203) (lf 9003056034351061729318)) (node (lf 10268876933) (lf 16846250155) (lf 16643981396) (lf 10268876933)) (node (lf 1368201) (lf 8389615675) (lf 666607517815701512) (lf 1368201)) (node (lf 47833655336967) (lf 3359035) (lf 1044912086343974924) (lf 47833655336967))) (node (node (lf 9740205143286557491204) (lf 8929278100447367282850) (lf 8322121744) (lf 1098987168514752568)) (node (lf 10330320810210796666888) (lf 1657395039200723052) (lf 107761267105800) (lf 10330320810210796666888)) (node (lf 11289920815357227327522) (lf 8658067577) (lf 909801896486043656) (lf 11289920815357227327522)) (node (lf 59929625468941) (lf 3277139) (lf 891794094777892884) (lf 59929625468941))) (node (node (lf 9887797105876965343236) (lf 9003074085041038983332) (lf 14362001436) (lf 1044950575425060946)) (node (lf 778273) (lf 68727597867093) (lf 1044916484390510612) (lf 778273)) (node (lf 65424767508503) (lf 3490065) (lf 9003074032256896827400) (lf 65424767508503)) (node (lf 1089988771729391762) (lf 3441009) (lf 8707773011286746021908) (lf 1089988771729391762))))) (node (node (node (node (lf 77978150488493595035746308) (lf 64327672045589) (lf 3178869) (lf 9003056024455457079316)) (node (lf 1155204) (lf 16040927463) (lf 5100863516) (lf 134153572876380)) (node (lf 1269903) (lf 136355885498596) (lf 107763280371750) (lf 1269903)) (node (lf 135252212596902) (lf 3293461) (lf 7453151215494289850380) (lf 135252212596902))) (node (node (lf 2483200005) (lf 138003407790235) (lf 3383707) (lf 8707755005684329529380)) (node (lf 14161207443) (lf 136355080093924) (lf 688200) (lf 14161207443)) (node (lf 160535408844834) (lf 66528306077753) (lf 1062977062656868447) (lf 160535408844834)) (node (lf 680003) (lf 3309861) (lf 1098955282677432332) (lf 680003))) (node (node (lf 11208351879) (lf 876647) (lf 12214255632) (lf 1098986072627380266)) (node (lf 5838921751) (lf 13429788193594314408012) (lf 100063880249398) (lf 5838921751)) (node (lf 127554490237064) (lf 14020102025499227619420) (lf 7305649318299359805448) (lf 127554490237064)) (node (lf 1035945575395639430) (lf 3547567) (lf 9003074034455920082956) (lf 1035945575395639430))) (node (node (lf 5033271307) (lf 7852630117) (lf 10201137176) (lf 129749620588600)) (node (lf 84122707067016) (lf 7852679219) (lf 738667311078342668) (lf 84122707067016)) (node (lf 1466533) (lf 3219847) (lf 891820487486259208) (lf 1466533)) (node (lf 1630351) (lf 3318163) (lf 891820488291565588) (lf 1630351)))) (node (node (node (lf 1597573) (lf 16577650899) (lf 3252619) (lf 1044925280483213348)) (node (lf 1171595) (lf 16040911047) (lf 589870) (lf 1098987168514932806)) (node (lf 2214830097) (lf 7986667575) (lf 13154115676) (lf 2214830097)) (node (lf 171527639580696) (lf 3490073) (lf 8707529812508821061644) (lf 171527639580696))) (node (node (lf 10000375941) (lf 51133398294605) (lf 10201096216) (lf 1044925280483508260)) (node (lf 1220629) (lf 7315742763) (lf 688204) (lf 1220629)) (node (lf 1351813) (lf 13872528070710125199416) (lf 6051162634893771505672) (lf 1351813)) (node (lf 1728707) (lf 3162411) (lf 107761535516684) (lf 1728707))) (node (node (lf 13356032135) (lf 1925349) (lf 688144) (lf 108864805060664)) (node (lf 14429659287) (lf 15906717924) (lf 119852807913548) (lf 14429659287)) (node (lf 11476942986) (lf 1007727) (lf 8707601867903835865096) (lf 11476942986)) (node (lf 12175328511995280900106) (lf 3342663) (lf 7453223277486374420500) (lf 12175328511995280900106))) (node (node (lf 13624270987) (lf 16443580645) (lf 136349643374616) (lf 945864786552963142)) (node (lf 6107389979) (lf 16577880275) (lf 1044912086343999500) (lf 6107389979)) (node (lf 2007205) (lf 3350935) (lf 1062957273326649352) (lf 2007205)) (node (lf 50033618231379) (lf 3342691) (lf 1044942875622440980) (lf 50033618231379)))) (node (node (node (lf 1597579) (lf 1761433) (lf 3506553) (lf 945863684893851684)) (node (lf 1224996691971784716) (lf 15503777959) (lf 12214435894) (lf 1099005860212703324)) (node (lf 352291) (lf 16577880247) (lf 134153572876383) (lf 352291)) (node (lf 67623924949035) (lf 3359007) (lf 8560027917512914272268) (lf 67623924949035))) (node (node (lf 1105927) (lf 68725718556749) (lf 1597516) (lf 9003074047650059616292)) (node (lf 10182981046450943836164) (lf 16040943819) (lf 16643981388) (lf 10182981046450943836164)) (node (lf 15503646887) (lf 16712114409) (lf 6051198663690790535176) (lf 15503646887)) (node (lf 125357547602052) (lf 3162419) (lf 8560199054298754662412) (lf 125357547602052))) (node (node (lf 40133852274697) (lf 1990887) (lf 1015824) (lf 129755526299704)) (node (lf 1253401) (lf 7584210991) (lf 119855089664084) (lf 1253401)) (node (lf 11142328850567594852366) (lf 2056431) (lf 882798994580127752) (lf 11142328850567594852366)) (node (lf 59929625469003) (lf 3260747) (lf 9002749779680795328532) (lf 59929625469003))) (node (node (lf 7453250302387237781643) (lf 15906676933) (lf 589852) (lf 111063828496458)) (node (lf 51129237020685) (lf 16309182643) (lf 891794096455729172) (lf 51129237020685)) (node (lf 31339772796967) (lf 3293453) (lf 1098953083654471688) (lf 31339772796967)) (node (lf 102158438020455122562727954) (lf 3342701) (lf 8707754996888236507156) (lf 102158438020455122562727954)))) (node (node (node (lf 1409359877) (lf 51133398278219) (lf 3416479) (lf 1098986072224727076)) (node (lf 5570207763) (lf 66528037642313) (lf 622650) (lf 5570207763)) (node (lf 1400995) (lf 2039929) (lf 111057050501194) (lf 1400995)) (node (lf 516151) (lf 3178789) (lf 107761535221772) (lf 516151))) (node (node (lf 4765048839) (lf 12839492372788973043788) (lf 10200743952) (lf 882803394908405802)) (node (lf 83572884127876) (lf 15772246187) (lf 1015892) (lf 83572884127876)) (node (lf 1908903) (lf 8255135803) (lf 8707529810309797806088) (lf 1908903)) (node (lf 12027736550504451858498) (lf 3391803) (lf 1062926485121892364) (lf 12027736550504451858498))) (node (node (lf 10268778631) (lf 1876069) (lf 10200776728) (lf 115454895603768)) (node (lf 10330428900450345598984) (lf 1657395039200723048) (lf 74773166784520) (lf 10330428900450345598984)) (node (lf 11289920813158002606098) (lf 8658067569) (lf 945830694041878536) (lf 11289920813158002606098)) (node (lf 1663175) (lf 3342675) (lf 909808493555810324) (lf 1663175))) (node (node (lf 9887797112474035109892) (lf 7986815079) (lf 917532) (lf 1062964973934575698)) (node (lf 221199) (lf 13724936103172250681444) (lf 107763146154020) (lf 221199)) (node (lf 30239992635415) (lf 3522833) (lf 6051198665889813790732) (lf 30239992635415)) (node (lf 1089990970752647314) (lf 3457393) (lf 9002920916466635718676) (lf 1089990970752647314))))))
set_option maxRecDepth 524288 in
private def p11104 : Prog := (q (q (ReplayFast.packedGroup 6 0x1a4434a803d00ce0e020ddc2e5013e093c12f824d037609cc21481c7043a07542db821f0b7910a621483de8703044c172809f034e07e40038381080e0f7c302c0b5060207d406b86b88377070c2a682e5013e06ec0fa8397080e0eb431741bb83860b9404f81a704120594312803d0d76132421e81bb0c0a071c10e81d50c56019c15681fa8c0b0f7c1cb8389080e02d418080d70c091aee0ee862e83870b9404f81130386055c06b839f074a0e5c1ce81f506021ae61048605863e086a2c6c6050c0e174c2c682e503620e941ce8303068a18021f9c067055a076c1f9815c885700940108532869b0d340254029805210aa35bc42908191ad6006801300c50206006801501010afe15782be87ef0724353404588520fda015c04500551ace17683728d5b0cdc153449982a2126408f46a984ea1aa418346ab849a0954167402b8056039403146a984b20b4a353c03d00b919ee010812a871b0e341d642a184ca0a840954079873e0e9c0fc838700f202da2bac297009e047220dc02701b6106a24cc25500220472215c06300220202214c3a9009501fe03383a706ee01fa17fc3a5073a0bfa213c271035d109605682f702410eae01983aa884704941bac37500f906d601a81b4883f019403f414d855e05321bac3750745106e05a8385025506960e48281007a069220cc027016a0e140254413841a0ec2207c28b02c90e361ce83a485bb0b5c16e42f5833a0cf41c642f185ea0bc2185c30b06511026356804a872703ac1b3c33d033103ee11e80fa818b030c06284988157075c13d8676814f02ac053810a81bf015c06f42d5821e0d7c03d836681ff043c1be839301fd025e16a8096880b00ec09a4349869203e2200c02b00c50ffe001807e86c703c4085434987260f0214ac3bb076503ee075833d069203ea105c29506c503060ce83b904160664060815b03110fe601681b286d70a4c0b2436785860dfa0cdc0eb0335037e06180de85ab0b541b542f185e20d6a150c2a106ce0e821bfc08b05ae0dfa1f6c08b012d066e19e819a87d7015c04c43e9806206ca1bcc29506f10f9e08480e687cb03340c443e3805e02021a4c3490443088421143c7819a062a07fc0ff01f50f1613b81ae86db0a5c0b2434f84d206c41a6c6ab0591052e1c8814a85c302c407c42db85c20d3416d415386920d3c16e404382a60262020c0410086042a0fdc1fb06d90e56081839486ff025c16e815386fe101208ac11502a50eb613386a6857f099c35440ef848203ba13dc1db0d65073e0d082be8387044c2ba41a3834609ea0abc027075904ae089812a824b044c092414b8342055a08bc117029506fe0d181be834b068c0e14135822a04d20acc1a102b105760d281ce823304640ae41f5834e07d20e0c1a3038107160d181c483e7069c0f943c3878e0f0a1bfc3c706fd040e1f4810287270fa41c9437d87d20df2003c3c5000d0ea61e283a883f70f9c0fd43db87ce0f921bbc3e706ed0efe20083fe877b107c1f143bb883e0efa1c6c4270719082e213820a8773109c1de439d87f210221cdc3f907750dd620783748733106c1dc424b8832092a0fcc41903f10e5e20c83da86a710ac1a9439588520d4a1c6c42506a5092e1f5824a86db0fb41254103873a040a1b5c39b02050d8e1cc810284170e5c081400786da001a0fdc36b000d07e61b18006833306740cc419b833a066a0fbc243041507360d281cc83a306940e841c7834e07da0d8c2690259053e01981b2823f047c0a74151823e05420d7c1a9036104e60d781f8823b047409c41ab835e07ea0b2c1ab038d0486090816482ab047c0aa41d5835a07520ffc1af03fd01d608f8074836f00cc0db429588260e32146c295051a0ce20fec1af03f90cfe102867a84430f1c1ca40ef81de0cfc0f782208b57185c2e582030c311046066818487e3104c20841fd85ee02b40fe43ef820a039a148c29505220d6a0afc11902bd0ec60d780a303f90dce0d781fc86df0f9c1b942e987e20ec215fc08b02b1054e14182e90302092c09a836f07dd01d615f807502a5053608b80650299075e2d785b303ae16aa359c1d90d0915d604f8027040a0eb41c280b4870f0f9c1c34389878a0e222b9c573040e080c2ba45738ae608142bb46b185ae06840458156876f10641db46af8d5e09ac134868c8d5f1874133861e8723109c1d84087883e0e42041c0830016021a07fc0ff012d04ae132812a8d5b0e841b8c41b06e11aae1fa83a28d530d140ee82c88d4f0d141038302824f044c093412d8226009409646a5855e0b121fac40f07e90da61b4840906051a8e18d80d303111a861cf804a87a70f4c20c839e882f081404f80b6875b09ac0964385874a0fe41c2438f865a0e3c1f4841685970a9c163c33506b509161658245058d0dbe1b783ac879b0f9c1e6469f86a60b7c21283f1884e0fea1e4c41907a50d961b283c8875f10641d743dd86d20f7213dc281038106d613d81b486cf0d9c1f843cb86ce0f2a0d9c1a903650fce16483d308320fca2cbc35f05bd0eae13881b4836f06a413c81b6836b06a40da427384e61654138859686f710641d5427384e609ec2d842d588020dea168c2d5049e0b42094c0cb01920062025c1130251011e023804b02151a7634e869f003a00842bf469f8d3a14dc012852c8d3b007c01180270a5d) (q (ReplayFast.packedGroup 6 0x724338422386b6088c0ff42b185620acc1ad4303860a09f213bc2770c3a098430d4301800e06ca17bc2970d460472105c20b089507fe17481fe85eb093c15342f184ae094415341bb85ea02da0afc10f00f60dfa08fc18d037501c6178812080db047c0368070814302840af42e58b860c9c2e342c985fa19a20c4c315031105860b08184855f0d740c84275855e0b220e3c26b0d6e09d204fc09f040a0b940e340f3877a0f82078c0f301e109e613c81ae81e303c400c40df831a037a02dc0b100b500561a0834304b9002e005801485d7050427f40bf802602fa0e6c24100ce07320afc2eb02bd074615681d085eb0f3c1d4867a85e70c541ad4047808e0472177c6430c8a07242ab41f18a8a07c430d42e985e60bbc1ad42e18402185a16fc31306220972149c29306b5087e14f821f02510b6616b812881670a7c16b80b306150b1616b815905d204a61b0812881730a7c05c42b9819a039a14ec683040619f20d3c257054d02e614e82de8167069c16f400181720004059429d834e0ca20b1c31702c5034e18d80d284e700941394287840a16b213dc2650d3509de13282690d1109d61728302810b0bdc042427380ca108a138c0270a75097e134804a83af029c0d54129853e0b7a084c4670162129a03bc105021201dc09440ab83ae02ac13d81dd0cf1092e01f8134846708ec170418b847a08cc11c84d6810b02b40ff406b807e062a034c06b00d2042a038c071021500be0178085002b005405f421f834e087a11fc2b902a106661e0819881f308ec07c422185ea0cf420e834680b708ec00bc39301d60d22007c00f002e021201cc03900b5058e0b183e4843f0cbc1a5832a81f30d1c11080f8841701ec23b41f7818e07da0fdc12102e506ee14f81ba83f30d6419c41f5847216ba0f9c22b045203c41b941f1839218520c5c2850389034e069818a83db0f4c0e840df861a0e3c06f4011801600420ddc3610375070e00f85448383072433941bb861a0b6419681a787e20ff2008c01100c50166010805881bf044406f415784ea0b32089c11302ad045e157811682ab0a1c144835a8093012408540598812016205ac3cd074d01e610580dc80ab0ea40d84035809e0db2016c0a706e5001e0d78031005a00d4019801b03da09e413b8271000e01542b9801b00aa01e410282030b8101e600d805504060814318801b00aa01e410282030d3101e600d80550406081403c825f016a006c025839f0792057434940b58036097c025839f06ca02dc102820303be1a3a03cc24f049a1a6c31a85c50af606c41cf8113013e006c0d380790c7a00ec0fc80650c92002c0aa4079801206c41d2839b023a05d433580db031d015602a86070402180202ac0550a82080429e405584be015403c80b50bae17fc025839f06ca070205ac25f016a06ec10085fa8377012c1cf8365016e08040ef85f480f301e430482010c0501e603c85d7016b08042e8407980960e7c1e4815c80ab1644100858a800f093c12f824d0036002c00481a70376001c03c80550b1e15fc2c8811305ca04ac1cf8365072e02d42c382ad04960a042c28165041207cc10f858a816b075410e81f3016e08240b2858480ab093c12f824d00aa18242ea80b50bee1a840d1c365016d02d61728165041204ac0d1839f0bfa0e5c05a81d48347019c095839f0792068c0ec86028347073410f860280ab093c12f824d00aa175c17281a30b9a05940ef82090b9e05741eb83dd03e6087c2e841a3839213240ee85d080ab012c1cf8365034601542ff81c183be06f605b85f880ab012c1d183f5074e0ddc1cf83c90226069c03382ad03b601540e081f103a1068e02583a307ea0e7c08981a705ca068c0de81c1855a076c12582c5053a13220dec4af03ba17ea0d1c2e500960e9c1ed839f072e0d940ea821d038e07cc002820902ca068c2fa834503ba08fa0aec067055a09ca05ac21d03e501e612f853f0a6e150429682e503620e941ce8303068a14f2003c24f04be093400d800b0012027c00382e500f2070c2a7852f016a0e5c203854f05ca0eb42a540b5834e07d40e38209043a05940ea85470a920a0403382ad03b6132421e81bd03f501e612f80b500f102de14081c9007a070205ac24d04be02dc172809f02ba101c2058397070e07d405a8209094e036c0b281c90c150576126825f016e0b941278301063e0c9c0ae83df0712105c07b860c82bb0b9404f81f5038e082410e816503aa086c06b80b507060dc40ae83f70c4d05761d6815d0392188a0aec4c90d4e076c31040b7813e0e0203cc2e5013e01e4025839f074e0e941cb8387073a181203cc07905ca103418083270b2501e604f8389016a036c2c94007800e14d404f859b0836169a003c09f04be006c0d380070c6e044c03c857c800f027c00d80070aa206c41d38387016e03dc2bb405580ce076c0fc807d00a61322003c25f003610a400381dd0c61001e04f81a7099210f40e4862903be18b403382ad02ba0f641c4800700aa02d2214c09f00360e060d3811300f301e4025427383b605720d1c1c9034501e61d38387016a01e402a84a680f301e425741bb84be16340dd869b0c6a171404f801b03620e9c1c380b701ee1a5a0ddc24f04be093400d800b001206ec31985790b8610a4172809f0036002c00481f5038e082410e816503aa) (ReplayFast.packedGroup 6 0x50c07e406f800609e4274400984f2000e120806f000602d4080818509ca06d421383f909ce13bc26c867b073e0d941cb80b709d606cc0d78009049a059404f820d09d906160a780b482030fa405ac003010613a201ec1df0a11000e05a8185036a00f400180b5020201ba0c2c003016a01bc2878101868a077426840fd836213fa035c24300d5000e07e80030a1d03f600180b5036a00f628081b1073e0d941e4815d0a3e077c21383f90a32149405b84de800701bc1008207000614340a784fa800702d40ee806f068a099c001803d029e13dc0ef8184807b090c284820d09a5000e0dd84f5000605b427f400383ba0d14012835101fa040412181b1069e0e7c1d1824704920d941fa82ff037e07141228003007a010c12d41bb836a053c21383f909e613f40dd84da830b0fcc27c40b585a2145416881b50a0606bc21381b307f20c041288527001a138429183730cf608341cf81a30a3501be28b806f078a14aa037c06f0a0a06d428b406f8a2e01bc1f484f080df01bc213852880df01bc33d839f06ca0f2405b815d0a3a077c290406f830a138a008c06f002100fe1408243007e012c05a81c480ab057402a83d8830b0fe428b40cf80ae07dc1bc80dc80db05440c2806d04aa096406680ce83af075c0f4813881f70d7c07d420584d20d32031c13d078e018a101c239094d07de08883ea832b017c07341818302026200cc05f00c200620c2c23f0309056616b8158800b1064002805880cf09a403340f3832a03ca0dec1f7061d067e102819f00fe080c2dd419f8402081c2c4407f8be6109c0de83f90a81019e0ed80670362067c15681db00fe08d41a741bd837a0f1430441bd8c0e020c2c882930cf60e7c1b283c904da06f2149c1b50bad09b60ef815d0bfd099632c86530402194209bc137052506b613686ab054e0cd40f6416180ba00ba096c26f0d59028e14580a3082608340d5825106820794165404f852e013c0b0816480e70e14000401180e6004203fc02500fe04b20c0c265095d026604c845f0302085c23e418188fe11ec23b81ad09020a7c24182fd030210541df847905860b6a0d6c0990432117a04cc44108fe11dc02b84750116044404c837d0806120c0d684788253022c16b812882af0ad40ab4319881e0c6a0d3c337034d037e06f849a85ef098c17b8318847312ec14f84bc845f11fc11c84ba831708bc0c5847a844f078411341eb83d6089e039822706b5074603381d0865707f40b94299818612ba116c22d06ae0a62023c2b907de011a113c22703a908ae0f0822a865316c434481dd0d050c7633285e301ee1692118c25704a20a9c118431b806a051a174c6650ac2072432d40ef85d203ba148c2030ca10476148811c85330d6c14c800e86330c6c34142b18d52055c19982b081e7067407941a784de069a102c58b0b8208142dc426580f6113a131c3190ad508c608e8146842308c426a40a784ca187c131861a8123084410780a6811f023c04842ff84d60bfc025426584d6099434542e18c320b8430f431b8cfa0804345422f846e08e41178488863315a41008570862f15bc0ee853285bf15c433a81c90d15005624b84b1093e005425942878b060a1c2da42dd83be02aa149c2dd078d0176070805c8417082c252422383820c2c0ee82b283ef083c11141ef8caa07dc2ad41938cae194c0ee859e82730ba409c4187832607bc0254185857a0d6a053c0a7021501360c3804d030903be1ad80ef063902fe00480be83070af424c823f06b6060c0364121814a04820ffc1fd018502a631a83450c5d029605280a8818707fc149820705bd029e06180a68577075415bc2b705750c5607b83fe86270494183c025004e160a13ac26904e906061b0818081f30bf407c42df84061a02054c0a9021507fe343833f0525029e05381fe859b12f423780b109010126077804881ab081c16f40418082035210dc24d04ae0c1a069c0d30435033e067831c85130a2418e41ed84da0b32008c1ed00210b3615882cc851b0a3419c831502390af615e8150861f0ba41b94049809205920f9c1f302710c2e2d485b1039214ca17bc1c90cde19d4100867080f3095403c402d85d200b2176c5ef0a7607242f342df8bc219a4102865e85bb0c6418b819685770aec1ad407984b20c72026c04d00f1070634481c10add08ce119833885a719b433382070bc908961aa83388427116c22c82fd08b9035606a810a83db038c085419f855a07b2061c22506b501e6109836a80d3067c061807880bb01a41f1401f807a072406d801f00b90a4e2f685eb040217ca147c3150671097625484a5058612b20d3c1a7060d096e0d8802506e9092e0bb824a814305dc0504253887610b421c843108660b5421a41ad86be0b0c16e4049809a012207fc07b01fd024604880188253044402b8043808604a2077c28f0525005607781ac801f003c00a40f1801e03c2119c00f05bd01de00780768033003c00c4197801e09720c0c29f0615058602782f681a303440b0417f821a08ca0a4c2ed005904560a4811481e7065c0bf8181072903be07980ee83ef072432741ad861e06b20f7c3990741003e007843681bf0d8414f80de835b07bc0fb41a980f607d2059c3610165003e129825b035206b4169800f01550c1618a8186850b067c0c7424b850a092a159c6830ad6))) (q (ReplayFast.packedGroup 6 0xc440f981d30271000e10a82190352002c007802f02e6000c0a486b300261ad40f18081063202ac0e384a4800705cc19982f9060609dc18f81a50b56055402e80350d6a04f418280030082026407680eb03ce078c0eb84a0806b09dc05a8147030e00d402a405d8b56069413b831f01d204140c48003016a01740c380558092026405882ed095a123c097849d06be08ec16b805480070c7c028802902ca0c4c0c38099074a0314058810d073603740c8838b0006021c0bf845701161252017c16b03fd003e0d38143084e0cac061400b84320854057802f00f206b41d5813f066a0a8c152816900160c1400780ab08d21294248844d018a022c067407982da086409b814702e202fc146401d803a0d8c00c406f8c3207742ca405d8aea051a01cc159039e00e2013c345004e040c1248204802f025400b40598116022408b4033803601441744031868a0172011c0d5016d006e1fc80078ab6001c1e28562800f156c00381b50a85001e2ad800707d214c2003c55b036606c41d38377000e15542ad8033016e15840ee8022800f001c0d9855a800f09a4091855b003600cc018804b0a620e7c1e4806f000e157c0b98085043a01640ed81d080df09e42ad405d840e0302011c0f70046107a02cc0750ab900de066801501cd007615d807903a900561688093034e086403780ef00ba038405d80bd029e03940578015027e05a42084015825a085c00a84af0156023c0f081df05e2042c1448106802b085c06b82630286007435782e105e20a240c3808f021603a404880ab013200540788229006e0cec02c810f09720d7407c4015830a0052049c0ef01260394168814f02e205b402e801d014e035c12e820b0b320b940c3409380de01740a780e5042e05b40b8831b06160bdc0c0406f81de017410c80bb029e039410b811103fa0f940d583b104ae0944153825905c61acc0b682cf03ca0c6c16f81c106160acc0f8822306420c94193834504260d3c04c84d3098e043c288856d05520aac07a80c7012601ba0f2c31b003a0b7c0e082b303e20d1417f41ab842e0ec412b821904a20a9c12c80bb0d6603bc02e82cf04ba082c17284aa81df017410c80bb029e039410b8193013212bc0f581ab02221acc1d881fd07ca095c1288341054e03bc26684cb04760b22077c1ef03ca03ba0f5c05d029e064c257817104c907a60878042838f0bb4185809901ee0aca088c359038d0406169810081e70b1c07940cf8222033a0ecc0db0831030613481b101820d3a09bc0bf080102d605a81368033094c00c400f84a6003a0ebc2530459023e129808e839b094c11940f184a603c20cbc253032d011602282748227069c0a3407381b603dc1038073022503fe13580fe838f083c18741c585ba088a0e1c28300d5064e1688192831710940b94185831606120aac155016d04de09b85ca835302640d484be8377043c1f641a98092124c22782d5095d067e02b825a8213042404c412f864609fc150411b81d60cf403740ff84d209ea024c4b5013212ec229808300920fe40d440498132114c024808301fe11b425d80b10952015c299814f0a5903fe04c84c3096a08bc0418453009212ec10c84c105fa07d413c85c080ef08f407f404982ae12d2016c16d036a085c0a083ef07ce00b4024816f018501260b6814101ce0fbc0418217023606040cf81df00920af40978076805b070c016419f828605b40a080e701920fbc04181b5042e0c2c253816f033e06ec0e1c1d706ae08aa0cac19508d103ee087807b01f506fe18b856a83770c3c1434195896a11342528491025212da065c0cb032906be0b6816f00fd041e08381ea81230adc113402d812200b20d2c29d0bdd061604c81850422134207dc2c301f5061611d8235099d037e22b8471095a130c06f84c4801f0784007401d8856151400e859482cb1a741fc83070b2a008c2e5415780f602620aac2910ca504de01381c2825b095417a412b858e0554153411d83420b5c0354103871a044a04fc5a30b42169c04f8592820319842f2866d0cce027c308400d801a0fe42b2400d884e19ac0da8613036606bc180800d04a219ec3318373073e08241068365034a197205bc5db036a176c1e285e50b9204042c085e100ce177c0ef85dd03620e7c1b284270bc60fe405b853882030fa42ed40fd84a6093412a813681e70bcc08e8146801f0d6c00782ba81830e941248368816b0084138409f804e044c1d38387073e0e5c0e3809f046a105a034c5ed0be207742c14003800601a204bc00301e501be001839480d7000c34f40558006088201fc003012d00f600180c08057000c081402580060d4a004c4ad08ae015c23840038106002403780030a1e0094289826f027e141c015850b02020f541e5806b0a120a2c0a182a709fe0cc40b281ed0a2900ae0018157007a04fc283828b0a1201ac01583ce807b04b4001402b875202d2012c0550a1606ec28a850f01fa01bc01e84dd030a14240a084ff050209840ee8243004a04ac01f839f074e141c1b283770056071418a84f4830b06ec0c2403d839200f202ac06f03761454001805502de13fa0ddc2b1000506160ef806f0a2a0bac0b2c0550a1503f607e800909ea01bc001850f01ee121c0ec81dd0a16055e0ab8514820307640e640fd800601bc0db850f05a214540ee84a4816b) (q (ReplayFast.packedGroup 6 0x616880790022000409d8003000a0024000816d000a01e40b38099016e002c21f80b1089d002e024801106be0b5c04c80030116002c237842f08ce119414f821f00a60cf404082c5023a192c17d81148017015c0844009801201241af809900ba0b5c0d0808b001611bc233846505b20a7c19e802501d604741fd8463061200f2005c04906be026402b80d901b612ac24e81af0642003a002c141000606d40ca8083037d0006168804900f2004404c8003000205c4009804900061154225829f000a0032000c00b00f2004404c804900060004009c041032900060248455089610fc14f800080170b4400540118092000c22b84c508e204a4256400b8052000c0ca83f9000d002622a843f031a034c22340018002002c06d800880030004307400d800218ca005c0010a99002600085d2800f0004037861c800b02a4000c08305a2048c0008009034e05cc09f8005009a005400c4005824600240d38427027e004421586af00960e7c1bd8011000a001c00085530ab2092c2b3400985a2005c0058009002200140df801500060652005c009002200140e381bf0949002600481b7001500260918001029e05ca002c2d10026002400d813f0042048c0d386af00960e7c1db8005001a000405186570c9a18ec050867e8037002400bc0010246004402781468013004c00280210002048c00481a7027e1abc025839f06f6195c3268673049618ea004c0050042048c13b804b073e19cc0d18688800b00140068049058600540044005801a005c0098005034e01e40b0813f004e008a002c017034e0034013801b037201e414d801300920b5c0b0802104be0e9c1bb801d0396001400f814b07a1009e15e823f02a2093c095401b802e069c0068079027e0a6c009800102c2008412f839f06f6007400f86390c82190c125863e802f097400681230022051c0c1816102e2004c00b801a80470684010825f074a0e6c1cf83b706f600040088123028e0a6c00e801f0c8e18fc320863905ce00ec0bb8049095a046409a82af05ae0cf40e1401f8042097c1d38377000a06841d183f5073e0dec1d78269029a107c352804504e60cf407582d70b2e0d7c04a83fb00d60e441dc815906ce025c1418404803b09a42da859d0b5e0d14022401b80f2004c010825f07460fd41d3837704d200040088123028e04cc02781ef05de0c2c1948065000a1a940cf82c5030d005e010825f07460fd4000801102460a6c0e48147009e0b7c2d482ef057e0aca009c14f001b00340918011000205cc0d38021022604941d3836f001617c43448657003e013c339400d8246004400081730042044c09283a706de04cc006801300920b0c03c8017076a026422b837d00f606ea009c00d0016048c0008173034e004404181c4801b12940108123002200040b98113024a002c0068269034e0e941cd82f9009201e402781ef01b6061c0c7830d010900360918011000205cc0d38113009e0bb2005c123000200ba002c08b011a01f2000c001078a048c00084270022051c024816b01fe049c1d3836f026605a40ad83e90d3a004c00d809900f2002c006818b0aea00740028016801b00042138011013202dc1f482b9001a0c740388202802705a40138022801705ac009800a8047048c00084270022051c011801980060062013c16b024600042138011028e03fc09383a5073605d40c78099021a064403c815b004e022c227844900b6115a013c04902660564162800587660eec002402387ce011c12b8120803b02dc21381230066003408080230062027a009c0130519005e16b8038800305a40b58000800b12741c984ac8003020c168815b003a00042c185f10bda01a400b806700ea17a2000c01d0056048c00880b50d5e012c1d2839b074e0e1c1cf83c9075e009c0c980ab01b601d40f181e1050a029401a81d9000a000404e809b021e01ec01f80590b39009e013815d053202b404c80f70cee07840de4027804e16d2015c68d0cae16cc0398684804f009c2d7401d802214cc2b7853b0ae200c42b540178246004405a807f0b06005c2ec401980f2017c015401187f2048c0a2805501060b4410c821700a201e403680190022026403180768023038c055801103c60072031c04905ae12942268061811607a202ac02b000601e402a805f832a012404c80df05ae0b0c16a844b088e047c22a4055800604f40694011802202aa00cc16300c2017c09e80fd00c61044068835506b205ac00c801100a902161b082d7017102063588295033501e62468049092a111404c80fb0921005e135804b07460fd41d38377073e0ebc0228273029a107c15f801680ef128c0248455098a026407d84b680e30b3417e84ad005602c422184850252122a020c35f058608f4020405d821e043421f403183ba00c202ac2c104fa065a01ac1bd0185002e0fc800a805711a4024802b0069010603b84030842054a01ac00308dd00ae01582c308e100ae1b0843f005611840af8472805711ac168843f02ae020c11b85be804b0cf4075819d004a05f40bd802b0331009619e819d004a003c1e181790725003e087811a80170a3c0384003800606d410a82190352002c007803502d60a3c11281f900e2004c35a80f2806b002c00181b5005f09e40b9400385a208540d4800b001e000c098816f067208940fc80c3039a) (ReplayFast.packedGroup 2 0x18001005a00140288015006e032c0738231019207ec10d80470225001600082170132012403c8003000a01dc003844b089e114417e80b2800f012416b808b0082043c02184a4800b012416b800308ae131403084ac800300040a18427000606b40ca8083000d))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11104 : (runProg 5 (evenMask 217) (s11104,get4 s11104 0) p11104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h44 h84 h86 h88 h90 h96 h100 h102 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u96 (R u90 (R u84 Z1431 84) 90) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u103 := (R (R u104 (R (R (R Z2079 u72 72) u100 100) u102 102) 104) u120 120)
  have u112 := (R (R u104 (R (R (R Z2082 u72 72) u100 100) u102 102) 104) u120 120)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u80 := (R u112 (R u96 (R u79 Z794 79) 96) 112)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u39 := (R u103 Z1977 103)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u108 := (R (R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112) u128 128)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u90 Z1527 90) 94) 96)
  have u78 := (R u96 (R u94 (R u90 Z1538 90) 94) 96)
  have u126 := (R u96 (R u94 (R u90 Z1539 90) 94) 96)
  have good : Claims4 f s11104 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2142,Z3830,(R Z7167 u110 110)⟩,⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R u49 Z2597 49),(R (R (R Z5086 u22 22) u78 78) u86 86),(R Z7758 u34 34)⟩,⟨(R u15 Z739 15),(R Z2989 u26 26),(R Z6219 u110 110),(R u15 Z739 15)⟩,⟨Z1356,Z3412,(R Z6889 u92 92),Z1356⟩⟩,⟨⟨(R u1 Z38 1),Z2318,Z3878,Z7257⟩,⟨(R u1 Z426 1),(R Z2671 u20 20),(R (R (R Z5358 u22 22) u86 86) u93 93),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z3075,Z6627,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3489,(R Z6976 u92 92),(R u63 (R u15 Z1573 15) 63)⟩⟩,⟨⟨(R u65 Z115 65),(R u63 (R u15 Z2417 15) 63),(R (R (R (R Z4752 u22 22) u72 72) u78 78) u86 86),(R (R Z7424 u34 34) u92 92)⟩,⟨Z512,Z2750,(R (R (R Z5415 u22 22) u86 86) u120 120),Z512⟩,⟨(R u88 (R u84 Z1008 84) 88),(R u127 Z3162 127),Z6747,(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z1788 u39 39),Z3595,(R Z7033 u110 110),(R Z1788 u39 39)⟩⟩,⟨⟨(R u84 Z181 84),(R u49 Z2542 49),(R (R Z4920 u78 78) u126 126),(R Z7676 u92 92)⟩,⟨(R u108 Z595 108),(R (R Z2885 u24 24) u40 40),Z6023,(R u108 Z595 108)⟩,⟨(R u90 Z1264 90),(R u63 Z3269 63),(R (R Z6825 u92 92) u110 110),(R u90 Z1264 90)⟩,⟨(R u104 (R u103 Z2006 103) 104),Z3718,(R (R Z7114 u92 92) u110 110),(R u104 (R u103 Z2006 103) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z2189,Z3847,Z7172⟩,⟨(R u15 Z302 15),(R u113 Z2622 113),(R (R Z5186 u78 78) u126 126),(R Z7766 u34 34)⟩,⟨(R u79 Z751 79),Z3018,(R Z6535 u34 34),(R u79 Z751 79)⟩,⟨(R (R Z1390 u92 92) u95 95),Z3420,Z6895,(R (R Z1390 u92 92) u95 95)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z2342 u110 110) u111 111),Z3885,Z7264⟩,⟨(R u65 Z449 65),(R u49 Z2701 49),(R (R (R (R Z5379 u22 22) u86 86) u100 100) u120 120),(R u65 Z449 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z3092 u44 44),Z6707,(R (R Z887 u20 20) u22 22)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3496,(R Z6992 u34 34),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R u65 Z127 65),(R u49 Z2518 49),(R (R (R (R Z4787 u22 22) u72 72) u86 86) u93 93),Z7487⟩,⟨(R u79 Z539 79),(R Z2778 u22 22),(R (R (R Z5754 u100 100) u102 102) u106 106),(R u79 Z539 79)⟩,⟨Z1038,(R Z3201 u30 30),Z6756,Z1038⟩,⟨Z1828,Z3642,(R Z7041 u92 92),Z1828⟩⟩,⟨⟨(R u65 Z221 65),(R u49 Z2548 49),(R (R (R Z4943 u22 22) u86 86) u102 102),(R (R Z7684 u92 92) u110 110)⟩,⟨Z618,(R u49 Z2927 49),(R Z6063 u34 34),Z618⟩,⟨(R u94 (R u90 Z1320 90) 94),Z3324,(R Z6842 u34 34),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z3763,(R Z7129 u34 34),(R u104 (R u103 Z2013 103) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u108 Z2219 108),Z3860,(R Z7236 u92 92)⟩,⟨(R u103 (R u79 Z344 79) 103),(R u113 Z2633 113),(R (R (R (R Z5318 u22 22) u86 86) u87 87) u102 102),Z7794⟩,⟨(R u15 Z763 15),(R u127 Z3045 127),(R Z6557 u34 34),(R u15 Z763 15)⟩,⟨(R (R (R Z1416 u20 20) u26 26) u32 32),Z3452,Z6900,(R (R (R Z1416 u20 20) u26 26) u32 32)⟩⟩,⟨⟨(R u65 Z68 65),Z2355,(R (R (R Z4126 u22 22) u78 78) u86 86),(R Z7289 u110 110)⟩,⟨Z472,(R u113 Z2727 113),(R (R (R Z5384 u22 22) u86 86) u102 102),Z472⟩,⟨(R u90 (R u84 Z905 84) 90),Z3099,(R Z6719 u92 92),(R u90 (R u84 Z905 84) 90)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z3536,(R Z6998 u34 34),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩⟩,⟨⟨Z141,(R u113 Z2527 113),(R (R (R Z4793 u22 22) u72 72) u86 86),(R (R Z7646 u34 34) u92 92)⟩,⟨(R u79 Z550 79),(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),(R (R (R Z5801 u102 102) u106 106) u126 126),(R u79 Z550 79)⟩,⟨(R (R (R Z1071 u86 86) u87 87) u93 93),(R u63 Z3244 63),Z6763,(R (R (R Z1071 u86 86) u87 87) u93 93)⟩,⟨Z1896,Z3652,(R Z7049 u110 110),Z1896⟩⟩,⟨⟨(R u65 Z237 65),(R u113 Z2570 113),(R (R (R Z4951 u22 22) u86 86) u126 126),(R (R Z7737 u34 34) u110 110)⟩,⟨(R u79 Z657 79),(R u113 Z2953 113),Z6099,(R u79 Z657 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z3352,(R Z6847 u34 34),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2102,Z3794,(R Z7135 u34 34),Z2102⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u112 (R u108 Z2287 108) 112),Z3866,(R (R Z7253 u34 34) u110 110)⟩,⟨(R (R Z378 u24 24) u40 40),Z2645,(R (R Z5346 u22 22) u86 86),(R Z7851 u110 110)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u127 Z3062 127),(R Z6587 u110 110),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1470 u30 30),Z3463,Z6915,(R Z1470 u30 30)⟩⟩,⟨⟨(R u1 Z89 1),Z2366,(R (R (R Z4302 u22 22) u86 86) u120 120),(R Z7297 u34 34)⟩,⟨(R Z485 u26 26),(R u113 Z2739 113),(R (R (R (R Z5389 u22 22) u86 86) u102 102) u126 126),(R Z485 u26 26)⟩,⟨(R Z969 u87 87),(R (R Z3119 u92 92) u128 128),(R Z6736 u92 92),(R Z969 u87 87)⟩,⟨Z1765,Z3582,(R Z7023 u110 110),Z1765⟩⟩,⟨⟨(R Z162 u20 20),(R u113 Z2534 113),(R (R (R Z4869 u72 72) u102 102) u106 106),(R (R Z7651 u34 34) u92 92)⟩,⟨Z573,(R Z2880 u40 40),Z5955,Z573⟩,⟨(R Z1154 u24 24),(R u127 Z3257 127),(R Z6808 u34 34),(R Z1154 u24 24)⟩,⟨Z1933,Z3670,(R Z7072 u34 34),Z1933⟩⟩,⟨⟨Z256,(R u113 Z2575 113),(R (R (R (R Z5079 u22 22) u78 78) u86 86) u102 102),(R Z7746 u34 34)⟩,⟨(R Z694 u30 30),Z2965,Z6139,(R Z694 u30 30)⟩,⟨Z1344,Z3394,Z6881,Z1344⟩,⟨(R Z2130 u106 106),Z3823,Z7144,(R Z2130 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2143,Z3831,(R Z7168 u110 110)⟩,⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R u49 Z2609 49),(R (R (R (R Z5087 u22 22) u78 78) u86 86) u126 126),(R (R Z7763 u34 34) u110 110)⟩,⟨(R u15 Z741 15),(R Z2990 u26 26),Z6227,(R u15 Z741 15)⟩,⟨Z1387,Z3413,(R Z6891 u34 34),Z1387⟩⟩,⟨⟨(R u1 Z40 1),Z2338,Z3879,(R Z7261 u110 110)⟩,⟨(R u65 Z441 65),(R u84 Z2682 84),(R (R (R Z5361 u22 22) u86 86) u93 93),(R u65 Z441 65)⟩,⟨Z864,Z3080,Z6667,Z864⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3491,(R (R Z6978 u92 92) u110 110),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u65 Z116 65),(R u63 (R u15 Z2420 15) 63),(R (R (R Z4767 u72 72) u78 78) u126 126),(R Z7444 u34 34)⟩,⟨(R u15 Z518 15),Z2767,(R (R (R (R Z5416 u22 22) u86 86) u120 120) u126 126),(R u15 Z518 15)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R u127 Z3164 127),(R Z6752 u92 92),(R u88 (R u84 Z1009 84) 88)⟩,⟨Z1789,Z3596,Z7034,Z1789⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R u49 Z2543 49),(R (R Z4939 u22 22) u86 86),(R Z7677 u92 92)⟩,⟨(R u108 Z600 108),Z2912,Z6027,(R u108 Z600 108)⟩,⟨(R u90 Z1265 90),Z3317,(R Z6827 u92 92),(R u90 Z1265 90)⟩,⟨(R u104 (R u103 Z2007 103) 104),Z3735,(R Z7115 u92 92),(R u104 (R u103 Z2007 103) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z2212 u44 44),Z3848,(R Z7229 u92 92)⟩,⟨(R u15 Z308 15),(R u113 Z2623 113),(R (R (R Z5191 u78 78) u120 120) u126 126),(R Z7767 u34 34)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R u63 Z3024 63),(R Z6539 u34 34),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1392 u92 92) u95 95),Z3433,(R Z6897 u110 110),(R (R Z1392 u92 92) u95 95)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z2345 u110 110) u111 111),Z3886,Z7269⟩,⟨(R u65 Z450 65),(R u49 Z2705 49),(R (R (R Z5380 u22 22) u86 86) u100 100),(R u65 Z450 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z3095 u44 44),Z6711,(R (R Z888 u20 20) u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3498,(R Z6993 u34 34),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u65 Z128 65),(R u49 Z2524 49),(R (R (R (R Z4789 u22 22) u72 72) u86 86) u100 100),(R Z7575 u92 92)⟩,⟨(R u79 Z543 79),(R Z2779 u22 22),(R (R Z5759 u100 100) u102 102),(R u79 Z543 79)⟩,⟨(R Z1046 u22 22),(R u63 Z3233 63),(R Z6760 u110 110),(R Z1046 u22 22)⟩,⟨(R (R (R Z1839 u34 34) u40 40) u44 44),Z3644,(R Z7043 u34 34),(R (R (R Z1839 u34 34) u40 40) u44 44)⟩⟩,⟨⟨(R u65 Z225 65),(R u49 Z2550 49),(R (R (R Z4945 u22 22) u86 86) u106 106),(R Z7686 u92 92)⟩,⟨(R u15 Z621 15),(R u49 Z2932 49),Z6067,(R u15 Z621 15)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z3325,(R (R Z6844 u34 34) u110 110),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R (R u103 Z2029 103) u111 111),Z3765,(R Z7131 u34 34),(R (R u103 Z2029 103) u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2235,Z3861,(R Z7237 u92 92)⟩,⟨Z354,(R u113 Z2634 113),(R (R (R (R Z5320 u22 22) u86 86) u87 87) u106 106),(R Z7814 u110 110)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u127 Z3049 127),(R Z6559 u34 34),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1420 u20 20) u26 26) u32 32),Z3456,(R Z6905 u92 92),(R (R (R Z1420 u20 20) u26 26) u32 32)⟩⟩,⟨⟨(R u65 Z70 65),Z2357,(R (R (R Z4254 u22 22) u86 86) u87 87),Z7290⟩,⟨(R Z482 u26 26),(R u113 Z2731 113),(R (R (R Z5385 u22 22) u86 86) u102 102),(R Z482 u26 26)⟩,⟨Z917,(R u108 Z3100 108),(R Z6721 u34 34),Z917⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z3538,(R Z6999 u34 34),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩⟩,⟨⟨Z148,(R u113 Z2528 113),(R (R (R (R Z4796 u22 22) u72 72) u86 86) u120 120),(R (R (R Z7648 u34 34) u92 92) u110 110)⟩,⟨(R u79 Z557 79),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R Z5806 u102 102) u126 126),(R u79 Z557 79)⟩,⟨(R (R Z1074 u86 86) u93 93),(R u63 Z3247 63),(R Z6769 u34 34),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u103 Z1911 103),Z3661,Z7050,(R u103 Z1911 103)⟩⟩,⟨⟨(R u65 Z238 65),(R u113 Z2571 113),(R (R Z4965 u87 87) u126 126),(R Z7739 u34 34)⟩,⟨(R u79 Z659 79),(R u113 Z2955 113),Z6103,(R u79 Z659 79)⟩,⟨(R (R u90 Z1338 90) u92 92),Z3357,(R Z6870 u110 110),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2104,Z3810,(R Z7136 u34 34),Z2104⟩⟩⟩,⟨⟨⟨Z35,(R u108 (R (R Z2292 u100 100) u106 106) 108),Z3868,(R Z7254 u34 34)⟩,⟨(R u1 Z408 1),Z2647,(R (R (R Z5351 u22 22) u86 86) u126 126),Z7852⟩,⟨(R u113 (R u65 Z847 65) 113),(R u127 Z3063 127),Z6595,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1471 u30 30),Z3464,Z6916,(R Z1471 u30 30)⟩⟩,⟨⟨(R u1 Z91 1),Z2367,(R (R (R Z4310 u22 22) u86 86) u126 126),(R Z7360 u34 34)⟩,⟨(R u90 Z488 90),(R u113 Z2743 113),(R (R (R (R Z5400 u22 22) u86 86) u106 106) u120 120),(R u90 Z488 90)⟩,⟨(R u88 (R u84 Z997 84) 88),Z3124,(R Z6738 u34 34),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1773,Z3585,Z7026,Z1773⟩⟩,⟨⟨(R Z164 u20 20),(R u113 Z2535 113),(R (R Z4874 u72 72) u102 102),(R (R Z7656 u92 92) u110 110)⟩,⟨Z579,(R (R Z2882 u24 24) u40 40),Z5959,Z579⟩,⟨Z1235,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R (R Z6819 u34 34) u92 92),Z1235⟩,⟨Z1934,Z3697,(R (R Z7108 u34 34) u92 92),Z1934⟩⟩,⟨⟨Z262,(R u113 Z2577 113),(R (R (R (R Z5081 u22 22) u78 78) u86 86) u106 106),(R (R Z7755 u34 34) u110 110)⟩,⟨(R Z695 u30 30),Z2976,Z6147,(R Z695 u30 30)⟩,⟨Z1345,Z3395,Z6882,Z1345⟩,⟨(R Z2131 u106 106),Z3826,(R Z7148 u110 110),(R Z2131 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2146,Z3832,Z7170⟩,⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R u49 Z2610 49),(R (R (R Z5101 u78 78) u87 87) u126 126),(R (R Z7764 u34 34) u110 110)⟩,⟨(R u79 Z747 79),(R u90 Z3006 90),Z6231,(R u79 Z747 79)⟩,⟨(R (R Z1388 u92 92) u95 95),Z3417,Z6892,(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨(R u1 Z41 1),Z2340,Z3880,Z7262⟩,⟨(R u65 Z446 65),(R u84 Z2688 84),(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),(R u65 Z446 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z3084,(R Z6691 u110 110),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3493,(R Z6979 u92 92),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u65 Z117 65),(R u49 Z2510 49),(R (R (R (R Z4784 u22 22) u72 72) u86 86) u87 87),(R Z7450 u34 34)⟩,⟨(R u15 Z519 15),(R Z2776 u22 22),(R (R (R Z5417 u22 22) u86 86) u126 126),(R u15 Z519 15)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z3194,(R Z6754 u34 34),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z1791 u39 39),Z3613,Z7035,(R Z1791 u39 39)⟩⟩,⟨⟨(R u1 Z200 1),(R u49 Z2545 49),(R (R (R Z4940 u22 22) u86 86) u93 93),(R (R Z7682 u92 92) u110 110)⟩,⟨(R u108 Z606 108),(R u49 Z2920 49),Z6031,(R u108 Z606 108)⟩,⟨(R Z1287 u93 93),Z3318,(R Z6828 u92 92),(R Z1287 u93 93)⟩,⟨(R u104 (R u103 Z2009 103) 104),Z3747,(R Z7116 u92 92),(R u104 (R u103 Z2009 103) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u108 Z2217 108),Z3849,(R (R Z7234 u92 92) u110 110)⟩,⟨(R u15 Z314 15),(R u113 Z2624 113),(R (R (R (R Z5315 u22 22) u86 86) u87 87) u93 93),(R Z7768 u34 34)⟩,⟨(R u15 Z759 15),(R u63 Z3025 63),(R Z6547 u34 34),(R u15 Z759 15)⟩,⟨Z1404,Z3434,Z6898,Z1404⟩⟩,⟨⟨(R u65 Z65 65),(R Z2347 u111 111),(R (R (R Z3986 u22 22) u72 72) u86 86),Z7271⟩,⟨(R u65 Z452 65),(R u49 Z2706 49),(R (R (R (R Z5381 u22 22) u86 86) u100 100) u126 126),(R u65 Z452 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z3096 u44 44),Z6713,(R (R Z889 u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3506,(R Z6995 u34 34),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨(R u65 Z129 65),(R u113 Z2525 113),(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),(R Z7595 u34 34)⟩,⟨(R u79 Z544 79),(R (R (R Z2801 u86 86) u120 120) u126 126),(R (R (R Z5760 u100 100) u102 102) u126 126),(R u79 Z544 79)⟩,⟨(R Z1048 u22 22),(R u63 Z3234 63),Z6761,(R Z1048 u22 22)⟩,⟨(R Z1893 u39 39),Z3649,Z7044,(R Z1893 u39 39)⟩⟩,⟨⟨(R u65 Z232 65),(R u113 Z2568 113),(R (R (R Z4949 u22 22) u86 86) u120 120),(R Z7687 u92 92)⟩,⟨(R u15 Z622 15),(R u113 Z2946 113),Z6079,(R u15 Z622 15)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z3327,(R Z6845 u34 34),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2083,Z3773,(R (R Z7133 u34 34) u110 110),Z2083⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u112 (R u108 Z2274 108) 112),Z3862,(R Z7248 u34 34)⟩,⟨Z364,(R u113 Z2635 113),(R (R (R (R Z5326 u22 22) u86 86) u87 87) u126 126),Z7815⟩,⟨(R u49 (R u1 Z827 1) 49),(R u127 Z3051 127),(R Z6563 u34 34),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1464,Z3458,(R Z6907 u34 34),Z1464⟩⟩,⟨⟨(R u65 Z71 65),Z2358,(R (R (R Z4278 u22 22) u86 86) u102 102),Z7291⟩,⟨(R Z483 u26 26),(R u113 Z2732 113),(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120),(R Z483 u26 26)⟩,⟨(R Z941 u20 20),(R u108 Z3105 108),Z6730,(R Z941 u20 20)⟩,⟨(R (R Z1762 u100 100) u106 106),Z3542,(R Z7000 u34 34),(R (R Z1762 u100 100) u106 106)⟩⟩,⟨⟨Z150,(R u113 Z2530 113),(R (R (R Z4797 u22 22) u72 72) u86 86),(R (R Z7649 u34 34) u92 92)⟩,⟨Z562,(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R (R Z5810 u102 102) u126 126),Z562⟩,⟨(R (R Z1075 u87 87) u93 93),(R u127 Z3253 127),(R Z6781 u92 92),(R (R Z1075 u87 87) u93 93)⟩,⟨(R Z1922 u102 102),Z3663,Z7051,(R Z1922 u102 102)⟩⟩,⟨⟨(R u65 Z239 65),(R u113 Z2572 113),(R (R (R (R Z5073 u22 22) u78 78) u86 86) u87 87),(R Z7740 u34 34)⟩,⟨Z680,(R u113 Z2956 113),(R Z6131 u34 34),Z680⟩,⟨Z1341,Z3375,Z6873,Z1341⟩,⟨Z2107,Z3813,(R Z7141 u110 110),Z2107⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2295,Z3873,(R Z7255 u34 34)⟩,⟨(R u1 Z411 1),Z2653,(R (R (R (R Z5353 u22 22) u86 86) u93 93) u100 100),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z3068,Z6599,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3465,(R Z6936 u34 34),(R u63 (R u15 Z1569 15) 63)⟩⟩,⟨⟨(R u1 Z92 1),Z2368,(R (R Z4593 u102 102) u106 106),Z7396⟩,⟨(R u90 Z499 90),(R u113 Z2744 113),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u90 Z499 90)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R u63 Z3128 63),(R Z6744 u110 110),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1774,Z3589,(R Z7031 u110 110),Z1774⟩⟩,⟨⟨(R Z165 u20 20),(R u113 Z2540 113),(R (R (R Z4875 u72 72) u102 102) u126 126),(R Z7659 u92 92)⟩,⟨(R Z587 u44 44),(R (R Z2883 u24 24) u40 40),(R Z5991 u34 34),(R Z587 u44 44)⟩,⟨(R Z1257 u26 26),(R u63 Z3265 63),(R Z6821 u92 92),(R Z1257 u26 26)⟩,⟨Z1944,Z3703,(R Z7109 u92 92),Z1944⟩⟩,⟨⟨(R Z270 u22 22),Z2593,(R (R (R Z5082 u22 22) u78 78) u86 86),(R Z7756 u34 34)⟩,⟨(R u15 Z730 15),Z2977,Z6159,(R u15 Z730 15)⟩,⟨Z1351,Z3397,Z6883,Z1351⟩,⟨(R Z2133 u106 106),Z3828,Z7150,(R Z2133 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2155,Z3842,Z7171⟩,⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R u113 Z2621 113),(R (R (R Z5148 u78 78) u100 100) u102 102),(R (R Z7765 u34 34) u110 110)⟩,⟨(R u79 Z748 79),(R (R Z3012 u106 106) u126 126),(R Z6255 u34 34),(R u79 Z748 79)⟩,⟨(R (R Z1389 u92 92) u95 95),Z3418,Z6893,(R (R Z1389 u92 92) u95 95)⟩⟩,⟨⟨(R u1 Z43 1),Z2341,Z3881,Z7263⟩,⟨(R u65 Z447 65),(R (R Z2694 u100 100) u120 120),(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),(R u65 Z447 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z3086,Z6703,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3495,(R Z6981 u92 92),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u65 Z126 65),(R u49 Z2514 49),(R (R (R Z4786 u22 22) u72 72) u86 86),(R Z7452 u34 34)⟩,⟨(R u15 Z531 15),(R Z2777 u22 22),(R (R Z5624 u102 102) u126 126),(R u15 Z531 15)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z3200 u30 30),Z6755,(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1815 u100 100),Z3620,Z7036,(R Z1815 u100 100)⟩⟩,⟨⟨(R u1 Z201 1),(R u49 Z2546 49),(R (R (R Z4942 u22 22) u86 86) u100 100),(R (R Z7683 u92 92) u110 110)⟩,⟨(R (R Z612 u80 80) u92 92),(R u49 Z2921 49),Z6035,(R (R Z612 u80 80) u92 92)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z3320,(R Z6839 u34 34),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z3756,(R Z7128 u34 34),(R u104 (R u103 Z2010 103) 104)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u108 Z2218 108),Z3854,(R Z7235 u92 92)⟩,⟨(R u103 (R u79 Z341 79) 103),(R u113 Z2632 113),(R (R (R (R Z5317 u22 22) u86 86) u87 87) u100 100),(R Z7793 u110 110)⟩,⟨(R u15 Z760 15),(R u63 Z3037 63),(R (R Z6555 u34 34) u110 110),(R u15 Z760 15)⟩,⟨(R (R (R Z1415 u20 20) u26 26) u32 32),Z3437,Z6899,(R (R (R Z1415 u20 20) u26 26) u32 32)⟩⟩,⟨⟨(R u65 Z66 65),Z2353,(R (R Z4059 u22 22) u86 86),(R Z7287 u110 110)⟩,⟨Z459,(R u49 Z2707 49),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),Z459⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z3097 u44 44),Z6714,(R u90 (R u84 Z904 84) 90)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3517,(R (R Z6997 u34 34) u110 110),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨(R u65 Z130 65),(R u113 Z2526 113),(R (R (R (R Z4792 u22 22) u72 72) u86 86) u106 106),(R (R Z7643 u34 34) u92 92)⟩,⟨(R u79 Z545 79),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z5797 u102 102) u106 106),(R u79 Z545 79)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R u63 Z3238 63),Z6762,(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨(R Z1894 u39 39),Z3651,Z7045,(R Z1894 u39 39)⟩⟩,⟨⟨(R u65 Z233 65),(R u113 Z2569 113),(R (R Z4950 u22 22) u86 86),(R Z7735 u34 34)⟩,⟨(R u15 Z634 15),(R u113 Z2952 113),Z6091,(R u15 Z634 15)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z3328,(R Z6846 u34 34),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2084,Z3774,(R Z7134 u34 34),Z2084⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u112 (R u108 Z2275 108) 112),Z3863,(R Z7251 u34 34)⟩,⟨(R (R Z377 u24 24) u40 40),(R u113 Z2636 113),(R (R (R Z5343 u22 22) u86 86) u102 102),(R Z7850 u110 110)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u127 Z3057 127),(R Z6567 u34 34),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1465,Z3460,Z6914,Z1465⟩⟩,⟨⟨Z88,Z2365,(R (R (R Z4280 u22 22) u86 86) u102 102),Z7292⟩,⟨(R Z484 u26 26),(R u113 Z2738 113),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z484 u26 26)⟩,⟨(R u84 Z952 84),(R u108 Z3111 108),Z6731,(R u84 Z952 84)⟩,⟨(R (R Z1763 u102 102) u106 106),Z3553,Z7013,(R (R Z1763 u102 102) u106 106)⟩⟩,⟨⟨Z159,(R u113 Z2531 113),(R (R (R (R Z4798 u22 22) u72 72) u86 86) u126 126),(R (R Z7650 u34 34) u92 92)⟩,⟨Z565,(R u63 Z2815 63),(R (R Z5846 u106 106) u126 126),Z565⟩,⟨(R Z1153 u24 24),(R u127 Z3254 127),(R Z6783 u34 34),(R Z1153 u24 24)⟩,⟨Z1932,Z3666,Z7052,Z1932⟩⟩,⟨⟨Z244,(R u113 Z2573 113),(R (R (R (R Z5078 u22 22) u78 78) u86 86) u100 100),(R (R Z7744 u34 34) u110 110)⟩,⟨Z689,(R u113 Z2958 113),Z6135,Z689⟩,⟨Z1343,Z3378,(R Z6880 u110 110),Z1343⟩,⟨Z2108,Z3817,Z7143,Z2108⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2300,Z3875,(R Z7256 u34 34)⟩,⟨(R u1 Z415 1),Z2664,(R (R (R (R Z5354 u22 22) u86 86) u93 93) u102 102),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z3071,(R Z6615 u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3488,(R (R Z6972 u34 34) u92 92),(R u63 (R u15 Z1572 15) 63)⟩⟩,⟨⟨(R u1 Z104 1),(R Z2369 u48 48),(R (R (R Z4735 u22 22) u72 72) u86 86),(R Z7413 u34 34)⟩,⟨(R (R Z507 u78 78) u106 106),(R u113 Z2745 113),(R (R (R (R Z5402 u22 22) u86 86) u106 106) u126 126),(R (R Z507 u78 78) u106 106)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R u63 Z3140 63),Z6746,(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1786 u39 39),Z3591,(R Z7032 u110 110),(R Z1786 u39 39)⟩⟩,⟨⟨(R u84 Z175 84),Z2541,(R (R (R Z4905 u22 22) u78 78) u86 86),(R (R Z7674 u92 92) u110 110)⟩,⟨(R Z590 u44 44),(R (R Z2884 u24 24) u40 40),(R Z6015 u110 110),(R Z590 u44 44)⟩,⟨(R Z1259 u26 26),(R u63 Z3266 63),(R Z6823 u92 92),(R Z1259 u26 26)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z3706,(R Z7110 u92 92),(R u104 (R u103 Z2004 103) 104)⟩⟩,⟨⟨(R Z272 u22 22),(R u49 Z2596 49),(R (R (R (R Z5085 u22 22) u78 78) u86 86) u120 120),(R Z7757 u34 34)⟩,⟨(R u15 Z732 15),(R Z2987 u26 26),(R Z6195 u34 34),(R u15 Z732 15)⟩,⟨Z1355,Z3399,Z6884,Z1355⟩,⟨(R Z2134 u106 106),Z3829,Z7151,(R Z2134 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11104 ok11104)
