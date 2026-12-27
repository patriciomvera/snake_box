import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s19040 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9298059818845317169180) (lf 90117) (lf 90117)) (node (lf 101717107957911) (lf 105015709139000) (lf 101717107957911) (lf 101717107957911)) (node (lf 1585337443753328720) (lf 7748515317645549535288) (lf 1585337443753328720) (lf 1585337443753328720)) (lf 3293509)) (node (node (lf 1225023081257508878) (lf 837769591886659638) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 565315) (lf 882786895388639244) (lf 565315) (lf 565315)) (node (lf 7449927727) (lf 990899676335702084) (lf 7449927727) (lf 7449927727)) (lf 3359103)) (node (node (lf 12550627475) (lf 927851480038883400) (lf 12550627475) (lf 12550627475)) (node (lf 8043708269824413548682) (lf 7231952420594004721684) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8389615707) (lf 8043591143241168617488)) (node (node (lf 7046897703) (lf 1004400583371014164) (lf 7046897703) (lf 7046897703)) (node (lf 102762974726248130400518164) (lf 1098976173398310954) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3285391) (lf 105558753935384))) (node (node (node (lf 4764852231) (lf 6863008546213539004462) (lf 4764852231) (lf 4764852231)) (node (lf 3825639449) (lf 14966161468) (lf 3825639449) (lf 3825639449)) (node (lf 1876163) (lf 972878681561825336) (lf 1876163) (lf 1876163)) (lf 3162451)) (node (node (lf 12013756563) (lf 963870381587464246) (lf 12013756563) (lf 12013756563)) (node (lf 125357748953282) (lf 945853783786012684) (lf 125357748953282) (lf 125357748953282)) (node (lf 7852679251) (lf 1098986069003436100) (lf 7852679251) (lf 7852679251)) (lf 107214866432024)) (node (node (lf 990879889489084564) (lf 131955086458964) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1071978770998051014) (lf 1098959680723976212) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 68727329366077) (lf 927820693713305616)) (node (node (lf 16174669969) (lf 122606686912550) (lf 16174669969) (lf 16174669969)) (node (lf 5973401625) (lf 134148203708458) (lf 5973401625) (lf 5973401625)) (lf 3375385) (lf 138552156323864))) (node (node (node (lf 1138699) (lf 1080959575597416494) (lf 1138699) (lf 1138699)) (node (lf 35738222026805) (lf 1004418178912763974) (lf 35738222026805) (lf 35738222026805)) (node (lf 2007269) (lf 990900775847247932) (lf 2007269) (lf 2007269)) (lf 3473761)) (node (node (lf 10470203538) (lf 981886979388637242) (lf 10470203538) (lf 10470203538)) (node (lf 7896134315035445444742) (lf 7248248844) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13724936101522781798484) (lf 134148204068944) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 13690896419)) (node (node (lf 1269903) (lf 1135026961187029076) (lf 1269903) (lf 1269903)) (node (lf 63228026200147) (lf 8117513229723985657876) (lf 63228026200147) (lf 63228026200147)) (lf 2105595) (lf 963856087935844376)) (node (node (lf 1089973376620331187) (lf 1098983323579875366) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 120410684874907) (lf 7969822200036403380274) (lf 120410684874907) (lf 120410684874907)) (lf 3260715) (lf 6641611578635998052380))) (node (node (node (lf 5301739535) (lf 900818887158333492) (lf 5301739535) (lf 5301739535)) (node (lf 516143) (lf 134155384815696) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 990910671452045372) (lf 1925227) (lf 1925227)) (lf 3342701)) (node (node (lf 31338296188949) (lf 927847081992372288) (lf 31338296188949) (lf 31338296188949)) (node (lf 14564270279) (lf 6789149498030877360148) (lf 14564270279) (lf 14564270279)) (lf 16577880247) (lf 112159849906192)) (node (node (lf 532513) (lf 122608700391436) (lf 532513) (lf 532513)) (node (lf 48933972369429) (lf 828753597881057318) (lf 48933972369429) (lf 48933972369429)) (lf 1056893) (lf 1080962874132037656)) (node (node (lf 12416622771) (lf 860288695843356722) (lf 12416622771) (lf 12416622771)) (node (lf 8389369885) (lf 9002902918560800620594) (lf 8389369885) (lf 8389369885)) (lf 3506491) (lf 9297978754052024352796)))) (node (node (node (node (lf 155659) (lf 1080976071224852508) (lf 155659) (lf 155659)) (node (lf 9076653869361651925142) (lf 1099000916973879352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337443484827680) (lf 9002893914660080746552) (lf 1585337443484827680) (lf 1585337443484827680)) (lf 3260743)) (node (node (lf 1204243) (lf 918839889314185270) (lf 1204243) (lf 1204243)) (node (lf 1614019) (lf 1098959680723648524) (lf 1614019) (lf 1614019)) (node (lf 16175194319) (lf 7969939303522319876164) (lf 16175194319) (lf 16175194319)) (lf 3539327)) (node (node (lf 14698373275) (lf 963880277192114248) (lf 14698373275) (lf 14698373275)) (node (lf 121509793849541) (lf 7969822183543728963604) (lf 121509793849541) (lf 121509793849541)) (lf 16980599027) (lf 837748701165731856)) (node (node (lf 10994736874783047434250) (lf 1004410478975811604) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12618104419557713788950) (lf 909828284765110314) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3244301) (lf 1135012667535654936))) (node (node (node (lf 1237127) (lf 8855274920576303972398) (lf 1237127) (lf 1237127)) (node (lf 12953526455) (lf 122608700489796) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 1098979471933669432) (lf 1990891) (lf 1990891)) (lf 3408215)) (node (node (lf 1220629) (lf 8855401025763917086774) (lf 1220629) (lf 1220629)) (node (lf 56630687948871) (lf 882806686598234124) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255332403) (lf 1098987168514834502) (lf 8255332403) (lf 8255332403)) (lf 131954482479128)) (node (node (lf 120957017759892) (lf 1080983771027472474) (lf 120957017759892) (lf 120957017759892)) (node (lf 5436465225) (lf 7969876226739257507860) (lf 5436465225) (lf 5436465225)) (lf 114852675792889672121417788) (lf 981863889644453904)) (node (node (lf 16174817425) (lf 1004403883113906214) (lf 16174817425) (lf 16174817425)) (node (lf 5973286937) (lf 909835981346619434) (lf 5973286937) (lf 5973286937)) (lf 3391773) (lf 1080977167783411736))) (node (node (node (lf 5033517067) (lf 918834391621746740) (lf 5033517067) (lf 5033517067)) (node (lf 68723570860085) (lf 122608834936902) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986815079) (lf 111057654333500) (lf 7986815079) (lf 7986815079)) (lf 3162467)) (node (node (lf 1237015) (lf 9298239979323086733370) (lf 1237015) (lf 1237015)) (node (lf 44535120453701) (lf 107759387836428) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980549875) (lf 1098993765584797778) (lf 16980549875) (lf 16980549875)) (lf 117660831105108)) (node (node (lf 1826967) (lf 14966128703) (lf 1826967) (lf 1826967)) (node (lf 102158438020456222141603906) (lf 972858890352525332) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2105535) (lf 810743593928343576)) (node (node (lf 1482805) (lf 14965768234) (lf 1482805) (lf 1482805)) (node (lf 8191345281055680184474) (lf 882803388063383602) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3162419) (lf 6715425576528734748700))) (node (node (node (lf 9731956875) (lf 112162266316852) (lf 9731956875) (lf 9731956875)) (node (lf 1564847) (lf 1099000918718709842) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 120953259130940) (lf 7181262891) (lf 7181262891)) (lf 3506545)) (node (node (lf 84628054252200188107210772) (lf 981890277923520576) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 58829979639883) (lf 7969741118750436147220) (lf 58829979639883) (lf 58829979639883)) (lf 16577896633) (lf 1080943082922508304)) (node (node (lf 105563922071696) (lf 122609640030220) (lf 105563922071696) (lf 105563922071696)) (node (lf 64327135158341) (lf 990883183661121574) (lf 64327135158341) (lf 64327135158341)) (lf 1056833) (lf 112162400288792)) (node (node (lf 134702322573461) (lf 1004410480989077554) (lf 134702322573461) (lf 134702322573461)) (node (lf 139103053766813) (lf 1098976173398753330) (lf 139103053766813) (lf 139103053766813)) (lf 3350935) (lf 7896044218846057807900)))) (node (node (node (node (lf 1204359) (lf 963856087936303132) (lf 1204359) (lf 1204359)) (node (lf 35737953558581) (lf 122609103093820) (lf 35737953558581) (lf 35737953558581)) (node (lf 942183) (lf 945857082321141816) (lf 942183) (lf 942183)) (lf 3260747)) (node (node (lf 3422773267) (lf 9298023804341949300790) (lf 3422773267) (lf 3422773267)) (node (lf 1613893) (lf 101158828195852) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 9002956971651933814852) (lf 16040911023) (lf 16040911023)) (lf 878301992559493136)) (node (node (lf 51129237020685) (lf 9298122893429356281928) (lf 51129237020685) (lf 51129237020685)) (node (lf 120960038027460) (lf 882786895388966932) (lf 120960038027460) (lf 120960038027460)) (lf 16846315739) (lf 7600959357463881646096)) (node (node (lf 61026049810471) (lf 1004418175557320724) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061571270) (lf 101162049536042) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457297) (lf 963880277192015896))) (node (node (node (lf 13355901063) (lf 8855301942174068244526) (lf 13355901063) (lf 13355901063)) (node (lf 33539064487979) (lf 1004423676336767044) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876069) (lf 945863679390810172) (lf 1876069) (lf 1876069)) (lf 3359067)) (node (node (lf 46731190542357) (lf 7896071256936496496698) (lf 46731190542357) (lf 46731190542357)) (node (lf 98531217821732469624815622) (lf 101162049536012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577880275) (lf 990902974870585418) (lf 16577880275) (lf 16577880275)) (lf 1080971125033140276)) (node (node (lf 188431) (lf 981897974504915022) (lf 188431) (lf 188431)) (node (lf 7583965257) (lf 9002893894868871446548) (lf 7583965257) (lf 7583965257)) (lf 1153060609606975708) (lf 783712100156669976)) (node (node (lf 92484965266054652776169490) (lf 1004411579695415334) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51133398278219) (lf 1098989367538040874) (lf 51133398278219) (lf 51133398278219)) (lf 3408159) (lf 131948912214040))) (node (node (node (lf 9887580933094851559428) (lf 7896044232040197341236) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 68723839311901) (lf 122609103339594) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 6979977276) (lf 16040911047) (lf 16040911047)) (lf 3211625)) (node (node (lf 5838921751) (lf 8855337980866691924032) (lf 5838921751) (lf 5838921751)) (node (lf 57729796874311) (lf 120952453726220) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547829) (lf 1098999263142936668) (lf 16443547829) (lf 16443547829)) (lf 131954482479188)) (node (node (lf 2214830097) (lf 122606686879756) (lf 2214830097) (lf 2214830097)) (node (lf 1089990970954113218) (lf 9003001981259928535060) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2056383) (lf 95663149137944)) (node (node (lf 33538661834773) (lf 122609103093802) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810525) (lf 97863514685490) (lf 1810525) (lf 1810525)) (lf 3326259) (lf 918833290499489820))) (node (node (node (lf 13892706443) (lf 1135019268364009524) (lf 13892706443) (lf 13892706443)) (node (lf 11806208975238779568160) (lf 122610311331932) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13429788193594314408036) (lf 134148204068924) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309941)) (node (node (lf 1269787) (lf 8855419045659984740416) (lf 1269787) (lf 1269787)) (node (lf 12175328519691862294538) (lf 909808493555695636) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16443449529) (lf 702640712344371216)) (node (node (lf 1876149) (lf 14966128652) (lf 1876149) (lf 1876149)) (node (lf 64327403610181) (lf 882796791798988838) (lf 64327403610181) (lf 64327403610181)) (lf 2105585) (lf 1135007169977434136)) (node (node (lf 16443154581) (lf 105015306682418) (lf 16443154581) (lf 16443154581)) (node (lf 138553297944732) (lf 909828284765143096) (lf 138553297944732) (lf 138553297944732)) (lf 3473729) (lf 918839887569354780)))) (node (node (node (node (lf 1409392645) (lf 9298140883638609985564) (lf 1409392645) (lf 1409392645)) (node (lf 35737953558553) (lf 122610311200828) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 1098979471933440056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457359)) (node (node (lf 12013707411) (lf 112162400534582) (lf 12013707411) (lf 12013707411)) (node (lf 97926681115941660810297348) (lf 115454224187404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13577380161132323242064) (lf 990899677409542212) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 1080971122617221136)) (node (node (lf 85837127663781805736280076) (lf 1080977173957705806) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 61028331806791) (lf 972858889278554132) (lf 61028331806791) (lf 61028331806791)) (lf 2072701) (lf 112159850397712)) (node (node (lf 1071961176664227982) (lf 122605479460884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1777753) (lf 118753161871402) (lf 1777753) (lf 1777753)) (lf 3227925) (lf 13690896408))) (node (node (node (lf 13422952582) (lf 1135019267961356334) (lf 13422952582) (lf 13422952582)) (node (lf 104466155454618) (lf 1098986074036666436) (lf 104466155454618) (lf 104466155454618)) (node (lf 7852630117) (lf 107759387836476) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 83418980840614172431630340) (lf 1135019268766662714) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 127008023060679) (lf 115454224334860) (lf 127008023060679) (lf 127008023060679)) (node (lf 16309182643) (lf 118754504278096) (lf 16309182643) (lf 16309182643)) (lf 112163071483968)) (node (node (lf 1319055) (lf 981902372551442516) (lf 1319055) (lf 1319055)) (node (lf 12396716465226540187664) (lf 990873288056635412) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1056891) (lf 864776894657298456)) (node (node (lf 102816619602099) (lf 1004421475300212774) (lf 102816619602099) (lf 102816619602099)) (node (lf 121510733439179) (lf 134148203872298) (lf 121510733439179) (lf 121510733439179)) (lf 3375401) (lf 1135024762163740696))) (node (node (node (lf 1206980094371930116) (lf 864790090139303988) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1564735) (lf 122610042732624) (lf 1564735) (lf 1564735)) (node (lf 62129454243913) (lf 990907372917112892) (lf 62129454243913) (lf 62129454243913)) (lf 3195245)) (node (node (lf 14429642887) (lf 963882483328925760) (lf 14429642887) (lf 14429642887)) (node (lf 57730333745221) (lf 1098993765584617484) (lf 57730333745221) (lf 57730333745221)) (lf 2023667) (lf 783705503086870544)) (node (node (lf 4362346521) (lf 122607894986764) (lf 4362346521) (lf 4362346521)) (node (lf 8929206034056095482002) (lf 6789203551122010554406) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1958111) (lf 112162266054680)) (node (node (lf 64325524332597) (lf 12818645034) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398294557) (lf 7748515314347014651954) (lf 51133398294557) (lf 51133398294557)) (lf 3506487) (lf 9297969746852769595420))) (node (node (node (lf 7600842263877932630150) (lf 981883680853753908) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11806492703664705568800) (lf 134155384815720) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1639378441600868452) (lf 891820485338775620) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3187075)) (node (node (lf 10537361555) (lf 963882483865796680) (lf 10537361555) (lf 10537361555)) (node (lf 120410282221707) (lf 7969795161945964691476) (lf 120410282221707) (lf 120410282221707)) (lf 135256306548920) (lf 918833289694183440)) (node (node (lf 100067236438150) (lf 134155384815628) (lf 100067236438150) (lf 100067236438150)) (node (lf 51132995510293) (lf 9002956955159259398182) (lf 51132995510293) (lf 51132995510293)) (lf 3219847) (lf 1135009369000722456)) (node (node (lf 93694038668630720082395158) (lf 1099000916571226162) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827031) (lf 101162049568824) (lf 1827031) (lf 1827031)) (lf 3178821) (lf 8855301932278463594524))))) (node (node (node (node (node (lf 155653) (lf 927853683893977116) (lf 155653) (lf 155653)) (node (lf 100617327796375) (lf 122607895183416) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585317652275527712) (lf 7969876246530466807864) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3342661)) (node (node (lf 1225023081257508876) (lf 8855274924974350483510) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 581699) (lf 81369229328396) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 107759119499332) (lf 7449731119) (lf 7449731119)) (lf 3383707)) (node (node (lf 14698111123) (lf 7896134315027861192776) (lf 14698111123) (lf 14698111123)) (node (lf 8634004080183119200394) (lf 7305739396888977145876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8389615675) (lf 8855247882485865283600)) (node (node (lf 19864682534) (lf 860288693830090772) (lf 19864682534) (lf 19864682534)) (node (lf 1761367) (lf 101159096746026) (lf 1761367) (lf 1761367)) (lf 3293443) (lf 963875879145439256))) (node (node (node (lf 4764917767) (lf 819750795330633774) (lf 4764917767) (lf 4764917767)) (node (lf 4362543129) (lf 134155384815676) (lf 4362543129) (lf 4362543129)) (node (lf 1925351) (lf 972878681830260792) (lf 1925351) (lf 1925351)) (lf 3277139)) (node (node (lf 14161240211) (lf 981884780365381686) (lf 14161240211) (lf 14161240211)) (node (lf 125358017388738) (lf 97863514603532) (lf 125358017388738) (lf 125358017388738)) (node (lf 7852679219) (lf 972886377069412422) (lf 7852679219) (lf 7852679219)) (lf 113262784528408)) (node (node (lf 990879889489084564) (lf 138552156323924) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 999912930287337614) (lf 7305793440084505690132) (lf 999912930287337614) (lf 999912930287337614)) (lf 68727329235005) (lf 8855364976076177129488)) (node (node (lf 1581201) (lf 860285396503117862) (lf 1581201) (lf 1581201)) (node (lf 48934106505241) (lf 107757508788266) (lf 48934106505241) (lf 48934106505241)) (lf 3424537) (lf 113255335444504))) (node (node (node (lf 1812045835) (lf 1135002771931168814) (lf 1812045835) (lf 1812045835)) (node (lf 35738222026781) (lf 1004421477447696454) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876165) (lf 108858631045180) (lf 1876165) (lf 1876165)) (lf 3490145)) (node (node (lf 12080816274) (lf 1080966172667183162) (lf 12080816274) (lf 12080816274)) (node (lf 8486430125394151096454) (lf 134148203708428) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13724936101522781798452) (lf 134148204101712) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 119860458373155)) (node (node (lf 1564827) (lf 1135039055815114836) (lf 1564827) (lf 1564827)) (node (lf 63228026216531) (lf 945837292588253204) (lf 63228026216531) (lf 63228026216531)) (lf 2105591) (lf 981870486713761816)) (node (node (lf 1089971177462849682) (lf 1099000915765919782) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 138003407855771) (lf 828760194950823986) (lf 138003407855771) (lf 138003407855771)) (lf 3309867) (lf 6862972507520915324956))) (node (node (node (lf 5301723147) (lf 7896107282434980642868) (lf 5301723147) (lf 5301723147)) (node (lf 1581247) (lf 1004423677276291154) (lf 1581247) (lf 1581247)) (node (lf 7315742795) (lf 118754235842620) (lf 7315742795) (lf 7315742795)) (lf 3285391)) (node (node (lf 48932092846101) (lf 8855365002464456196160) (lf 48932092846101) (lf 48932092846101)) (node (lf 14564270277) (lf 7231871355800711905300) (lf 14564270277) (lf 14564270277)) (lf 16577781975) (lf 927820693310210064)) (node (node (lf 10805813393) (lf 122608834625548) (lf 10805813393) (lf 10805813393)) (node (lf 51132995625029) (lf 828753598149492774) (lf 51132995625029) (lf 51132995625029)) (lf 8658067521) (lf 837769590141796376)) (node (node (lf 101716973740181) (lf 1004403883919212594) (lf 101716973740181) (lf 101716973740181)) (node (lf 68725718556701) (lf 990889780731052082) (lf 68725718556701) (lf 68725718556701)) (lf 3178813) (lf 7084387479601361141788)))) (node (node (node (node (lf 286739) (lf 1135019266753396764) (lf 286739) (lf 286739)) (node (lf 9076653869361651826838) (lf 107764957872188) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 891813886658396216) (lf 843877) (lf 843877)) (lf 3162443)) (node (node (lf 3422724115) (lf 864791189650931766) (lf 3422724115) (lf 3422724115)) (node (lf 1630403) (lf 828753594659684364) (lf 1630403) (lf 1630403)) (node (lf 16040943823) (lf 8117513256112264724548) (lf 16040943823) (lf 16040943823)) (lf 107212047581200)) (node (node (lf 8043618171440365453450) (lf 1080973869248577608) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 120960038027460) (lf 828743702276407316) (lf 120960038027460) (lf 120960038027460)) (lf 16980599019) (lf 918839886764048400)) (node (node (lf 10994736881380117200906) (lf 1004411578487455764) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12618104419557713690646) (lf 101160438923306) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3293453) (lf 112163608395800))) (node (node (node (lf 1368199) (lf 7379562416274619760686) (lf 1368199) (lf 1368199)) (node (lf 12953526453) (lf 945863686705791044) (lf 12953526453) (lf 12953526453)) (node (lf 1925315) (lf 891820483057057852) (lf 1925315) (lf 1925315)) (lf 3424599)) (node (node (lf 46730922074131) (lf 918839889582620730) (lf 46730922074131) (lf 46730922074131)) (node (lf 47834057990151) (lf 891813885987192844) (lf 47834057990151) (lf 47834057990151)) (node (lf 7718199347) (lf 972886378143219782) (lf 7718199347) (lf 7718199347)) (lf 138551552344088)) (node (node (lf 270359) (lf 1135026966556016730) (lf 270359) (lf 270359)) (node (lf 7583965263) (lf 8117450179329202356244) (lf 7583965263) (lf 7583965263)) (lf 139105067245789) (lf 1080943082922999824)) (node (node (lf 131954281660560) (lf 105014501015590) (lf 131954281660560) (lf 131954281660560)) (node (lf 14564384969) (lf 111056043720746) (lf 14564384969) (lf 14564384969)) (lf 3490077) (lf 1135020364117164056))) (node (node (node (lf 13624369291) (lf 819754093865517108) (lf 13624369291) (lf 13624369291)) (node (lf 68723570860061) (lf 1099000917913403462) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 115454224498748) (lf 7047274567) (lf 7047274567)) (lf 3228003)) (node (node (lf 3691192343) (lf 918844288031850560) (lf 3691192343) (lf 3691192343)) (node (lf 48933166964805) (lf 1098986069003108364) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443662517) (lf 990910672257384536) (lf 16443662517) (lf 16443662517)) (lf 119852807913507)) (node (node (lf 1826959) (lf 105013292728332) (lf 1826959) (lf 1826959)) (node (lf 102158438002440724053245970) (lf 9002983966861419020308) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2056439) (lf 864786790262095896)) (node (node (lf 33538930286643) (lf 107764957872170) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675162) (lf 97861904072754) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227955) (lf 6862999529118679597084))) (node (node (node (lf 9731956871) (lf 963882482523619380) (lf 9731956871) (lf 9731956871)) (node (lf 1581121) (lf 122610042863704) (lf 1581121) (lf 1581121)) (node (lf 16040943819) (lf 120953527566396) (lf 16040943819) (lf 16040943819)) (lf 3539313)) (node (node (lf 10330573028832560988180) (lf 1080969471202066496) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 50033081278475) (lf 9002758786880050085908) (lf 50033081278475) (lf 50033081278475)) (lf 16577667257) (lf 6641530507245635469328)) (node (node (lf 319523) (lf 122610042732556) (lf 319523) (lf 319523)) (node (lf 46734814781461) (lf 91266444918822) (lf 46734814781461) (lf 46734814781461)) (lf 2105597) (lf 100061195714584)) (node (node (lf 12416622741) (lf 1004411580500721714) (lf 12416622741) (lf 12416622741)) (node (lf 139103053652125) (lf 1098976173398786098) (lf 139103053652125) (lf 139103053652125)) (lf 3375425) (lf 8855274910680699322396)))) (node (node (node (node (lf 1597575) (lf 981870486714220572) (lf 1597575) (lf 1597575)) (node (lf 3825655861) (lf 12818448444) (lf 3825655861) (lf 3825655861)) (node (lf 843843) (lf 972878680488017976) (lf 843843) (lf 843843)) (lf 3293515)) (node (node (lf 5570453523) (lf 918844287360761910) (lf 5570453523) (lf 5570453523)) (node (lf 11953940565910847266882) (lf 107756703268876) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16040714415) (lf 972885278631592004) (lf 16040714415) (lf 16040714415)) (lf 107212048072720)) (node (node (lf 51131384569877) (lf 9298140907827865796680) (lf 51131384569877) (lf 51131384569877)) (node (lf 14765629636) (lf 891794094777925652) (lf 14765629636) (lf 14765629636)) (lf 16846250203) (lf 900799095949033488)) (node (node (lf 11142328850567594852366) (lf 1004421474092253204) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571222) (lf 101162317971498) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490065) (lf 1080973869248479256))) (node (node (node (lf 13356032135) (lf 900815588623450158) (lf 13356032135) (lf 13356032135)) (node (lf 94905178124558541550665754) (lf 122608700686404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 972885277557686332) (lf 7315726437) (lf 7315726437)) (lf 3391835)) (node (node (lf 46732801155093) (lf 8855301948771138011194) (lf 46732801155093) (lf 46732801155093)) (node (lf 118211393167559) (lf 101162317971468) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577880243) (lf 115455969345616) (lf 16577880243) (lf 16577880243)) (lf 963877534855512118)) (node (node (lf 10551816850932691550222) (lf 1080977167783460942) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 5436416017) (lf 891794095449096212) (lf 5436416017) (lf 5436416017)) (lf 140754468946140) (lf 810733698323546136)) (node (node (lf 92487031319406406334308386) (lf 1004413778718703654) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12765561280206010400794) (lf 115454224498730) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3440927) (lf 138546787287064))) (node (node (node (lf 1206973497100812292) (lf 8855274923874838855732) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 68723570810909) (lf 122609103372362) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040911015) (lf 7248412732) (lf 16040911015) (lf 16040911015)) (lf 3228009)) (node (node (lf 12282159251) (lf 9298059838636526469184) (lf 12282159251) (lf 12282159251)) (node (lf 57730333745223) (lf 6979977228) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135041812513980596) (lf 134148204101736) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 1080981571400237142)) (node (node (lf 4362346525) (lf 14965620748) (lf 4362346525) (lf 4362346525)) (node (lf 981902380672499858) (lf 1098959680724336660) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023663) (lf 963865983540641816)) (node (node (lf 64325524299827) (lf 14965932074) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241869909) (lf 97863783120946) (lf 6241869909) (lf 6241869909)) (lf 3424565) (lf 810733700471226396))) (node (node (node (lf 11745222791) (lf 927840484922605620) (lf 11745222791) (lf 11745222791)) (node (lf 11806492703664705601592) (lf 1099000919389798492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1639371844329750628) (lf 134148204101692) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342709)) (node (node (lf 3959660571) (lf 9298239982621621616704) (lf 3959660571) (lf 3959660571)) (node (lf 120410416455883) (lf 81369229508628) (lf 120410416455883) (lf 120410416455883)) (lf 17248755897) (lf 8855139796094808195088)) (node (node (lf 1867956) (lf 12818677772) (lf 1867956) (lf 1867956)) (node (lf 48933972254741) (lf 7748515307749944885286) (lf 48933972254741) (lf 48933972254741)) (lf 2105537) (lf 864793387331960856)) (node (node (lf 1098979476296319124) (lf 122607492726834) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1135028616763637916) (lf 101160438956088) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3506497) (lf 7600923335263932383260)))) (node (node (node (node (lf 4630618117) (lf 9298239962830412316700) (lf 4630618117) (lf 4630618117)) (node (lf 3825655833) (lf 12818645052) (lf 3825655833) (lf 3825655833)) (node (lf 1892581) (lf 945857083797553208) (lf 1892581) (lf 1892581)) (lf 3490127)) (node (node (lf 14161191059) (lf 1135019268498227254) (lf 14161191059) (lf 14161191059)) (node (lf 11953940565910645915652) (lf 134148203560972) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13577380161132323209296) (lf 9003002007648207601732) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 107214061027352)) (node (node (lf 121506572230805) (lf 1135020369486250062) (lf 121506572230805) (lf 121506572230805)) (node (lf 12322785372643846045710) (lf 990873288056471572) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 68727732084829) (lf 981896878617214992)) (node (node (lf 1581231) (lf 122605479493652) (lf 1581231) (lf 1581231)) (node (lf 5973401685) (lf 120952453562410) (lf 5973401685) (lf 5973401685)) (lf 3277077) (lf 117661435084824))) (node (node (node (lf 13422952582) (lf 927837186387722286) (lf 13422952582) (lf 13422952582)) (node (lf 137451705688242) (lf 1099000917779185732) (lf 137451705688242) (lf 137451705688242)) (node (lf 7315693637) (lf 1098986069003108412) (lf 7315693637) (lf 7315693637)) (lf 3375457)) (node (node (lf 83418980840616371454885892) (lf 927843783457488954) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 127008023109831) (lf 118753161871372) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224480056519836713138) (lf 120953527566416) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 112163273834560)) (node (node (lf 1564833) (lf 1080981565829988436) (lf 1564833) (lf 1564833)) (node (lf 1728595) (lf 81370840432660) (lf 1728595) (lf 1728595)) (lf 1007735) (lf 112160655245336)) (node (node (lf 100617462112403) (lf 1004423674323501094) (lf 100617462112403) (lf 100617462112403)) (node (lf 121510733439131) (lf 134148204101674) (lf 121510733439131) (lf 121510733439131)) (lf 3506473) (lf 1080983764853276696))) (node (node (node (lf 1140973579) (lf 7896071253637961613364) (lf 1140973579) (lf 1140973579)) (node (lf 532543) (lf 122610311200848) (lf 532543) (lf 532543)) (node (lf 7047274569) (lf 115455700910140) (lf 7047274569) (lf 7047274569)) (lf 3244397)) (node (node (lf 14429905047) (lf 981896881838440512) (lf 14429905047) (lf 14429905047)) (node (lf 57730333810761) (lf 990910671452045324) (lf 57730333810761) (lf 57730333810761)) (lf 2023655) (lf 810727101253746704)) (node (node (lf 270361) (lf 12818284556) (lf 270361) (lf 270361)) (node (lf 51133264076883) (lf 9002812839971183280166) (lf 51133264076883) (lf 51133264076883)) (lf 1958079) (lf 98961684070424)) (node (node (lf 64325255864341) (lf 14966128682) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605853) (lf 882803390479368242) (lf 68725718605853) (lf 68725718605853)) (lf 3522871) (lf 6863008536317934354460))) (node (node (node (lf 1187857) (lf 1080962874132299828) (lf 1187857) (lf 1187857)) (node (lf 12953526433) (lf 134155384815724) (lf 12953526433) (lf 12953526433)) (node (lf 1957999) (lf 9002902928456405270596) (lf 1957999) (lf 1957999)) (lf 3219847)) (node (node (lf 10537361547) (lf 981896882375311432) (lf 10537361547) (lf 10537361547)) (node (lf 129206375243915) (lf 801722104512135188) (lf 129206375243915) (lf 129206375243915)) (lf 140753998905528) (lf 7600869285471334072336)) (node (node (lf 126456052433063) (lf 860278798225293332) (lf 126456052433063) (lf 126456052433063)) (node (lf 64327672045589) (lf 1098969576329019430) (lf 64327672045589) (lf 64327672045589)) (lf 3227907) (lf 900825483422728216)) (node (node (lf 93696104730989123407855638) (lf 122607895019576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827023) (lf 101162318004280) (lf 1827023) (lf 1827023)) (lf 3195205) (lf 9298023790048298139676))))) (node (node (node (node (node (lf 286725) (lf 112160655704092) (lf 286725) (lf 286725)) (node (lf 7010591510958326464662) (lf 105015709368376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585337443753328672) (lf 882806689014251576) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3162439)) (node (node (lf 1187983) (lf 9297996782744185028662) (lf 1187983) (lf 1187983)) (node (lf 614467) (lf 945837291111350284) (lf 614467) (lf 614467)) (node (lf 16175194347) (lf 107759387934788) (lf 16175194347) (lf 16175194347)) (lf 3441023)) (node (node (lf 12550627467) (lf 8043708267617806041160) (lf 12550627467) (lf 12550627467)) (node (lf 8634058123378647646346) (lf 828743700665794580) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8255266907) (lf 6863008529720864587792)) (node (node (lf 162734700691494) (lf 122605479100436) (lf 162734700691494) (lf 162734700691494)) (node (lf 48934106587207) (lf 882806686598234154) (lf 48934106587207) (lf 48934106587207)) (lf 3318163) (lf 981890277923356696))) (node (node (node (lf 4765048839) (lf 7084387489496965791790) (lf 4765048839) (lf 4765048839)) (node (lf 106115288719541) (lf 1004411581708681284) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990887) (lf 101162318364728) (lf 1990887) (lf 1990887)) (lf 3391829)) (node (node (lf 14161436819) (lf 1080963973643927606) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 97863783038988) (lf 1630279) (lf 1630279)) (node (lf 7986896947) (lf 108858631127110) (lf 7986896947) (lf 7986896947)) (lf 13086916632)) (node (node (lf 120957017759898) (lf 981902380201885782) (lf 120957017759898) (lf 120957017759898)) (node (lf 1071978770998050958) (lf 882786896194338836) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 68726792364093) (lf 9298086833846011674640)) (node (node (lf 1974465) (lf 1004400584578973734) (lf 1974465) (lf 1974465)) (node (lf 5973385289) (lf 945863679390810154) (lf 5973385289) (lf 5973385289)) (lf 3473689) (lf 963883575726948376))) (node (node (node (lf 2885787659) (lf 6863008549512073887796) (lf 2885787659) (lf 2885787659)) (node (lf 68723839311931) (lf 1004423676470984774) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 108858899480636) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 98966516703378) (lf 1135009369000935482) (lf 98966516703378) (lf 98966516703378)) (node (lf 8486466157489704943750) (lf 107757508788236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13724904574675183108148) (lf 9002984000946279481426) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 113255335444515)) (node (node (lf 1826971) (lf 122608700391487) (lf 1826971) (lf 1826971)) (node (lf 50033618214931) (lf 9002956945263654748180) (lf 50033618214931) (lf 50033618214931)) (lf 2105583) (lf 1080949679992307736)) (node (node (lf 1089973376486105234) (lf 105015708942378) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 138003407790235) (lf 828760195219259442) (lf 138003407790235) (lf 138003407790235)) (lf 3359023) (lf 918829991964557340))) (node (node (node (lf 5301723143) (lf 8043681235024925491252) (lf 5301723143) (lf 5301723143)) (node (lf 1564859) (lf 122609640210514) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 118754504278076) (lf 7315742763) (lf 7315742763)) (lf 3457393)) (node (node (lf 10330428900450345598996) (lf 9298086860234290741312) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 118760746303684) (lf 747678907372978196) (lf 118760746303684) (lf 118760746303684)) (lf 16577650871) (lf 79170474541072)) (node (node (lf 12953329821) (lf 14965932044) (lf 12953329821) (lf 12953329821)) (node (lf 64327672045651) (lf 891803990382575654) (lf 64327672045651) (lf 64327672045651)) (lf 1056881) (lf 864791188308672536)) (node (node (lf 12148170901) (lf 122607492366386) (lf 12148170901) (lf 12148170901)) (node (lf 139103053766861) (lf 97863514849330) (lf 139103053766861) (lf 139103053766861)) (lf 3277117) (lf 918836589034422300)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927827290783072284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653868811560468630) (lf 122608700391484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 891813888269008952) (lf 876645) (lf 876645)) (lf 3195211)) (node (node (lf 5570207763) (lf 8043645207327418089526) (lf 5570207763) (lf 5570207763)) (node (lf 1663171) (lf 91264834125836) (lf 1663171) (lf 1663171)) (node (lf 16040943791) (lf 945863680867319876) (lf 16040943791) (lf 16040943791)) (lf 878287698908119056)) (node (node (lf 1286173) (lf 1135017065582329928) (lf 1286173) (lf 1286173)) (node (lf 13758972100) (lf 828743702544842772) (lf 13758972100) (lf 13758972100)) (lf 16980599003) (lf 864770298930003984)) (node (node (lf 1433647) (lf 1004413777510744084) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 972878680487821354) (lf 119311441748119) (lf 119311441748119)) (lf 3326221) (lf 927851479636181016))) (node (node (node (lf 1630343) (lf 918839888777314350) (lf 1630343) (lf 1630343)) (node (lf 105565532897460) (lf 1004418178778546244) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990851) (lf 909834881834975292) (lf 1990851) (lf 1990851)) (lf 3490135)) (node (node (lf 15944596496389) (lf 7600923351756606799930) (lf 15944596496389) (lf 15944596496389)) (node (lf 56630687883271) (lf 101160438923276) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443662547) (lf 1098987168515031110) (lf 16443662547) (lf 16443662547)) (lf 1080971123422527516)) (node (node (lf 270351) (lf 1135039061183922288) (lf 270351) (lf 270351)) (node (lf 5436465169) (lf 882786897804951572) (lf 5436465169) (lf 5436465169)) (lf 1153060609606975708) (lf 1134986279256752144)) (node (node (lf 1466419) (lf 122606687060006) (lf 1466419) (lf 1466419)) (node (lf 14564376776) (lf 111057654333482) (lf 14564376776) (lf 14564376776)) (lf 3522845) (lf 117653516222488))) (node (node (node (lf 111061010333835) (lf 918836590645035060) (lf 111061010333835) (lf 111061010333835)) (node (lf 35738221977629) (lf 1004418179181199434) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274535) (lf 118753162035260) (lf 7047274535) (lf 7047274535)) (lf 3309923)) (node (node (lf 5838675991) (lf 7600959383852160712768) (lf 5838675991) (lf 5838675991)) (node (lf 57729259987013) (lf 111056043720716) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980549861) (lf 990910672525819992) (lf 16980549861) (lf 16980549861)) (lf 131948912214051)) (node (node (lf 8191210140627507527822) (lf 122605478772748) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 102158438020455122562727954) (lf 990873288862040084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2056431) (lf 112161863352344)) (node (node (lf 31339638579221) (lf 122608700391466) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029609626) (lf 972875381952970802) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3277107) (lf 7084360458003596869660))) (node (node (node (lf 13892722831) (lf 981896881033134132) (lf 13892722831) (lf 13892722831)) (node (lf 35738222010401) (lf 122610042896472) (lf 35738222010401) (lf 35738222010401)) (node (lf 16846250187) (lf 1098999263142838332) (lf 16846250187) (lf 16846250187)) (lf 3178869)) (node (node (lf 10330573028833030774806) (lf 1135012667535818816) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12175256455500754599946) (lf 828743699055067156) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17248985305) (lf 918820095554453520)) (node (node (lf 352291) (lf 122610311200780) (lf 352291) (lf 352291)) (node (lf 64327135158293) (lf 91266713354278) (lf 64327135158293) (lf 64327135158293)) (lf 17249050865) (lf 963870381587218456)) (node (node (lf 16443187381) (lf 122607492530226) (lf 16443187381) (lf 16443187381)) (node (lf 138553297944780) (lf 882806686598266936) (lf 138553297944780) (lf 138553297944780)) (lf 3408193) (lf 9297996768450533867548)))) (node (node (node (node (lf 1204363) (lf 1080949679992766492) (lf 1204363) (lf 1204363)) (node (lf 31339772813337) (lf 14965932092) (lf 31339772813337) (lf 31339772813337)) (node (lf 843811) (lf 101162049732664) (lf 843811) (lf 843811)) (lf 3359055)) (node (node (lf 10134659219) (lf 7600959378354602573878) (lf 10134659219) (lf 10134659219)) (node (lf 11953868501719538221060) (lf 111055640805388) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1974385) (lf 9002983993249698086980) (lf 1974385) (lf 1974385)) (lf 963877532305375248)) (node (node (lf 51131384569869) (lf 113263388557390) (lf 51131384569869) (lf 51131384569869)) (node (lf 1695823) (lf 81369229656084) (lf 1695823) (lf 1695823)) (lf 16846250171) (lf 8855337954478412857360)) (node (node (lf 11142328850567594819598) (lf 1004423673115541524) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061472918) (lf 107756703416362) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522833) (lf 1135017065582231576))) (node (node (node (lf 13490069639) (lf 927853685101936686) (lf 13490069639) (lf 13490069639)) (node (lf 94905178124558541550600218) (lf 107764958199876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 990899676335603772) (lf 7852597349) (lf 7852597349)) (lf 3490139)) (node (node (lf 46732801187861) (lf 9298023806540972556346) (lf 46732801187861) (lf 46732801187861)) (node (lf 127007486189767) (lf 1098979471933243404) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846315731) (lf 990910671452045392) (lf 16846315731) (lf 16846315731)) (lf 1080971125167358006)) (node (node (lf 1319067) (lf 8855401038958056620110) (lf 1319067) (lf 1319067)) (node (lf 62127843385361) (lf 891794097059708948) (lf 62127843385361) (lf 62127843385361)) (lf 139105000128732) (lf 819740897712504856)) (node (node (lf 92487031301390908245950482) (lf 122606687223846) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12765696388745191374874) (lf 120952453726250) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3490079) (lf 981902372551442456))) (node (node (node (lf 1206980094371930122) (lf 7379562419573154644020) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11658630518499585720348) (lf 1099000918181838922) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 15503777959) (lf 134148203872316) (lf 15503777959) (lf 15503777959)) (lf 3309929)) (node (node (lf 14429642899) (lf 927853686309896256) (lf 14429642899) (lf 14429642899)) (node (lf 48933703852101) (lf 134148203872268) (lf 48933703852101) (lf 48933703852101)) (lf 7986798647) (lf 1080983770423492698)) (node (node (lf 270365) (lf 122607492284428) (lf 270365) (lf 270365)) (node (lf 1089988771729391762) (lf 1098959680724369428) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2023647) (lf 819754091852234776)) (node (node (lf 64324987412501) (lf 122609640030250) (lf 64324987412501) (lf 64324987412501)) (node (lf 8389369947) (lf 1098976173398392882) (lf 8389369947) (lf 8389369947)) (lf 3359031) (lf 7896017197248293535772))) (node (node (node (lf 13892706439) (lf 8855364995867386429492) (lf 13892706439) (lf 13892706439)) (node (lf 96718788228421268288241696) (lf 12818677864) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639378441600868458) (lf 891820483728162884) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3252619)) (node (node (lf 6107144219) (lf 927853686846767176) (lf 6107144219) (lf 6107144219)) (node (lf 113813212455051) (lf 1098959680723828756) (lf 113813212455051) (lf 113813212455051)) (lf 140753999134936) (lf 6641611572038928285712)) (node (node (lf 1368103) (lf 14966161420) (lf 1368103) (lf 1368103)) (node (lf 64327403610133) (lf 9002893904764476096550) (lf 64327403610133) (lf 64327403610133)) (lf 3162371) (lf 112162668757016)) (node (node (lf 1499191) (lf 122607492759602) (lf 1499191) (lf 1499191)) (node (lf 138553297830044) (lf 972878680487854136) (lf 138553297830044) (lf 138553297830044)) (lf 3522881) (lf 864776895999770652)))) (node (node (node (node (lf 4630683653) (lf 810743596075876398) (lf 4630683653) (lf 4630683653)) (node (lf 4362543157) (lf 14966128700) (lf 4362543157) (lf 4362543157)) (node (lf 1925349) (lf 945857084065988664) (lf 1925349) (lf 1925349)) (lf 3211601)) (node (node (lf 12013723795) (lf 927841584434233398) (lf 12013723795) (lf 12013723795)) (node (lf 125907840344261) (lf 828760191729549324) (lf 125907840344261) (lf 125907840344261)) (node (lf 17181843694) (lf 107759388131396) (lf 17181843694) (lf 17181843694)) (lf 107214463729688)) (node (node (lf 121506840682645) (lf 117661435084884) (lf 121506840682645) (lf 121506840682645)) (node (lf 12322920481182758551566) (lf 81370840268820) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 70926889558109) (lf 1080976070419546128)) (node (node (lf 1433745) (lf 1099000914557960212) (lf 1433745) (lf 1433745)) (node (lf 48934106603545) (lf 6979813418) (lf 48934106603545) (lf 48934106603545)) (lf 3293461) (lf 119860458373144))) (node (node (node (lf 1638534) (lf 963865983540953134) (lf 1638534) (lf 1638534)) (node (lf 1126004372998078618) (lf 1004413780866187334) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564549) (lf 108857020432444) (lf 7852564549) (lf 7852564549)) (lf 3408225)) (node (node (lf 99516339626131) (lf 9298086856935755857978) (lf 99516339626131) (lf 99516339626131)) (node (lf 127008023044231) (lf 120952453562380) (lf 127008023044231) (lf 127008023044231)) (node (lf 2007157) (lf 1098999263142838352) (lf 2007157) (lf 2007157)) (lf 1080973874818842696)) (node (node (lf 1826977) (lf 1135024762163740756) (lf 1826977) (lf 1826977)) (node (lf 50033618231379) (lf 1098959680724140052) (lf 50033618231379) (lf 50033618231379)) (lf 974959) (lf 927827290380009496)) (node (node (lf 133602945179827) (lf 105014501408806) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139083) (lf 7231952437086679138354) (lf 138003542139083) (lf 138003542139083)) (lf 3162411) (lf 1135026961187029016))) (node (node (node (lf 1140973575) (lf 8855301945472603127860) (lf 1140973575) (lf 1140973575)) (node (lf 516155) (lf 14966128720) (lf 516155) (lf 516155)) (node (lf 7584161865) (lf 115455969345596) (lf 7584161865) (lf 7584161865)) (lf 3260781)) (node (node (lf 963870385950048390) (lf 1080976073640771648) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 119310502125765) (lf 134148204101644) (lf 119310502125765) (lf 119310502125765)) (lf 2023639) (lf 819734300642705424)) (node (node (lf 4362346513) (lf 14965768204) (lf 4362346513) (lf 4362346513)) (node (lf 48933972369477) (lf 7231952430489609371686) (lf 48933972369477) (lf 48933972369477)) (lf 9445859000902036996286) (lf 963869282075574296)) (node (node (lf 64325524299797) (lf 14966161450) (lf 64325524299797) (lf 64325524299797)) (node (lf 8389369941) (lf 882803390747803698) (lf 8389369941) (lf 8389369941)) (lf 3359035) (lf 7084369465202851627036))) (node (node (node (lf 44531361898509) (lf 1135006070466052148) (lf 44531361898509) (lf 44531361898509)) (node (lf 17248559289) (lf 828743699054886924) (lf 17248559289) (lf 17248559289)) (node (lf 7584211023) (lf 945863679390908484) (lf 7584211023) (lf 7584211023)) (lf 3391869)) (node (node (lf 12550643867) (lf 1080976074177642568) (lf 12550643867) (lf 12550643867)) (node (lf 120410416439435) (lf 801722104780570644) (lf 120410416439435) (lf 120410416439435)) (lf 140753864687800) (lf 810727103401459728)) (node (node (lf 126455515504774) (lf 1004393986301149204) (lf 126455515504774) (lf 126455515504774)) (node (lf 64327135043605) (lf 828760191729549354) (lf 64327135043605) (lf 64327135043605)) (lf 3252619) (lf 112163071459352)) (node (node (lf 93696104730989123407757334) (lf 882810542673657912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241853521) (lf 7305793459875714990136) (lf 6241853521) (lf 6241853521)) (lf 3227973) (lf 918844285615931420))))) (node (node (node (node (node (lf 548869) (lf 981896879422521372) (lf 548869) (lf 548869)) (node (lf 9076653869361651925158) (lf 122607895412792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337443753263136) (lf 882806689282687032) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3227975)) (node (node (lf 1319057) (lf 7379562420672666271798) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 972858889278226444) (lf 680003) (lf 680003)) (node (lf 16175194343) (lf 1098986069003206724) (lf 16175194343) (lf 16175194343)) (lf 3506559)) (node (node (lf 14698111115) (lf 8855365006862502707272) (lf 14698111115) (lf 14698111115)) (node (lf 8634058124478159274122) (lf 7748461254658811691028) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8255135803) (lf 819734302656217104)) (node (node (lf 19865075768) (lf 882810540257738772) (lf 19865075768) (lf 19865075768)) (node (lf 65426781003847) (lf 891813885987192874) (lf 65426781003847) (lf 65426781003847)) (lf 3178765) (lf 1080969471201902616))) (node (node (node (lf 1171591) (lf 837765193840148526) (lf 1171591) (lf 1171591)) (node (lf 12416639157) (lf 1004413780731969604) (lf 12416639157) (lf 12416639157)) (node (lf 1892547) (lf 1098979471933636664) (lf 1892547) (lf 1892547)) (lf 3424597)) (node (node (lf 7748434236364146507923) (lf 1135007169977679926) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 47834058006599) (lf 1098976173398310924) (lf 47834058006599) (lf 47834058006599)) (node (lf 8255332435) (lf 108858899562566) (lf 8255332435) (lf 8255332435)) (lf 117660831105048)) (node (node (lf 120956816408724) (lf 1080981572004216918) (lf 120956816408724) (lf 120956816408724)) (node (lf 1071978770998018190) (lf 7748515297854340235284) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 114852675792889672658288700) (lf 963849490866536464)) (node (node (lf 1974417) (lf 860288695038050342) (lf 1974417) (lf 1974417)) (node (lf 5973385241) (lf 107759387836458) (lf 5973385241) (lf 5973385241)) (lf 3490073) (lf 981897974504865816))) (node (node (node (lf 5033271307) (lf 7084369478396991160372) (lf 5033271307) (lf 5033271307)) (node (lf 33539064504349) (lf 122608834904134) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449944167) (lf 972888576092618812) (lf 7449944167) (lf 7449944167)) (lf 3539297)) (node (node (lf 12080873621) (lf 9298140900131284402234) (lf 12080873621) (lf 12080873621)) (node (lf 1646665) (lf 945863679390810124) (lf 1646665) (lf 1646665)) (node (lf 112434676543674628493180980) (lf 9003002015344788996178) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1080977173353726030)) (node (node (lf 1237135) (lf 122608834625599) (lf 1237135) (lf 1237135)) (node (lf 63227757748243) (lf 8117540251321749930004) (lf 63227757748243) (lf 63227757748243)) (lf 2105567) (lf 1134992876326060056)) (node (node (lf 1089973376620322962) (lf 122607894986794) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956933029675210) (lf 9002839868166017318962) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3506479) (lf 783712102706954268))) (node (node (node (lf 5301985295) (lf 9298059832039456702516) (lf 5301985295) (lf 5301985295)) (node (lf 1564855) (lf 122609640243282) (lf 1564855) (lf 1564855)) (node (lf 7449960491) (lf 1098997064119550012) (lf 7449960491) (lf 7449960491)) (lf 3482023)) (node (node (lf 10330573015638421454868) (lf 963875879145603136) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1663051) (lf 7748380189865518874644) (lf 1663051) (lf 1663051)) (lf 16577896665) (lf 963849490866044944)) (node (node (lf 12953329809) (lf 115461539381260) (lf 12953329809) (lf 12953329809)) (node (lf 51132995624981) (lf 91264834306086) (lf 51132995624981) (lf 51132995624981)) (lf 8657969217) (lf 900819985864507416)) (node (node (lf 16443154611) (lf 882810542271004722) (lf 16443154611) (lf 16443154611)) (node (lf 121510733389981) (lf 1098976173398556722) (lf 121510733389981) (lf 121510733389981)) (lf 3309885) (lf 837755298235498524)))) (node (node (node (node (lf 1138823) (lf 8855364982673246896156) (lf 1138823) (lf 1138823)) (node (lf 1515577) (lf 122608834625596) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 891813888537444408) (lf 876647) (lf 876647)) (lf 3244363)) (node (node (lf 3422740499) (lf 8855301946572114755638) (lf 3422740499) (lf 3422740499)) (node (lf 1728707) (lf 97859890659340) (lf 1728707) (lf 1728707)) (node (lf 16040911055) (lf 945863681135755332) (lf 16040911055) (lf 16040911055)) (lf 878297594512916496)) (node (node (lf 33537050976269) (lf 8855401035659521736776) (lf 33537050976269) (lf 33537050976269)) (node (lf 14765629642) (lf 9002839851673342902292) (lf 14765629642) (lf 14765629642)) (lf 16980598971) (lf 918844284810625040)) (node (node (lf 25841409253391) (lf 122605479264276) (lf 25841409253391) (lf 25841409253391)) (node (lf 118211661586583) (lf 990893079265738794) (lf 118211661586583) (lf 118211661586583)) (lf 3375377) (lf 109956800512024))) (node (node (node (lf 13355835527) (lf 864786791604420654) (lf 13355835527) (lf 13355835527)) (node (lf 1531963) (lf 1004421477313478724) (lf 1531963) (lf 1531963)) (node (lf 1089999768121016514) (lf 107757508788284) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3539287)) (node (node (lf 29139004497941) (lf 864793388674187322) (lf 29139004497941) (lf 29139004497941)) (node (lf 98531217785703672605851654) (lf 972878680487821324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443662515) (lf 972888576092667978) (lf 16443662515) (lf 16443662515)) (lf 1080971124630487086)) (node (node (lf 221207) (lf 963883575726997582) (lf 221207) (lf 221207)) (node (lf 62127843434513) (lf 882786898073387028) (lf 62127843434513) (lf 62127843434513)) (lf 140754468946164) (lf 9298239956233342550032)) (node (node (lf 32439284441139) (lf 1004410480183771174) (lf 32439284441139) (lf 32439284441139)) (node (lf 1794139) (lf 111057922768938) (lf 1794139) (lf 1794139)) (lf 3359007) (lf 119852807913496))) (node (node (node (lf 9887580933094851559428) (lf 837768492375031860) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 68723839311925) (lf 1004423676739420234) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 120952453726268) (lf 6912794663) (lf 6912794663)) (lf 3342691)) (node (node (lf 5838659603) (lf 900825484228100160) (lf 5838659603) (lf 5838659603)) (node (lf 48933703852103) (lf 118753162035212) (lf 48933703852103) (lf 48933703852103)) (node (lf 16980549813) (lf 1098997064119713880) (lf 16980549813) (lf 16980549813)) (lf 131948912214083)) (node (node (lf 2214830105) (lf 105014500835340) (lf 2214830105) (lf 2214830105)) (node (lf 133605361377491) (lf 990873289130475540) (lf 133605361377491) (lf 133605361377491)) (lf 2056415) (lf 927837185984806936)) (node (node (lf 64325255864371) (lf 122608834625578) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 990889780730888242) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309875) (lf 7379508363183486566428))) (node (node (node (lf 11745222795) (lf 1080976072835465268) (lf 11745222795) (lf 11745222795)) (node (lf 70922862567481) (lf 122610311299164) (lf 70922862567481) (lf 70922862567481)) (node (lf 137454927306954) (lf 7248609340) (lf 137454927306954) (lf 137454927306954)) (lf 3277173)) (node (node (lf 10330573028833030774804) (lf 8855401031261475225664) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12175328513094792527882) (lf 81367887331348) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 17248985273) (lf 7600761199080276983824)) (node (node (lf 417827) (lf 12818645004) (lf 417827) (lf 417827)) (node (lf 51133264076821) (lf 7305793449980110340134) (lf 51133264076821) (lf 51133264076821)) (lf 17249050817) (lf 1080963973643681816)) (node (node (lf 134702591025301) (lf 1004418177570586674) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510666272924) (lf 891813885987225656) (lf 121510666272924) (lf 121510666272924)) (lf 3440961) (lf 7379562406379015110684)))) (node (node (node (node (lf 106662426919046) (lf 1134992876326518812) (lf 106662426919046) (lf 106662426919046)) (node (lf 4362543159) (lf 122609640030268) (lf 4362543159) (lf 4362543159)) (node (lf 942187) (lf 101162318168120) (lf 942187) (lf 942187)) (lf 3440975)) (node (node (lf 10403094675) (lf 8855337975369133785142) (lf 10403094675) (lf 10403094675)) (node (lf 11953940559313576148996) (lf 5369053196) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129722695761) (lf 990899677141106756) (lf 62129722695761) (lf 62129722695761)) (lf 981891930814890000)) (node (node (lf 85837127663781805736280084) (lf 981897982155374670) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535523139655) (lf 945837291111677972) (lf 44535523139655) (lf 44535523139655)) (lf 16846119099) (lf 927853683088670736)) (node (node (lf 16040452263) (lf 105013293416468) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 111055640952874) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178773) (lf 113263388508184))) (node (node (node (lf 1179782) (lf 112161863663662) (lf 1179782) (lf 1179782)) (node (lf 138001260109979) (lf 122608700719172) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047258181) (lf 107759119401020) (lf 7047258181) (lf 7047258181)) (lf 3539291)) (node (node (lf 83417800140907063963435012) (lf 1080976073238118458) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 113812943986823) (lf 5369200652) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846315699) (lf 118754235842640) (lf 16846315699) (lf 16846315699)) (lf 112163071459363)) (node (node (lf 1319063) (lf 9298239990318203011150) (lf 1319063) (lf 1319063)) (node (lf 7583965201) (lf 9002902902068126203924) (lf 7583965201) (lf 7583965201)) (lf 140754468896988) (lf 837755296490422296)) (node (node (lf 92487031319405306755432466) (lf 1004418176765280294) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12765696388745191309338) (lf 6979977258) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3522847) (lf 1080981565829988376))) (node (node (node (lf 1206980094170578948) (lf 918839889179967540) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11658900734477227950108) (lf 122609640030288) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1108016365720617126) (lf 972892974139195452) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3178861)) (node (node (lf 12282159239) (lf 112163071623232) (lf 12282159239) (lf 12282159239)) (node (lf 57729796874309) (lf 115455969345548) (lf 57729796874309) (lf 57729796874309)) (lf 7986667575) (lf 702640708586242064)) (node (node (lf 2214797329) (lf 105015708942348) (lf 2214797329) (lf 2214797329)) (node (lf 1089990970752647314) (lf 828753594659717158) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2023615) (lf 864790088797028376)) (node (node (lf 33538930286613) (lf 122610311200810) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241869853) (lf 882803388868755506) (lf 6241869853) (lf 6241869853)) (lf 3424567) (lf 8855247889082935050268))) (node (node (node (lf 13892968591) (lf 963869282075836468) (lf 13892968591) (lf 13892968591)) (node (lf 11806492703664705601568) (lf 14966161512) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1639378441399517284) (lf 7969885260326791331908) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3449251)) (node (node (lf 6107389979) (lf 112163608494152) (lf 6107389979) (lf 6107389979)) (node (lf 129207314784459) (lf 801722102901522452) (lf 129207314784459) (lf 129207314784459)) (lf 140753999134904) (lf 783705505637187600)) (node (node (lf 3691372583) (lf 134153237331980) (lf 3691372583) (lf 3691372583)) (node (lf 64327672045637) (lf 1098969576328790054) (lf 64327672045637) (lf 64327672045637)) (lf 3187075) (lf 102260219002904)) (node (node (lf 31339772796967) (lf 1098983324385181746) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 990893079265771576) (lf 1827035) (lf 1827035)) (lf 3547567) (lf 7896071240443822080028)))) (node (node (node (node (lf 1105927) (lf 8855247898978539700270) (lf 1105927) (lf 1105927)) (node (lf 35737953542169) (lf 12818677820) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990885) (lf 9002956965054864048184) (lf 1990885) (lf 1990885)) (lf 3293521)) (node (node (lf 14161207443) (lf 8855364996966898057270) (lf 14161207443) (lf 14161207443)) (node (lf 112163609419970) (lf 97860561813516) (lf 112163609419970) (lf 112163609419970)) (node (lf 1990771) (lf 1098986069003403332) (lf 1990771) (lf 1990771)) (lf 107214597963800)) (node (node (lf 87971467575444) (lf 119860458373204) (lf 87971467575444) (lf 87971467575444)) (node (lf 12322920481182758518798) (lf 81371108704276) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 68727329366109) (lf 1135019265948090384)) (node (node (lf 1974447) (lf 105014500868134) (lf 1974447) (lf 1974447)) (node (lf 5973401673) (lf 7248248874) (lf 5973401673) (lf 5973401673)) (lf 3326229) (lf 131955086458904))) (node (node (node (lf 1638544) (lf 981880382318870574) (lf 1638544) (lf 1638544)) (node (lf 137451705688218) (lf 122608834707526) (lf 137451705688218) (lf 137451705688218)) (node (lf 16443547845) (lf 972886377069330492) (lf 16443547845) (lf 16443547845)) (lf 3440993)) (node (node (lf 98966516703378) (lf 963872580610719802) (lf 98966516703378) (lf 98966516703378)) (node (lf 8486466157489772093634) (lf 6979813388) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727329169461) (lf 7248609360) (lf 68727329169461) (lf 68727329169461)) (lf 113263389466702)) (node (node (lf 1269911) (lf 1080983764853276756) (lf 1269911) (lf 1269911)) (node (lf 63227757764691) (lf 7969939277134040809492) (lf 63227757764691) (lf 63227757764691)) (lf 14093889000144529899582) (lf 85767544340504)) (node (node (lf 837769598330101906) (lf 122606687453222) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 121510733373595) (lf 828760193340211250) (lf 121510733373595) (lf 121510733373595)) (lf 3244331) (lf 1135039055815114776))) (node (node (node (lf 3154255887) (lf 918844287226544180) (lf 3154255887) (lf 3154255887)) (node (lf 516151) (lf 14966161488) (lf 516151) (lf 516151)) (node (lf 13282160193960349040712) (lf 1098993765584617532) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309933)) (node (node (lf 31337759301653) (lf 1135019269169315904) (lf 31337759301653) (lf 31337759301653)) (node (lf 13490512069) (lf 6567788569145960087572) (lf 13490512069) (lf 13490512069)) (lf 2023607) (lf 837748699420622864)) (node (node (lf 270353) (lf 107764957872140) (lf 270353) (lf 270353)) (node (lf 64327403610195) (lf 828753596270444582) (lf 64327403610195) (lf 64327403610195)) (lf 2105473) (lf 981883680853491736)) (node (node (lf 93091568025198314593337364) (lf 134155384815658) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6241820701) (lf 9002893911361545863218) (lf 6241820701) (lf 6241820701)) (lf 3440955) (lf 819740899725983772))) (node (node (node (lf 1225023080250851340) (lf 7084387493895012302902) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1153027620231119008) (lf 81367887151116) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584210991) (lf 972885277557784644) (lf 7584210991) (lf 7584210991)) (lf 3416479)) (node (node (lf 14698127515) (lf 1135019269706186824) (lf 14698127515) (lf 14698127515)) (node (lf 8634058124478226456770) (lf 9002812830075578630164) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 2056315) (lf 7896017190651223769104)) (node (node (lf 126456052375686) (lf 122605478952980) (lf 126456052375686) (lf 126456052375686)) (node (lf 102762974726248130400632852) (lf 882803388063301674) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3260675) (lf 927847081589604376)) (node (node (lf 101717107957927) (lf 1004411580903374904) (lf 101717107957927) (lf 101717107957927)) (node (lf 8657805393) (lf 882806687403638840) (lf 8657805393) (lf 8657805393)) (lf 3260741) (lf 900805693018800156))))))
set_option maxRecDepth 524288 in
private def p19040 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17dc2ca41338c8a04ca2d5c6450b55186e322861a8bd3191431a45938c8a164a2d3c6450b4d16362f4858c8ba317a42e8400d8c72003230fc6390c3d162e31c858a8ccb199c33246198cce1862313c6770c4d174e33b85d28c5719dc315466f8cfe19f2319c67f0c65189633f86248c971a0c32545838d06160a318c6830c61185634186148bbb1a0c2ee45d58d061752331c6630cdd179633185e48c1f19d430745898cea162230ec67b0c39192633c86488aeb19e42ba46218cf2188229fc6890a7d193e343853e8c9b1a1429f464b8d0214fa20cc64b0831192632484188b6f193c20c45b58c9a1062099c5b5026516ce2db81328b5f16cc09945838b5e04ca006c583001915fe2bf800c8af715ec00645758aea0032119c25d046508d612e823485db0a1417642f1850a0bc21a6c28706992cfe0b08b3e9ad709946b5427f84c609fa6aec2651ab934ee0af8d3a9a1b15a46864d4b88d2352a180c28d060134b625c8d2c99ef0a0467b412984ba04a22bec2830af933be1328cee833309a40cc43c787ee0f1a183c28d060d0bfe14682fe86470fec191432187f60c82193c3fb064d081e13382068417099c105420d84ce083211dc265047508e6132823886b30a3c1ac4353851e0d4a1cbc3f9072d0e561fc839487270fe41c9420584ce0812104c26704110b1614582c485870a2c16142bf85160afa160c28b05810c0e1468302860b0a341824357851e0d5a1c8c3f907210f3e1fb83ce87970fdc1e543c987ee0f221e6c3f7079933661468cd880e70a2c0394351851e0d4269cc4411a7133ce1fc8cf29aff357c05f4d7d81d235ee31f85a38cee168a6bcc3dd1ac935de00e82988c5b1764322862c8baf19dc2eb45378a6e06d26bac0fd023d2bae26282990c0219c2571cae315d532262e285b880e700cc22a82c480df01cc037801685330a0414c4b73884e004c0be4b3f8ad21012594ccc709392b9e573835f06ea0dc45934ae795ce0db41b48b2895cf2cfc1be8c888ecf2b9c11187668a63088c10b873487d314341f4853095cf1dec10d888686ab0a3c1aa4ae395c62b9c1be8b7295c70db41b48ae29ae70f7c6b24c8b86da322a646c37d06da32326b8c10700d205322d6c1550c8e045c2fb85ac9acb05846b24d6f81ee141c6b6c33d076935ae287823a998f121c242842e91e305541ef840491df23ac477833d11e132565988c9506c2324264dcb5119360dac66340b98502007405c8d4505310d5625c83549ad303ec08f4b798ada14ba5bac3f909c60ae41ca4aeb95d62de41b58b749acf2674534836b1475317e5908c5f06d630ea1aac0a506a935962b484051a2a09da11ec2650479358e015803685470c241514d61802600da6afc011006d3166015817e86a30fdc1fc8350836b05bc0da4c57851e026c1aa436f86de0de41b58c5886df0dbc62b4d5d8a1e08f262bcc3518b20b8c1b08c6086df0dbc1b3811318620b8c62b4d5b88ca05b467f427f8ade09fa6acc28f06a91d9e3b382170ef5355e02f8194847f099411f4d5584ca143c11f4d519aa2354a248c491091a10ba6a9c16d008a062a6a8c6230b0d353e2a5854109f5353600d8d489a9705b4024818a9a9310ec14d45bd88761194140816d008a006c0c585bd0535180631c86009a8f110c0b9459d8c7216726a2c6030b3f17a42cf4d438a9a150424e4d41816a045a69fc56f0a6534f62b182749a77159419b84069a7307c40b94d378872148423b4d358a1615ac2ae4d3385160fec1fc82c49a6301240c445c98cf21722697c1eb02e5330e6978c85087a330a697c4390876321a696c0a506b107ee12f81fa9a570e6c1d087989a1b096c6864d2987360e843d9430181fe03ec1804d27866e0cac38b4d1384b615946898d1b1a4b17ac2e2c6830b8916a633f85a88a17142c284842e9a47098c13f4d218a1a0fa42994d1f81ea0eda68ec47f0935346e23f8177032934660b08d0d1a2f101c68ac5f30c8719143214d1384be085c6864d118ae61424264852e9a1b058413c41298a0e03dc1194127824e04d40944cff8832343423b4cfb83aa0df467cc08b0175300e111821b111115f62278025056113f62be8c2089f313f42a184f88cb7147c23b457d984610c42218c0319fe33e42fe857d0cb62e342328cfa9a1f1064686c6570cf21922685c4971a13118c2394d0788ca11ca682c29708ee340e2fe8d018cea196a67ec521098d16f667e85bc99ff304c16b8c208c17182c67ec6790bf133ee2398497182533e6140829700362aba67bc43d003a0df414d4cf586da023405d4cf389ca036c1c945b182aa04cc20285af0d0618ea2cdc6630b3511e61db81330c6619fc2d8447588f2103423a4cf188c611da677c5150475025e04b8095029914de2e486790cd90a7e144829e8a6b14d42a0853699bb07a466e432587f60c92675cceb0b7933a633c860a8c0b0a2415145778aee1812328c28919d1188e33c85bc8b03160431145798af219422e6c5810b990a8614482a099db16142e14ceb8cf2195a674c43f0545184e04c80c48b0b161430945cb8b9616fe33a85be99cf19042c8c6670b21339606a80d9002d338e06b80d3002d338602f808084ef096c13b4cdf83c602640e14cdd813212bc0e14cdb826e04fc0924cd981f603fc1824cd7886a130266ac3370e1d0a5614083730529) (ReplayFast.packedGroup 6 0x15c427d4e17808e385a2e5c1b70b96381a719c57109ea38c62a9849c9c5f343c23443c786760f441e34e2d83ba043c67a43c7878e0ec448f4e2b8ae21272714c04700a5389e1f680ff07e933f6023846305dd19c60ee8cfd021e19c42ce8cf49c4b07fc0bf4e238a1e14ba70fc04b047d37be2728dee9bf7041411c411982a604624bbc09309560d324b9c009036d231e23284768fdb231c1eb87ec92cf06dc2dbc5d10b6d256e0db85e38b92178a4a5c24b115d165e2ba8596898719b426147e19bf625dc4b981bf1c3e1f844af894b0392259c4ad8cfd1c37386c3384e2183c237ea0dfc26504ce07940df4e1f92ee10f44af497792ee38761328267095e079c0e04e1b8c0233da67ec36d094233f270cc3690989196e232865a9c2f0ec41784e15893a06aa709ce090b86162c7054d1380ce344a708c5fb1c1f15e422f4e0d895a35624e0c231139526f669c84f68ec71dcc10b8762839f37dc0e749ab8b0e013a4d3c01b052e375c70549a38022030a4cfc04500a525ee23286488c1310d40ea897a8b031604304497b89461fea4a7c2df05412316016803c88d3125c2394049809211a417848b5808e015a442c24304a223123fdc37509891f8e2a4855709ed1f861328267038f029425c81c680070004001818b0b9606da0e7c88512f6253c0e7855104ca152409d8143137a26ac08f899f021e1f8c3f089a703da07844e0852f1346148411887ec8fc726ac4de81cf0aa209942a482630fc608c44d181e7138214bc29087fa8fc3085c4d581cf0aa209942a482670fb608c412289a30fc2079c2974885839e1544132854904ce098c0f881eb03ca27044d389a3135626f4297899f0a4208c444282171169382e02280569c1308c4703c4651aa518b63168df09c0712ac049834a9c03026c061443f887e211617182a0839f073c13282671bf6268c6ff8e01108a26ac118899e839f099c131822d039e098c70189a69c0b085c42c4e03842e086c3ab4dff8a92099c2ab8263045a13da0e7cdfb1346099c1318e011382073c6ff4e019bf6268c13382631a7225ec0e68dff845a269a6fec44102e537ee1328267038237e620f81729bef099c1348907805605e238ac24f0c89192e12e85030c951c4609c8141023d12de25b833706561c4225bc715065a241a259c4b7096536d60338db48bb7058c092406b8ac2176a034c06900d6005a6c3cd8704f137d60798503046537ce2b083d5080d37c626b80d103f906ee671801703760822543c113022a2a1a6f7c0db072d368e0ad8da29bdb0f543a34deb82b603b204fc0a3013e05326f4c7a107c21cea6f3c159049e158c10f82749bcb099407e814c9b9b01d42448dcc9b3303f411f449381fe0bdc1e64077892601dc1934d8582c23612283c5071b31357607e8d5c9bc7057c19b83dd1b7137860a8833707be36e22d7c5af0b4603922ecc5a70bb1376e6ed81169bbf11f418e86198c3219026eec1af0251369e0d7823283f703440fd41bf813206fa69ec0db0729176e2028d3d0a4d07ee12e84d7035e07ec2ed853e87930a3c14683c88c2f369c30b4ddb8b5617826ecc01b052e014c6ebc58d0c05145628a823e9bab325400b4c3398ce2c641be8c329ba7325401b4dd1856e0c8a6e7c0970185373615b83269b9718cc31e427782ae020208cc277023216ac2f94dc98056005a07dc0f901f6005a6e3c0cb01d9371607f81249b8703f46aa4dc18a86152c2994dbf8b1a19826dec1271b7734e429a4db99b5a34ea6dbc50f0a6536d6241831c896712cc2ae41938906064a6d9c5f30c8610226d8c01b00ad00e601680389b2709446c94235849608d26d7c3e10ac2101a6d6c6410b2233826cec2511b3936ae21f82a08a5309dc2948da98cde17b2326c64d1b4f18ac1c54d8382c2360a6d2c6690931368e2048d7b01d936862bc865899cf339c204458f8b8a163a6cfcce3041536760a983e11b35135628b83ce89030fd41e642358a0603cc12e83e10ac2055431d863d0bba16a433782350466045c08c85290a4e19ec02284650946022c23986570c4617243248189036a1354240864a9b370cdc6c14d9981ee0eda6cbc02b02f9365606680ec9b27158c13b4d9181fe0f3263ec36d18f9363e07a83db0a020eda6c6c2f30212145c1e64d8b82aa101a6c4c56704ed361e2c985f29b0b15a413b4d838ad2345c13b46698cd210226c0c5a70be519a632186689ae3068c01f4d57890606522bfc6630afd352628083b49a7b19bc31e4d319a76346667380809a0b18042da4cfb86260c3417983f0992b009c014814c801b00342da466b8266193a2cac5950cd51a2621e8aea8d0f122424e468585660e52341c06101011a062b083e1080919fe05284b9038919f632185ba8cf7149c21c85288cf30a04682467795ce325232dc4390cb5096e12d8d188ceb0fdc6b842a3851a0a8a333c2611aad191612d8d3c8c730a046a4463588d234c22fbc01d19f506c60b781b084f3096c13c419384c2064a0c5c16d031506260b6818885630a0c15841fd84be07f20cac26103290bbe14282ee83f3097c0fc41b782de06da0d9c16f036509d612d827484e7096c139427184b609c214bc281052d0a5600e829485270a04149429b85020a6a1a5c28706950abe14182ae86930a1c1a445b38bee16ca2fac5f70be9176e2fb85da8b2b)) (q (ReplayFast.packedGroup 6 0xd8c00d8021086e0a6c2fc862107620d3404485ff0cc604f40a284c503920d0a005c00b144d033e1fc83fb089a112c4d780731449002e51d8e43145a00841cc843506ca0ec42508285128a0d141a4834d0016033c1c38e170c22161433185b50982111c224844b0a361474326438788c628da1a2c6210cda13042918a0c83c7078c1a1c125017d0cfe0918e4c8633390c51642eb87f20fec4dc807314850ba6015803c85630fe41fd89c300e6292a156c30f1c86298c01085590a8e0fe41fb8a7114b6127424b8929124e0cf449042ab87f20fec226844b137601cc522412380420ab417582b114620c2c00d8021086e39145318047050a0fe41fb83fb0632247448f89150d820a6c1a1834505d217e42ba8649003e0aac0914319803600847228a63008e15642a383f914e20c6419e833f093a249a19fc49714b50c662318437050a0fe41fb86c3124a0bc419f8ce90b0a17e432b85b5052e116423942b185d6011c722854f06160c6421b801b070e0ac452b82d7052e180c2c683df00ad0e1e1b183c6863339142a7813d028a0fdc51683b1078e0f7c092880685d739145268a4f144e0d8c18582b1827a05141fb891f07ae049440242ad861e1942154c525130904ce1d88976824711146998a4481ef12bc04c81e9038901967058dd70c71008e195890e804329740118a6b00420ff4537402180ca008c5358a79004228cc7228a6519ba294402182c1148d010e1c2831707f20fec1d3892e80470084519843f14f1008653c80211ca226640f880c3018e026408689f312e2287453b801b1c26276a010c0231cd60082011c43b14ed008653c8e4514ca0084044808d012626644f981e9018500860918e59053217e41758a4714f20fe41cc86211c8a299414383f707f6008449886cb12720d3403182ab094e15d4021802314f2391453283f707f224e41c38065019a0fec498815b129216cc52e831907fe14fa021c06507ee0fe449c80cd07f624c40ad8949004616cc3238403167e0cb419588e90e5206a449f4023808625c2010c1231cb20a642fc82eb148e008407b87a300ca056c310857714f2391453282871292276c0b6806302660d2c208849f09560ac44f982a9094e008c23c42a994f20fe41e883d507ae24f440884cf1b86071404c8e5682670a1c1a182a88043048c72c82990bf20bac5238a791c8a299414383fb0d8a2974010857513b601144b8402194f2391453283fb07f224bc1c3834300ca0334362815b050e252401082ad0c9203dc2d981330c6e119c2318a7688cf14144a483b707fe276c233864e855f009422782ae85d739641708e6c85530fdc1fd82ab055215d4324804105d611841838a508247396414c8a6b0c0616342fc806507f20fdc1d08939024624f41ea8a6f07e20434733412380ca0e841fc862114f2391453284cf10ee39bc1a584ab13e639c44cc80af10220fe409e814502460fac48e4e718132030a737ca791c8a2994044808d01862662736c06507f20eb448483a114d539661fc82c71cb20eb45354a7994f228cc72dc5470aaa13d4729c3f91ca5183e3078cfc9ca70b8c1d64a7994f2396c7298e6b803625c207bc0f713b629dc2de89709ccf276c70589709ca729e472984a1087a0a6c2ff8663098229dc2908a1c9ca729e421e829b0bfe198c1fc83f714ca0a3c69689f31ca6128c21e81d50989398e0168d329cb70df41b48e6713310b061fc83fb0581396673282cb148d0b0601682df0581394e721899886b310a41ac4e4f87ee205c1eb894099ef12bc0e24cdd861239822cdc51907e10196729806514ca166c2ac854707ee297424e8e5b067a398a3d1c31714b9166e1fb83fb0f4e0cf43d1406592e20fdc1a883f906a6390c4cc84ad14f20d544f981d50112107c72c80650a320fc40868cdd14d6006405b859b0bfe33dc4228a3299bb39a4727806507ee396428c83f1027a051408f85550732151c27d8e531cd639a40328cdd143939ae1fb839b0f5d33760f7820f097a153c0a2833d0eb61c5412487810eee08a466e823c9cd30e647264e679c862992732c3f907f60b1c71e4e6386561eea032c0651cb2394c2a7854707ee0fb43ce8799067a29941a884ad0a5d39861fb83fb05fe107430247bd86561e7a032ce590ab2151c1fd87bd133201941f58a5d093a396c7288a33061225c45288e610e7a043c50e4e61862e291c729839b06560ca453582dd0f25396e1fd87a306561ec2032ca5d07f61eac2ac8547065612743df406380c601942ba47bd9ca60fdc7218a651cb61ef419e87b29cb739641f580c7099e153c2a3852e9cb3396453783f707aa396a72cca6f07ee397472c87bc9cbf0fe41fb8e4088470fe41fb83fb057e0b04211800f060d39762a785470a651d0e3a183d707c21ef272dc3dd0f5d39661e987b29caf04f40a281228327019c0c94e538ab2151c24e8e5314b939561708e3c9ca70fe41fd87a506561eda728c37d06d629e4727ce4514c915ee2c4857a8e2b05842b4850107aa093c38a8da99b52149a726c5471c97155427a4e4987f20fdc24f84a112d2026c1ac4e4387f20fdc7214e4786fa0dac4bc89691c8b12b41a84e4381360d4a720c28f1a5938fe4b1807312a138f601682c09c77205c71cc3d5102538de28b8109047d37b6128824b0ee514a62b185010a511d0e6f687429c6b) (ReplayFast.packedGroup 6 0x25fc1a089950552267421182ad13110aa6010834101ee25fc1558993132a0aa421f898885531194219801b078e0aa2155c5470aaa0e6427a800501ee25fc010834108660aac722899119ba262400d83c706ba010c14c42ab81ee265407b82aa85530aa433c42ab87fa263a07bc021068200141ff80f705550bb6219801b052e17f4680846914ad03de72182f101ee0f8c17689d487c7128469c82ed13bd03de721854f028a28b425084ab147627a411f80f685e3390c21982f1139a033c516816d08ca0a1c7178a2885e30bc4176c01b08660bb4021c465008a006c02142f188660f8c72189d505020da46a685ff0cc6130429089c885570ffc01084330556275c4e682811c8627541b18d4d0bfe198c1f184a105e10f8e69c89de85e3147c26042ab87fe00847218447055634e451d42ab80420ffc721844707c61194219828100360aac178849f083229a41b184ab0b7a27e4117809903ca071220cc44103e2397426943e3804211342258d3905610bc600d828108ca05b420c864919fe16242fc8e0b07c63532155c16d00420fdc1fd82ab14e611040f88e5d09a6127c2148419060e162400a82f0888f11940b68433088e0a0421182ab14c60da42508d051a99111e232816d086628b40678a31050e147c2508cfe88470a041bb865b1a06353220bc4411a5d0ffe69c8e43004215642a78547027a05141fb8cdd0a5a12746a381c903ca08fc0928423082e05b423283ff142e298c4f7852104621fb21ffc433050e12841ff8d370a42197467f866305560d9426343ff942a0ffc50c442393be29a451189f90956024c1d6441793aa275c4e983ff8a3e0d9424b8942868300844cd8341086a111a1a0c021000a266c7218a6713ba0ffc1a083f707f6108c17f84611cc228dc00d84170bf20a641b484479a7229ea20bc16d082d108e002899b0846006c2234423804200144cd83ff08460a5c223ca37061229c44ee854f0a8e04f40a283f71a72351c53d852d03ca08fc510812513ea08c429187ec8847266c7218a670bfe198c211830914e234e46a38a7b039212841b284c48847266c51b85f91c86299c14389dd02da0ffc1a083f707f634e453d84a106d219242308307002a108c0e48aea8847180c2c682f086830fe41fd844d08960d0220bc2870c4619246a984ab094208bc4fa80f714f50ffe163842314920b4452f43c79cca0b344c543498c0616344cf42f19c16043405f42ad888621120a5c317055d01466eb805680870fdc1e3400b862e195c6748cfc800f357c061400580a2008402184331c8634e40028a4d06920bc2002c00b00a2010c23180471c86052c0038005004210cc1fb82ad078f180c2fe858d1a02015c23b8285821a166a003c0210866289c0678a2d050a34e451d84a1000d0eb611885ca800f283400389cc85e30a1c69c8a551422274425080078a42356a002c01b000a052c51340058036010c2318007000a00842198e430296033c5168d391476128467f85211419052e22182891c8615642a7814b0a8e05142aa83f7058234e40b981e50a5e12ec026846f07e210bc05e8dc908ad010e17880430036351c51b404394a60bc44d18021008e00dc01e807b14be014c2c68603008628dc1c3c43705d9010e7218a6707f20fec16082e3149229b40218317070a1e92178c1eb05e10d065248073137d0bc60f882ef8a8e155427b42ed852e0b3416c82d7147e0d0c52c42ad8a8e0fe42aa829709ea0a6e16383ac83c705842b482791a2a2cfa091cdd7052d01464c6805100420cfc4c7831705a2266c219849719fa383c30640519316078c4c6812307f60fe44c5807312fa05ac1428021067e10dc00d8e65052e18044cd8463053616d428c849f06a226441a08050853717f4680843708c611c424b898e80a3002c4c68021003610dc14d85f919d2011c17786030b1a0a441fb898f061a01441f941239316048c0f1c2c11311048e01082ed1326011c21b801b05b20a5c2fc8ce905e2118c4cd400b8042048c0058995131a078c72682ad05db0d0c4c542ad933a26544c48377086a006c14d85f919d2011c15682ed062e263a156c377086a006c14d85ff0cc60fe41fb83b113220a3c69682ad13010cfe1fc83fb089a112c4be807313150ab625184c10a4626120f1c0210a8e155427a81e313220ec44c782e3055a0b044c542ad87ee0fec16883171209078e1a8841f1089002e0918e5b001504ce1fc83ac80170ab40918021067e390c0058281086e006c09981e3149a29541b184a1053617e41a4864902da27421a4c3f907f6113422589b300e628f20f1c01b004210dc02381e300360d8c70b860b0535078e01084371c8629a41bb8343053629042fc8ce905de0c5c52b4133855a048c19f800b0036008421b8e4307ee0fec20b8133149a29a41bb829b0bfe198c1a18a410616295c18b891707aa335a099c12302662954156833f0016006c010843706c60a6c2ff8663082e078c1ea84c086870fe41fd8e5483c7006c21b8363053617fc33186030b1a17e431083f707f60d34004808906920c2c48b4051821a0cb40284133855a048c19f800b0036008421b8363053617e431084170a8e04f40a28555076204cc1a68089068627e40f184f686930e6426084c50a3a072405f810d00a20d16196806102be339c0404343882e048c156833f0016))) (q (q (ReplayFast.packedGroup 6 0xc7a23bc477096d146e07f83ca8a0b086c6f544c18aa6153425d8cc6869f14441a744a7827e04dc090434f81fe0d3c1f383ca88f311ac183447786660cc4194872288e31144161402f805e0532233c33306521c5a231c33306621c7218dc061065a0c6a230c37706fa2d3222dc45b059a0b24660445b995a0b5c65444499a7237fa223c4b303890fee1fd806d029910a60ac80e888470a2c22a850a88330f5c20244178d4e10ba20ac415082e21640578780882f02d40588756882b1ce43e680b30fe9104e12082430fa9102e245842e84b715a412d43e380c20cbc23e831e878f012c1df8304875b15ac27a436182ca348a175c36106ea0dcc1758a3a87170e6c6b78dcb08050d4632385f51a190d2e22186048563128c0da40e1859a35da05cc0b901c20ac219fc3851c050bbe0e48dfc85db0f5c39442b1817201cc15282e505d20ac2175ce45145902e605c817f9c8a0aac21f8a2d011a05fa05cc2eb05de01cc16684370556037c00e808d053217e430185c90b3e02e46fe84590392279417689548173023425581cd0172086c0da42ef89e20bac03982cd086e2564002801901be023414c86030b3e11044fd810f017607240b942ed821e02ea175ce4512d2001400c8073059a10dc06f82990c06167c6fe84590392285c4f7810f19f10b7611f81c0858324cc196872a85630aac16e82ed135e10dc06f8073059a0b0405c833f13860ac44dc81490aaa13c44d4820b04261daa160c2eb136e0b0425589a5067e270c06f82b1137205242aa82ef09e226a4105821b03ce212a1a0ce0510950bbe19f89c3056226e4278822113510b0606f807305da26bc16682c1086e0a6417785f8867f037c03982ed135e0b341608437053217fc33182eb136e128426281dd13590bbe039828300c6268417889be85db0ac44dc843f05d626dc4e18435094226d4039828300c626840b689bf08ca38ba175c0df056201cc0a483f90aaa0fdc1fd828f067634b410689b51c8a0d441a982ef08520054107830713660c5c497889d09ae0344316838885bb0fe41fb808d011626dc72089a48583007415542b192a226fc00280df00e60fe47348e45136e0cfc1c289b5092e24ea14dc08b094614dc30440df81be0a6c15880a907f20fdc17782dd06fa359c16089c285bb0fe41fb89af145a0b061a983510022109420f838b02e50ac614d80df00e6391451682cd13aa391c533846505d90a6e06f836b06da023451d817f88b237f450689e9039212ac4e68961075a28da06fc443108a037c070c5470aaa0d2c27d40df8a8e211472540cf87f20a6a039c073141e01cc06f83c7000a00640878459019e292470989ce80e70fe41fd8073136a038424b89be81c30fec1fc8073058226bc1a182eb05560dcc1a082c7086e007414c85fb0af2018c22f40df8a8e155406f834309e9037e4d8802b056210d4070841b055605cc0e480df07c6078406784a30116102c5078a25003a0df40bf85f905ba0a62205c2ab01c2106c4d8817303c2033c04584a30392283c20882eb0c1219b40bfc5c9036e08c44e740df83920aac05482b1086a083c0f98e5f01be0a1c250836d098a19b403189cf05e22922070c5470aaa05fc06780e108b213da16ec2c7007905fe73189b1005605242aa81ad05ba08240bf42dd9cc626c462c82ab069a0ac40ea89b1069a0ac421a802b007a0b1c16e434d83da37f216ec9b10946102c2e785c90c0219b43fd82eb08222894099c01d06fa0a62031c4451cc6018c15540e19cc60d32031c44d0896018c0e4844502e637f420f82b103b607541f180cf136207fc0e180111c49033e1fc83fb01c1018e225844d088a04cc1758063019e0b744d8841185c60ba21c5c22702fd0b761fc83fb05ba0afa1a5c1ed1a8d018e225844d0556018c1be836b06960ac2031c0630896113409982eb071613c4158440b83ea07fc4f5808b03690e2e155801d0816104422d8aea826715541cc8547026613d21a6c9b100563892099c44b089a04cc1a5ce4501bd04ce1a58d4702650d2e0f68062867f15642a3849c8267033c16c81330556102c208808d003a02e414c85f90c420e841a541338896113419f813305610cfe1ba82aa8267112c2268e4501be0d8400283c681c327ac03989a480c7018c2aa854709f5037e1fc83fb136e01cc52040638a8e155427b841708960ffc19f844d07c6111c0678e5f08960d0c5208423083202344a383990892102c2088413082a04cc1638299017217e430180e101be18842cf834d069602ec1c580f50c5e16cc03181e707f621ca22cc44103ce05ca223c5470aaa10fc27b4423889611341b5836d019e10fc1584419889a112c1558019078d105e226844b068626c40a485550412111462c43ff81520aaa1f1c3f907f627fc03989a8878f0fe41fd8e3e86830fe41fd8e3c855700144a6834100420aac4b1844b12ea10cc4ba897907fe39247218969050e356c4a94341882e0d02155c34112ea008415583fb07f201cc4a884331c8625a41438e49078e0f8c33684c107ff14844ae43e3889a0bc44a943c786d20d7c4b0896b08860b7415043418a8e15544de42f182da10cc4bd42ab882e25e204cc09903ca0aa66fc81c481ef360413a4043812612ac4b34005800a00841a080f7055225fc2198cdd1312006c1e38043052d0aa607b82ab1326) (ReplayFast.packedGroup 6 0x5b402285748dbf003c01b46dd8dba1b7c0d786da8207040c053406b87c205540354633946634544d146298c6618a228bc10714f1135611483608213042426a83550a2d2bae08485178a2e08f2342c4dd07561a12563c60505c929e6081801694ef13741c94a73856a123c19345138a8a13d226ac10909a914462888513085d29be03683268c3b0b84462460d8c3a1832536c4891c5529ae2b88a6589ba13d2255c02d0955298e00880c094bf11cc207c40f08bd263632b8cf089570b7c01e429d85120a744c641b5895606d252ec3eb0a69171e03385c694ab05cc20d8d9684e70584139470f8e1e0cb447a4a53899213342054a5184ce137c2ae4a4f89660702258c4b509621572526c0671aad26862b3816106622682525c4db09b210ba521c223148529262b9822b06c1126623e832f0931291e26e82b30d0a051c1934a4582ba361c0404a439bd629066c08d0c8cd319a468e45098a1a14242a583ab075a133445482b90a1528ce2b28a32947f15ac2964a3d856601da519c15f066e1022518c4751b7e0152514c4c90759289e26e8394943b087c07b4a1588860a822e3c4831b6a171c0ca48ad915a2cea4e7c9cf193d00ee01d8027005a0c9a497c24f0ac636a46f346c381b6147467980330d85239626785348b8f186c2e340b98172008231bce270c6e0fd2456cb25059a2cca3f9c7f3115a092c472481b848a206a468c5650ac223ca38bc92f11a230141648c0c8c5f0064317445589ca1c5a019c4550065124e289849294230fac6de434986920a5a507c011007926ee2a6854513750bfe23582fe85a7283c63a82d31905283e16c82cb194927ce198832912310b5616582d905aa32924f7c8eb074e1e1a4f5c67715ce0dcc1ae8b4493bb1fd41eb88e893b70b2416b8c4293ab03b46c0827093a700ac0be43c180960f0408549d186da2b1a4e7ccc906d62d4a4e1c105047d1f563ea87b107361eda3eac3a70fa926fe447821b0f0d26f60878e129377133c29747938f1a1e4a44bc89711f926e60b3827e936f2484195891488a72c045878369160d05f6229817c936b26d41be836b183d26d6604836d180126ce19588e09363128426349ad9196088c3c54471899e0eb206cc47101b200441ab4689803a0df4344498589722612021c16d0462010a4d4c54d0a8a14ca4d2c3d7123d234649782d705a22ff22acc92107be2022228c805074e1cea15fc09f06a503662a9845101b20afa097c55b0ab204ba466cb4106d22caa360c6c1119a2342360c3310d81268e2b38278912f0cac47a4895912e0cac44a49a19b663432466c32b1199266e2b28da49333133c27b499585e60c8a1dac50101ea0f6c1da4481820612024c9c54d0a8a0fac299498d96ea10ba4c5c1610811261605283568e1f119c38749638372258c11e497f866e23724bec54d0a8a14ba3c6c3310f1925ee0dc8dfa92eb25d44058977848a1f924bac8e3048622e245ec24311791efe47187be83f3032c0fc48b38a9a1514278852e90bb01b4191485390a6217445982470ff125c60b0815502b61ce208bc565022d0afe22882be92d723cc3fc824b1165251e4a6894692d3237419588d490a725a43eb824310a525a612682410fd5259e235830292c704fc10445b187ae03d42d8478d86561e322ecc5d91be122760bb8df08bb317646f5445b88b622722d5c15f065a1022074c14f04ea17bc2f985a30b5603a22f1c5e304ad035e104820701ae05f24acc561015e0f8408b495581e6091c6a049539af6101208bc14f080a18fc31e85a30b5203a608b80e892a316d412580f31bb5102e247840a85870f7c05884031af6039a06cc39307220364161494d851e0a2c1c84949874e056c0588d7d11e1251e672839491530e544548390928b32dc63f82cd194514160658504863f02cc05887c0854f019c06882a709ae0c7a497cc1518160b345ff445b88b6327c1688c7a924f110c2208ca08af715ec02b4835865a20d2492c0db04190e260688388922f249448b87d6924b02bc058887a922f02cc40a45ad8b5a101a487c56510e9185e2b083dd08090c7e30b831e920b0cf41c443fb82c60fea471c3e104a218e2454c0d506ad227622d8c8690eb032c6d142738ad2345c13948739b0210a23fdc56508111fb62b284008fab0e8449d47a5812e0372327c5690c9d03de0ac80af049a03dc07547a381420532391c10902020d5a38bc0db041519161b48bb282a7054c12886448d9718cc2f6412f813e0d5a095c0af01c903be06580e481d703bc09580ea822f04bc08b46c590ea0cb438146c38cfe0832019c03302f91b0619488e28d4f18e44754679819a032c4544671965a11845a9465d801e00f232dc02b00520832327c3a91b45165e0b085968c9b35f42044639967e345413945978ad236cc13940598732102202ac0590002015205dc597017518de0b1811e8c6b00741be84a30d1106de251808b036d002605d800900ad0ac604582b080870a1c0214505875214121c5c3d3071518be21c867088d310cc234441982aa1062070c43701c10a6e0ea829a8c5b00647164619887633c2308c4331a15182e0af8d9a8b7b098468d444983d611222dac24b1be9124e1f384928b67054c6c9459b82aa36ba2c2c2811a9914fe0b6863484e715a41394537808a11940c4451d89ca34f225bc4070c32)) (q (ReplayFast.packedGroup 6 0x1a7e0098d348a17004c285469d8026338a34dc01319c9005e0098016885f004c21742498492377234cc56d09391a566d0845e8d270b5c3e5469182b22752314c62906191a3e26e83ab1c6919ce0a1867285870e9c161466982aa1a720d9c1d3036518ce0ad866882c30584319446788ce1c3a346c3ab148d1a2e2b4898a89b3136451446778ad22342037c01300dd16b60aa85ac8587053c161464f84a62562314c31307ce0c1a192c06d064917862868d3e832b361469281948bb70f5c68f45d981fe0f9c2ed45d59a96188c4c645bd82ca37120c2c1770b7a32240c245b584462912289c6291add12360ab80e488fb12340cc442d829e16d41f085e112a2190c0718b068857152c2a18693047910a600985711651109e1d084288843139c276855c882f0cdc37e43c98aa6144a185c4db08ad0a36573867713d628d2145c24f10150a2655b8c4f02222c520d4c1a9049e093440b41a990fa09443e941a180c22912009c1a90d7605840d08a1903521aec009847d0d920a2414681e307920f44195830b0d7d06a60d18d608343004c23e86c903c618cc34640d1887a0a62009ca71051611f436485d50026272c0d089fd0d7606a434886950d1e1a2c06881770bb106864e58d61034211f436481611a1a17bc2d185d7082e1acc6ca869e882f11f421684210856109c3278417113a1a6a327c47d0d92371a2eac5d50d7a29c434c828b0d6a1aa406586a10c9e1aea350ca7103461a622eac28b0d6a11f436489cb0da61aa426b80d11bd616842ea81fd02ee27f435743c988fa1b2414743518ae213d2145c6a105150a3e2b4835085170f2411486bb044e0a2c1478def0d521b4c35880cd08fa1b2436880b310e634321e4c28b051e37bc23e86c90d461a8435486d3019a1b442b481e312920f441e986ad07921b52350c1a71ac11a361e8868c8c9f11f4145828d0d42193a351cb0f0d750e2626b83888d432174363469d87be255223ecd61165611f434f8217129911f64a684df1656083c3648a1908fa08740d0869d16e6266410286a50d562ccc350447d96561b2435186a90ad20584195847d0ff618ec32085c50cca126c0c08a4d15e52cce1228d7882cf15cc0b38d22965735840d18b2a933315ac4cc4b2b84461aea587c57313fa2c3a590c1371a452c3e691813716e62c2626f820a960f158420249a382b2268a1c4c33d07110d461a8898a8c9b056c32646c786520cc43634af3833a1a6a214c0cd085127060af8d18929b068c35d411984a2046216dc2db18f11b264e08399129a1b2421684210856109c57949c1873627043524af3874e105a339c1450ab9174621e84a3036a17443398e18840f137c1034a77961207945e04a7180f63582535c94505920b5c6554a5b8ac216c2252c3371b5908160dc8207040a152c2524a3982b2088c4d14a3596960dac6624a2b8a9614ba50cc28b051a21724f5c39913d51aee35d8289051a0c32505cbb306d62bca4fec19d1ac11a5e06683a11b451a4e09a8d228d1b1a4c1ef83d30d1a0f2434b49e782ca09fa4e5c3ab129b13744a64013802600f21e4c0ff079127061d089c109ba1b224e0c3990742253436449b58742290a4c3c3ab14d525ce26884f892d70414026495f922e1d1405a87609193205447588e31285206e2b584fa8fd70ee41f847a392d61e8c3f5825111911e8e121881a814b1e8c0528cf281ab035453b49258aa6151427d4825899213342174821986620845888371164120861b9837518751f8622081f109a51f2e00d8296890312041f947bd98ce07c458c478181f21e020c5c23112e6062a206c01b008a014c2c3858d0c46180c0c4840d052d1ece19687a88f5f15ac297854b07591e960aa83d7080d19a622e856506620ea433447a389ca2492258c4b106ad19ae25683b906ad18961ef825a825b08646e3408399d6382203fc07f025a020a2c7c7bd0f2d129609f823c870310141c086250c7904662b180f507b6046207cc4a503461b9419b80f90e7e05442c7857301f21cfc1f087b307a20f5c3d7850d0a6518be2878d3e81f303e4252c1a50f6103e607c83d1094a0cdc0af858f9a7636b40cd875081f329240b28125024e03e406144d58ae60d82254c57309a912960d186e4890705dc02f847f0cce163c04041b3894608c40d94453936a114a137c2e3053d06d604981b484db154c4e9820a84b330dc61782d1185507de3d2814c837f0b5c0df41ed887610dc21e8cd28247006c091804e837f048c02a41918a3a00cc22a40d384ce034c3d1818f89be0822048c0fb023d023e0df89e70906073c132825904ce098c0f689fd03ee257c3f08a0b146a272c43f81cb1c1209b41378191031e17042e681b10366024404784a9094a19aa0f6c1bf13ce11244c3808b0c5e07240f68a39094606fc4f387e1146a272c2e5895e8c5f11244c381bf13ce099409d81430fc2282c08f895f03a2043c3e544838c5e120c71089e6890718bc5058449130e099409d814304d21f84241895e8c5f18bc0df89e70fc3270450541bf8fc228d40df8a0a8c5f27f4132826704d2098c41082171049071e00c810f00ad06fe1328267038e38740df8a2b147218bc4c347c3849622aa241c11f021e1f0a153c483054d275e40283e1124525b6155802114b629c450c89d712da043c232801908d229e66df8e0a8aeb) (q (ReplayFast.packedGroup 6 0xe1436d80b50dad0e1605880b30dd50dde37286fd015e1bc21bacd51133d0d9628882ea86c7145c1e5435d86620d721afc4bb0921002600c859d0b1600221aec329113d0cfe1d088e28633267c2ba8586829305240e14301878a0bae236830685bb0f0c33942d98a2e0be402642d38202005a165c2d312890ac6198868a85370ea4199828e807729bc01d4225837208920bcc14106023364245832682670ac40f08bd3069a31cc251803d058e07240f58b1f02661a2461c413383d62c7c01e8037069a31cc50f82df05c631146378c65053618241ba81f50cda188419f8c5d0266021404381a316da2b0404f8807058e0d34639816b045a07240f581e1163e2f4c00c808b09461a2461c82df05c631146378c65050600942bf8608826700ac0998d63033a05e2158cc6f02e6106c1588b6d02663162158cd4718722b045cf81730862314c226801b05ae1f2c2fc86030bf615dc2c68579133e117c03d832f006e0abc0168c4483ff021c0314133805604cc52a819d006d04ce0ff8bd303ea0d3463981c903d60ba458f82c70562173c3008c6f03fe2f4c0fa8435053631942088133187103461be85f71a8a034215fc0150185041608282bf168a0ddc59342bf86c60d945984105919a2d42035c503049601aa052c1651ae901a626e83ab09f500be27280db0d86029400b8069020a018a002c005005d0aae0028420853300145274285800a12c20fbc00503ed07be0028dce81a7001406941e9800a0afa0bfc005088d05360028a5082930014259413d800a379204fc005013d038600286a281bf00146e940cf800a325205cc0050d3d025e002809680cb00142ae4063800a0532010c39b0f0500161558149003a008421b83870c0617fc2fe859f0cc634040328181000a0df409e8062800b052421b8005017201cc53d834d140d02e64ef834d138d01960028149003a00841c385fd1a0210dc05c806514f6277c039c4971a0d019601080df00e60384031c0050292007401083870bf615e421b8063019e019422f843d092e128c36a40cf8292001416b8020800b0014067817e800b001452c417f800a05fc52c40e182920da421b80e10c0617fc2cf8663027905fe0a4806503d205fc52b41e9804207a453084f10172060450141e9829201942508689055504f60a4837d003a0194369896d07ee33d414289b0800b001409e838514ae00140a482cb00ca05fe7228e431cbe29844f68635131d00164b2802100e6052421b82d9003600140f782990bfe198c0c0817f1cc6106c5018173069a0784530860913d905fe0108073030227fc1cc85470aaa0d3427a414582ee171a09ec17f0732151c1fc855505ba07bc3d6815b09ea0fe4369896d0a9e04f40a283f7097a133c1f8893d149237cc2b0850111ce18f43378527048a22fc6ba81e9047907be16e839902920a442a3855506320d741758e45132207bc27d42dd85ba0e9c2c2417f87f20fdc3da83f907ee0e9c49c4149829205fc72641499ca605221a1c1a708cd05264e68a3708ca05fc51d81490cae0d7a0a4c9cd146e11940bf8a3b087205b44b08607145e0d0c51281490d76188c3248537088a113c0c68d97135d181e734817f82fe151c2aa834d09f5052e0a583170c1e181a387c4970fa90d7e69b8a0c86330bac18c8a3b133a0d747218a6886330bac1b8835f063226222c2c06507f221dc1d082dc87ff0e6c1d3879085e324241d0878e85df0e6427d42dd80ca0fe43ad820b87361d720edc4a105e1052614082831449019616e81db00ca391472f89f880cb082c0ed82ef05560064087814907fe07241a68d4713be28ec6b3806514f50bbe0ed8149069a25e2105c1db05de288a0edc2ab03ba25741fb83f907fe076c72082ab03ba285c1b684a1050e008421a8063039227240b6820b0c9217e46a38a0d0b0a2882105c4651441076e16e89e503ba26020a4c1db029228244fd81dd055505260ed82dd13c612bc0e48555029202e40ba820b0382153c0a2823e85bb0b740e882aa85bb076c16e81d513f60d3451142dd800a25720edc2ab03b6075c16e80b914450b7615581d703b6288c15581cd03ae07240ba820f13ca15540a4820b0a9e051425782dc8b030e1438785811c050d661ac8306900f010400b470f870a15f236ac3f907ee27d47208a668da71b4c1e88e5c8da71b4c38786d51c9d1c3e1e983f707be0f7440c46d58da60fdc1f08e388da70f4409e814502491b46695879b074e2472364c92907a62482363c6c707ba0f4c495464d819a1932363c92307aa247a35fc3b106ce247a35ec6bd07be269235ec80707a6201235dc4a1094628b472f89e8885737b439b82450e710896112842b12c608242a08b208d6b15cc590818e89a31344265842e898f128c21c852108ca131c33686230b92062a24dc5650935054e02f86b080630f6c0a9402f806200ba2efc5651b15048607d812083f3177c2eb81f88d6701d400b415381ea352436581528d630cdc0af8d30898b1434297443d887a386c26246af8aa6151427b46ad8166087c1ce80cd10e609c2289c5130711004e00988248a23004c28845178026145a048c013012103ee00980fa8a13004c28446ab8026292a354c0131b3d1a960098a528817004c20544c180261302034c01300d106ee00981ba8923004c24846a380263752350c013198d) (ReplayFast.packedGroup 6 0x24b21b3c3671861198e08289230cc5068618681a080df357c0374721910a222224ec49d0d0e259a181c303083a11b4563406f85c600dc03783c9005606622a3c54706560cdc39242c18e420b023d5c0cb11411d16195825a8cc724743cc866311ad14fe29f87448f4f13744dd856b0a12019239ec09f078203722cbc1e3129a165a0a2c3a713ba09c42f986430e7a1f7c3e3814510191cf62cd87a51281141e1958507074e1eac39e8d8f0f4d141e45d8507126114761d5851c8eff1dfc19589ee8eff23841d3877e929b26cc35349458756289a49ec31305b20fc2468c1e311a122f612888bc9247235c491824f10d121c605a80b30e750a2e14588570fa20944438472186561c822fbc9d7136e17da145c28b11be094c3f8428b849a0a2a49cc8990f32235c36880cb14851dae694893c85b71d0c4ee83d705b60e8449c433f91421dac453833f111524de3ea88c88e7f1f7c40787f505b61cfa471cbc9036a30c20d0c1a1122a1c6419789208d471a8c18646c3827e1b0a07bc8cb0b9e069c3fe889701ee238c53789bb11fd247e28b83ce8f67247c19b87b28d17137c345490f89d61a2c11647b58fc602740f942d593ae0b521c2c385121d0aa626f820d044e0aa2397c5570a9213d22a3c72f065a24da293c4651a6d0e3e34d839305c20e5a04ec09d0f690e361c7838d05c90dee2ab854909f50416293810506f6151a494c9291289243e48780f892930e944d0490f9096243c43d42dd85ba0a124a2c7590446215a439c4670609068638c892111ae24542b381a08ecb088410e82130ec919c62b584f688c319c42308872925705cc22084f89253088410e877c8da715bc369446788d6119a42fc3f106251e4e19888f68f1b1e4c3c683290f5103de3c588fd10be1ff42b280f69233102c537446d88d611b421e43b987720d4a1bac46506e91c76693871d065a246244bc9f3112d1b16362833706561bea486c1631ae90b266468b2d05922cd2484c0eb02b6254a47ac8f511fa0cac2e7486191ee235c4d089208f1f2434467890910c21e3c1278662923f1ba419586e291e7168c24648e7843a08843c04721866e1c8246cc6e1066e1e7a437c86f066e1be2230c67108c20de46684771989e2b440878b388903088c10b8770879b145c1e6804d0901224656d810f168d03466278ad119022ce465e80d117c506ee26f81ba911b149408a8a3090eb197417486a8874b0ea41d2476d8042088c10b839b0ed91efe33b87ed0c7618c43c388750f1235243c247879122352444647458e8a1efc3c344219376115c210454b892e1e8a1b2c43d061629bc1b245418a96150427a4009821e0022068c10f01a112c625883128f071e0c445821b0f01234619587f2919b1c6419b8920917f10ac3c4489f874e17fa444c7e7102e09143fa480f90220e8439f46f3901e0cb4379488788160c9a1a4c01b069121ce64f837b192d167e40488dd11c624b229fc6910b3e23ca024c53f19da0122361c137023d01ce21980728c9b0e8432644c783a6131a068c01d01a11a060aa86808d6b08a435a41bf886e06fa272c4e50d852176288870a905b20b40bb88888d132dc45bb868915c90406080823e905724541968718904b12c41fa84bb0b0a10ba40ccc55185e0df458a460d8c1a0c32403c2d105ae2c8a3c8cc030f211fe632d868a8c9f1e64402864f1245151e1b3854719211d2e47682530fe912e625c87230cfd165e2cb84030c7e18ec2d186151bd61d2c6da877e8f6b028403147ad9c5236fc68447918efa085c3b443a5874a1e623c1c223042e1daa3a3c57109ed1b964ba87468ce719cc3c443ef8a6a13141f742a78dca165c15346398daa18e23adc82b02ee221a3a3c8ab0fe2092c46f46e592ea0a9a293cc9b0a4e322c08242a7911220b446c88cb054e2352142c09f05091b564eb860787ba0f7c405439f8c0e0e7c1d4879a8c0f181c3c546d38a1a019235fc223051d08de2e28a4c82ff08dc0bf41bf803606fa017c267005d1216242848709a21aba35dce330d5b133421446a3893a1a1c23c412582b21ab207dc0fb02491a7e09f804d0d3907de07d81f6829308fc080814904750fe635e83f90a4e0b52345c2670d3a005c03180a1041919ce10d889085b7032c34842d591ae1b440f142cf812e030206ec0cf01b90b2e16582cf14d631dc1688c92859f0b5416782da8cdb10dc70882928cc703343484635986e31c45e886351639004e009852e8c430f4c40c460f8a8638c20cac0670329183618383bf062518266538c85059a32fa303c3a111f10c5e18b8cfd0c1a0ce2300c3ef098a0fd22ffc42b0e8d17de12d88d68b9f0a3c46545c7990e31f4592431f863e1cc405a87488b3f25c407685a30c7e1a043fc4585861a0c4c2bfc2f707e108f60808063013a08f22aec91712be1ec2240c481002d155626f82271331153e2b5814c8a8f0de40824527820a0df464d402180421e041d088e68a230cb446a4021874e0082285c36b06fa2b62277c09f1ab112ce5408a8906d22a12258c3f50fd60c3208bc4150f02045c3fa446788da0192223c4e909de019221ec4eb09e60192210c50b07ed096612c89db18a20b3461e441187ee152c4cc43f9985a30d458886bf18610fde26783c58ad614ba1e1c56b0a650e1e2a5854109ed0e1620b887a81bb0374031437786ee))))) (q (q (q (ReplayFast.packedGroup 6 0x34397800d04ce08b42a883f7027611240a1811f041e00541cc81cf04ca099c134882d0dca18e200ac61d001a156c133826910aa37dc185822d02e207842a883f7027611240a1811f0aae0d3400a8035142a20941894015801a099c134855b10aa0e6411681e1039215441fb8449007a0b1c171806e801b003401e802d006200a45138049010e033c1748a0f0cba06740d3834d041e0f2401d80151c6e03fc154822d02e20ef4010839f054d008607f82a108c10056024800d007a00b4018834d079200ec0148a27010e033c507865d034e083c00a829f05960e7c47a4015869a285410782cb0626183418683d1083a0d64697828d0b3d00360248087006202141a68035002a1504006834b0a2e0b6400b809f07960c241e7400d809200542558031069a06746a3822703c2021c01a84431a5e02441de820f069625c404283c9064e241c2a0823b034e0fc418782e7004213741ca88a90b0a13d4064849f0082157c017800d0e8602fc06889dc817f1a441fe8144801b31046358b69173631b45e78b1b157a31a4141844b004a10e40b5846501160064006402f8e42034405f802f0efe1892010c3f100420374068873f05b60cfa06ecc61189e31ac3878c6880431c8406880bf005e0082068c3df07ba1882017c9710cee09e42f985e90f4602fc283825a802b012401a808700620674042834d041e034426f822702e6295420d82e5075a00bc34582c5002a040c17a82fd0186024406e40d1809200d40438031010a069c1a6820f045a07840f5809101ee15041de823b01a2145c0318107079a0fd41e5838d0e79041e11681eb0092021407b808700620d3401a820f034e07841de85410476034428b806301220724163831305b212c41e8869b051a01bc49b8721004218d4099849704e5034604882c710be0fcc35e80dd01a20acc2fb8821113e1b9207bc03105c9037616a81e9051902fe3d180bf116e078c3f681311bbe1fca05fc8b7034100c615684eb09e618741cc8049033a021c042834d041e037411684b914aa03dc32e8a0f007a1a743fc80cf055205fc71b813d11663904018878f04b206a43a588588063283c05f8031020e096462f84bf0f2a234c0928910820f041c22d81dd115a201c16441079002234c12987ee8063283c05f81a70062116c2e382c905ae0b443a28b2281ef03740b9841f0092067452a8085010e08b4279861d09720e641a6820f006a243c27780150186024407b83ef0c6e198a081c0150d3e25ac15440f78092021c01a80dd010a067452a890f002a030c0488173083e08b4279861d097213bc1cc81a7041e24f4186831305b222cc2a782e707a213fc28780f702061a9c0f181168207069c1a6820f1032078c20a8b1d162e2c7c24b88ee81ef25c4429856503c6101420a863b121218c439c85db0f090376275861d073201240ce8087010a069c1a6820f044e07ac0b889070842037401e80cf0206041c30e8399069a083c2368179078e03da083c323112e173c304825908b6148444d891b125a237c68988388207012404380dd007a033c0788a0f0cba0674113890709d618740b8842103d607841cc81a7069a083c186831305ce11b41b283d1077e18342a6840b047612ec085833b021a040c21e81e311d60cc43df4103833a041c40c83b90206116c1be88ac820f067448381a7020e078c14581870b76169c2f483b30f0e14143c2428b85ae0b4422e833d16dd041e0ce810391761d6c469877b0306056c33e8b0681bb01240ce8227120e13ac30e8171084207ac0f081c90732021c042834d041e0b1c01a83ab012201bc31b82d5020a027c1a98017020e0372037c087012225c40ce8085034e0d34107893d061a0c4c00b82e707a21f3c3f583f102060bcc064806f05161c842cb428b903206860f186771b4622fa037c34d041e22dc31a853f092e04ca024c03f069a0124171806f1c6606aa024c037005a0124172803e809300dc0138029005a358c6af803f0dbe0d3410784f309d60eac024822d02e6030c154865b083a38dc1aa8303060a0c8c0d08d4316f236641f6828b07f1068610781ab0342066408288b307d90c0e18686a3060e01dc0d54049807e0eac27584f3073200dc013802d058e358c6af86df069a083c0e481e1044e07ac0b8835f0092350c0cf8b790852373424e849f09760d4c49c830310ba20b4344430383c60f446c8860680930b1c10781ab031a01dc0cc83030a9a12440d0823b0a5e12ec38e8353198620641d786e5021a0ee4024801b052e180c2c68e0b00ae011c5d54049959a012454b43b9964a2b145d18c8517ae0064709435f9abe1b7c186831307720d7c0d584c110a90d7e03b819905d60d7a42ace2b035518961d385ff085618943c443bd899e15041fb42eb86260c341de82ea906322e446f824310151c863908889129623b2400c24f049a20023a2c45d12bd00c6018878e8b3f242c46787451201161626e894688c3161430642a7912e0a9a07bc29f007e069c2cf886101ee1174230443d83c6233a0bfc4f302fe10f23e7c90d1c6e0fc219ec88f02ee20c2018c86510ce215443187cf067a00c225cc4df01b637bc03184b905ba274c10648bb83c60f4c1ee89128b8f22b41be85c6910b31944428c62913f1e8c3bf832b0e4222f444f48b791a21e8a442c49718991c9645b88dd048a) (ReplayFast.packedGroup 6 0x10c107809712e618141878925010a12ac1938035010e03ec27c84cb077a353c0ce801713860be417d83570d5610bc15c84fb053e05d405ec1a7017a04440688c61199633342a58cb4817b069c05f87d502fe31ac627849718d1025e107892b0087021c01a820f010a0b8c021802f09be034c00b8097022a0d046fe8670812f0c4c4944043841e10441d582e305c20e6401a8087010a0b1c0218091012e132c0f987b5037a0d5400b87830682041204bc20f082205c4443806b07ea1e441e08267037625ec08984ef055220146278195162901ae107831306820fc400b81bb1c6e1ed403784bd027601ac29881868087083c04380850086030404b8d390fc5010e69c80bd002e0104043810d041e07240ce808500f60e1c3f189c303ee07d426f80990656035c62b8445076606d40f6805103662b640f5818f00862a6a0d9c13d15321744547413d852617240d98aa5154204f455142938bf2195c14983690a4e2b5a0dac1b50b0e195c02a8ac91596149c54941b58b920d4c1ff81eb036a32421ffc5c903662f645ee813d17b50ece1d98c3b18620e3461c8bc9172a238c14384a108ca05bc2db43b383da0ecc0918ab90ba22a7a154c2a907fe20c4209c4cf081b15ac1f742a9855210343f282410fa11036121824d109910262d1850487ff0ffc4bb87f087ff09443e143fd873e2a545d58baf175a125c219807b17120ff41ff84ab17522e5c22582d108be1954329858b1a02015423a810f0a422bc40f88bb087ff2eac5d78b89175a125c0d3830d0f3e088c0b388dc87fb351c0d1830d125107ae5538bd503d601ec1ff8be91a8e05cc5f58bdf0862006c1fe840883d70ffc5f481eb178e06046a38b5b17be2954015818d007a2e04163840c8813102414b4089811203121ffc3ff17d62a9c209807b17d22f9c04289f7010e025c5c080730cbe162c060810d00a9104e5f481eb178e358c0c08b5a881317f402b8b8087ff07cc0f5cbeb17d210cc0f58bdf17022a9c232801b03b62f9a1fec2c7059a00e45f040a5814a00320f5cbe917aa351c0f58aff154e2e0400c810f1c161634330807317cd07fe04281fe80af01142df85891a02381c02b824b118d095e70482310b82179412b42bf803a006c544418f95ba269c5dd417d82fa10446fe417d87f219c2023c0470c3236fc6d84115857e35a2008c0110822279c01740118ad6137c27b8011020714ac69c8126802315ac26f84f7099213346908267082214cc03283eb0922102c17f81151b86040c0c78cf7002205f2081c203020504561338b09027e04dc0a381148123058c01a809084df09bc1fe83930ca10ff669c826f94ba09bc3d743f98a8628aa021c46500850fce7058dbf118d076e24b82d7020d04f614381da804304f401043ed827e059413181a301bd0ac61d482b0879f03d46b643cd834e00fa1e5c22304f10f261d58191845206421d2c3a511ed0f1e114800c8783069c2c7822312d10ee60d18790840b1e4410289288767014456143af80a22ad21cfc1a300190e561108dea83ab1edc3dd85130edd06de0ea81b687270fac09340a78282029a1c8c0cb1129008e011890282230444543889082232c6455d811118c10a2e2b5897d05160f121bcc33110110ca61948934804300841064367821e2b221a0c3f105b20fd210ec4f91036134a109c341043a084c445419586f20d9a0bfc0d107ae0f7c41f893f126205fc23f8194871318ac1c4438d871a327c21c8c9c871b10cc21a8ca083bb2cbc0ee8ca0814f051c053807086cb1584204435f974e01145644359989e32f465d8be3098e2ed214cc01105310d4e5d281b516fd01360268a26853f150c14f433f99b60e4a169c2391bf60b4a028c0510f950cf61708076856b0ad444342278fee091c45840bf817e0e9c39041bb844e06ea03ac0751ba10ae627182b88603098c36942b780960c02009c56b00250a3614688d681a3034471d4299856e0bc2104c883066e1c12026c13f028e01320e0c6f3066e0a64379411382261dc2081c103041102860e181c101423552195c42509c2035a028c01b00a10c16172802d006d04060e1810103810ae615c83908607159c13c85b50bde04c4479428992fe1c2a089c11305110bd6428841310b50bc6038832685b7193c434411583de047a089c113022a2a0a162c2c5162a31540ea8bca8237046c53142d5903a090441342c990b222bc12387f4858b0b1457b81dd17cd0b160e881d316790ab671b8dfb060901c603886b28553215c3f8824711550a9e2318cd511f90a7e2a2845685330cac377411d82ae120a08dc11d0236018a026c04d0d350a361e988da847738dc4c2823b047212d4391428b8a1e0a6211fc23f130909ce6d68a32847f38dc33f40a381460f0211acd71001900260878008820f041c23941e9939e32345a183691659078656f818115f505160a281f2835312cc28589d1159506865d186451771061e39c821b0fb905fe3fa88e907b623b20a2c35508a504ee3b18223043621fa099c4851c5504960af8b06822f341c083cd03052d040e0a3869e81ef0c3470f860d047d03761ff82f0817f10ac2ff878904861de2037c4810ce5012611a8680807710dc21d8c2480631a94346402f8eca00bc3ab82170ea900be111821b108d008604e81c4802b102c19040098012179c12a400d869a)) (q (ReplayFast.packedGroup 6 0x13c03d8036817700940498b2f011630e45d38231001204341a6800d194209ac2518116804b024c61c834d03b9002600480dd18722e9c0498b2f02da023c1a6800d03ba068c13d80371abe1b7c06f8ac906be009400f810b003202ec1dd808c801330e40498b2f045e0d3400681dd029209ac0048ac8829308ec019409381ba031c0a480dd02e6249c5d38c39021a059c5ee8231094638046478093022e09ac006416781ba05cc20f808f0132337c07e820102cd052606e8173124e107c61c808f03a62f7404c8cdf0402052407e816783fe003413d80de8293037430940bb993230e4650853503ba148c3ec408d991e00cc143808d0175035606a84c2828714840a14145887617520a1c2310bc606da09ec0cd0f5504ee0cc81aa823f059408f4135910e1832091c10705c9045e4ad825481472b140878c2e80a710cc029403b894600ea048c1790122042c05183bf020a23344eb8358820f00b446280fb800200da06ec22b0019035e2918b4e81ab188c2e484a30315034e067803c8187035467981c2812f050c04b40c187b20f3a008c20f002102fe0af84a4817b10ec083409d84ca052204bc13505b9024667782ac81070f9c2de4081925215543c840238002008c11a808105d21152040c001034e068c360878d0102088c686835d081217ba040c0810002069c0d186c10f1a088c0ac865d004634342f785a301060e4407640838d360e64513408180022312011c0230002068c0d3878d04461b02011c001034e068c360878d02b2008c0418a411b29008e040802281071e3406e83a301030cc4194406b8102165424d40639a9e2494237404d809a341a029c497009a1842021c1a5001901065a98b550082125c59e404196a62d542198af500860b1c0208b3105be2cf40298b3680872d4c5aa843300c601040214063807a00b459b8b53059a010a029c073009b112c34a4043942a2cc2020caf5057e045a01acd830e1900ce6478ca106da2cba012c367165d00061cf8000803b098c043808503dd000e4148177110500060208033008601ec00082e30956000c5598bc516c6303c012828317f62e4c00e8b0d1a7213e200ec0450032022c08785751355000e00084ab008200cc0218035058e000c5df8bc316b2125c21980971a0e2df2001c01d00f6000c0d182d3009a014c5c38bef010601ca029c07b00a6018a026cb9117f211941188e0906ea188c00c8657161634e40264053834e01ec24b8433062e014c1fe8b83111a025c5c7847506121464392406396c22d5c022806280a7125c21980bc8007351c0e48bf3171608c423283750032000c58284a31a72306200ecaad156210cc24b8a8b012e341c548400180860b1c0008ab1155a2acc5548437092e014c69c8a7d1522007408b4053808600cc0008041153a2ab45548ab11566125c5458281089a05bc21b8ab509462a4401dc4651a1e341a000c043008200cc163807b000200ec5ff8c07177a2e1460280730cae188c7048bec800300040228b8b17222d5c5c28b93086e113414b84971c2101060198043010e021401a807b058e014c17084ab00d6010400b809d12ae01144e2406b80d6024401d8ab1155a125c559409197fe301c24b8c0480d7116404880bf16be30546098bff00d6306205fc03b180e2e146028b5d071a02f60398097889a1a5201dc03b1bb102465588a8b155e2aa455a806b889a0dc433640538066010c043808500f60b1c04b805317222d846068c2517f205b4141844f08ca1164613804d0a4210e432b8cff0aee12842be8c1b07060d52029c043058e01ec04280870066025c0298aab15222acc2258433092e1a54683405380860b1c03d8085010e00cc04b8053138a2e4c5c38b83013a125c18b888d17122e3c03580bf15d901ae0218b83034e01ec054810f012206fc40483091709014e02182c700f602140438033012e011405e8c0f140a2d8c1418025013a01ac02983190b0e15dc2be8383017e2c340468355183902fe0f280c280d7006c00c8c0700d62c3205ec045058e10cc24b80730cae197c32c86230b1615e47038053045e006404c8ae1089a117a04bcc1716be302c5008aad182a2e2c219816b089a0a0c012804508ca025c02983190b0e15dc324857d093e0d1c1c184ef1821025e00d801917fe2c14035c1e51a8d018e24b807308ca195c32f81830c46187c2dc8189046e0ce2026cd3708d2309a019c033084a06746cb4033806a021c042819d120e034c00b8041006614746cb841b056a11140fa8167009a37dc0ba8043034e2954208897b09de01ac27c806305c602641018145012219d4390834102fe2fda035c1750086021401a8d3901220d0403582e306960b6405e406b86261b541548bf680c7010c043808500f60b1c27c81f305c60b3c08683b3036a07b409183af027a2a42026c19d03922952021c1a3041e010c27c804d1a720242026c0bf041e010c27c809709960ef41bd8d4f010e00d404283f107ea018c2558309123e01342774063841e0dec1de83f10a2e018c1fa83410d3606ec3c1876d077a083c1bd82cf00d502fe0218097041e0dec27c8087033a00d404280fb059e02fc172831300661e440f38206817f010c1078097124a02142558327010e00d407d83bd06f6353c0ce80bf013e034c06a83630f0608f405e876d022203440c08cca817f) (q (ReplayFast.packedGroup 6 0x26140328423041901d634786d080ab068c02a406f89be1aa202ac20f0002015426f887480ab000403d810d00ea1d9c22e833115a6004402a806f18a2161c3118cbf176e38242908be508b2330203ac1a7137e069c11182170edd004e3a8801300ea004c3a8809111ce086c40e8555104502462b98013041e0d8442187510f8e239c10d881d10460894413842d035a1ad203ac223105d004e0618075007e004c41780750dee1d440ab80d307320eac41e8091080618fc2d18d94812320dc07880910f8d034e07287c701a6004c41780750dee1d440ab8105080e18fc2d18117045608a440e8823015e03ba08bc751002620bc2b98c13074201a441e410581ca1f1c009882f01e30f441f083d71086178441f40e5906e004c41780e501232844041809081cb01d437b875102ae034c20386410b2218fc2d18013105e12a441180cb0d2e20f40728683015203c2069c5650ac22104069884281e320ec36186848027004c082883c8027004c40e875100ea1bdc14d883301e213741d581171b0604a441d86850566051c0978471108504be1ea8837132a20fa094c56900ea1bdc3a880610b69045e03a86f7066e0cb4420883b01f3122434640c380ea1bdc19b832d108229b441d40138ea201d437b829b106603c400988270186041441e84dd01f2210c2b58509078a019429986a513260f4441a825a81f31d4403a86f7053620cc082883d075613740ab80f104e217cc30d85ef0b46140c41b80f90c1624bc42084bd06a103e603a86f70ea20f441ea883f01f2032425380a9091904163a880cd136903e624980750dee0eac1a78a270d0a0a74152883b06220b9c18d40c38392030c3a8401383921d44078801301871f1c063801c802701d43a886f7053620cc0e4815701e209c42f9861b0c8617bc2e985a30026210c41b80c3097a03e41e8860b024a21041cc8e3281f31d4403a86f7024e336c0548427107a261c1d58a270d0a210415283e31075030e38a883f15d60f9c0d681270152077a009c0fd0a2a15a42b58d5d0a1e05f41e28d211b6e12bc4c2801309e2060c1e880c3090e182c07c40f180ea1bdc3a881571a1a17cc32180f1103a0b54126824f0f8e210c07e856b1aba143c0be8515078a34846db84af130a004c278818307a215a406184871a7603e63ea840481e303c442085671a1a17c433285f30c8601d437b875102ae0cdc69d83d111ca210c1228df30a4a209c41f88370932363441d40f18ea201d437b856914da20ec030832d0b69034e26c86ba8123210c1ea883e80eb069c03a819d0ea2210411189a30be6190c00082b1106501f60a4880480eb068c0ce882e806703cc1194021825208cc0798812803b02bc026400d827e037a001c0dd001a068c00e800d04fa09ec1078399007e357c36f82e105c605bc3438003024e0c4c01084f105b6041401b823f019e024403a40219b8226a41908301032900260bc811e8007003413d80df001a09ec01f82e102de0f44171827d0d0e01dc16386df1abe0074107839901e204fc0a08323064e0b9c1df8553030e0654069810d072635d427881170216107c0e2812f00420e3c00180f9027a0e141ca80090b4214e42b08631076e2502004c15b12a60e52001c20f03d206a4571844d036a002433c800308be097432a858b00aa055c07685a10b46160c31f807d080500260f4800901660b14026849702d62bf2004c033092e002419b81be806720640d0804500a200cc5928bd70286321a0dac1b50aca06dc20082c50c7e1d543af83890eb906de19b84970dba06fc5ee41b583aa000a069c16f007e0b840a08323064e0efc2a684f1078a0fc2047c08f01a506ce04783fa832f023c0ff4021811e008208dc08f023506560478872831f023c3d3418b811e119a0c4c08f0509060e0478446800b023c00240df811e037a0bfc08f0555027e047809e81c3023c07040cf811e033a05cc08f01710196047806482df023c006827b01be007401f82e30dbe00340b7818302fd05be01f82e30dbe05bc0c1c60d083a042a0b7c00d04f609f401f82e3030605ba0c3c19713a5060e04783d107320f1c27883ab0c02389c1458d7501fe0b14435886910da2134289884882df0e64093831302fe044c3768803068a05bc2b0880a803b003406e801d000d05fe0d2871c823324fc4a188eb02322052068c0d107ae0f7c1f0894082e3091c026416f9a4613c429a40a1814235aa096c159025905ae0e881d30081059e1a18896829304340a4879910e21d620a4c0af016221a208bc431021703740b9404d963a2c7c2198117058e042c58882df162a2c4c24b804d15dd045e0858a151621042e58f8b15163a29fc04985fd1a0217ec2bc849705ae10ec52f40bb82ca08b2047c0bb142a023a05dc55b0a9209a413180011c29024e21b8692811f024c0478d391c3a0d3405d89d912de286c53a899713e2006c4de40bb886e042c00d80bb022e287c23281db1425045e0e781170302278208bc117140a26f44c141178302073a085c1cf0302255a05dc1cf03022712049c0930fc502de0868050814b1484037409384c60032046c08b016d01c619381c0809f00ac07d82e8804b03746a3401f80e20c8a004c093001202945648ba7187203740498009004a02ec5ee867f069a32846478b2f021a05b402280190c5a02342cc801f0b12) (ReplayFast.packedGroup 6 0xadc1df802b161211e40bf841108b6029412c4051873e1c5c028804f00de0ee2028c2c70cb90116537848b091e1abc2688dfc804b334c012804f16f608d40c08c28804b011465082e300490116000805115ba02545dd804503da0b1c05b8d7e812b037404a8c2880a3010404b82e3194207b41638bbb18e62b740228050812f01041638ccf004a025c6504025804a13e204bcadd177631cc02282951bae071a04ac04f16f60604669409385da1bc2040c5b30d96363a03ac337058604c4358406d818214ec0364031844600c2014c247005101b61ce80d8801b04dc00640538282025a018c159060500ae016802b00de00bc38b400580a600c40b3807501fe01b4537832505fa058c00283d10366020404a80ee80db0f44018805300ea03fc2a6806d0a3502060b180e080db058c0b3806d013e020203ac053034e030c2ac83df0f25014e0b382a709121a6402940558ada14b2029c053066623fc1ee88f680a71c7c1ee87188063014c0d3803106621b22029c03106661c6c1e98718806323ec1e988f6802300440188de901261df43d080c304a201d43cf8d9d0dc2026c6c1403180221e84069803101261df4053805504b500c6049877d00221e8403a879f0dc22364029860b04b6093c3ac80310f21014e0088052818b033c07d40a780ea1e7c04dc33100021e2a049c1a300221e8403a86e10f3e066c3a68de30f31020632e80e0806300443d0824504a21dd406180fd037208e2008c0110f1600c43be80750f3e05f41078948806301d43cf803108ba00443c540318062083c03a879f0452068c3b486e103361d3402f81848063279c06180750f3e1e644dc80930dc100460188dc300221dd2018c0750186020420684cf0eb21e641ef81a30efa09346b98d830da200c42c740818102030c37080750f3e133c3ac8799018e0524026824d0efa024e0cd8de10e99020600887751b861032008c093008e00442b58799010229243be83e90f3a0f4c0f1818f0da1020604980810eb21e6404980470ad6026c0d1877d048235941e983e90f39026e023856b07322994368409380ea1e7c2b280c301e6103426784c9099a1d640a48799048e19a41ef85a90b5a18f446c858f11e2246415986d081031b842b580751a42011c46c879d078a057c284879907161e6a03ac1a50126083c1e681a70dc21df40ae879900ea02043d083dd0c2e359431d82450b8a1dd40cf82050e9a29b40ba80c481030204049c77d0ad2069c3708d0d0be6190c04985ab0f2e122434c877d0126014c0f1409387321df468685f30c861b441e6877d0ad2069c370815d0126014c203832d01f21e5a049c4dd130e15c428484d9099a1a84032405381a61e8201bc127006d005e26e83ab128e00b400b403b94de008a01bc113018500a60798da6802b008c23b400b888600540058025142a0b7c17182c700522afc01d8bd1009e31bc6288c4316d6052c62482a3006d00ee0f28172806f31a45b58c43007600dc62d403b86b6160201bc09b09f100a6012802917f606040278b6c8053285416f8025006e00a424b8bf30302013c5b34037889611340278b64805310cc0058a15058e34e422f86531a023424683847517422e5c28f82a31735005600580a9142a0b7c1718c3f18c622146328283089610cc22181730f7a07945cc8bcd02da00ea005c443142a0b7c1718015189a30fc6318c65157600a4151800b188d00a60268abb0032318c6328433110a04440498b98802b0d2c0268025142a0b7c17180011a8e0054093830f09f224940998411009e00dc6af80b900520a64268894505ee38340688120802b00946a38133004a2854000801518a22fcc0c08d6316cd00562218a1505be0a8c01280a71a8e07cc00a804d00020b1c02980e30f65014e5fd8bf917de014c5f840a7888605cc0128a1505c6079c27c4015802a0c8c25684af014d0486627800103820dbc160411b838202c43d940b9924a0c2a048c09101f5026e04d84ad017103ee07d803c822f21ec20b86fd023a212a08ac0c7082a01ca087c0bf146501460878050820b13f46098c2118462abc0b98b8d17ea10cc24b80451a0e195c32f86230b1638240e38a768207245c063804c81e30cdc49640ef82c6048206bc04d0a42035a035c15f00d5024e53c8d0680e72c140498b01161a2c2c24b843309562bb4581807308960b4434a4093961a024c24b8b0a812729f4585801b086e0b5c04985fb0af22c3420780bc81cb12f41cc84f881b705dc333853d03f90366066890481a70f743cc40c5949a1e5a061c0d3018a202406c83370185036639d815b08a2034c06288090ff6068c0cd86ed1b5a1f12069c0c51012034c19b83790ffa000437640d38fe2114435f873a818b06940628a6d100503160d386ed00c20cb43f885690b6a1cea061c1a30dd9002e00586108177357c01f83ab1c1902e60f887e1008e0312048c0270052046a03cc3a70415011e6e1817d1a7209bc03c84f10ad6348426484cd0a32043409383930a56060c35286a105fe0e7c38e8cb9159e32bc0238c7e80f3040c2b580790a660fac368407989e213a42b58d21099213342678091045a01e435288a901b209bc0d1830480f313c4264856b1a4213a445484cf099a024405d822d00ca02e429582bb057a068c0cd811500f2062419f40919152036c2728cf30922)))) (q (q (ReplayFast.packedGroup 6 0x2b1400c8ba3185e32140e88e090462050c04582570b86170464385cb0a3216742e685e50882127c269808d0362095406e821917fd007669c8c87190a2e8c2328c2f158a00745ff80dd007a2f5c04c822f1c0e188c32b8d36807b14840e982310946095c2e5810d011100766428c2f1a72321c2908cc31746119400e803d17ae128c06a403d9a72083c0f28099070e3664309401d83b2075c6438d391649005e221810b002e211427c40179bfa133c22182a100021b7c6af810b087e07c4022804f129e0d2c49284cb1c5602e400b8199085e04ec03182f71492001c15180d1003a04440388cb4803b00743ea403394c603ea018c0310f9a1ccc10c87c8806300c439c82110e6900c610f82150fb9003e00780fa803b0e6c1d386e70f72378c3a94007803a08ac018826b0f0215cc0158007010213740ad82ef00be0cdc68c8a32800f0074018826b0f02001c0ad802b0336004c0198337101e09ca019c22b066e36b42cd8a3308221daa00ec03104d61e04003802b003a00cc3e98811101e0334519863f0b460e52019c00704d61e040ad8031003a00ac0638033015e21dc1d08a33066e01f2019c02b066e159413587810066083c114864d11420474040403384d61e0403980330742239c43b4033866e09ac3c08a330c7e19042d1859104ee04c4073401d806209ac3c0800702b600ac00e8081066e15cc019863300d21ffa019c22909061f7a00ec007018e00c4135878102b600ac00e819b002600f40578033009a08a4123805f066e120c358888107a218ba01ec19b002600c401583370aca09ac3c0815b022e36b402c8190806709ac3c080af11ce01ca00ec007006209ac3c0815b0056020419b801d1b5a166a00ec0c704d61e04024887d11ce120c00e80728063001c018872d0066031c1bb803d009900ce018872d0056159400386f104d61e040cd801308fe014439383a10d0218fc31d85d700661c24112870704362272019c5dd0496140c325803309ae06b435a870680a300ac13587810336004c31987130ae608ac03440318062143c1fb8031000e1bf4473804b045234440504031800e00c4115841080631c2437880c706ee05c437e400784d61e042b9802b149200c437e8565033612a400988e70e0e11fc3198713000e01440238e23078a0eac38484ff03f61c9a003c03104d61e040b2819b002612a4383817714921bf4473872d000a020c394806b0e12001c6ba406b835e07e4124403184d61e04015803f0336004c02f84d5041e12a419b856502ae04746d686970d6222841e880310b7a229c6f988a28093205c057887c807b1bc412986fc803b08a43ef88a7003a212a015c0970ae6027c024887b00561cac01e881502a21ec4473806b045202544528943098a032c286818302561a942d285910135027e01e8815127e03d404b804910f600ac39581510f621574473806b04522294065825f0b5e017c0404095809221ec01e881504a6040c3d840818336004a024c08111d608ac0248411128501263d8802b0e56027c199890b0582158404088eb045615cc0e4803d102a1b34367819b1a46004c09b826100be1a1449d87d5019a012404a85b11186042449f409f810223ac015872b007a20540a8807d0b3500f601e87b0812f0204475403d800a00ac3958157007a02044758a111286020c49f8df300fb19042c8819b19c2004a01ec02b007a01f4475403d80561cac01e8333121500f60cd8013012e250c01582c1000a020c49f87b1007a1f541f68684807b00ac395803d0c76171431f85d700561cac25484d5114a083c06580da812f2844002409594b60014179893e810301f4015c02b000901ae063855d00e500ae0d187b111d6056404a893f0056250c2b4809f1422205420c86470bea0f2a015c09f012a24fc28088eb0ac614643d8815900f6025c13c85ef0be617b42d185e90cde029440a811904a20f6c040806b005603a2052c8eb0f6203ac054812707a2078a04ac8eb012a1764052809f11910296052887b07ca2392052c09f0bb2205447587b10ad2287204fc7b107520004485407d8f621cac111815d04d601f468685f30b26026c04f8a4304461cac03e815d1a1a17cc2c9809b04d6033449d8a3d0355027e0d58a3d0fa9026e395893305821a0a04bc8eb012b088c3d8407d8536242a035c081076a0ec4294401d84a60072028c0470f5d012e063837700e500c62848047147d0016018804b11ae004411183a5051e00140f1404b83461c640cd801300be00c447b81a512420cd422e847f00d500c6008805111ce056c018804b0e3206940cd8921119a004c2b284830d2e22641e4891c8097068c018c00100a2239c46b8d0d0be6164c008815b03921c6404b83d10096025449088cd02c200c436880a9013601f204ac01102b6014447388d71a1a17cc2c9809480a321a404f81a3034a066c38c892100a2004c02f86b114921b5204fc8690022235c0ac82231a1a17cc2c980010e32012c04b83d111ca1b545368921119a058401886d10152026e2538684812f004446b8159044634342f985930096190c2b4840714da233204aca6d00950146524841280971c6448a882b0d0501160a0813901bd00f61ea8124805702b433d87ac802b0b1c01f805106260c3416381a7073e011400a86090e2e021c165804f011e00f40d1813f0096) (ReplayFast.packedGroup 6 0xa43fd80b70c7e1904098805d00b6168c2c880e700fe006401c80230d6e1ae400280ab058615ea014c0490021008e2888a6d0149008600983c5070e0fe400183ac8027133c6fe400b8992133401080130016133c02380c7009a257c011803d05220dcc03180a91899008e063804d066e0232009c0230026133c02380c7001602cc2668221021601ca009c0230052132426680130d421244205847b07a2002c2678047097a1464015808d0076016403d8087048e019c0508155080615944cd863b0702171430a8193028a0c72015c0290992133400986a10922102c1e88047014200ac398815f006100ae01484c9099a004c3508491081600ac3a7810f0f5100ae0a884c9099a004c350840b014200a41e880611a32100a011c4c9099a004c35084910016133c023802b0992133400986a10922133c02380230fae1f042678047007e0f440a940238052133c26484cd00261a84248840b08f6154c1e8800b097a02c40a7802f00be01ac03e826100ce026420185650c7e18ec25b862b0c4e18c4152837f0676014c1f280230b6201b40648397010500be0a780290992133400986a10922102c1e884cf013200bc40f80319b5a100a017c00b07a201d2015c73301021d846f0874880530e6426784c9002613342a9834d0439004e295800b099e011c2b58065030605fc26e80c7002604140398079016a0e6c1d387408027133c0238013018e15ac295806509ba136c0bf814d099200a40eb81cb0202066c0bd81e08053133c02380c7034a0f44005819b02f601e4014808d063e054c4af40299692060457440138a5615ac267809d002614ac2b5806509ba05fc0c1800b099e011c17a839b005e0412009c52b0ad6019426e817f0306053400584cf008e004c120824d013a1fa43ed8211020a0e7405c40138a5615ac03284dd02fe060c0a6800b0992133c023809d0202089c0638115082a072c0188af9048e0e743b9400b899e011c2b5800700160214009802b00520274164402b806a0f44005856b0026133c0038183029a011c10981150096182c34c802a806b002c1e14029813a00a2009c00b0ad602b400384c9099a1244350802b0026102c023806f00e225c404780351b5a177a038c06f000e132426686a10056011c038860b0fe901be26484cd0d4200ac24880130816001c023806f00e21fd4406815d065e36e2037c0070992133424886a10056004c2058085049a01bc470832f0175021600580070992133426780470ad61f4c42c80af0486213c04e853307a2021204ec14d01390216042840b09221a8404c8013005602ee05f85de815f001c2678859010a002c2b580930056182c056c3d10a65024e26486ac80431a8434c400b800e133c0058859008e1f4c287884f0486143443c80850a9a0f5c3058e2b0055002e00585dd0bd6143c00384cf008e350c4b880ad005600a46c4400b8016001e0d280068017143428784ff099e011c06380ad005201340468093004207340058bf3066e350c015400b808e143c26780ad005215a44b880c7009a13fc28680930042073413a85f30c8614ac2a6869900560f1c00540ad818e02b2049c777015e1f9a005c26b12e2002c014c241049a1f9a005c565001600a4203849718d500a62b28093066e02ec01488a307ae1f7a05dc7e70f4a2302014c0291bba204a05cc241049a1cda045c043011500b6078802c816f0cdc4e08a32815b1054164804c8003000408d40078002001a025c0010095024e00080928153000405d400d8002003201ac0010069029e0008208814b000414440a3800221ba050c0010f65027e00085468137000438e409980021b1204bc001038102560008d5e811f0004160408d80020dda045c001035502260008168810f0004374408580021bf2041c0010dfd020600086da80fb000437a407b80021b8a038c0010de101be000870c80d7000437d405f80021c0a02cc0010db1014e00086f8807f0004375403b80021b5a01cc0010e1500b6000871e804700043804015807e000602f839f00021abc083803a800301640008d71004600b408380151359008e0118059073e139c276802d002200046b8819d0732069c083801511fa232c51c81590bde168c6ca812d01da23e444980c91bde065c1368052805b041c01184ed09ce000401c818b001e021c04280591bfa023c22084cb0269008e02f8023073e03ec016892514dd01660008daa807336ac186400b801631bc61b843b157e00e424a806b0f9617f46808d07173900e661b8c51157e10ec02c806f0072013c621801516d61f2c2fc8577055e0c5423b406f82460b1c6288c3708760b846218b9d08ca2afc00d83490f9602f419785f90aee0abc0278b6a80b3002c000839f17f2013c083800f002a068c02c402f805e353c0a64017820e005c172406b802e069c03540438086183c0378dfd0e8d01be021813280d70b1c01c801480d301a4567800315a62ab4027806a80d301a456a806f069a2ab2037c04f15a601ae0c08a8c80d303941cc803d0522048c11a4063803a0dac625405f807a000432e823503460a4403d804f020e014400a8059155a0d245c5405980de1d9a028c43b086e32fa024c3a70009011600880af018500f600b801d958a32146178ba3003a2c9400c80a3007a321c661852107e500f601e845917ad00f600e8b250146)) (q (ReplayFast.packedGroup 4 0xc34314830701ee0f940088001003a0144034800b000d0046039804d0036004459d401b805600d40188b090436092c01d401981f6009c0078077033611f4314860d004500460c08ae480170b1c171801d00360a5c2fe80910016004404a866a802300741b5801b00c6282c02b8cb28017007400d837d1032009402b8bb88013002419381390e2209fc67d40098a8a0d8467d801312f900160088003000a0b84017833d0116002426a80070ae6008406180331a4600b41fa80b10272035c191832714e6010423584d0801300bc00880390442022c04a82f1003e15140048361018d0026045807300120112002c003000a022c17182c70032002c111801080170074034801b00a20a5c2fc8623031a305c29b8b8a800b00140058dbb006d002e005856f13ce0fba002c2e3003a0144034801b05c20b1c14b86030b1a001404883f51c4e047a002c005012a003c0348029021a059407088b50b7a05e43638cb08053004401986d5018602c459c40018052010c000402d808600b201dc043014d00e602180a2806b010c05040318086027a017c043013500ae02180968053010c04740238112031200cc0110072057c011801911aa1a0c2c88641009200e4011815f0ff60d9420188dd11be0f4404980550a1a0a3200cc039002229b446e802302be) (q (ReplayFast.packedGroup 1 0x13c00c808b09aa0b8c002830d06260b8402780190116003c17580010afe15bc009852e8003001400782e305d6000c170804f0032022c00683130122) (ReplayFast.packedGroup 0 0x5400b82e305c2001400183130122013c00c808b0012000c17182e1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19040 : (runProg 6 (evenMask 217) (s19040,get4 s19040 0) p19040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h48 h68 h76 h82 h84 h86 h88 h94 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u68 (R u65 Z64 65) 68) 82)
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s19040 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5156,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1370,(R Z6466 u104 104),Z1370,Z1370⟩,⟨(R u48 (R Z2475 u47 47) 48),Z7646,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,Z3639⟩,⟨⟨(R (R Z378 u4 4) u24 24),(R Z5591 u106 106),(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6891 u70 70),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2824 63),(R Z7750 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3880⟩,⟨⟨(R u79 Z656 79),(R Z5761 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1919,Z7108,Z1919,Z1919⟩,(R u63 Z3127 63),Z4821⟩,⟨⟨(R u20 Z979 20),Z6120,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2162,(R Z7422 u85 85),Z2162,Z2162⟩,Z3324,(R (R Z5005 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5431,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z1408 20),(R (R Z6528 u94 94) u118 118),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2528 113),(R Z7679 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3697⟩,⟨⟨(R u65 Z449 65),(R Z5632 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z6965 u70 70),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R u49 Z2920 49),(R Z7768 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4076 u76 76)⟩,⟨⟨(R Z719 u70 70),(R (R Z5799 u38 38) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z2024 u104 104),(R Z7127 u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3195,(R Z4876 u106 106)⟩,⟨⟨(R u88 Z1218 88),(R Z6236 u85 85),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u48 Z2249 48),(R (R Z7443 u85 85) u94 94),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3432,(R (R Z5028 u38 38) u76 76)⟩⟩,⟨⟨⟨Z194,(R Z5491 u106 106),Z194,Z194⟩,⟨Z1501,Z6580,Z1501,Z1501⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z7701 u94 94),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3761⟩,⟨⟨(R (R (R Z507 u66 66) u76 76) u106 106),(R Z5688 u106 106),(R (R (R Z507 u66 66) u76 76) u106 106),(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨Z1813,(R (R (R Z6990 u70 70) u94 94) u118 118),Z1813,Z1813⟩,⟨(R Z2986 u60 60),(R (R Z7831 u104 104) u116 116),(R Z2986 u60 60),(R Z2986 u60 60)⟩,(R (R Z4593 u38 38) u106 106)⟩,⟨⟨(R u79 Z748 79),(R Z5846 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2089,Z7159,Z2089,Z2089⟩,(R u127 Z3248 127),(R Z4915 u76 76)⟩,⟨⟨(R Z1283 u81 81),Z6290,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2339,Z7573,Z2339,Z2339⟩,Z3522,Z5088⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5544 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6652 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z7723 u94 94),Z2700,Z2700⟩,Z3817⟩,⟨⟨Z577,(R Z5725 u106 106),Z577,Z577⟩,⟨(R u68 Z1853 68),Z7056,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u127 Z3057 127),(R (R Z4742 u38 38) u76 76)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z6064 u70 70),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2140,(R Z7340 u116 116),Z2140,Z2140⟩,(R u63 (R u48 Z3267 48) 63),(R Z4976 u76 76)⟩,⟨⟨(R u82 Z1316 82),Z6402,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u48 Z2364 48),Z7604,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3595,Z5126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5162 u38 38),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1390,Z6492,Z1390,Z1390⟩,⟨(R u48 (R Z2479 u47 47) 48),Z7651,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,Z3647⟩,⟨⟨Z406,(R Z5599 u38 38),Z406,Z406⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6900 u70 70),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2840 127),Z7754,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3886⟩,⟨⟨(R u79 Z660 79),(R Z5768 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1955,Z7113,Z1955,Z1955⟩,(R u127 Z3151 127),(R Z4842 u106 106)⟩,⟨⟨(R Z1046 u22 22),Z6132,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2212 u47 47),(R Z7426 u85 85),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3375,(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5451,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u124 Z1427 124),(R Z6544 u104 104),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2534 113),(R Z7687 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3718⟩,⟨⟨Z459,Z5640,Z459,Z459⟩,⟨Z1782,(R Z6972 u70 70),Z1782,Z1782⟩,⟨(R u49 Z2930 49),(R Z7781 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z4112 u76 76)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z5808 u38 38),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u48 Z2035 48),Z7132,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3201,(R Z4884 u106 106)⟩,⟨⟨(R u88 Z1228 88),Z6248,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u48 Z2260 48),(R Z7453 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3452,(R Z5033 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5512 u38 38),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1507,(R Z6596 u118 118),Z1507,Z1507⟩,⟨(R u49 Z2596 49),(R (R Z7709 u94 94) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3765⟩,⟨⟨Z512,Z5706,Z512,Z512⟩,⟨Z1819,(R (R Z6999 u70 70) u118 118),Z1819,Z1819⟩,⟨(R u124 Z2992 124),(R Z7841 u116 116),(R u124 Z2992 124),(R u124 Z2992 124)⟩,(R Z4652 u106 106)⟩,⟨⟨(R u79 Z753 79),(R Z5942 u116 116),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2104,(R Z7164 u116 116),Z2104,Z2104⟩,(R u127 Z3252 127),(R Z4952 u76 76)⟩,⟨⟨Z1288,(R (R Z6308 u85 85) u94 94),Z1288,Z1288⟩,⟨Z2343,(R Z7578 u94 94),Z2343,Z2343⟩,Z3553,Z5102⟩⟩,⟨⟨⟨(R u79 Z328 79),(R (R Z5552 u38 38) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6672,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z7727 u94 94) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3831⟩,⟨⟨Z588,(R Z5733 u106 106),Z588,Z588⟩,⟨Z1885,Z7063,Z1885,Z1885⟩,(R u124 Z3101 124),(R Z4748 u76 76)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6080 u70 70),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2144,(R Z7349 u94 94),Z2144,Z2144⟩,(R u63 (R u48 Z3274 48) 63),(R (R Z4982 u38 38) u76 76)⟩,⟨⟨Z1324,Z6412,Z1324,Z1324⟩,⟨Z2384,(R Z7631 u116 116),Z2384,Z2384⟩,Z3613,Z5132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5172 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1395,(R Z6504 u94 94),Z1395,Z1395⟩,⟨(R u49 Z2515 49),(R Z7667 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3666⟩,⟨⟨(R u1 Z423 1),Z5607,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1712,(R (R Z6934 u70 70) u85 85),Z1712,Z1712⟩,⟨(R u127 Z2850 127),Z7758,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z4000⟩,⟨⟨Z689,Z5778,Z689,Z689⟩,⟨(R (R Z1975 u70 70) u118 118),(R Z7118 u94 94),(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,(R u127 Z3162 127),Z4860⟩,⟨⟨Z1142,Z6148,Z1142,Z1142⟩,⟨Z2236,(R (R Z7431 u85 85) u116 116),Z2236,Z2236⟩,Z3395,(R Z5015 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5461,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1452,Z6556,Z1452,Z1452⟩,⟨Z2541,(R Z7691 u94 94),Z2541,Z2541⟩,Z3733⟩,⟨⟨Z472,Z5657,Z472,Z472⟩,⟨Z1789,(R (R Z6979 u70 70) u116 116),Z1789,Z1789⟩,⟨(R u113 Z2952 113),(R Z7799 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4412⟩,⟨⟨(R u15 Z735 15),(R Z5818 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u48 Z2047 48),Z7136,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3226 u94 94),(R Z4906 u76 76)⟩,⟨⟨Z1256,Z6260,Z1256,Z1256⟩,⟨Z2300,(R Z7467 u85 85),Z2300,Z2300⟩,Z3462,(R (R Z5039 u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5526,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1516,(R Z6620 u116 116),Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R (R (R Z7715 u94 94) u104 104) u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3794⟩,⟨⟨(R u15 Z531 15),Z5714,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1824,(R (R Z7018 u70 70) u104 104),Z1824,Z1824⟩,⟨(R u124 Z3006 124),(R Z7850 u116 116),(R u124 Z3006 124),(R u124 Z3006 124)⟩,(R Z4664 u106 106)⟩,⟨⟨(R u15 Z760 15),(R Z6040 u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2130 u106 106),Z7169,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3256 127),(R (R Z4959 u76 76) u106 106)⟩,⟨⟨Z1294,(R Z6320 u85 85),Z1294,Z1294⟩,⟨Z2348,(R (R Z7585 u94 94) u116 116),Z2348,Z2348⟩,Z3561,(R Z5106 u38 38)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z5558 u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1627 u24 24),(R Z6696 u118 118),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2774 u38 38),(R (R Z7731 u94 94) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3848⟩,⟨⟨Z618,Z5744,Z618,Z618⟩,⟨(R Z1896 u38 38),(R Z7074 u85 85),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u124 Z3113 124),(R Z4761 u106 106)⟩,⟨⟨(R u86 (R u82 Z908 82) 86),(R (R Z6092 u70 70) u116 116),(R u86 (R u82 Z908 82) 86),(R u86 (R u82 Z908 82) 86)⟩,⟨Z2150,(R Z7355 u104 104),Z2150,Z2150⟩,(R u127 (R u124 Z3295 124) 127),(R Z4990 u76 76)⟩,⟨⟨(R u82 Z1334 82),(R Z6438 u116 116),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7635 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3617,(R Z5139 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5186,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1400,(R Z6520 u94 94),Z1400,Z1400⟩,⟨(R u49 Z2524 49),(R Z7672 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3684⟩,⟨⟨(R u65 Z440 65),(R (R Z5618 u38 38) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1736,(R (R Z6940 u70 70) u85 85),Z1736,Z1736⟩,⟨(R Z2883 u24 24),(R Z7764 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z4040⟩,⟨⟨Z695,(R Z5793 u38 38),Z695,Z695⟩,⟨Z1983,(R Z7123 u94 94),Z1983,Z1983⟩,Z3177,(R (R Z4869 u38 38) u106 106)⟩,⟨⟨(R Z1181 u85 85),(R Z6160 u116 116),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2242,(R (R Z7439 u85 85) u94 94),Z2242,Z2242⟩,Z3415,(R (R (R Z5022 u38 38) u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u76 76),(R Z5480 u38 38),(R (R u68 (R Z189 u66 66) 68) u76 76),(R (R u68 (R Z189 u66 66) 68) u76 76)⟩,⟨(R (R Z1494 u85 85) u94 94),Z6566,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u49 Z2546 49),(R (R Z7695 u94 94) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3756⟩,⟨⟨Z483,(R Z5679 u38 38),Z483,Z483⟩,⟨Z1799,(R (R Z6986 u70 70) u94 94),Z1799,Z1799⟩,⟨(R u113 Z2958 113),(R (R Z7825 u104 104) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4519 u38 38)⟩,⟨⟨(R u79 Z744 79),(R Z5838 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2053 u38 38),(R Z7154 u104 104),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u63 Z3232 63),(R Z4910 u76 76)⟩,⟨⟨Z1262,Z6276,Z1262,Z1262⟩,⟨Z2326,(R (R Z7473 u85 85) u104 104),Z2326,Z2326⟩,Z3508,(R Z5046 u76 76)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R Z5535 u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1553,(R Z6636 u104 104),Z1553,Z1553⟩,⟨Z2653,(R Z7719 u94 94),Z2653,Z2653⟩,Z3811⟩,⟨⟨(R u79 Z556 79),(R Z5719 u38 38),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1832,(R Z7026 u70 70),Z1832,Z1832⟩,(R u127 (R u124 Z3045 124) 127),(R Z4736 u76 76)⟩,⟨⟨(R u15 Z764 15),(R Z6056 u70 70),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2135,Z7320,Z2135,Z2135⟩,(R u127 Z3260 127),(R (R Z4970 u38 38) u76 76)⟩,⟨⟨Z1301,(R (R Z6338 u85 85) u116 116),Z1301,Z1301⟩,⟨Z2355,Z7591,Z2355,Z2355⟩,Z3578,Z5114⟩⟩,⟨⟨⟨Z349,(R Z5567 u106 106),Z349,Z349⟩,⟨(R Z1631 u24 24),(R Z6708 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7738 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3866⟩,⟨⟨(R u79 Z645 79),(R Z5755 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1906,Z7102,Z1906,Z1906⟩,(R u124 (R Z3121 u116 116) 124),(R Z4817 u38 38)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z6100 u70 70),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2154,Z7387,Z2154,Z2154⟩,Z3320,(R Z5001 u76 76)⟩,⟨⟨Z1362,Z6448,Z1362,Z1362⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7640 u94 94) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3632,Z5145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5157 u38 38),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1381,(R Z6468 u104 104),Z1381,Z1381⟩,⟨(R u48 (R Z2476 u47 47) 48),Z7647,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,Z3641⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z5595,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6894 u70 70) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z7751 u104 104) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3881⟩,⟨⟨(R u79 Z657 79),Z5762,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1920,Z7109,Z1920,Z1920⟩,(R u63 Z3128 63),Z4823⟩,⟨⟨(R (R u20 (R (R Z991 u4 4) u18 18) 20) u24 24),Z6122,(R (R u20 (R (R Z991 u4 4) u18 18) 20) u24 24),(R (R u20 (R (R Z991 u4 4) u18 18) 20) u24 24)⟩,⟨Z2189,(R (R Z7423 u85 85) u94 94),Z2189,Z2189⟩,Z3325,(R Z5006 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5436 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1411 20),(R Z6532 u94 94),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2530 113),(R Z7680 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3703⟩,⟨⟨(R u65 Z450 65),(R Z5633 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1763 u66 66) u106 106),(R (R Z6968 u70 70) u116 116),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u49 Z2921 49),(R Z7777 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4092 u76 76)⟩,⟨⟨(R Z720 u94 94),(R (R Z5801 u38 38) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z2025 u104 104),Z7128,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3196,Z4880⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z6242,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2251,(R (R Z7446 u85 85) u104 104),Z2251,Z2251⟩,Z3434,(R (R Z5029 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5493 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1503,Z6584,Z1503,Z1503⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7702 u94 94) u116 116),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3762⟩,⟨⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R Z5690 u106 106),(R (R (R Z509 u66 66) u76 76) u106 106),(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨Z1814,(R (R Z6991 u70 70) u94 94),Z1814,Z1814⟩,⟨(R Z2987 u60 60),(R (R Z7832 u104 104) u118 118),(R Z2987 u60 60),(R Z2987 u60 60)⟩,(R Z4601 u38 38)⟩,⟨⟨(R u79 Z749 79),(R Z5851 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2095,(R Z7160 u116 116),Z2095,Z2095⟩,(R u127 Z3249 127),(R Z4916 u76 76)⟩,⟨⟨(R Z1285 u81 81),Z6292,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2340,(R Z7575 u116 116),Z2340,Z2340⟩,Z3524,Z5090⟩⟩,⟨⟨⟨(R u15 Z315 15),Z5545,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6660,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2706 49),(R (R Z7724 u94 94) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3823⟩,⟨⟨Z581,Z5729,Z581,Z581⟩,⟨(R u68 Z1859 68),Z7058,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u127 Z3061 127),(R Z4743 u76 76)⟩,⟨⟨(R u79 Z786 79),(R Z6068 u70 70),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2141,(R Z7341 u118 118),Z2141,Z2141⟩,(R u63 Z3268 63),(R Z4979 u76 76)⟩,⟨⟨Z1317,Z6404,Z1317,Z1317⟩,⟨Z2367,(R Z7614 u104 104),Z2367,Z2367⟩,Z3598,Z5127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5164 u38 38),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1392,(R Z6494 u94 94),Z1392,Z1392⟩,⟨(R u49 Z2509 49),(R Z7653 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3661⟩,⟨⟨(R u1 Z414 1),(R Z5601 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6920 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2846 127),Z7755,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3976 u76 76)⟩,⟨⟨Z669,(R Z5771 u106 106),Z669,Z669⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z7115 u116 116),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,(R u127 Z3152 127),(R Z4850 u38 38)⟩,⟨⟨(R Z1048 u22 22),Z6136,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2214 u47 47),(R (R Z7427 u85 85) u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3378,(R (R Z5012 u38 38) u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5454,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u124 Z1433 124),Z6546,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u113 Z2535 113),(R Z7688 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3719⟩,⟨⟨Z463,(R Z5654 u38 38),Z463,Z463⟩,⟨Z1783,(R Z6973 u70 70),Z1783,Z1783⟩,⟨(R u49 Z2932 49),(R Z7788 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u15 Z727 15),(R Z5810 u38 38),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u48 Z2038 48),Z7133,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3209,(R Z4886 u106 106)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z6250 u94 94),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u124 Z2276 124),(R (R Z7461 u85 85) u104 104),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3456,(R Z5035 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5514 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1510,Z6600,Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R (R Z7712 u94 94) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3769⟩,⟨⟨(R u15 Z518 15),(R Z5708 u38 38),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1820,(R Z7000 u70 70),Z1820,Z1820⟩,⟨(R u124 Z2995 124),(R Z7843 u116 116),(R u124 Z2995 124),(R u124 Z2995 124)⟩,(R Z4653 u106 106)⟩,⟨⟨(R u79 Z755 79),(R Z6030 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2107,Z7166,Z2107,Z2107⟩,(R u127 Z3253 127),(R Z4955 u76 76)⟩,⟨⟨Z1289,(R Z6310 u85 85),Z1289,Z1289⟩,⟨Z2344,(R (R Z7581 u94 94) u104 104),Z2344,Z2344⟩,Z3557,Z5103⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z5553 u38 38),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1606,(R Z6680 u116 116),Z1606,Z1606⟩,⟨(R u113 Z2738 113),(R (R Z7728 u94 94) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3832⟩,⟨⟨(R Z589 u4 4),(R Z5735 u106 106),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1886,Z7067,Z1886,Z1886⟩,(R u124 Z3107 124),Z4754⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6084 u70 70),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2145,(R (R Z7350 u94 94) u116 116),Z2145,Z2145⟩,(R u127 (R u124 Z3291 124) 127),(R (R Z4984 u76 76) u106 106)⟩,⟨⟨(R u82 Z1328 82),Z6416,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2394,(R Z7632 u118 118),Z2394,Z2394⟩,Z3614,Z5135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5173 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1396 20),(R (R Z6506 u94 94) u104 104),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2516 49),(R Z7668 u104 104),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3668⟩,⟨⟨(R u1 Z426 1),(R Z5608 u38 38),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1733 u38 38),(R (R Z6936 u70 70) u85 85),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u127 Z2852 127),(R Z7760 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z4024 u106 106)⟩,⟨⟨Z690,Z5782,Z690,Z690⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R Z7119 u94 94),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,(R u127 Z3164 127),(R Z4861 u106 106)⟩,⟨⟨(R Z1153 u24 24),Z6152,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2238,(R (R Z7432 u85 85) u118 118),Z2238,Z2238⟩,Z3397,(R Z5018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5466 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1470,(R Z6560 u116 116),Z1470,Z1470⟩,⟨(R u49 Z2542 49),(R Z7692 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3735⟩,⟨⟨Z475,Z5660,Z475,Z475⟩,⟨Z1796,(R (R Z6980 u70 70) u118 118),Z1796,Z1796⟩,⟨(R u113 Z2953 113),(R (R Z7821 u104 104) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4448⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5820 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u48 Z2048 48),(R Z7138 u104 104),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3227 u94 94) u118 118),(R Z4907 u76 76)⟩,⟨⟨Z1257,Z6264,Z1257,Z1257⟩,⟨(R Z2317 u47 47),(R (R Z7468 u85 85) u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,Z3463,(R (R Z5041 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z5529,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1519,(R Z6624 u118 118),Z1519,Z1519⟩,⟨(R u113 Z2633 113),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3795⟩,⟨⟨(R u79 Z550 79),Z5716,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1826,(R (R (R Z7019 u70 70) u104 104) u116 116),Z1826,Z1826⟩,⟨(R Z3016 u106 106),(R (R Z7852 u116 116) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩,Z4684⟩,⟨⟨(R u15 Z761 15),(R (R Z6044 u70 70) u85 85),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2131 u106 106),(R Z7171 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3257 127),(R Z4960 u76 76)⟩,⟨⟨Z1295,(R (R Z6324 u85 85) u104 104),Z1295,Z1295⟩,⟨(R u48 Z2349 48),(R (R Z7586 u94 94) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3566,(R Z5108 u106 106)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z5559 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1628 u24 24),Z6700,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7732 u94 94) u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3849⟩,⟨⟨(R u15 Z621 15),Z5751,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1899,(R (R Z7075 u85 85) u104 104),Z1899,Z1899⟩,(R u124 Z3116 124),Z4765⟩,⟨⟨(R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84),(R (R Z6094 u70 70) u118 118),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84),(R (R u82 (R (R Z914 u66 66) u81 81) 82) u84 84)⟩,⟨Z2151,Z7356,Z2151,Z2151⟩,(R u127 (R u124 Z3297 124) 127),(R Z4991 u76 76)⟩,⟨⟨(R Z1337 u94 94),(R Z6440 u116 116),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2398 u112 112),(R (R Z7636 u94 94) u104 104),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3618,Z5140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5191,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1402 20),(R (R Z6522 u94 94) u116 116),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2525 113),(R Z7675 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3686⟩,⟨⟨(R u65 Z441 65),(R Z5624 u38 38),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1737 u38 38),(R (R Z6945 u70 70) u85 85),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2884 u24 24),Z7765,(R Z2884 u24 24),(R Z2884 u24 24)⟩,(R Z4064 u76 76)⟩,⟨⟨Z704,(R Z5795 u38 38),Z704,Z704⟩,⟨(R Z1999 u47 47),(R Z7124 u94 94),(R Z1999 u47 47),(R Z1999 u47 47)⟩,Z3183,(R Z4871 u38 38)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z6164 u118 118),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u48 Z2243 48),(R (R Z7440 u85 85) u94 94),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3417,(R (R Z5023 u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u84 84),(R Z5481 u106 106),(R (R u68 (R Z190 u66 66) 68) u84 84),(R (R u68 (R Z190 u66 66) 68) u84 84)⟩,⟨(R (R Z1495 u85 85) u94 94),Z6568,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u49 Z2547 49),(R Z7696 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3758⟩,⟨⟨Z484,(R Z5680 u106 106),Z484,Z484⟩,⟨Z1808,(R (R Z6987 u70 70) u94 94),Z1808,Z1808⟩,⟨Z2961,(R (R Z7828 u104 104) u118 118),Z2961,Z2961⟩,(R Z4520 u38 38)⟩,⟨⟨(R u79 Z745 79),(R Z5840 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2083,(R (R Z7155 u104 104) u116 116),Z2083,Z2083⟩,(R u63 Z3237 63),(R (R Z4912 u38 38) u76 76)⟩,⟨⟨Z1264,Z6280,Z1264,Z1264⟩,⟨Z2328,(R (R Z7488 u85 85) u118 118),Z2328,Z2328⟩,Z3514,(R Z5048 u76 76)⟩⟩,⟨⟨⟨(R u15 Z302 15),Z5536,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6640 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u20 Z2657 20),(R (R Z7720 u94 94) u116 116),(R u20 Z2657 20),(R u20 Z2657 20)⟩,Z3813⟩,⟨⟨(R u79 Z557 79),(R Z5720 u38 38),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1835,(R Z7027 u70 70),Z1835,Z1835⟩,(R u127 (R u124 Z3049 124) 127),(R Z4737 u76 76)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z6058 u70 70) u94 94),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2137,Z7331,Z2137,Z2137⟩,(R u127 Z3261 127),(R (R Z4972 u76 76) u106 106)⟩,⟨⟨Z1304,(R (R Z6340 u85 85) u116 116),Z1304,Z1304⟩,⟨Z2358,(R Z7594 u116 116),Z2358,Z2358⟩,Z3579,Z5115⟩⟩,⟨⟨⟨Z353,(R Z5569 u106 106),Z353,Z353⟩,⟨(R u88 Z1649 88),(R Z6712 u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2806,Z7740,Z2806,Z2806⟩,Z3868⟩,⟨⟨(R u79 Z646 79),(R Z5756 u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1907,(R Z7104 u116 116),Z1907,Z1907⟩,(R u124 (R Z3122 u116 116) 124),Z4818⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6106,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2155,(R Z7397 u118 118),Z2155,Z2155⟩,Z3321,(R Z5002 u76 76)⟩,⟨⟨Z1364,(R Z6452 u94 94),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7641 u94 94) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3633,Z5147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5158 u38 38) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1388,(R Z6486 u118 118),Z1388,Z1388⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7649 u116 116),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3642⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z5597,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6895 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2834 127),(R (R Z7752 u104 104) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3883⟩,⟨⟨(R u79 Z658 79),Z5763,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1922,(R Z7111 u104 104),Z1922,Z1922⟩,(R u63 Z3138 63),Z4826⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u24 24),(R Z6128 u94 94),(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨Z2191,(R Z7424 u85 85),Z2191,Z2191⟩,Z3326,(R Z5007 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5443,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1421,Z6536,Z1421,Z1421⟩,⟨(R u113 Z2531 113),(R (R Z7685 u116 116) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3708⟩,⟨⟨(R u65 Z452 65),(R Z5635 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,(R (R Z6969 u70 70) u118 118),Z1765,Z1765⟩,⟨(R u49 Z2927 49),(R (R Z7779 u104 104) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z5802 u38 38),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z2027 u104 104),(R Z7130 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3197,Z4882⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z6244,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u48 Z2253 48),(R Z7447 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3436,(R Z5030 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5509,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1504,Z6588,Z1504,Z1504⟩,⟨Z2594,(R (R Z7703 u94 94) u118 118),Z2594,Z2594⟩,Z3763⟩,⟨⟨(R (R Z510 u66 66) u106 106),(R Z5692 u106 106),(R (R Z510 u66 66) u106 106),(R (R Z510 u66 66) u106 106)⟩,⟨Z1817,(R (R Z6994 u70 70) u104 104),Z1817,Z1817⟩,⟨(R Z2989 u60 60),Z7836,(R Z2989 u60 60),(R Z2989 u60 60)⟩,(R Z4621 u106 106)⟩,⟨⟨(R u79 Z750 79),Z5914,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2096,Z7162,Z2096,Z2096⟩,(R u127 Z3250 127),(R Z4918 u76 76)⟩,⟨⟨(R Z1286 u81 81),(R Z6302 u85 85),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2341,(R Z7576 u118 118),Z2341,Z2341⟩,Z3536,(R Z5093 u38 38)⟩⟩,⟨⟨⟨(R u15 Z318 15),Z5546,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6664 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),(R (R Z7725 u94 94) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3829⟩,⟨⟨(R Z586 u4 4),Z5731,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z7061 u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u127 Z3063 127),(R (R Z4744 u76 76) u106 106)⟩,⟨⟨(R u79 Z787 79),(R (R Z6076 u70 70) u104 104),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2142,(R Z7344 u94 94),Z2142,Z2142⟩,(R u63 (R u48 Z3272 48) 63),(R Z4980 u76 76)⟩,⟨⟨(R u82 Z1322 82),(R Z6408 u94 94),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2382,(R (R Z7615 u104 104) u116 116),Z2382,Z2382⟩,Z3602,(R Z5129 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5165 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1393,(R Z6496 u94 94),Z1393,Z1393⟩,⟨(R u49 Z2510 49),(R Z7657 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3663⟩,⟨⟨(R u1 Z415 1),Z5603,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6925 u70 70) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2847 127),(R Z7756 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3980⟩,⟨⟨Z671,(R Z5773 u106 106),Z671,Z671⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z7116 u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,(R u127 Z3153 127),(R Z4852 u106 106)⟩,⟨⟨Z1129,Z6140,Z1129,Z1129⟩,⟨Z2219,(R Z7429 u85 85),Z2219,Z2219⟩,Z3380,(R Z5013 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5455 u38 38),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6548,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2537 113),(R Z7689 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3722⟩,⟨⟨Z470,Z5655,Z470,Z470⟩,⟨Z1785,(R (R Z6975 u70 70) u104 104),Z1785,Z1785⟩,⟨(R u113 Z2946 113),(R Z7795 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4180⟩,⟨⟨(R u15 Z728 15),(R Z5815 u38 38),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u48 Z2039 48),(R Z7134 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3224 u118 118),(R Z4888 u106 106)⟩,⟨⟨Z1235,(R Z6252 u94 94),Z1235,Z1235⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z7465 u85 85) u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3458,(R (R Z5036 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R Z5523 u38 38),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1512,Z6608,Z1512,Z1512⟩,⟨(R u49 Z2598 49),(R (R Z7713 u94 94) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3773⟩,⟨⟨(R u15 Z519 15),Z5709,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1821,(R (R Z7009 u70 70) u104 104),Z1821,Z1821⟩,⟨(R u124 Z3002 124),(R Z7844 u118 118),(R u124 Z3002 124),(R u124 Z3002 124)⟩,(R Z4661 u106 106)⟩,⟨⟨(R u79 Z757 79),(R Z6032 u70 70),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2108,(R Z7167 u116 116),Z2108,Z2108⟩,(R u127 Z3254 127),(R (R Z4957 u38 38) u76 76)⟩,⟨⟨Z1291,(R Z6312 u85 85),Z1291,Z1291⟩,⟨Z2345,(R Z7583 u94 94),Z2345,Z2345⟩,Z3559,Z5104⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z5554 u38 38),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1618,(R Z6684 u118 118),Z1618,Z1618⟩,⟨(R u113 Z2743 113),(R Z7729 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3842⟩,⟨⟨(R Z590 u4 4),(R Z5737 u106 106),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R Z1893 u38 38),(R Z7070 u85 85),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u124 Z3109 124),(R Z4759 u38 38)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6088 u70 70),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2146,(R (R Z7351 u94 94) u118 118),Z2146,Z2146⟩,(R u127 Z3292 127),(R Z4985 u76 76)⟩,⟨⟨(R u82 Z1329 82),(R Z6424 u104 104),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7633 u94 94),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3615,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5175 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1397,(R (R Z6508 u94 94) u104 104),Z1397,Z1397⟩,⟨(R u49 Z2517 49),(R (R Z7670 u104 104) u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3680⟩,⟨⟨(R u65 Z434 65),Z5609,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1734 u38 38),(R (R Z6938 u70 70) u85 85),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2859,Z7762,Z2859,Z2859⟩,Z4028⟩,⟨⟨Z691,(R (R Z5789 u38 38) u106 106),Z691,Z691⟩,⟨Z1977,(R (R Z7121 u94 94) u104 104),Z1977,Z1977⟩,(R u127 Z3165 127),Z4865⟩,⟨⟨(R Z1154 u24 24),Z6156,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2240,(R (R Z7434 u85 85) u94 94),Z2240,Z2240⟩,Z3399,(R Z5020 u76 76)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5473 u38 38),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1471,(R Z6562 u118 118),Z1471,Z1471⟩,⟨(R u49 Z2543 49),(R Z7693 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3739⟩,⟨⟨Z478,Z5662,Z478,Z478⟩,⟨Z1797,(R Z6981 u70 70),Z1797,Z1797⟩,⟨(R u113 Z2955 113),(R Z7823 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4460⟩,⟨⟨(R u79 Z742 79),Z5825,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2049,(R Z7142 u116 116),Z2049,Z2049⟩,(R (R Z3228 u94 94) u118 118),(R Z4908 u76 76)⟩,⟨⟨Z1259,(R Z6268 u104 104),Z1259,Z1259⟩,⟨(R Z2318 u47 47),(R (R Z7470 u85 85) u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3465,(R Z5042 u76 76)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z5532,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1521 u22 22),Z6628,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2636 113),(R (R Z7717 u94 94) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3799⟩,⟨⟨(R u79 Z551 79),(R Z5717 u38 38),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1829,(R (R Z7021 u70 70) u104 104),Z1829,Z1829⟩,(R u63 Z3036 63),Z4700⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z6052 u70 70),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z2133 u106 106),(R Z7172 u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3258 127),(R Z4966 u76 76)⟩,⟨⟨Z1298,(R Z6328 u85 85),Z1298,Z1298⟩,⟨(R u48 Z2351 48),(R Z7587 u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3572,Z5109⟩⟩,⟨⟨⟨(R u79 Z344 79),Z5563,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1629,(R (R Z6702 u116 116) u118 118),Z1629,Z1629⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7734 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3854⟩,⟨⟨(R u15 Z622 15),(R Z5753 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1901,(R Z7081 u85 85),Z1901,Z1901⟩,(R u124 (R Z3118 u116 116) 124),Z4799⟩,⟨⟨Z917,(R (R Z6096 u70 70) u118 118),Z917,Z917⟩,⟨Z2152,Z7361,Z2152,Z2152⟩,Z3317,(R (R Z4993 u38 38) u76 76)⟩,⟨⟨Z1341,(R Z6444 u118 118),Z1341,Z1341⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7638 u94 94),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3619,(R Z5141 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5424 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1405 20),(R (R Z6524 u94 94) u116 116),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2526 113),(R Z7676 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3690⟩,⟨⟨(R u65 Z446 65),(R Z5625 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1750,(R Z6959 u70 70),Z1750,Z1750⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z7766 u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,(R Z4068 u76 76)⟩,⟨⟨Z710,(R (R Z5796 u38 38) u106 106),Z710,Z710⟩,⟨(R Z2001 u47 47),(R (R Z7125 u94 94) u116 116),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3189,(R Z4873 u38 38)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z6168,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2246,(R (R (R Z7441 u85 85) u94 94) u116 116),Z2246,Z2246⟩,Z3418,(R (R Z5024 u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u66 66) 68) u76 76) u84 84),(R Z5488 u106 106),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u66 66) 68) u76 76) u84 84)⟩,⟨(R Z1496 u94 94),Z6572,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2549 49),(R (R Z7698 u94 94) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3759⟩,⟨⟨Z491,Z5686,Z491,Z491⟩,⟨Z1811,(R (R Z6988 u70 70) u94 94),Z1811,Z1811⟩,⟨Z2965,(R Z7829 u104 104),Z2965,Z2965⟩,Z4580⟩,⟨⟨(R u79 Z746 79),(R Z5842 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2084,(R Z7157 u104 104),Z2084,Z2084⟩,(R u63 Z3241 63),(R Z4913 u76 76)⟩,⟨⟨Z1265,(R Z6286 u118 118),Z1265,Z1265⟩,⟨Z2329,Z7568,Z2329,Z2329⟩,Z3517,(R Z5050 u76 76)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z5539,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6644 u104 104) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2666 20),(R (R Z7721 u94 94) u118 118),(R u20 Z2666 20),(R u20 Z2666 20)⟩,Z3814⟩,⟨⟨(R Z562 u76 76),(R Z5722 u38 38),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1846,(R (R Z7036 u70 70) u118 118),Z1846,Z1846⟩,(R u127 (R u124 Z3050 124) 127),(R Z4738 u76 76)⟩,⟨⟨(R u15 Z766 15),(R (R Z6060 u70 70) u94 94),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2138,Z7333,Z2138,Z2138⟩,(R u127 Z3263 127),(R Z4973 u76 76)⟩,⟨⟨Z1307,(R (R Z6344 u85 85) u118 118),Z1307,Z1307⟩,⟨(R u48 Z2360 48),(R Z7595 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3589,Z5116⟩⟩,⟨⟨⟨Z357,(R Z5571 u106 106),Z357,Z357⟩,⟨(R u88 Z1650 88),(R Z6889 u70 70),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2814 63),(R Z7748 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3874⟩,⟨⟨(R u79 Z647 79),(R Z5758 u38 38),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1912,(R Z7105 u118 118),Z1912,Z1912⟩,(R u124 (R Z3123 u116 116) 124),(R Z4819 u106 106)⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z6108,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2156,(R Z7411 u85 85),Z2156,Z2156⟩,Z3322,(R (R Z5003 u38 38) u76 76)⟩,⟨⟨Z1366,Z6454,Z1366,Z1366⟩,⟨(R u48 Z2465 48),Z7643,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3635,(R Z5148 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5160 u38 38),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1389,(R Z6488 u118 118),Z1389,Z1389⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z7650 u118 118),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3645⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z5598,(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6896 u70 70),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2837 127),(R Z7753 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3885⟩,⟨⟨(R u79 Z659 79),Z5765,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1923,Z7112,Z1923,Z1923⟩,(R u63 Z3140 63),(R Z4831 u106 106)⟩,⟨⟨(R (R u20 (R (R Z996 u4 4) u18 18) 20) u24 24),Z6130,(R (R u20 (R (R Z996 u4 4) u18 18) 20) u24 24),(R (R u20 (R (R Z996 u4 4) u18 18) 20) u24 24)⟩,⟨Z2203,(R Z7425 u85 85),Z2203,Z2203⟩,Z3372,(R Z5009 u76 76)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5447 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u124 Z1424 124),Z6540,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2532 113),(R Z7686 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3710⟩,⟨⟨Z455,(R Z5637 u106 106),Z455,Z455⟩,⟨Z1770,(R Z6970 u70 70),Z1770,Z1770⟩,⟨(R u49 Z2929 49),(R (R Z7780 u104 104) u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z4100 u76 76)⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z5804 u38 38),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z2028 u104 104),Z7131,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3200,(R Z4883 u106 106)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z6246,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u48 Z2255 48),(R (R Z7451 u85 85) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3437,(R Z5031 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5510,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1506,(R Z6592 u116 116),Z1506,Z1506⟩,⟨(R u49 Z2595 49),(R Z7707 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3764⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u106 106),Z5701,(R (R (R Z511 u66 66) u76 76) u106 106),(R (R (R Z511 u66 66) u76 76) u106 106)⟩,⟨Z1818,(R Z6995 u70 70),Z1818,Z1818⟩,⟨Z2990,Z7839,Z2990,Z2990⟩,Z4640⟩,⟨⟨(R u79 Z751 79),Z5918,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2099,Z7163,Z2099,Z2099⟩,(R u127 Z3251 127),(R Z4920 u76 76)⟩,⟨⟨(R Z1287 u81 81),(R Z6304 u85 85),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2342,Z7577,Z2342,Z2342⟩,Z3542,(R Z5095 u106 106)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5550,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6668 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2713 49),(R Z7726 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3830⟩,⟨⟨(R Z587 u4 4),(R Z5732 u106 106),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1871,Z7062,Z1871,Z1871⟩,(R u124 Z3100 124),(R Z4745 u76 76)⟩,⟨⟨(R u79 Z792 79),(R Z6078 u70 70),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2143,(R (R Z7346 u94 94) u104 104),Z2143,Z2143⟩,(R u63 Z3273 63),(R Z4981 u76 76)⟩,⟨⟨(R u82 Z1323 82),Z6410,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2383,(R Z7617 u104 104),Z2383,Z2383⟩,Z3603,(R Z5131 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5169,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1394,(R Z6500 u94 94),Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R Z7658 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3665⟩,⟨⟨(R u1 Z420 1),Z5605,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6933 u70 70) u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2849 127),(R Z7757 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3992⟩,⟨⟨Z688,Z5776,Z688,Z688⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z7117,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,(R u127 Z3154 127),(R Z4859 u38 38)⟩,⟨⟨Z1141,(R Z6144 u104 104),Z1141,Z1141⟩,⟨Z2230,(R Z7430 u85 85),Z2230,Z2230⟩,Z3392,(R (R Z5014 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5457 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1447,Z6552,Z1447,Z1447⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7690 u94 94) u104 104),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3724⟩,⟨⟨Z471,(R Z5656 u106 106),Z471,Z471⟩,⟨Z1788,(R Z6977 u70 70),Z1788,Z1788⟩,⟨(R u113 Z2947 113),(R Z7798 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4360⟩,⟨⟨(R u15 Z731 15),(R Z5817 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2040,(R Z7135 u118 118),Z2040,Z2040⟩,(R (R Z3225 u94 94) u118 118),Z4902⟩,⟨⟨Z1236,Z6256,Z1236,Z1236⟩,⟨Z2295,(R (R Z7466 u85 85) u118 118),Z2295,Z2295⟩,Z3460,(R (R Z5037 u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z5525 u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1513,Z6616,Z1513,Z1513⟩,⟨(R u49 Z2610 49),(R (R Z7714 u94 94) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3774⟩,⟨⟨(R u15 Z525 15),(R Z5710 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1823,(R (R Z7017 u70 70) u104 104),Z1823,Z1823⟩,⟨(R u124 Z3004 124),(R Z7848 u118 118),(R u124 Z3004 124),(R u124 Z3004 124)⟩,(R Z4663 u106 106)⟩,⟨⟨(R u15 Z759 15),(R Z6038 u70 70),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2121,(R Z7168 u118 118),Z2121,Z2121⟩,(R u127 Z3255 127),(R Z4958 u76 76)⟩,⟨⟨Z1292,(R Z6316 u85 85),Z1292,Z1292⟩,⟨Z2347,(R Z7584 u94 94),Z2347,Z2347⟩,Z3560,Z5105⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5556 u38 38),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1619,(R Z6692 u116 116),Z1619,Z1619⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R (R Z7730 u94 94) u116 116) u118 118),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,Z3847⟩,⟨⟨(R Z591 u4 4),Z5740,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R Z1894 u38 38),(R (R Z7071 u85 85) u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u124 Z3110 124),Z4760⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6090 u70 70) u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2149,Z7353,Z2149,Z2149⟩,(R u127 Z3294 127),(R Z4988 u76 76)⟩,⟨⟨Z1330,Z6428,Z1330,Z1330⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7634 u94 94),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3616,Z5138⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z5177 u106 106),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u20 Z1399 20),(R Z6512 u94 94),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2518 49),(R (R Z7671 u104 104) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3683⟩,⟨⟨(R u65 Z437 65),Z5614,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1735 u38 38),(R (R (R Z6939 u70 70) u85 85) u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2871,(R Z7763 u116 116),Z2871,Z2871⟩,Z4032⟩,⟨⟨Z694,(R Z5791 u38 38),Z694,Z694⟩,⟨Z1978,(R Z7122 u94 94),Z1978,Z1978⟩,(R u127 Z3166 127),(R Z4868 u38 38)⟩,⟨⟨(R u88 Z1162 88),(R Z6158 u116 116),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2241,(R (R Z7436 u85 85) u94 94),Z2241,Z2241⟩,Z3412,(R (R Z5021 u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u76 76) u84 84),(R (R Z5474 u38 38) u106 106),(R (R (R u68 (R Z188 u66 66) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u66 66) 68) u76 76) u84 84)⟩,⟨Z1492,(R Z6564 u118 118),Z1492,Z1492⟩,⟨(R u49 Z2544 49),(R (R Z7694 u94 94) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3741⟩,⟨⟨Z480,(R Z5677 u38 38),Z480,Z480⟩,⟨Z1798,(R (R (R Z6985 u70 70) u94 94) u104 104),Z1798,Z1798⟩,⟨(R u113 Z2956 113),(R (R Z7824 u104 104) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4517 u38 38)⟩,⟨⟨(R u79 Z743 79),Z5836,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u48 Z2050 48),Z7144,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3229 u94 94) u118 118),(R Z4909 u76 76)⟩,⟨⟨Z1260,Z6272,Z1260,Z1260⟩,⟨(R Z2319 u47 47),(R (R (R Z7471 u85 85) u104 104) u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3467,(R Z5044 u76 76)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z5533 u38 38),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1525 u22 22),(R Z6632 u104 104),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2645 u116 116),(R Z7718 u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3810⟩,⟨⟨(R u79 Z555 79),(R (R Z5718 u38 38) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1830,(R (R Z7025 u70 70) u118 118),Z1830,Z1830⟩,(R u63 Z3037 63),(R Z4733 u76 76)⟩,⟨⟨(R u15 Z763 15),(R Z6054 u70 70),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2134 u106 106),(R Z7295 u85 85),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3259 127),(R Z4968 u76 76)⟩,⟨⟨Z1300,(R Z6336 u85 85),Z1300,Z1300⟩,⟨(R u48 Z2352 48),(R Z7590 u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3575,Z5112⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z5566 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1630 u24 24),(R (R Z6704 u116 116) u118 118),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7736,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3861⟩,⟨⟨(R u15 Z634 15),(R (R Z5754 u38 38) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1905,(R Z7100 u104 104),Z1905,Z1905⟩,(R u124 (R Z3119 u116 116) 124),(R Z4806 u106 106)⟩,⟨⟨(R u20 Z922 20),(R Z6098 u70 70),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2153,(R Z7382 u104 104),Z2153,Z2153⟩,Z3318,(R (R Z4995 u76 76) u106 106)⟩,⟨⟨Z1343,Z6446,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7639 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3620,Z5142⟩⟩⟩,⟨⟨⟨⟨Z88,Z5428,Z88,Z88⟩,⟨Z1406,(R (R Z6526 u94 94) u118 118),Z1406,Z1406⟩,⟨(R u113 Z2527 113),Z7677,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3694⟩,⟨⟨(R u65 Z447 65),Z5629,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z6960 u70 70) u94 94),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨Z2912,(R Z7767 u116 116),Z2912,Z2912⟩,(R Z4072 u76 76)⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z5797 u38 38) u106 106),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z2002 u47 47),(R (R Z7126 u94 94) u118 118),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3194,(R Z4875 u38 38)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z6234 u85 85),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u48 Z2247 48),(R (R (R Z7442 u85 85) u94 94) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3420,(R (R Z5026 u38 38) u76 76)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u76 76) u84 84),(R Z5489 u106 106),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u84 84),(R (R (R u68 (R Z193 u66 66) 68) u76 76) u84 84)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6576 u104 104),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2575 113),(R Z7700 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3760⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R Z5687 u106 106),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨Z1812,(R (R (R Z6989 u70 70) u94 94) u116 116),Z1812,Z1812⟩,⟨Z2984,(R (R (R Z7830 u104 104) u116 116) u118 118),Z2984,Z2984⟩,(R Z4592 u38 38)⟩,⟨⟨(R u79 Z747 79),(R Z5844 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2086,Z7158,Z2086,Z2086⟩,(R u63 (R Z3247 u47 47) 63),(R (R Z4914 u76 76) u106 106)⟩,⟨⟨(R Z1282 u81 81),(R Z6288 u118 118),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2330,(R Z7571 u104 104),Z2330,Z2330⟩,Z3521,(R Z5055 u76 76)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z5542 u38 38),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6648 u104 104) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2668 u60 60),(R Z7722 u94 94),(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3816⟩,⟨⟨Z568,(R Z5724 u38 38),Z568,Z568⟩,⟨(R u68 Z1848 68),Z7055,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u127 (R u124 Z3051 124) 127),(R Z4739 u76 76)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z6062 u70 70),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2139,(R Z7336 u104 104),Z2139,Z2139⟩,Z3264,(R Z4974 u76 76)⟩,⟨⟨Z1311,(R Z6348 u85 85),Z1311,Z1311⟩,⟨(R u48 Z2361 48),Z7596,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3593,(R Z5120 u106 106)⟩⟩,⟨⟨⟨(R (R Z376 u4 4) u24 24),Z5587,(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨(R Z1655 u94 94),(R (R Z6890 u70 70) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u63 Z2815 63),(R Z7749 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3875⟩,⟨⟨(R u79 Z648 79),(R Z5760 u38 38),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1918,Z7106,Z1918,Z1918⟩,Z3124,Z4820⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z6112 u85 85),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2159,(R Z7413 u85 85),Z2159,Z2159⟩,Z3323,(R Z5004 u76 76)⟩,⟨⟨Z1369,Z6460,Z1369,Z1369⟩,⟨(R u48 Z2468 48),(R Z7645 u104 104),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3637,(R Z5150 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19040 ok19040)
