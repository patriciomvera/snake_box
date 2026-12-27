import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s26668 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162451) (lf 90117) (lf 90117)) (node (lf 8117414157133615939724) (lf 11677564974) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5436399625) (lf 97867541135396) (lf 5436399625) (lf 5436399625)) (lf 138554371817700)) (node (node (lf 684626317392527492) (lf 963877532305375248) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 14966423564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 925777) (lf 7453331375972059414570) (lf 925777) (lf 925777)) (lf 1675407238955302996)) (node (node (lf 114909770817677) (lf 16913031292) (lf 114909770817677) (lf 114909770817677)) (node (lf 12282388627) (lf 6936606350433440595976) (lf 12282388627) (lf 12282388627)) (node (lf 121510733439131) (lf 134152767569976) (lf 121510733439131) (lf 121510733439131)) (lf 139105067180221)) (node (node (lf 10330428900450345598996) (lf 116558433779736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550665754) (lf 738667307924226060) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7315726437) (lf 3277077))) (node (node (node (lf 1335435) (lf 3473761) (lf 1335435) (lf 1335435)) (node (lf 1826971) (lf 138550948364346) (lf 1826971) (lf 1826971)) (node (lf 120410416439435) (lf 115459727441956) (lf 120410416439435) (lf 120410416439435)) (lf 16040911055)) (node (node (lf 11476885643) (lf 89620667170844) (lf 11476885643) (lf 11476885643)) (node (lf 57728185999397) (lf 12819136548) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 936849882931986480) (lf 133605361377491) (lf 133605361377491)) (lf 7986667575)) (node (node (lf 12013707411) (lf 117660831105100) (lf 12013707411) (lf 12013707411)) (node (lf 16443138197) (lf 8117306057544056471560) (lf 16443138197) (lf 16443138197)) (node (lf 51133398229021) (lf 114362497499206) (lf 51133398229021) (lf 51133398229021)) (lf 9445872510601273245884)) (node (node (lf 12416393353) (lf 102265050841116) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 120955675049996) (lf 1548349) (lf 1548349)) (lf 7047274535) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (node (lf 532513) (lf 131955623329876) (lf 532513) (lf 532513)) (node (lf 100344827939109294114947084) (lf 846767993437683750) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192107241)) (node (node (lf 702640716170477700) (lf 116559171977256) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053944578863022218) (lf 129757338239024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510330785941) (lf 16375513136) (lf 121510330785941) (lf 121510330785941)) (lf 2105589)) (node (node (lf 10268876947) (lf 9297861653864642740240) (lf 10268876947) (lf 10268876947)) (node (lf 1499191) (lf 936823494652854280) (lf 1499191) (lf 1499191)) (node (lf 138553297895580) (lf 129756465823826) (lf 138553297895580) (lf 138553297895580)) (lf 2023663)) (node (node (lf 12550627467) (lf 11677319208) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 101165002326036) (lf 1564859) (lf 1564859)) (lf 16175145191) (lf 3227955))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10773348921001831055364) (lf 1135020364117164108) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092566125265038) (lf 115459861659686) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7718199347)) (node (node (lf 13892706439) (lf 1597504) (lf 13892706439) (lf 13892706439)) (node (lf 35737416622121) (lf 14967079004) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430036119) (lf 108863597101106) (lf 14430036119) (lf 14430036119)) (lf 16980598971)) (node (node (lf 5838921751) (lf 927820693310636048) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 111059801817096) (lf 1515577) (lf 1515577)) (lf 1925349) (lf 3219847)) (node (node (lf 86322065875085) (lf 102258876825640) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630403) (lf 91270471270436) (lf 1630403) (lf 1630403)) (lf 1941613) (lf 3473729)))) (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 270359) (lf 131953073193006) (lf 270359) (lf 270359)) (node (lf 180325276237832) (lf 7305739405685070168100) (lf 180325276237832) (lf 180325276237832)) (lf 7584211047)) (node (node (lf 83572548509828) (lf 10939990040) (lf 83572548509828) (lf 83572548509828)) (node (lf 22542605918217) (lf 1004400583371014164) (lf 22542605918217) (lf 22542605918217)) (node (lf 16107839694) (lf 120957688315946) (lf 16107839694) (lf 16107839694)) (lf 16980549875)) (node (node (lf 936836693155233932) (lf 963877534318641198) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 102816619585683) (lf 9002641686692668473352) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003407855771) (lf 8560235107285029503032) (lf 138003407855771) (lf 138003407855771)) (lf 141304224653533)) (node (node (lf 84122774184073) (lf 9297978751853001097240) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399648923) (lf 846753699786522636) (lf 103916399648923) (lf 103916399648923)) (lf 7315693605) (lf 3424537))) (node (node (node (lf 7158066364012550996100) (lf 3162467) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564815) (lf 14362001472) (lf 1564815) (lf 1564815)) (node (lf 1053962173196812426) (lf 134151425392676) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1974385)) (node (node (lf 15944059559947) (lf 327715) (lf 15944059559947) (lf 15944059559947)) (node (lf 57727649128457) (lf 1062972118612672548) (lf 57727649128457) (lf 57727649128457)) (node (lf 8929206032956583854226) (lf 891816085010481200) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2023607)) (node (node (lf 12013756563) (lf 954876383787122766) (lf 12013756563) (lf 12013756563)) (node (lf 12416491669) (lf 747672308155727880) (lf 12416491669) (lf 12416491669)) (node (lf 6241820701) (lf 134153707094086) (lf 6241820701) (lf 6241820701)) (lf 1007727)) (node (node (lf 1946378251) (lf 116558702215196) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311901) (lf 9003056020057410568204) (lf 68723839311901) (lf 68723839311901)) (lf 15638257831) (lf 3309863))) (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 303139) (lf 95662612414510) (lf 303139) (lf 303139)) (node (lf 12322920481182758551566) (lf 1044926379994775590) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 132507057856721)) (node (node (lf 85771571798148) (lf 131952334995496) (lf 85771571798148) (lf 85771571798148)) (node (lf 25841409253391) (lf 12819300408) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443416725) (lf 945870276460675120) (lf 16443416725) (lf 16443416725)) (lf 2105577)) (node (node (lf 10537345173) (lf 1080943082922639376) (lf 10537345173) (lf 10537345173)) (node (lf 101717107957927) (lf 1098953083654111240) (lf 101717107957927) (lf 101717107957927)) (node (lf 193522637176912) (lf 134155183489116) (lf 193522637176912) (lf 193522637176912)) (lf 1958079)) (node (node (lf 1286173) (lf 622632) (lf 1286173) (lf 1286173)) (node (lf 70922862567473) (lf 114359142055956) (lf 70922862567473) (lf 70922862567473)) (lf 7315742795) (lf 3359031))) (node (node (node (lf 1677795335) (lf 13086556195) (lf 1677795335) (lf 1677795335)) (node (lf 1368103) (lf 8855392031758801862734) (lf 1368103) (lf 1368103)) (node (lf 5436465229) (lf 8560226090190170095654) (lf 5436465229) (lf 5436465229)) (lf 16443662515)) (node (node (lf 26939175854089) (lf 13825761358) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446959) (lf 15839256684) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761493) (lf 120958225186866) (lf 1761493) (lf 1761493)) (lf 16846250171)) (node (node (lf 14429659287) (lf 85772107743256) (lf 14429659287) (lf 14429659287)) (node (lf 35737953443865) (lf 127552476479496) (lf 35737953443865) (lf 35737953443865)) (lf 1925351) (lf 3318163)) (node (node (lf 121508719730843) (lf 116553870213160) (lf 121508719730843) (lf 121508719730843)) (node (lf 5839118407) (lf 9002758795676143108132) (lf 5839118407) (lf 5839118407)) (lf 110016824881924623630630988) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 1319067) (lf 12214435894) (lf 1319067) (lf 1319067)) (node (lf 50033081294923) (lf 8707691955289546227748) (lf 50033081294923) (lf 50033081294923)) (lf 7449927727)) (node (node (lf 5033385995) (lf 89620398833688) (lf 5033385995) (lf 5033385995)) (node (lf 57727649128487) (lf 1004413777510744084) (lf 57727649128487) (lf 57727649128487)) (node (lf 131955422773392) (lf 846774590507466800) (lf 131955422773392) (lf 131955422773392)) (lf 2007269)) (node (node (lf 1543675923) (lf 1135007172595253302) (lf 1543675923) (lf 1543675923)) (node (lf 12416606373) (lf 81372987424776) (lf 12416606373) (lf 12416606373)) (node (lf 9224371956382669815962) (lf 114361826410556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139104664527037)) (node (node (lf 10268893321) (lf 8855392002071987912728) (lf 10268893321) (lf 10268893321)) (node (lf 102816351084699) (lf 1044912086343614476) (lf 102816351084699) (lf 102816351084699)) (lf 15638241445) (lf 3490077))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 2214830097) (lf 13825065036) (lf 2214830097) (lf 2214830097)) (node (lf 44535388921869) (lf 8707854084876131860516) (lf 44535388921869) (lf 44535388921869)) (lf 70926084186161)) (node (node (lf 81000833945388945089052676) (lf 95668450738216) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994736881380318601250) (lf 12819185706) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 51132995624981) (lf 1044938474622779440) (lf 51132995624981) (lf 51132995624981)) (lf 16577781943)) (node (node (lf 1220629) (lf 1080981571400237142) (lf 1220629) (lf 1220629)) (node (lf 16443220133) (lf 8707610875103090622472) (lf 16443220133) (lf 16443220133)) (node (lf 139103053766869) (lf 129755928952906) (lf 139103053766869) (lf 139103053766869)) (lf 2105591)) (node (node (lf 6107389979) (lf 138548935098396) (lf 6107389979) (lf 6107389979)) (node (lf 16980091067) (lf 91269397528596) (lf 16980091067) (lf 16980091067)) (lf 16577781927) (lf 3244331))) (node (node (node (lf 10134560903) (lf 3277173) (lf 10134560903) (lf 10134560903)) (node (lf 1351843) (lf 1135009369000869946) (lf 1351843) (lf 1351843)) (node (lf 114912858300559) (lf 101166210285606) (lf 114912858300559) (lf 114912858300559)) (lf 1153054011731837160)) (node (node (lf 5301985295) (lf 11678277678) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 14966816828) (lf 131403384971431) (lf 131403384971431)) (node (lf 1540295949585891398) (lf 1098992666072973360) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 1153056760913526968)) (node (node (lf 14295474325) (lf 9664200720) (lf 14295474325) (lf 14295474325)) (node (lf 100617327796375) (lf 101164197019656) (lf 100617327796375) (lf 100617327796375)) (node (lf 193522637078560) (lf 8117504252211544850506) (lf 193522637078560) (lf 193522637078560)) (lf 1056881)) (node (node (lf 51129237020685) (lf 14630469672) (lf 51129237020685) (lf 51129237020685)) (node (lf 96718788228421268288241712) (lf 129752305074196) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16846266603) (lf 3522875))) (node (node (node (lf 22541666230281) (lf 107212047712272) (lf 22541666230281) (lf 22541666230281)) (node (lf 88859811084653856798556166) (lf 105012487651336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465169) (lf 11408900138) (lf 5436465169) (lf 5436465169)) (lf 16846315699)) (node (node (lf 82208726765350394861289480) (lf 14362894422) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 62125695639569) (lf 1099000917913403462) (lf 62125695639569) (lf 62125695639569)) (node (lf 14363033752) (lf 103366441533496) (lf 14363033752) (lf 14363033752)) (lf 68727329366109)) (node (node (lf 14429642887) (lf 963853888912687128) (lf 14429642887) (lf 14429642887)) (node (lf 1515673) (lf 8560226073697495678984) (lf 1515673) (lf 1515673)) (lf 1990891) (lf 3178765)) (node (node (lf 121506840682637) (lf 119852807847976) (lf 121506840682637) (lf 121506840682637)) (node (lf 127008023109831) (lf 828752495148138532) (lf 127008023109831) (lf 127008023109831)) (lf 13429788191944845590604) (lf 3162443)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (node (lf 1826977) (lf 12482773050) (lf 1826977) (lf 1826977)) (node (lf 99740291179273090748661770) (lf 8707709969688055742500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175194319)) (node (node (lf 11476770955) (lf 963877532842246168) (lf 11476770955) (lf 11476770955)) (node (lf 31339370061861) (lf 1062972117538930708) (lf 31339370061861) (lf 31339370061861)) (node (lf 63227757764691) (lf 1044932977064558640) (lf 63227757764691) (lf 63227757764691)) (lf 16980549845)) (node (node (lf 5570256915) (lf 131954482479168) (lf 5570256915) (lf 5570256915)) (node (lf 12685041813) (lf 6789140484234552836104) (lf 12685041813) (lf 12685041813)) (node (lf 8389369947) (lf 129754989428796) (lf 8389369947) (lf 8389369947)) (lf 9445872513900345131196)) (node (node (lf 10268876937) (lf 85767007567900) (lf 10268876937) (lf 10268876937)) (node (lf 9224227824150620029098) (lf 108861046964236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1099008067021611172) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 4362346521) (lf 16912449612) (lf 4362346521) (lf 4362346521)) (node (lf 51132727140365) (lf 765703199339659302) (lf 51132727140365) (lf 51132727140365)) (lf 111225344864161882050265136)) (node (node (lf 9887797112474236461060) (lf 10939269160) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 129205167055019) (lf 1564720) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832804051) (lf 14093533232) (lf 14832804051) (lf 14832804051)) (lf 2023657)) (node (node (lf 10182981044251920580612) (lf 83572547584016) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1098981675520901268) (lf 801715503818473480) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 121510666338460) (lf 129756331606096) (lf 121510666338460) (lf 121510666338460)) (lf 2056439)) (node (node (lf 12550643867) (lf 8043735265026314502172) (lf 12550643867) (lf 12550643867)) (node (lf 532543) (lf 936830091722620948) (lf 532543) (lf 532543)) (lf 62129454243881) (lf 3359023))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 1351717) (lf 138546787221568) (lf 1351717) (lf 1351717)) (node (lf 113813078204559) (lf 103365233573926) (lf 113813078204559) (lf 113813078204559)) (lf 1153054011597586640)) (node (node (lf 13892722831) (lf 13087719478) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260774) (lf 14966931530) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134471) (lf 1062977062656868400) (lf 14430134471) (lf 14430134471)) (lf 8255135803)) (node (node (lf 1677910035) (lf 138548129792016) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651925158) (lf 8707691939896383438856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 942183) (lf 17249050865)) (node (node (lf 85837127663781805736280084) (lf 95662612267048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1597507) (lf 8707908119275567382548) (lf 1597507) (lf 1597507)) (lf 16040943787) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 89619861962768) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298439) (lf 1004418174752014344) (lf 127005875298439) (lf 127005875298439)) (node (lf 663629) (lf 6936777505910978658346) (lf 663629) (lf 663629)) (lf 1675407238955417700)) (node (node (lf 114908697059469) (lf 16107044931) (lf 114908697059469) (lf 114908697059469)) (node (lf 32439284424723) (lf 1099008066416705644) (lf 32439284424723) (lf 32439284424723)) (node (lf 12765696388745191374874) (lf 115461069619256) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 114852675792889672121417788)) (node (node (lf 13745439023113) (lf 102264782405656) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624059232307) (lf 9003056017858387312648) (lf 67624059232307) (lf 67624059232307)) (lf 1990819) (lf 3375377)) (node (node (lf 121508719730829) (lf 1135023662652096552) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035941177349128326) (lf 936838887815643172) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1135039063399416036) (lf 3359055))))) (node (node (node (node (node (lf 155653) (lf 3277139) (lf 155653) (lf 155653)) (node (lf 8117414155484147122316) (lf 113261375242286) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047012361) (lf 8707664933691781955620) (lf 7047012361) (lf 7047012361)) (lf 138554573168868)) (node (node (lf 79174032212100) (lf 1080953530431176720) (lf 79174032212100) (lf 79174032212100)) (node (lf 8486322024707295297670) (lf 1004393986301149204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 663569) (lf 108863060230186) (lf 663569) (lf 663569)) (lf 16980549875)) (node (node (lf 114909770817673) (lf 878301994572759086) (lf 114909770817673) (lf 114909770817673)) (node (lf 16308953267) (lf 76974940848136) (lf 16308953267) (lf 16308953267)) (node (lf 138003542139083) (lf 7674737348549831868472) (lf 138003542139083) (lf 138003542139083)) (lf 139105067049149)) (node (node (lf 10330428896601853558792) (lf 117657945423896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550600218) (lf 747674507178983436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7852597349) (lf 3293461))) (node (node (node (lf 1597579) (lf 3490145) (lf 1597579) (lf 1597579)) (node (lf 1237135) (lf 622656) (lf 1237135) (lf 1237135)) (node (lf 1053962173398212802) (lf 120957285662756) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16040911023)) (node (node (lf 13624369291) (lf 954870333855924252) (lf 13624369291) (lf 13624369291)) (node (lf 57727112224777) (lf 14966620196) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056162730178) (lf 1044936275599491120) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2023667)) (node (node (lf 14161191059) (lf 138546787221539) (lf 14161191059) (lf 14161191059)) (node (lf 12685090981) (lf 8560027915313891016712) (lf 12685090981) (lf 12685090981)) (node (lf 68725718605853) (lf 115462009143366) (lf 68725718605853) (lf 68725718605853)) (lf 1056887)) (node (node (lf 6789122479188201341064) (lf 10469507100) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738222026781) (lf 127552744914956) (lf 35738222026781) (lf 35738222026781)) (lf 6912794663) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 10805813401) (lf 131955757547606) (lf 10805813401) (lf 10805813401)) (node (lf 12249124504285802504204) (lf 11140464678) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 132507192107217)) (node (node (lf 79174300680324) (lf 116561319460904) (lf 79174300680324) (lf 79174300680324)) (node (lf 8633913991695749628042) (lf 134155384815664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704470319253) (lf 990900775847247920) (lf 134704470319253) (lf 134704470319253)) (lf 2007273)) (node (node (lf 10537312403) (lf 9664004112) (lf 10537312403) (lf 10537312403)) (node (lf 31339772796967) (lf 990866690986606600) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 134154512400466) (lf 1827035) (lf 1827035)) (lf 2023647)) (node (node (lf 14698111115) (lf 12214255656) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 103364025614356) (lf 1564855) (lf 1564855)) (lf 16175145189) (lf 3277107))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 1315106069256880132) (lf 981901273039798348) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8781650092016033906830) (lf 127554489745446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577896691)) (node (node (lf 13892968591) (lf 622627) (lf 13892968591) (lf 13892968591)) (node (lf 26941189333009) (lf 15570108479) (lf 26941189333009) (lf 26941189333009)) (node (lf 16577650839) (lf 111062620389426) (lf 16577650839) (lf 16577650839)) (lf 16846315739)) (node (node (lf 10268893331) (lf 1080943082922934288) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558569) (lf 114358336749576) (lf 35737953558569) (lf 35737953558569)) (lf 1990885) (lf 3260675)) (node (node (lf 121506572230805) (lf 954865381221548072) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663171) (lf 7674593222366639472676) (lf 1663171) (lf 1663171)) (lf 62129722712141) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 221207) (lf 138550143057966) (lf 221207) (lf 221207)) (node (lf 1477237857751449608) (lf 7674674287159932289060) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 7584211023)) (node (node (lf 1138699) (lf 13087473688) (lf 1138699) (lf 1138699)) (node (lf 57727112241189) (lf 12819005460) (lf 57727112241189) (lf 57727112241189)) (node (lf 14027440272) (lf 127554758180906) (lf 14027440272) (lf 14027440272)) (lf 16980549861)) (node (node (lf 936836693155233928) (lf 1080971124630487086) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 133603213631667) (lf 6272559592575707807752) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 8707908139066776682552) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 141304224653501)) (node (node (lf 101715094462613) (lf 1134990677303099416) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001394393267) (lf 9395634188) (lf 138001394393267) (lf 138001394393267)) (lf 7852564517) (lf 3490073))) (node (node (node (lf 1089541) (lf 3195235) (lf 1089541) (lf 1089541)) (node (lf 1826959) (lf 14630469696) (lf 1826959) (lf 1826959)) (node (lf 8634058124478159274122) (lf 8560226089090658467876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 70926084186217)) (node (node (lf 15944059559941) (lf 1335336) (lf 15944059559941) (lf 15944059559941)) (node (lf 57728185999369) (lf 12819152934) (lf 57728185999369) (lf 57728185999369)) (node (lf 8929206034056095482002) (lf 909830483788398640) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577880279)) (node (node (lf 14161240211) (lf 1080977171206242382) (lf 14161240211) (lf 14161240211)) (node (lf 16443187365) (lf 6789149491433807593480) (lf 16443187365) (lf 16443187365)) (node (lf 8389369933) (lf 114362765934666) (lf 8389369933) (lf 8389369933)) (lf 974959)) (node (node (lf 3959660571) (lf 117658213859356) (lf 3959660571) (lf 3959660571)) (node (lf 1423205656265465914) (lf 90169885884436) (lf 1423205656265465914) (lf 1423205656265465914)) (lf 16040911047) (lf 3424553))) (node (node (node (lf 4764803079) (lf 3539313) (lf 4764803079) (lf 4764803079)) (node (lf 319523) (lf 1080959575597350958) (lf 319523) (lf 319523)) (node (lf 12322920481182758518798) (lf 1098969576328527910) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 141303419347153)) (node (node (lf 1171471) (lf 131954482479144) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 14966784056) (lf 61026049810471) (lf 61026049810471)) (node (lf 134705007206549) (lf 990906273405468720) (lf 134705007206549) (lf 134705007206549)) (lf 17248886969)) (node (node (lf 10268876933) (lf 95667175669776) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957911) (lf 97865662087176) (lf 101717107957911) (lf 101717107957911)) (node (lf 193520221159456) (lf 129757942218856) (lf 193520221159456) (lf 193520221159456)) (lf 9445859000902036996286)) (node (node (lf 33537051025429) (lf 13825065000) (lf 33537051025429) (lf 33537051025429)) (node (lf 35737953509409) (lf 115458653700116) (lf 35737953509409) (lf 35737953509409)) (lf 7315742763) (lf 3424567))) (node (node (node (lf 1140924421) (lf 1335363) (lf 1140924421) (lf 1140924421)) (node (lf 30239724216359) (lf 9298140914424935563348) (lf 30239724216359) (lf 30239724216359)) (node (lf 62127843434573) (lf 9003056034351061729318) (lf 62127843434573) (lf 62127843434573)) (lf 16577880275)) (node (node (lf 26939175837705) (lf 14228414548) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695688721) (lf 15839518828) (lf 62125695688721) (lf 62125695688721)) (node (lf 14430150809) (lf 127555295051826) (lf 14430150809) (lf 14430150809)) (lf 16846119099)) (node (node (lf 12282159251) (lf 702645109048705048) (lf 12282159251) (lf 12282159251)) (node (lf 12416639129) (lf 129751499767816) (lf 12416639129) (lf 12416639129)) (lf 1990887) (lf 3326211)) (node (node (lf 88521223348365) (lf 131948912050216) (lf 88521223348365) (lf 88521223348365)) (node (lf 6912860231) (lf 765702099828031524) (lf 6912860231) (lf 6912860231)) (lf 13429788193594314408036) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 1319063) (lf 116560447045686) (lf 1319063) (lf 1319063)) (node (lf 58829174317131) (lf 9002839860469435924516) (lf 58829174317131) (lf 58829174317131)) (lf 7449731119)) (node (node (lf 5033517067) (lf 107212584878104) (lf 5033517067) (lf 5033517067)) (node (lf 31338833174537) (lf 1004417076045676564) (lf 31338833174537) (lf 31338833174537)) (node (lf 16107839632) (lf 11945787440) (lf 16107839632) (lf 16107839632)) (lf 2007253)) (node (node (lf 1812111379) (lf 954870335869190202) (lf 1812111379) (lf 1812111379)) (node (lf 12416606357) (lf 8117233999950018412552) (lf 12416606357) (lf 12416606357)) (node (lf 1810525) (lf 115461338054716) (lf 1810525) (lf 1810525)) (lf 139104664395965)) (node (node (lf 88520954912905) (lf 10469310492) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001260109995) (lf 97865930522636) (lf 138001260109995) (lf 138001260109995)) (lf 16443613413) (lf 3522845))) (node (node (node (lf 1409392645) (lf 3342691) (lf 1409392645) (lf 1409392645)) (node (lf 4362346525) (lf 14227767372) (lf 4362346525) (lf 4362346525)) (node (lf 59929625469003) (lf 8707908128071660404772) (lf 59929625469003) (lf 59929625469003)) (lf 62129722499121)) (node (node (lf 9887797105876965343236) (lf 107214061027368) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10994736874783047434250) (lf 14966669354) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135158293) (lf 13288128560) (lf 64327135158293) (lf 64327135158293)) (lf 16577650871)) (node (node (lf 46731190542357) (lf 1080983770423492698) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443023509) (lf 9002758780282980319240) (lf 16443023509) (lf 16443023509)) (node (lf 139103053766813) (lf 134153975529546) (lf 139103053766813) (lf 139103053766813)) (lf 2105583)) (node (node (lf 85232590957988797898440714) (lf 954848888547278876) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100906021021) (lf 93468420816916) (lf 139100906021021) (lf 139100906021021)) (lf 15503777959) (lf 3260715))) (node (node (node (lf 11208302727) (lf 3309941) (lf 11208302727) (lf 11208302727)) (node (lf 1368227) (lf 116553870311488) (lf 1368227) (lf 1368227)) (node (lf 131405666967751) (lf 7674674288259443916838) (lf 131405666967751) (lf 131405666967751)) (lf 1085498367919587536)) (node (node (lf 9731956875) (lf 11677491246) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971407) (lf 13289119814) (lf 131403384971407) (lf 131403384971407)) (node (lf 1540278906820018198) (lf 1044956066809086000) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 2056315)) (node (node (lf 14295408773) (lf 9664299024) (lf 14295408773) (lf 14295408773)) (node (lf 135801968418983) (lf 7305739390291907379208) (lf 135801968418983) (lf 135801968418983)) (node (lf 843877) (lf 9003056054142271029322) (lf 843877) (lf 843877)) (lf 8657969217)) (node (node (lf 51131384569877) (lf 16107044904) (lf 51131384569877) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 134150351650836) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 15906726091) (lf 3178813))) (node (node (node (lf 1677860873) (lf 10939924496) (lf 1677860873) (lf 1677860873)) (node (lf 88859811120682653817520134) (lf 860288693024784392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583965263) (lf 936842186350526506) (lf 7583965263) (lf 7583965263)) (lf 16309182643)) (node (node (lf 82209907356971112272592904) (lf 14631067738) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 62126769446929) (lf 1099000918181838922) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 108863999754296) (lf 1794139) (lf 1794139)) (lf 68727329366077)) (node (node (lf 14429905047) (lf 1134990677302902808) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 8707800026287440527368) (lf 1531963) (lf 1531963)) (lf 1925315) (lf 3244301)) (node (node (lf 103914386137229) (lf 131948912148520) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393151111) (lf 846766893926055972) (lf 118211393151111) (lf 118211393151111)) (lf 13429788193594314358860) (lf 3293515)))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 1335431) (lf 1335431)) (node (lf 1269911) (lf 12482871354) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 108862657576996) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16175194287)) (node (node (lf 13624254603) (lf 1080971123154092056) (lf 13624254603) (lf 13624254603)) (node (lf 26940786647049) (lf 1099000914557960212) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438002440724053245970) (lf 846777889042399280) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2023543)) (node (node (lf 5570453523) (lf 138549404860480) (lf 5570453523) (lf 5570453523)) (node (lf 16443220147) (lf 6936714436824497684488) (lf 16443220147) (lf 16443220147)) (node (lf 6241869853) (lf 134153036005436) (lf 6241869853) (lf 6241869853)) (lf 9445872513900345000124)) (node (node (lf 12416393365) (lf 1134992876326158364) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029082) (lf 111060070252556) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892455) (lf 3195173))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 270361) (lf 116562057658446) (lf 270361) (lf 270361)) (node (lf 59928820162573) (lf 6936741474914936373286) (lf 59928820162573) (lf 59928820162573)) (lf 111225898279995991998988336)) (node (node (lf 86321394720907) (lf 13086752808) (lf 86321394720907) (lf 86321394720907)) (node (lf 837765199679471754) (lf 1826864) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443416787) (lf 14764703792) (lf 16443416787) (lf 16443416787)) (lf 16577798329)) (node (node (lf 10182981046450943836164) (lf 85771570872336) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098979476094877844) (lf 828737101985349640) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1135028616763703452) (lf 134154378182736) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2056431)) (node (node (lf 14698127515) (lf 8855392004271011168284) (lf 14698127515) (lf 14698127515)) (node (lf 516155) (lf 990873288056373268) (lf 516155) (lf 516155)) (lf 7047258153) (lf 3211569))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 1315073083908046852) (lf 1080980466318344256) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 8781650092566125297862) (lf 7453331373773036159014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1990771)) (node (node (lf 11745222795) (lf 12483584058) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260750) (lf 14966980688) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650899) (lf 1099005860212703280) (lf 16577650899) (lf 16577650899)) (lf 16980599027)) (node (node (lf 1677910023) (lf 837748699823554576) (lf 1677910023) (lf 1677910023)) (node (lf 9076653869361651925142) (lf 103363220307976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 942187) (lf 2105585)) (node (node (lf 85837127663781805736280076) (lf 954858784151683112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 747687701318516772) (lf 581699) (lf 581699)) (lf 16846250187) (lf 3375425))) (node (node (node (lf 84122371432583) (lf 107212048007184) (lf 84122371432583) (lf 84122371432583)) (node (lf 819750800901554310) (lf 1004384090159480844) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436448785) (lf 97867943788586) (lf 5436448785) (lf 5436448785)) (lf 1675407238955417684)) (node (node (lf 114908697059465) (lf 16107724912) (lf 114908697059465) (lf 114908697059465)) (node (lf 11289920813158002606098) (lf 5460866824533992112136) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12765696388745191309338) (lf 120958627840056) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 139105067245805)) (node (node (lf 18143619751945) (lf 10201071640) (lf 18143619751945) (lf 18143619751945)) (node (lf 32439015923739) (lf 9003074032256896827400) (lf 32439015923739) (lf 32439015923739)) (lf 1597603) (lf 3457297)) (node (node (lf 6936696433977169445004) (lf 100067235512366) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575395639430) (lf 1044925280483147812) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1135039063399416036) (lf 3408207))))) (node (node (node (node (node (lf 286725) (lf 3342675) (lf 286725) (lf 286725)) (node (lf 8117414157133615890572) (lf 116559910174766) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7047094281) (lf 6936804524210208047140) (lf 7047094281) (lf 7047094281)) (lf 1957999)) (node (node (lf 83572078723204) (lf 1080971122617221136) (lf 83572078723204) (lf 83572078723204)) (node (lf 26940786663461) (lf 1004396185324437524) (lf 26940786663461) (lf 26940786663461)) (node (lf 7583965201) (lf 111062083518506) (lf 7583965201) (lf 7583965201)) (lf 16443662549)) (node (node (lf 720655664502898824) (lf 107214061174830) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550824083) (lf 7674476113383164837896) (lf 12550824083) (lf 12550824083)) (node (lf 121510733373595) (lf 8560226100085774745656) (lf 121510733373595) (lf 121510733373595)) (lf 141304224719085)) (node (node (lf 10330428900450345598984) (lf 131951596797976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124557991190806554) (lf 91268860657676) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 7047258149) (lf 3326229))) (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 1564823) (lf 13825065024) (lf 1564823) (lf 1564823)) (node (lf 981897982089117834) (lf 127554355527716) (lf 981897982089117834) (lf 981897982089117834)) (lf 16040714415)) (node (node (lf 13624500363) (lf 1080971123422527516) (lf 13624500363) (lf 13624500363)) (node (lf 31339370061833) (lf 1004413778584485924) (lf 31339370061833) (lf 31339370061833)) (node (lf 8043744303020015894674) (lf 1062950674377408560) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023655)) (node (node (lf 12013723795) (lf 138549404860492) (lf 12013723795) (lf 12013723795)) (node (lf 12685090965) (lf 8707601867903835865096) (lf 12685090965) (lf 12685090965)) (node (lf 6241820749) (lf 127556637229126) (lf 6241820749) (lf 6241820749)) (lf 1056879)) (node (node (lf 1269787) (lf 10469605404) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 129751768203276) (lf 68723839311931) (lf 68723839311931)) (lf 16040927463) (lf 3162407))) (node (node (node (lf 738671712145571973) (lf 3457393) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10805813393) (lf 131956025983066) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 909818389160394790) (lf 1695823) (lf 1695823)) (lf 132507192074449)) (node (node (lf 85771571798154) (lf 117660831105064) (lf 85771571798154) (lf 85771571798154)) (node (lf 1433647) (lf 12819251250) (lf 1433647) (lf 1433647)) (node (lf 16443482325) (lf 936859778536783920) (lf 16443482325) (lf 16443482325)) (lf 16443580601)) (node (node (lf 14295408787) (lf 79169937801232) (lf 14295408787) (lf 14295408787)) (node (lf 93696104730989123407855638) (lf 1044909887320358920) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827031) (lf 127558113624156) (lf 1827031) (lf 1827031)) (lf 2023615)) (node (node (lf 14698373275) (lf 12482723880) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 108861583835156) (lf 1564847) (lf 1564847)) (lf 131957033582820) (lf 3309875))) (node (node (node (lf 13745036271623) (lf 3383707) (lf 13745036271623) (lf 13745036271623)) (node (lf 15369281669) (lf 1135023662652096588) (lf 15369281669) (lf 15369281669)) (node (lf 1712209) (lf 129753513033766) (lf 1712209) (lf 1712209)) (lf 16846332147)) (node (node (lf 7600842263877932630150) (lf 1335372) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688745) (lf 15570821224) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804116164807) (lf 114361155321906) (lf 135804116164807) (lf 135804116164807)) (lf 16846315707)) (node (node (lf 10268893319) (lf 7822347307946563190800) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 115457848393736) (lf 35737953558553) (lf 35737953558553)) (lf 1876163) (lf 3285391)) (node (node (lf 103914386186381) (lf 1135009369000722472) (lf 103914386186381) (lf 103914386186381)) (node (lf 1728707) (lf 8560036937906308562980) (lf 1728707) (lf 1728707)) (lf 68727060930637) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 221199) (lf 102266795671606) (lf 221199) (lf 221199)) (node (lf 180326886932488) (lf 7748461263454904713252) (lf 180326886932488) (lf 180326886932488)) (lf 7584210991)) (node (node (lf 2885787659) (lf 878297595049787416) (lf 2885787659) (lf 2885787659)) (node (lf 31339370061863) (lf 14966489108) (lf 31339370061863) (lf 31339370061863)) (node (lf 131955422773392) (lf 129753781469226) (lf 131955422773392) (lf 131955422773392)) (lf 16980549845)) (node (node (lf 936836693155217544) (lf 927848737836482614) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8929061901273685835922) (lf 6567707497755597504520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 108864268189756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224522429)) (node (node (lf 10268893333) (lf 981868287690899480) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 936825693676109836) (lf 103916399583387) (lf 103916399583387)) (lf 15906709733) (lf 3277083))) (node (node (node (lf 872488965) (lf 3228003) (lf 872488965) (lf 872488965)) (node (lf 8191210140627507527822) (lf 16107044928) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132727140427) (lf 8707800041680603316260) (lf 51132727140427) (lf 51132727140427)) (lf 62129722695761)) (node (node (lf 42333143965709) (lf 548904) (lf 42333143965709) (lf 42333143965709)) (node (lf 89464347826477860678582280) (lf 14966636582) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1744981) (lf 936852081955274800) (lf 1744981) (lf 1744981)) (lf 16577880247)) (node (node (lf 14161436819) (lf 1080977173353726030) (lf 14161436819) (lf 14161436819)) (node (lf 16443187349) (lf 91268592222216) (lf 16443187349) (lf 16443187349)) (node (lf 6241755165) (lf 120959835799626) (lf 6241755165) (lf 6241755165)) (lf 14093889000144529899582)) (node (node (lf 6107144219) (lf 119857237147676) (lf 6107144219) (lf 6107144219)) (node (lf 1423205656064114716) (lf 8707601874500905631764) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 16040911015) (lf 3162411))) (node (node (node (lf 4765048839) (lf 3178869) (lf 4765048839) (lf 4765048839)) (node (lf 352291) (lf 1135007169977516086) (lf 352291) (lf 352291)) (node (lf 114912858300615) (lf 6936777503711955402790) (lf 114912858300615) (lf 114912858300615)) (lf 141303419314385)) (node (node (lf 3154255887) (lf 138549404860456) (lf 3154255887) (lf 3154255887)) (node (lf 91277957943849737030778894) (lf 936853738202202168) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1098999269653364884) (lf 1044949469739221040) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2105529)) (node (node (lf 14295441557) (lf 100065222246416) (lf 14295441557) (lf 14295441557)) (node (lf 101717107859607) (lf 7748434226463977652232) (lf 101717107859607) (lf 101717107859607)) (node (lf 193522637176864) (lf 134155988795496) (lf 193522637176864) (lf 193522637176864)) (lf 1056893)) (node (node (lf 33537051025421) (lf 14227767336) (lf 33537051025421) (lf 33537051025421)) (node (lf 70922862534705) (lf 120956211920916) (lf 70922862534705) (lf 70922862534705)) (lf 7181262891) (lf 3522871))) (node (node (node (lf 1677795333) (lf 878285499884830736) (lf 1677795333) (lf 1677795333)) (node (lf 56628540153895) (lf 9298239993616737894484) (lf 56628540153895) (lf 56628540153895)) (node (lf 663631) (lf 801734195516145706) (lf 663631) (lf 663631)) (lf 16577880243)) (node (node (lf 44533509398541) (lf 14228676692) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416572945) (lf 16376127604) (lf 35737416572945) (lf 35737416572945)) (node (lf 1761433) (lf 129754318340146) (lf 1761433) (lf 1761433)) (lf 9298289549712696230074)) (node (node (lf 14429642899) (lf 10200875032) (lf 14429642899) (lf 14429642899)) (node (lf 1515703) (lf 134149546344456) (lf 1515703) (lf 1515703)) (lf 1892547) (lf 3211529)) (node (node (lf 121506840682645) (lf 138546787123240) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834057990151) (lf 8707628904894762926116) (lf 47834057990151) (lf 47834057990151)) (lf 13429734148749317144652) (lf 3424585)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 1319055) (lf 117659958689846) (lf 1319055) (lf 1319055)) (node (lf 43435877294091) (lf 103365099356196) (lf 43435877294091) (lf 43435877294091)) (lf 16175194347)) (node (node (lf 9597722763) (lf 927848735823216664) (lf 9597722763) (lf 9597722763)) (node (lf 57728185999399) (lf 1004418175557320724) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728595) (lf 936846584397054000) (lf 1728595) (lf 1728595)) (lf 139104664461525)) (node (node (lf 3422724115) (lf 1080971125435793466) (lf 3422724115) (lf 3422724115)) (node (lf 16443187379) (lf 6125057697579801018376) (lf 16443187379) (lf 16443187379)) (node (lf 6241869909) (lf 120958896275516) (lf 6241869909) (lf 6241869909)) (lf 139104127525053)) (node (node (lf 10805780629) (lf 837755296490520604) (lf 10805780629) (lf 10805780629)) (node (lf 138001260044443) (lf 101164465455116) (lf 138001260044443) (lf 138001260044443)) (lf 15906676901) (lf 3359007))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 270365) (lf 14630469708) (lf 270365) (lf 270365)) (node (lf 51132458688525) (lf 9003056033251550101540) (lf 51132458688525) (lf 51132458688525)) (lf 62129454063665)) (node (node (lf 9887797112474236461066) (lf 107214597963816) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 10994736881380117200906) (lf 105015708942384) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045589) (lf 13556596784) (lf 64327672045589) (lf 64327672045589)) (lf 16577896681)) (node (node (lf 10182728842672787832836) (lf 1135026963804553306) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 846777896962130068) (lf 765686706665242632) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 139103053717661) (lf 120960238452816) (lf 139103053717661) (lf 139103053717661)) (lf 2105567)) (node (node (lf 10537361555) (lf 981870486714155036) (lf 10537361555) (lf 10537361555)) (node (lf 16980091037) (lf 846758097833033748) (lf 16980091037) (lf 16980091037)) (lf 9076870068535266164902) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 1400995) (lf 119852807848000) (lf 1400995) (lf 1400995)) (node (lf 114912858267791) (lf 8560118003799113007142) (lf 114912858267791) (lf 114912858267791)) (lf 1153054011731837136)) (node (node (lf 9731956871) (lf 13087653934) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 14966898758) (lf 131403384938639) (lf 131403384938639)) (node (lf 1540295949585891350) (lf 1062970465587003440) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 8389615707)) (node (node (lf 7822122132367603810436) (lf 116557896908816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968418967) (lf 7674674271766769500168) (lf 135801968418967) (lf 135801968418967)) (node (lf 876645) (lf 9003074085033454960744) (lf 876645) (lf 876645)) (lf 1056833)) (node (node (lf 51131384569869) (lf 16912449576) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288176160) (lf 8560226080294565445652) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 15906726059) (lf 3244349))) (node (node (node (lf 2751602697) (lf 13087408144) (lf 2751602697) (lf 2751602697)) (node (lf 100617059360903) (lf 12818907144) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465169) (lf 990885382684278826) (lf 5436465169) (lf 5436465169)) (lf 9224480056519836713138)) (node (node (lf 82209907429036952849072136) (lf 14631329882) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11216124826914795094032) (lf 1004418179583852624) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 51133398278219) (lf 111063023042616) (lf 51133398278219) (lf 51133398278219)) (lf 68727329235005)) (node (node (lf 7896026202252887867526) (lf 95667712540696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064487979) (lf 9002956938666584981512) (lf 33539064487979) (lf 33539064487979)) (lf 1925283) (lf 3293453)) (node (node (lf 121506572181645) (lf 138546787221544) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575865442498) (lf 11006246948) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 139104396091627) (lf 3342667)))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 1597575) (lf 1597575)) (node (lf 1269903) (lf 116560715481146) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 111061680865316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16040943823)) (node (node (lf 11476787339) (lf 10940022812) (lf 11476787339) (lf 11476787339)) (node (lf 57727649128485) (lf 105014366699556) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438020455122562727954) (lf 12348489776) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 7986896951)) (node (node (lf 10134659219) (lf 113260637044812) (lf 10134659219) (lf 10134659219)) (node (lf 12013838485) (lf 90169080578056) (lf 12013838485) (lf 12013838485)) (node (lf 68725718605909) (lf 8707908141265799938108) (lf 68725718605909) (lf 68725718605909)) (lf 9445872513899808129212)) (node (node (lf 101715631349897) (lf 95667980976156) (lf 101715631349897) (lf 101715631349897)) (node (lf 9224227824150619963546) (lf 114358605185036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7986815079) (lf 3227941))) (node (node (node (lf 11074084997) (lf 3260781) (lf 11074084997) (lf 11074084997)) (node (lf 4362346513) (lf 131955220676686) (lf 4362346513) (lf 4362346513)) (node (lf 59929625468941) (lf 801731996492890150) (lf 59929625468941) (lf 59929625468941)) (lf 111225898279995991730552880)) (node (node (lf 86321394720901) (lf 13086851112) (lf 86321394720901) (lf 86321394720901)) (node (lf 1053944579064422562) (lf 122609103093808) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14295916693) (lf 15570108464) (lf 14295916693) (lf 14295916693)) (lf 2023609)) (node (node (lf 10182981046451145187332) (lf 6862891436130552741904) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1098981675118133396) (lf 846751500763267080) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 138553297944732) (lf 120960372670546) (lf 138553297944732) (lf 138553297944732)) (lf 2056415)) (node (node (lf 12550627475) (lf 9298113862040845713436) (lf 12550627475) (lf 12550627475)) (node (lf 516151) (lf 1062930883168043028) (lf 516151) (lf 516151)) (lf 7584161833) (lf 3162419))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (node (lf 1315106069458231330) (lf 981897974504865868) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8191291231262545068174) (lf 108862791794726) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7852679251)) (node (node (lf 13892706443) (lf 13087752250) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664227982) (lf 14966997074) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134423) (lf 101167015591986) (lf 14430134423) (lf 14430134423)) (lf 16980599019)) (node (node (lf 3691192343) (lf 9297996761853464100880) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 8117414143935113560072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 106994141370981130044981282) (lf 3162371)) (node (node (lf 85837127663780156267462668) (lf 1080959575597105192) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 614467) (lf 6789149506826970382372) (lf 614467) (lf 614467)) (lf 16846250155) (lf 3408193))) (node (node (node (lf 84122371432581) (lf 927831143100301328) (lf 84122371432581) (lf 84122371432581)) (node (lf 1035927981531652258) (lf 9395757068) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7583965261) (lf 7674674290458467172394) (lf 7583965261) (lf 7583965261)) (lf 1675403390463279188)) (node (node (lf 88520417976457) (lf 16912769148) (lf 88520417976457) (lf 88520417976457)) (node (lf 11289920815357025861650) (lf 6051162634893771505672) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733439179) (lf 127555697705016) (lf 121510733439179) (lf 121510733439179)) (lf 139105067245789)) (node (node (lf 31338296188949) (lf 10201169944) (lf 31338296188949) (lf 31338296188949)) (node (lf 67623924949035) (lf 666609713886167052) (lf 67623924949035) (lf 67623924949035)) (lf 8929278100447367282850) (lf 3490065)) (node (node (lf 8117288054694580748428) (lf 102266258800686) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8486466157489704943750) (lf 1062939679261065252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 131957302051044) (lf 3440975))))) (node (node (node (node (node (lf 155655) (lf 3375445) (lf 155655) (lf 155655)) (node (lf 270363) (lf 117659421818926) (lf 270363) (lf 270363)) (node (lf 180326886932550) (lf 101166076067876) (lf 180326886932550) (lf 180326886932550)) (lf 7584211051)) (node (node (lf 83572548509830) (lf 107212584583192) (lf 83572548509830) (lf 83572548509830)) (node (lf 31338833174565) (lf 122605479002132) (lf 31338833174565) (lf 31338833174565)) (node (lf 132505178595473) (lf 115460130095146) (lf 132505178595473) (lf 132505178595473)) (lf 2007283)) (node (node (lf 936828446616682632) (lf 927848737299611694) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308986035) (lf 8117197971152999383048) (lf 16308986035) (lf 16308986035)) (node (lf 138003407855819) (lf 8707800052675719594040) (lf 138003407855819) (lf 138003407855819)) (lf 141304224719069)) (node (node (lf 10330428900450345582600) (lf 138548666662936) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103916399648939) (lf 93467883945996) (lf 103916399648939) (lf 103916399648939)) (lf 7852630117) (lf 3375385))) (node (node (node (lf 1597587) (lf 3539297) (lf 1597587) (lf 1597587)) (node (lf 1826967) (lf 14227767360) (lf 1826967) (lf 1826967)) (node (lf 1053955576127045770) (lf 129753378816036) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8855513644349823500462)) (node (node (lf 1155085) (lf 1134996726765027356) (lf 1155085) (lf 1155085)) (node (lf 57728186064937) (lf 1004418176631062564) (lf 57728186064937) (lf 57728186064937)) (node (lf 8929188018558074372242) (lf 12616958000) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2023639)) (node (node (lf 14161207443) (lf 138551552344140) (lf 14161207443) (lf 14161207443)) (node (lf 16443220153) (lf 9002749773083725561864) (lf 16443220153) (lf 16443220153)) (node (lf 8389369941) (lf 129755660517446) (lf 8389369941) (lf 8389369941)) (lf 1007735)) (node (node (lf 1946378259) (lf 113260167282716) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860061) (lf 134149814779916) (lf 68723570860061) (lf 68723570860061)) (lf 15638257863) (lf 3211559))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 10805780625) (lf 138554572243056) (lf 10805780625) (lf 10805780625)) (node (lf 44535523139655) (lf 936839987327270950) (lf 44535523139655) (lf 44535523139655)) (lf 141303419347177)) (node (node (lf 85771370446980) (lf 119859854393384) (lf 85771370446980) (lf 85771370446980)) (node (lf 26941189349415) (lf 14966734898) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832803989) (lf 1044946171204288560) (lf 14832803989) (lf 14832803989)) (lf 2007225)) (node (node (lf 86321931657349) (lf 954842291477217296) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 1062924286098276360) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 129757136912476) (lf 1827023) (lf 1827023)) (lf 1958111)) (node (node (lf 8043618171440365453450) (lf 524328) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222010417) (lf 111060607123476) (lf 35738222010417) (lf 35738222010417)) (lf 1925227) (lf 3326259))) (node (node (node (lf 1140924423) (lf 3539327) (lf 1140924423) (lf 1140924423)) (node (lf 125355399856260) (lf 1135026961187029068) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436465229) (lf 134151559610406) (lf 5436465229) (lf 5436465229)) (lf 16443662547)) (node (node (lf 1187857) (lf 622659) (lf 1187857) (lf 1187857)) (node (lf 35737416622097) (lf 15571083368) (lf 35737416622097) (lf 35737416622097)) (node (lf 9076798001593970114710) (lf 115460666966066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250203)) (node (node (lf 12282175639) (lf 8855391997673941401616) (lf 12282175639) (lf 12282175639)) (node (lf 31339772715033) (lf 120955406614536) (lf 31339772715033) (lf 31339772715033)) (lf 1876131) (lf 3293443)) (node (node (lf 121506572230797) (lf 5100797992) (lf 121506572230797) (lf 121506572230797)) (node (lf 1630279) (lf 8707610890496253411364) (lf 1630279) (lf 1630279)) (lf 68726792429645) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3473751) (lf 1138821) (lf 1138821)) (node (lf 10551816850932691550222) (lf 12214337590) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1663051) (lf 8560118002699601379364) (lf 1663051) (lf 1663051)) (lf 7449960495)) (node (node (lf 5033271307) (lf 878301993096364056) (lf 5033271307) (lf 5033271307)) (node (lf 26940786663433) (lf 1004411578487455764) (lf 26940786663433) (lf 26940786663433)) (node (lf 131955422773392) (lf 134151828045866) (lf 131955422773392) (lf 131955422773392)) (lf 2072821)) (node (node (lf 1204243) (lf 1080971125167358006) (lf 1204243) (lf 1204243)) (node (lf 12685090995) (lf 6936642379230459625480) (lf 12685090995) (lf 12685090995)) (node (lf 9224371956933029609626) (lf 111063291478076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139104664527069)) (node (node (lf 101715094462601) (lf 1134990677303197720) (lf 101715094462601) (lf 101715094462601)) (node (lf 138001394393259) (lf 990868890009862156) (lf 138001394393259) (lf 138001394393259)) (lf 16443580645) (lf 3391773))) (node (node (node (lf 1409359877) (lf 3260771) (lf 1409359877) (lf 1409359877)) (node (lf 1318945) (lf 16912449600) (lf 1318945) (lf 1318945)) (node (lf 59928820162635) (lf 8560235096289913225252) (lf 59928820162635) (lf 59928820162635)) (lf 62129722695729)) (node (node (lf 9887580933094851559428) (lf 1597480) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1400875) (lf 1099000915765919782) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 990895278289027120) (lf 64327672045651) (lf 64327672045651)) (lf 16577781975)) (node (node (lf 7748434236364146507923) (lf 1080980471888609364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12684927125) (lf 8560036922513145774088) (lf 12684927125) (lf 12684927125)) (node (lf 8389369885) (lf 127556905664586) (lf 8389369885) (lf 8389369885)) (lf 2105595)) (node (node (lf 3959644171) (lf 131951865233436) (lf 3959644171) (lf 3959644171)) (node (lf 12685107357) (lf 747678905225494548) (lf 12685107357) (lf 12685107357)) (lf 16577781959) (lf 3195179))) (node (node (node (lf 9597689991) (lf 3228021) (lf 9597689991) (lf 9597689991)) (node (lf 417827) (lf 1080966172667019322) (lf 417827) (lf 417827)) (node (lf 131405666967755) (lf 97867675353126) (lf 131405666967755) (lf 131405666967755)) (lf 9445818464107210014928)) (node (node (lf 5301739535) (lf 138551552344104) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 12819333180) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1062963868517138480) (lf 1761367) (lf 1761367)) (lf 1908921)) (node (node (lf 10537312389) (lf 102264245534736) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 9002812823478508863496) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337443753263136) (lf 134156257230956) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 8658067521)) (node (node (lf 33537050976269) (lf 14362001448) (lf 33537050976269) (lf 33537050976269)) (node (lf 96716463925156082222497824) (lf 127553281785876) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 16040960235) (lf 3359035))) (node (node (node (lf 2751537157) (lf 734172510832263184) (lf 2751537157) (lf 2751537157)) (node (lf 88859811120685952419553314) (lf 860277697908342792) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7583965263) (lf 846770192460939306) (lf 7583965263) (lf 7583965263)) (lf 16846315731)) (node (node (lf 26940249612297) (lf 14362632278) (lf 26940249612297) (lf 26940249612297)) (node (lf 62126769446953) (lf 16376389748) (lf 62126769446953) (lf 62126769446953)) (node (lf 1745049) (lf 134152364916786) (lf 1745049) (lf 1745049)) (lf 2072701)) (node (node (lf 12282159239) (lf 927825091356852248) (lf 12282159239) (lf 12282159239)) (node (lf 12416639129) (lf 9002920909869565952008) (lf 12416639129) (lf 12416639129)) (lf 1892515) (lf 3293449)) (node (node (lf 103914654638221) (lf 116553870311464) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217821735768159698950) (lf 801730896981262372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13429788193594314408012) (lf 3457353)))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (node (lf 1564833) (lf 131953610063926) (lf 1564833) (lf 1564833)) (node (lf 58829979607051) (lf 8560136017098110894116) (lf 58829979607051) (lf 58829979607051)) (lf 16175194343)) (node (node (lf 10403029131) (lf 963859940656201752) (lf 10403029131) (lf 10403029131)) (node (lf 57727112241161) (lf 1004423673115541524) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033618231379) (lf 990889780730806320) (lf 50033618231379) (lf 50033618231379)) (lf 16980549861)) (node (node (lf 5570207763) (lf 131952334995520) (lf 5570207763) (lf 5570207763)) (node (lf 12685041829) (lf 738665108900970504) (lf 12685041829) (lf 12685041829)) (node (lf 6241869901) (lf 127555966140476) (lf 6241869901) (lf 6241869901)) (lf 9445872513900345131228)) (node (node (lf 101715094446217) (lf 85766202261532) (lf 101715094446217) (lf 101715094446217)) (node (lf 7010609527555859234970) (lf 103363488743436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16443547813) (lf 3490079))) (node (node (node (lf 2483200005) (lf 3178861) (lf 2483200005) (lf 2483200005)) (node (lf 2214797329) (lf 16107044940) (lf 2214797329) (lf 2214797329)) (node (lf 59928551710733) (lf 9003074047650059616292) (lf 59928551710733) (lf 59928551710733)) (lf 111225898279995991999184976)) (node (node (lf 9887797112474035109892) (lf 107214866432040) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 102816082649227) (lf 122608163455024) (lf 102816082649227) (lf 102816082649227)) (node (lf 1531287651155091538) (lf 13959299120) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 2023669)) (node (node (lf 10182981046451145187346) (lf 1135039060579942512) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1098981675520901284) (lf 93467615510536) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 138553297944788) (lf 127557308317776) (lf 138553297944788) (lf 138553297944788)) (lf 2105535)) (node (node (lf 10537361547) (lf 1134992876326453276) (lf 10537361547) (lf 10537361547)) (node (lf 138551150198940) (lf 9932505108) (lf 138551150198940) (lf 138551150198940)) (lf 1908841) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 1466531) (lf 131948912148544) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 8707691956389057855526) (lf 131405532717255) (lf 131405532717255)) (lf 1153054011731804368)) (node (node (lf 11745239183) (lf 12215148598) (lf 11745239183) (lf 11745239183)) (node (lf 855780147877691534) (lf 13557555274) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1540295949585793046) (lf 1098999263142838320) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 8389615675)) (node (node (lf 1237015) (lf 131951059927056) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8560117987306438590472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 942181) (lf 2105597)) (node (node (lf 85837127537679366701088780) (lf 837765192095219752) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268019740704) (lf 8707800032884510294036) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16040943819) (lf 3277117))) (node (node (node (lf 2751668233) (lf 89619861864464) (lf 2751668233) (lf 2751668233)) (node (lf 127005875364007) (lf 14966390792) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434513) (lf 1044928579018031146) (lf 62127843434513) (lf 62127843434513)) (lf 2007157)) (node (node (lf 79724190736521) (lf 16107462768) (lf 79724190736521) (lf 79724190736521)) (node (lf 1466419) (lf 1062972121565462608) (lf 1466419) (lf 1466419)) (node (lf 12765561280206010400794) (lf 114361557975096) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 114852675792889672658288700)) (node (node (lf 1253401) (lf 100065759117336) (lf 1253401) (lf 1253401)) (node (lf 33539064487963) (lf 8707908112678497615880) (lf 33539064487963) (lf 33539064487963)) (lf 1990851) (lf 3326221)) (node (node (lf 121508719730837) (lf 1080977167783411752) (lf 121508719730837) (lf 121508719730837)) (node (lf 963883583311200390) (lf 909817289648767012) (lf 963883583311200390) (lf 963883583311200390)) (lf 139104396091621) (lf 3391821)))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 1204363) (lf 1204363)) (node (lf 1564827) (lf 131953878499386) (lf 1564827) (lf 1564827)) (node (lf 129207314800843) (lf 114360215797796) (lf 129207314800843) (lf 129207314800843)) (lf 16040943791)) (node (node (lf 13624270987) (lf 13087506460) (lf 13624270987) (lf 13624270987)) (node (lf 31338833158153) (lf 122606552743972) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410953392339) (lf 909828284765110320) (lf 120410953392339) (lf 120410953392339)) (lf 7986798647)) (node (node (lf 10403094675) (lf 113262784528460) (lf 10403094675) (lf 10403094675)) (node (lf 16443138213) (lf 7674584199774221926408) (lf 16443138213) (lf 16443138213)) (node (lf 51133398294557) (lf 111063962566726) (lf 51133398294557) (lf 51133398294557)) (lf 9335178535360133824700)) (node (node (lf 10805780617) (lf 100066027552796) (lf 10805780617) (lf 10805780617)) (node (lf 9224227823600260169882) (lf 115458116829196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7047274567) (lf 3260709))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (node (lf 270353) (lf 117661971955796) (lf 270353) (lf 270353)) (node (lf 12249052440094493458444) (lf 828753594659766310) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 111225898279994892218925104)) (node (node (lf 702640716170477700) (lf 113262784528424) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053937981793255562) (lf 122609640030256) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134705007206611) (lf 15838576688) (lf 134705007206611) (lf 134705007206611)) (lf 17248985321)) (node (node (lf 86321931657363) (lf 702640711002193936) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098981675520786580) (lf 9127198728) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1135028616763703452) (lf 127557442535506) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2056383)) (node (node (lf 14698111123) (lf 9298140883638609985564) (lf 14698111123) (lf 14698111123)) (node (lf 516143) (lf 97866467393556) (lf 516143) (lf 516143)) (lf 13282160193960349040680) (lf 3195187))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 10773348921001831055364) (lf 1080977167783411788) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8781650092566125297806) (lf 114360350015526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7852679219)) (node (node (lf 11745222791) (lf 1335360) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959233624260750) (lf 14765514844) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650887) (lf 103366038880306) (lf 16577650887) (lf 16577650887)) (lf 16980599003)) (node (node (lf 5838675991) (lf 1134986279256588304) (lf 5838675991) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 108860778528776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892581) (lf 3187075)) (node (node (lf 85837127663781805736230924) (lf 1135007169977434152) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 680003) (lf 6936723459416915230756) (lf 680003) (lf 680003)) (lf 15772246187) (lf 3440961))) (node (node (node (lf 684626317392527492) (lf 927848735286345744) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035923583015338118) (lf 12818939916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436448785) (lf 103365502009386) (lf 5436448785) (lf 5436448785)) (lf 13724936101522781798484)) (node (node (lf 114908697043081) (lf 16912449603) (lf 114908697043081) (lf 114908697043081)) (node (lf 12550856883) (lf 630578717843881992) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139091) (lf 129754720993336) (lf 138003542139091) (lf 138003542139091)) (lf 139105067180253)) (node (node (lf 31337759285257) (lf 113259898847256) (lf 31337759285257) (lf 31337759285257)) (node (lf 94902964506261946789871642) (lf 81373255860236) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1876069) (lf 3178773)) (node (node (lf 8117414157133615939732) (lf 11677466670) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047094343) (lf 1098968476816900132) (lf 7047094343) (lf 7047094343)) (lf 138554573168874) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p26668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xafa15ec255057910ae1f1842a884b0f8c212442387c6108a22ec54708b9116e2a3845a88c3151c230435987860d621aec3c306b90d7e1e1835e89470f94251439f87820e7a1ccc3c107310e5e1e083968503094c140427d84a609f2141c25305050b0612a82c09abf02746af44ab87ca12aa252c3e5094909ee129827a87f70f841fd44e78a8a139a1abc3c306ad0d6e1e1835a861b095c18642c384aa0b0a1fcc3e107f10fd61f083f487ef0f841fb442787c6109a214c3e3085112a61f284a88a23150c288450d8a861432285c5430a15143e2a1850e99ff0f8c67f43fd87c20ff273bc36f1ca938de2ca8dde9c4b0f947124e0f84aa383a2bdc57b1c6d365e1e18d968be7094c2f94e758c36195a739c11505f637bc09d4e71821639be02b827e9cdb0604735c81f0f13215c3c442db84f60a042d682da8f57215c3d547cb90ae1f2a734c61b0ca1399e123810a9c9f393c6334e658f06214a731c0571cb609fa730c5b10b521b4272fc5f50bee15f216ac74b05aa08b21fec05f0b660ff272ec2570dc21b6c1864e5b81be036c0144e59802a15940644e578ada007413f4e5587861aa40b3835a97771d542a64b8f977632bc0e78b8e9c8b1d542948133160237647224e5387463932728c6df0a661c6a253c3e5094d393e63084b3176139362948e389c970f1406b80889c93094401e8e270abe0322723c2510b52379400682809c8b08cc1d181ab03b134f62598d3c9c8712cc69f4e418386034c11647938fce1e4a71cc2411c7138fe0d886d9092e13e271ec247034538ee370839896bb30845d584b118452c4e30b86150af92c1e1e1816706ad2c0611a85290a992bee5808b0703a6075457d4b079626073c5834b01961e2c040e88b5c894f19cc09684a69c731d542a68dbf07a913de0d6849709ed38de2b6801d05010e6e1e0839a9c6b084410d81a29c6700f4029807e8f6f172c046855d056620cc3ec87b69c63086411381a29c5f048c2544e2d802a007403f4e2b9c46389a714c30d00520adc0e0839c9c4f014c1404e258a8615142514e238b6216b43a542fb849e0bea710c2430345387e1f28123094d3876370839a9b6b1d646da4e1b87ca129a3b7c8190edd386601d81990109385e1f085a707f1385612985a904f90e761e0839c9c270f04370839c9c2306e41004e0f8bbe029416042dd878a0b72706c2d91c17188c30f857c9c13093404682b49c0f2e845d284331735381621c84311a591da61ee85cd0ed23802701c4351a8d3806126809305691e0e40c87828f0b1f643c24dff8ad215ac3764d618b6635826fec58d0b52375a6fdc74f07a537e63a884850a9d37de2c380311b3937d62c386f30be137ce2c485cb049a023413182b31be31eb43cc4def821a1dfa6f6cdd70eae1d2a6f5c6bb0d961d2a3dec0930565043642c87bc820f043410a81069bd337a42c585891a9d37a661385871851379e09684aa868b0ef41a24de58b2203226ddc3b91b75378e1a48d609bc316446efc0410191377604d84249bb715140b68029036a08b23dcc8650f71075e2a781d71bb320743c7c85f0f1d375e36e86db0af937564d28dd38a3628d2133c0d7021503261288266818b031400780c884ff094c13f4dd18136109a6b0c2531ac1373669c8dcd1a55373e2ed842708460084371857c9b9b10dc5ce4dcb8c1a0b9431e445f8a8e038c22f4dc9813610a26e3c7570e961b6c2ed857c9b8b16342e985fc9b8709046dd8dc18a9e36fe3f18823904a208a6dec3bd06c636ee12083d69b7300fc6bd80289b6f0f043748db58c2a1d2a102c54307821bac3a54203840608441024da38aba368c2f842618b0a09823b6c79b10b61db26d9c61b0ca936c607f80c08a7f072429f4daf8dc21d2a6d6c83b0f3936ae38a85fe9b530a7412f4da78aca157c1fc4da58aba368e41b88591051098e124803504c536860fb853e9b3f17242f64d9d8492098a41dc8551075366e0f780fd017d3666379867e9b2f1acc0b9835a9b2b18a42464d93832606241164d918c8e19043a54d8f8966045c09d4d8d8b16098a6c5c235041e15343ca88651035362609d8d878f3e1e0642187808fe31fc442c87709b0b1ad435f874a9b07186432a4d81842a084c16e874106b9022630d82dc810f022400680869aff1ae4364874a8cb30f8c6bf45f38b520d3402d82808bdf17cc2aa85ee8ca7194c39986589aff177c05284269afb1ba41cc4d7b823e0474116445f8c4a117a6bcc3c50c4a0b726bbc3c505b51c862a3862508c51c7e38f872f0e411fae2a3845e8fd320643f547c390b21fc23afc75f0fd1001600280030f851eb642c87ac906b05a411648038b96172464247658eca200a3b0c76110691f0e1ba865f05f91efe3b287c28f4f1e9c42d87be8ed310643b487b49aeb17c46b9c7f110b220da6b8c85b0f4d35be2c885951a951fce2c78c2885af0f1416b47698ed21fca3d2c8590f4935b63e087b190aa1ec23bdc8210c07211c3bd416d82da05c401445ff8c0615842ff4d6b82de05ac0144d6982ca058c0144d678dbe06ec2864d65819a0b9c07a4d638caa163432b4d6180be0a021eac3b907a9357e12982cf0575342e31a86331a153576109821b040133fe0db81bb085133d667a843719fd097e124825e9ab712044b1c4790906258a6acc05700b608b26abc24107a5) (q (ReplayFast.packedGroup 6 0xa26a8c517082211a46a84f478eaa3d1611f84830aa13d0e3508161068d3d0629781da84cb031c1328dde9e7f33645bb829b18653cf614f8bfa8f2714bc1d387929e773cec79e8c0f0536328a79ec2a905462fc279dcb3b16ae0a7458c47cd8f9a209a79ccd6b00520c041ad4db9813209546dc4f378132031a79ac17309cd3cce11d8184942b05740af8a149a5b381c42d8d2c9e6304ac093822c9bab16f420549bf9baa14ac2968517137d3cbe4c385e513093cb623184889e57080470881b705813ca60e889a4937b14ac296852513793c9e00780849e4b003c00b80849d8708ec7614f23801a005c0634f2183720ebc0fd4f1f878206e41164f1d83720e7278dc72f0dca1ba46b1857c9e33189407184609e2f026478ac5d5057d384e1d98e129d2709047494ebf81be09d416e40f5847e3afc07a4f13807202fa781c6251e053c462ee82c09e1f0bac31d4f0d80760202785c7ff10413c260af820e8e5b1f343964f0789561332782ce5b05b93c0e07182dc9e0306e40ff4ec988be383c71547fd9d921ff277fc1bf04591e4e0d586d70f26076a6e1c0490b42370a1c0c3bb0f9e1dac1c0815705ee0d6a77ec21d0a1d20a63b088289c57038c7154efb8ece1ed277cc03b1b8e00a277bcdc700fd3bd610e810a9de71e243ef83d69cd708d40998e6b16013a361208e8c9de3203440f4eef90262072776c3d503b61e463c887e29dd73ac4404881b0aa1376e13a83090051056e05e8dda82b3056c0ac82fb0f7e1d8a768c1ab1da13ba60da81b700513b9e0de822c9da30e9c7684ee582ba06123fdc8130ff5384e0dc8e129cd739ac0c34ee38eee2102770c6ab0e953b7e2088edd8c261122336c66d0e953b6e65d843519693b663ae87991b393b5e0d583a303b53b561d4874f07a918461d386109da714bc3a6854e9da31b5c1c14ecf8baa0af2766c2410eaa154241ac54510693b2e1ea86f90fdf20c43ee41478fde208209fc147027e00a2764c80d09ad3b1e03980f49d8b208c2a44ec38aa239ac0c24ec185ae0b7430f82c09d7f1dec2a84ebd8446068a75dc6d9082213ea75ccd6b06b93ade068844a9d6b1bac2884eb38a22143c24fc49f0a813ac61f4869f8d42058426b46118dae06ac1dd852f0e9a08d440d881d0f9e1e3c4188383070207640ed86f90dee360404685cb0cbe045405685ed106e1eb4086879705660bec34f861110593abe12381049d5b059c1ad4861807e03023c9c6f90f262182078c28901e13aae0b3835c9d53014c13f4ea78b5209fa752c1a1010d3a8e0dd850e9d4316cc1fd4e9f835a148c36a84fa8c7f39f431d46398c7e1c9431c4e9984663a6274ece931d371f8c41185509d331d4c1ea4e978a8a127c6b34e9581ae35da749c75507a93a4634a87169d1f035c7204e8d8eaa37041ea4e8b906618f2744c0391d0f026c0634e8583b637642a74e838dbe143a740c60b07d2112a425c7e5109539fe1b482ed079d39f673185508f171e2c3f14e7b87d2102a73ccdc70105398e41188489c83186c6bb4e2b8c4a35da714c0d7010538362d48e269c071b5427c4dfd906220726fdc29717f5373e3f188231775371e02780510459370e3b3878c9b7b18642304db5802e01fa6d4c0cf01e9366e3a6852f0a99363630d82d88fa31f444134d818dee161c37c4d6584ae38a26abc3e31b8d0b561e282d48f6f09343db42db84a60b6a433c3c51c1921961298e2a83af08d40eb486384a6398a42fc3b91b8521762a18e4090b710dc70146dd8dba36d23b4c0930ed121661298dfc90af0ee46fd47bd8b9a1ef242ac2171b01214601b8d8c908f162c6ce426184920982422c7551b79210e01c8d9a904b0f8c6e748198b0a36a212dc24904b50f5e1dc83d68563093415842b5849a0ad2159c24d056510761ee841c902b08f46b24347877a0d1a139c24b04e509be125826e84e3092c138441987ba1062166c3bf05990976124825c85fb093c17e47e78772355a1e9c3b907a50f461dc83d0879f0ee41e7449b87be126a1f7c3db07dd1f963f387e48fa31f9c3e847cd8fce1f32107c825041d1e4641287908fb3209440a477d904a1df23c5c8250f15002e3ec800a8f471f643d147778fb21dda3e3c7d90f8d1d9e40c87668eeb20643ba4833908e21123ffc8470ffd1fbe42387ee901b215c40647ed90ae1fb2418c85f10b9204e42f88128fef217c3fb482d90ca20b23b5c8650ed5204643288109013219440447f990ca1fe23e7c8650f9d1f2643287c88367210c0d9482f908621423ebc8430fad1f5642a87d48ee721543b947bb90b61eea3cbc8590f2d1d7642c875c90032164400472d90ce1cb2416c8630e591576417855c905720b42ae4829905615723cbc8290ab91e56419855c8f1b20c42ae420f8f2e083a3b5c795041d06ce3c681b280171dac00547678ece002a3b1c76300151d763ae800a870b0eec1c2437f87760dfa1c0c3bb07010e0e1dd838288370f7420d449d87be12725ddc241177538ee1e08e3a9c4f094c7134e1d87823872717c3e51c5d378e2d98de29bf308fc6fc4dbb8eaa36ea700c5cd1c0137761f18ddc9bcf19cc6f34dc987c63722131c58904c5369e02a8da69ba30f8c6e84089878a02226bec3c11af9359e2998d668fe716443f942d9878a0b6216fc3c505bd118e2a384628577095415d42bf84aa) (ReplayFast.packedGroup 6 0x3f963b284c71519373e1ee879915ba2bbc807865d0f2d14fe2a187a10f3a1dd441d80b70a7e17c22dcc5b90f2d2a3e2d08049052e09c2543c5d5058113062608fe4950709043aa8dcf07ad17a62f4862f150d1d963b28a8c87fb15142a385a10b3e2a0c1fe8a8e8ecb2b84804876481eb11d406780f48ecb1d9456c500f8a8a151c2d0859f201b2ab41fe8ad493af0a7455d476595de3ff456e84af15ce023c39a87430da2275c56a840314ee4004556824b009a0c4c5638765006a0ca455149d79ffa2b7404785450a8e0ff41fb8aad008e01541258a77005a1d941898ac68ecb0f744eb811b0ec9400601d819715e3014c0424aaf8a8a151c55783fd15e13fee39a87431ff64002804d00915c22b6421a8fe30a862b7427a8a34a01715140cc84f09cc7398c31d500989922a324ebc4f513ad401e2a185471bb9401632e8e651b1d400e07f848a8ecb1d943b150018a8a13c27ffc67f03923fca7fec4bd1fc93fee0cd86d09ff315142a38fd89f1f157c7c74fe78a863f9a7fbc70f0a86132c29b4fdb843208842a185391fb607ea7fac5430a8e02942ef842a9fe71bbc29e4ff1876a1c627f0c5450a863f8209cc1391ccb399433f4fef8e3a0c9c38b4fed9c6e0cfa7f5ce8b0a9d3fa63f083d69bf31d442428df91d17398c31e47e19d161f823f7c7ef0ded3f9e38785369fcb15142a181229fc7199c7124123824612927f0c3e51bcd3f7e2a185471fbb174c2114fdb8a861c5429b4fd980aa0fda7ebca390a3228d27eac6eb038a0e72765c74f0daa3b2a76dcedb17153a8602f8ea09fa70ec470e4daf8eb236ba7e8c1150cbe04e46f7cdef05f93f3e02682709f9b16a4545441b811e10d420d455b8ab612727e5cd8904c536966d285ec9f93073c6c74fc78baa18027e2c5d50bf93f0e0e78d891b393f062e984269f7f15a413f4fbd8bbe10a22f6c43b0c5a17b27d4c2a917fd3e9e31484929f4b023c21b80b29f3f3cd43ad874a9f3b14dc0dd85409f0f039c2454f6d8dde19e279ac6a709e13666396834684c30a8c1304d758dde19fa20cc08f0b92106229fc6ef0a7d2bb612488050f46214256fcd99039e214c3c18d8e95170d241404419886e1062469c6970e311b163598f348aab15842af844d07f2005c2134553811e172421b8d75083109be01b8375022a0ad43d987ad0f7e1e6417e85571b3909b627e8e2e84b709b42568aa11f4a2aac5628a7f151609bc1a18ac904b60454555832715da197c7d48f6c84b72b145558a8b04de045401b8acf0aa636742aa85570b122ba47c38ab106ea096c17e826b0f821ec41584553959e2b145458115006e12b43d087830276074c56f84c5067909be5558fa9006e04545558f9f04dd09b65508fa515561b145628a7f15163d9c01b8115156209b42a98f9d04dd1e9e2c5865f04be0bec08687988aa73ea4555426f91a61e6412f85570aa60bec3d3826e91a71e940868fa684db2a847de8a7f1f4a2b14555834315923efc136832715d909b67b38ab10cbe12d456f81f9096a2b7c2c58aab04960f041e283b70e2a2ba42e5885111a61e643cb826d13813efe5558a7f1f3f3d9c7cf4fbd94fe3ef41e28a049f7b3d9c5588f9d15553db601b858b1eda097a7cdced50ed61f6a776c2331dd93db61e087a10f3e1e0c417813b1eda19fa4ebc11b0cc21272362cacf14fe2a847d28a8b006e2b145558335067a275c57485891b3a1e6c3b08ab9050a1b1457285a11f35275e7c38ab106ea2ae455583c1078a0a1416389d69f77002417e4fb98ba618027dbc82f10793ed617e87c70f293ece08687d294430ea45104fa784de156417d4fa59f4e2a841888ac9062e29fc5678f671f4a2ac27d8c6f3078e28ba7d7c01f0022030a7d6c01701853e0601c8f809f57004400f80c09f4f3e9c53f4fa9850a2ae27d3cfa715713666259865d1b313e9e5558285078a3d9c55882c713813e9655583c515720b1c1e389fe9f4706840404fa1802200640424f9f95623e761638ab89f0f0f041e285d51f0d106e27a841a9b5b09746d685ec9f3718bc2df4ad38cce386a555caab07860f1470a8ad29f0b0f041e183c5057a3e1415d4f9993820b9c4e34f978ad217e2569cad315553e562af85690bf93e4e090830c9f2300ec0cc80809f1f15a43004ad395a62b927c3c09905852b4e5698f4d14e92b4e7c3840315a53e362ef80a50585098601882609f1715a42134d9581ce36527c4c7670f413e1e1e183c50b66017c1414f858ad2005c1414f838ba637227c0c0810f23005c06041d98f2207627bfc44d0cb13df627e8dc89ef713647bcc05507f53dde31785ea9eeb13142a04f6d83923db27b9c3a714313dc61da89a29edf04b4339830c9edb1bbc1db4f6b907617aa7b4c48702153d9e1e083c51eb53d961e083c51d9d3d8e3798a469ec316047afc62f0bd93d761ba8e098b9638223b9c7730f393d467a8825e9eb7026415d4f598272361c12f4f5789b23d562d383fa8937198408d849a9ea736747a8c67d1e9f20bc3cf4f4d87860f14787c05304f536f63068f0e8daf121c6de43bb87761b5c4164f4584aa094c16c466d8ce219b237cc6d70df1096e01b825a9dbb17542fc480f81a23b723ffc7310e821942392c0cf101e20243ff881b08961c947a2450d838a1bac2864f4b81a6035401441b7836e06d47a4c07d00f6))) (q (q (ReplayFast.packedGroup 6 0x300e188839a97db15842af8b2500a63aa454582d11e9e300c5f68f5f06ea0bbc50c4fc3848a041217dc11505f53ed64ea89930752271a7bbc2ed145938ce43280ff06d638ca7afca47143e0e945164f5985a209fc00b82be9e9f1cec1cc839b05a2028415f4f49869221927a0c5630abe0d24545801906191db6018876c8cef0f7c33b4f3d896640126d6c5891b593c6e01a8fca9dff1cec78d4ddb84ae376a56fc58715bd1c9623887249dbf08d47a048659e9a21926d8cdb110e5275e28d89d69daf00d412f4ed5806e097a6d7c3c11b5d3aee0198fc89d03034476f4e7f83623aea28fc46f1d0108de11b8e7e89ef147c27b4ed384663b52712c2351da5214612488508fcf1d543f34de7807a379236bc0d90dad359e2a18d669b9f084410e81089b630b8c4554da591be0b844554da1802600545894d958c5e274a29dc4b30a75362679d8299054e2c8a159c08d0b960aca690c4fd08512d8e04c80951aed2d7e2a78f0b08952be600f8011020207c40604af780ee0d9c7994af58e821cec33a8b1295e716ac1fc4ac380b208b2560c479090611b44b04abd854a0aac79e4aaf848a03541164aa7955e2af42018aa6957b2abc5b183ff16d12abe5af8aa7080a3482556c36d04f92a9e54d8d3684e316841384a9b880a1004692476d85121db2549caab05120a145384a898a8e036411641818472060244cc25307c216cc6eb4897912e22642be4a798c3a15f242fc75510bd11de06784770c16112a282c0a30a0a10a23b6c25f0eda01e2534c0990581297e399873b0e2d2176123885d1e92150c77f49d7835a076e11a81da931f08cc76b47a7885e111c52f453b806e401217dc65f05f5132628c898e89772a442a284bb151a132420184f1033229da25dca7915d629a4551858509762b744eb87a7022e00dc5448a811f862b44388853b006e362412f453b8a8607240e88ae1098a14ea544ca9115120ffc56d4a8995222a5c53dc547200529e65348aa30b0a092425d8add13ae2a441ed900f14f62b6c54487a7022e00dc12f879915262acc54d8a81200e2b64049875d008e012c53b803901fe29e47ac4a9b9522275c5348aa30b0a2a243d3803709762b7412f87a10f06045c2a28f59027605dc0e884f1153313145704a93806e12ec56e825f0f421e0c3cc82491fea2b642e487970cc22b1c01b84bb15ba045c2a1831b15a204ec0e481d315c2131429c4a89951a13248058a9694f70ffc5484a6995322a424ebc9d7152a29dc1548aba93af275c551455b94d211d44b344f58b2e377a20dc4f50ab6106a53cc17701011e9e3d38a79006e161454886c715960a8412f879b0ec2161480785470b7e0ffc3148ab68f4f29e401b84ad152215142a18aad15de12cc56e83e51bce12947128ac7021e15ac2018a771c4e0d044eb87a694f316dc54d8a79152612b42a28543155a2b742528e25003215ac53d4a79953612b45488fe3154e165c544840314f12a6e54884b315462bbc54cca95152f100c53b4a958b2e2a22549c7350e861b42548c5450a8e4032544c03d01912a1601c80991b6129ee1b68280924f3d3c12f49238a8a1ef634984f0849b093416387bc8ecb026415f433186622a322f4c1f50a86131c29c433186620ff40fa85430bd214e238ec22b0432042a2f4c4c706610ff62608a80866314fc3b284c115ce1cf439a85450a86151c53d83fd15322a5c2c0833115361c5c3788ddd15220f742e484331246249c53384f5152a379c544865f105620ec2f443318eca130453d8a971532151c2a18ddd152210cc39e873506621c747eb4765898214fc71b8a7a897712ec7f14677823619847da453f8e6a1d0c19983290da1130629f8fdf09822a322f6c4bf1fc513062f68aa315ce2bac29f8765150a130433b8adc950b13042c08ff50a86151c559900f15ba093404685cb098e0f7c5428da50ee220dc56d900b0a6e14e453b86ef039200b42f58d95015d1d967fa8ab3049a2b9c2c08ff51ffa2a4c5578add15c20f7c21e8a85106e1d9455d4aaf95ce16842cf8333155d2a4e2e5824d0b022b748078ae107be10f4378865d1b4517b62f68aba950b172c3cb86778cc21974563832115dd17b629f8fdf15ce2afc3ce883b0b0a14fc7fa87470e6a151c3288677150a2a642e585ed09122a4a33bcae70cee2afc3ce883b0b0a150c2a384230b8e2bac7af843d15c11d965758ab30b963d7a33bc7470e6a194457384c7157e1e7441d87a10eea00d42c285430a8e109429c85370846022c0e486ef0b8e02bc07380ed091e3ddc57b453f8eca2a3433b8ac3157a2bac57382490b0a00d455f853f15b12af63b28a8d0cee2b0c01a8ae70b0a092455e8ac104c614fe21b85c9011e130429f84cb1b9d2b0e2638ff71ff52afe01a8818956f122456d46778eca2a3433b802d14ee2a7e263900a8cef1d945468a9f0cee131c7fd4aa98e2a14f2552c11b05f92a7e3b28a8d153e2a947fb8aee954b2aa41998af8953f2a343b28ae70e8e1cd42f08651156e2a7c2658aee953f13045528abf15e618bc5618333153d2afe21b85c90b02151c55f8f5f107e1dd47d280e701da124457a4af38a8a150c5208a43092e2912552caa506662bca55bc765151a3f9456c8ae70b02150c2e4843720221ddc42085f11bea3d7c3778da1156d404621b808f0a8602dc804c1c90a71) (ReplayFast.packedGroup 6 0x2f92683cd0b1a0e18bc682503380b60a02818c2a5051a2c5280ec097203940be04d80c2a04730c46e3501f838a0e7a80ac05f04fd3f2e58a8291164530ce02d8c32980b036c80a4bd9843a408c16b480990123d8a5ebc05d09c20fea4f5cc1313d52f565ea86350c662f625eacbd70c5e2f520bdc0d70c4a3f2a05cc0b9180a05ec80f89d3205e28b41708a090c4a28b41d09033147a404481a898509da40c4521503586d2409a819c7330e821a44368502f945a274c1708a090c4a28f42af902f130a13b452183f520630fa460d502f86d201dc58c502b8be608b2813c23908da304a812c23b0aa11e460068790a03f1b3c05c8327180a166280ec1e5017d3d664e18e9182ba3b0a619c34d050130b63638598984f30b43198c26985b30cc31a8c2c9b6b3a444e64c31812e07940634c278c5e30aa5d5c00f1b691fce1f48a248c63288c0bec2e9140105ee602817b017236fc312855f02fa406c27683f518360b541778a2507d228a216ad01d139505f639986911b7e0bc41d085610e921cec3a3817702fa0c6416a9019204230443198c0b202e0bbc5d68b1910ca040c70c901f1f910b5639d87330e820d641ad8f5904ea086c109816b073e38645f4803f03e60edc618815482fb1d0439986910da236fc17883a10676409480c8c270c6618c481382ef180e0a345d58625144a2eb42db873b0e8e1ccc3a0817d0fe640ac5138133096a268c7b88be1184609141a88f9d05a940ae27490291451409e1d08c270c66405c5d589c704721d0439986d11b7e18944e586310c6616dc17880d70e921d1c0bf90272056273409984b50966264c6118c21048a07a4253902d89ba08b2815c4e9139e40a673d8147828e1542813c7410e661fcc368502582ba408460886330c62405c1778bad1d85405e80b89c6a0430d941b389c682f702e460286cf07420c940bd8c331b7e18948105023871a028476050218c661224615501f802e371c1c682c0a03b0fa44e74bad80ee271a0bdc62f175a18bc31a83610e761d1c399836d06e2406c0bd8b25202e21944e3829117cd05ee154817b1826271a80dc96d05de25ea80cca0f05de270a80bc2391825405604c82d6a01739b42a84f6387d2135a6dfcdbf05d20bbc4e04dbf938e0b944ff4d658482304a618c4c70e2d2fa65f48c198446041260bc4031a4d30565dd8dbf0fcd304e3aa8e9b0fcd30162c885970e661d04368832301710bae60282eb05d22542602c9ff05e6252a601c1f901891ede79884aa81731ccc3db8c1901721cec60a8c03145a30141e38c0f0b1e1c647b18c12980b305c2c789d3180a28b415283691636261460ec199067d300e39980b90e763074618858f0e32300c51783c7180d300e2c785e50de6300c6094c31983a1ccc05c873b181e0f1c61888d3145d30c660783c718613076399873b182e163c38c900a982b1ccc3a085970b221b42601c3c7144502e605c858f0b2e30925f4c5610abe1d245f6810506972a2406b862681731cec399871918060d2c60a40b5984610cc60e40018172000405a434ba016291c7af86f3145a274c2b285630e921cec3a383a905da0b844d7895714123c740dc824501ae3d64116839b17d20d2c0928313051e07ec59380bd1b8e3592805d0052015404e18981fa982b300c60a501180aa385a806c6250911402e4ea82ef145d40162f28ffa85e30bc44a882ef12853fee51182ef13910bc617882f3138d300e39d87330e32164439d8c371a2e3fec1778a471ebe0ea460189ae9ffb06e41cd4d6f93aa17944e44c6b98d60a3c5bc4c37945a28bc618c5e5144530663db8c191ffa35bc8028c11186e0f1c399873b0e321d1c3a08a2d145e271c37a833f066e0a94172828d18622c944ff8be710ca0bfc1a88a19074e268c0f681e305a940162c890038e821ccc3684ffd8b1e165c6194fe588a612227e5c2450912042a7e4c0d705ad35be3db8d6f0d9e30ca68ec821106618da60ccd1d0b2230623dbc7b71f9218bc7e585970e663f9460285b70e761d1c4e982911e762f7443285610d2e3d7c17f8f4e9fcb0a9c4e94fcb8e6616dc3a086d09f931edc7e48c1918220a9c1e389c69f9316dc3a087330b2e1b427a4c9c713aa0e944e24f4181ae38ce122810a98cf02640614bed8422087408247b78f6e2fb431789d305220aa42b08c1518ce158434b8fc917c1319e39d87470e661c645238f5f0de62fa45938f491e9d2fb63db8c6718321cec3998bec98cf1cec39988d318cd369e07f80390185319e3db8c190e7627547fb8fe5138a0e6c18a87b70b6e166247cc24503f51ede39d87330b2e1c643db86351ffa274c14882a9146e319c52388f91ebd319e2b0855f087610bc5ad8c59172e400c68747b78e761ccc2cb87191ffa18bc3db8ffb148e3d7c14888f98de63f2c63347b79ffa18bc4e982910552316447c8f591f963d042cb857f0abe344468d8c7f19be2d6c32f8da71d5238cc68682c5172e167c3db4e338e761d1c3998e32a0073aa43128dd0980706e46014ffd8e761ccc2cb87191a323fec1488ffd1ebe3f2c6324ffd8e761ccc2cb87191a3216f47fdc73b13aa3f944e28c031fef27547f289c503723ed27f2c3a5138d3f8e02a83f897db0a441548be711a62fb27ebc65f022a0bf27e5c56106223d3a7e4cf5f062a3d3a6d3c4531b4d3d662b0855f1eb1)) (q (ReplayFast.packedGroup 6 0x1b441d0851306c230545138bad0476152c40f8789030604cc7b85041817221542fb86190c3627044ff83691406410481348558172186c42a9053941627541708a2e94c311e42368a608ff739fc3fd8e809f6b144410d84e695ef057457b4f99847605747e74f5981a21ff60b087fc98d3003400b8245018d2d7e2348b5e8ffb0fa435087fc90ab3ed47cc80b90c32186c2e18a3110aa3d644b648558ca6165430d855f18d23aa442a504b892a1b127dac0b90c363ed47fbd04b12f53ed605c861b0c8a3e6423286190e661d047ac80770e9a08ec2a8881f0f121a44368836106da06140ae8a0f05c227ea7acc6ef0ac21cec39987411396271c3a686910da20d841b690271eb20e847da8f4900c63fdc122839d0eca0afc04e8104a0a30574826504f853a0a14597504d8e9a3b0a518c479146141165128467144531a68228c68a08f411c500504b92da0b844ba4a3188da28c2824c46d139531a6615828518d139c67548e70a08f11a45015045853a0a445f1504385520a3c14d8be483bb04cc0ee50418742061a81fc5331d4540f630c848a9f9f39b42a54f998172186c4a5cf991f9e2544170894a9f9f250c7cccf9905da0b8c4ff4c0985fe365a42bc17306bd21562c685950c863012396c16109a905ee1de86a10e5a3d0a0b4c15d10a902e67e7855f02f6076c3128fe3207a0bc406b885700c602e42ca856713a628f44c282410eaa11b4123816914860fa42a8881f0fda20342058eb1054e0a7450b836f181140f60ed885702f602e42c685931f9e189403189d3147a40ee1b487330e8211b44eb815d142e40a61b686d09f9f215c51647fd8ffa112a7bbc15d13ad3d7e29783a918293c9e29a871a90af215c0ed862505de272c3a9817b00c602e42c685930e661d0423786d10342406c1b0836d1eb1215e0ed862502f6215c05c4edf83421b4242bca25138e16342c985e10e6618143a085bd08de1b440d0901b0476215a762c2ff1fa5370610581d69b7f309468ec29b16d1301668e82a9053a2c7a504c21b06bd05ee0ed862514120bc405c858d0abe05ec8068107154e3014063800d07f136d626c85109a3b30ac14d8b709413157c81b81db0c4a282405c4cf58eaa37043f34a098b1a282263ec7510aa120a620988289413122455341db83b636fc51682e11411306e2018c1a985b25ec4ba82e913092e562368d6494bf35ec0ba4391872208b242bc7511a3a1542318c47d08e6215c31840b98ace02e24ebc7551d85234e094822c90af189451848558ea2120476148498ea23b0a3ddccf517290bd61638c7c84bb0bd43dd879b04b918de0e281bd0951127e0b9835c88d73dac3ce40f38ef603ca0efc5a31f9d06a657b8ec3024f1e1c39187c9068d02e609382f1017206a451689d305c20a6414e829b1412189406b81df04110fb611983a910ad06a60d482ef01720a6c14e82f1024e36fc31280d7144a3fec1f68109201a36fa1f6c46b045e09144d1852d0ea2153c1e9c81f0fda1032104c489020d06a617881271b7e035c31281a90412091c244810884130d847fd8dbf0c4a272c23580d70ac225b481090190912041c0848dcd10aa109c0298f26835336fc31289cb138e035c2448109048e09144b69027074206a20efc755048228f423681df130a091c03d8af302d240a452141df88da1d542b087411d86409c0ab815d0742285c0c38f5f05fe3d3c1af41698aca158c3a487470e8205a442e84e709d63cc425441db9b7e274a0d4c1871f69069e3678c2c824f02e4093829905e206a451682e104821d545048625147a076c0c383a1034e0f4a0edca2d050a0a640ef41a9853a029c1778dbf0c4a1d44512847307da0e840d481db034f035c2b2855f0e921d1c12280bb017a07941d9822d0412069a1f6c2ef053a061c0d443d387a626bc3f1882307da1cec39985130a521c5c34a8a4083b7268c11a8ffb0a5a153c40e878f03b606ac1d88a1883bf0b845048625147a1d541208a470aca077c4d783a90a5e0f4c3f1882307db153c103c469146d077e1708a090c4a28f406b87550482291c3a38245017602f41048a37142e11a4295854f103e209c3e587e51e861f9c5218f5f02da3c7a0d4ca2f1b7e189451284730ea218147fd85e50a5618dc7628848824f0bc405c89d31b7e18944e589c70ea6029c12081270352264c52f88d3103a1e3c4c789c50762061a0d4cdbf01ae15942af87490e8e091405d80bd0412061c0f283b3045a069e8198ec0824f36fc31289cb08e6271c1208753115a029c12c82490afe1cec30289d5024e264c7da852f1c4a255c40d881d006e1fe43c7825f13ae3b7c3cc89d1041a06940d381a916be11243ae840f07da1444287849f139d049e6df8625139611cc4e3824101ae1d4c05385650ac615843a4873b0e8e181412280bb017a3fec6e885e50a56153c40e88210fee20cc2208637082216dc4e8859903761444116850f024e12fc0b68e1a83bb077410381de94bf1cec39985130a5236d2469c4730a9e234c29486951399234e239854f1c4a144c52f89d484131d243a38d6b1e3e08b476081b504ea00a20c3c73b0e66234a0c1c1870412060a6ecc0ad1391255e2978e251bb2077a175c2eb13a6255c1718a0885e30bc44e98f7712ad40e61fc80df05ad40de80a805f206b18945794387870e0cea685c2a7051a) (ReplayFast.packedGroup 6 0x48609081548c7f1d4431f4e639cc6152a837c2411d3b1d5474e506b8e661d04834c68f0da141761d18a1ea09338ec8398e1c9c0f068c75b908a9a5b0e8c4bc495f8e921d1c2058d7b0679102e205830c92b724f44af493f8bae113c2114685847e1a1242dce071a5a216c21e8d3090f721fc234887a8d0b02b43424273809a09ca49ec93d127e0e9c4ad493d874a0ea449e5041881600a2079c0f30a9d40ee09684a8a04305247105017874204c419f4081807202021f9c3f300c12a9632f8aa4a02711b423c891e9f6b1cec3a08fb4859b03441664ffd8372404c1cd4b738b2617e2205c7490e8e04944694147828e102a5b8c73b0e6614c434c871a8c6b2dc431a862f16e52dc65b8863316ed3fde06c845c92d7090411a823b12d53f3e2d583f49833084c60c46278abe189a7bbc21320e1255e11a89568c4f158431341d7834a075a7a7c5d7084d3bd606c84889d6f1d243a38e85812e02541164d0380b20fe2580c0971e9d2bd66b490850051281e0a58149018d280e0f080c68423084477a48d585fe3f4c10d835a9113007c0aa4809898a12e457a47f3842641aa3e8c5291f9d0d7e0ab835e8d0b14b4742437f802e037c760430b8c36418a16ac235035631f43e8837e83530ebc1838ffc824f0c2c09390790c32252c34a86150c2e2224820860503521fcc3428605138e27044e582d504821d5475b47f3848e185c399874102ce39dc1ae86691ce2191436841a9824e0c2c83c836f0c32181482081a90d0b13b4503904920ee0b8412087550d42280c2a88ef1207506a6185812720f218641b78605138642342768a06824f0c2c0938ff720f2185c30c861506161a5439986050e8208ec404904111121a1427486d1140e0fd432281a900ee1fcc1b4909120911fce0af8d0313ae1fca404d0790c3208ec185860506c241042748a0702be06a403b8ec31e66275c3918787101228920d4c9c71382272c3aa908e824f0c2c7fb90790c2e185418586950e82049c0d488d5204241dc50748d5861641e430b827d0d2a185444486192082417439987410d0e1b4446a864500ee314c580826b05c2283a0d4d0750c3e13c4837849e824f41e430b86190c2a0c2c34a836106da049c820888911aa01dc58082e1141e057413581a8960327fc7bb89fa91ab08ec30c8605138e27044e1908d139e1d54609815d0aa20e8446a881b20d21fe47a4907d202d049e4e68a051476284c135807708da057476181271e6523564e389930eaa2c02444c8d5111142461819074a11f11b41f48eb79d6e1542844c5a50b894126512846d21113ade7858eb6a08341048244a079452273c1708a068ffb034423687fca11b27044e590491eb1422e0a580c6a11327fc5128a291eb2283a843c70f0c0142160a081a2a0ef27ec17089c291ab235483b857c91ab235417088ae9cdb0dac736508387462e52840c2e711a941fe5128a23082228aa82ed05d139941a630a873b060e41a2793c6991e4d3ece7d983aca0fb12846b34e8188d23a0283dcddf019200f408350798616076a83bcda511a141d61ad835902de09fa82ed05d144d41a6834839920e7070415f50718446042a837d0150d8941b630c8a30a0d7088c08450698c2a1cec1cd839d04ae0c1c15f8023162519de1278676a0cf173c2fd506584a6095c1ac4ff18e761ccc7f850638b9e17f253cc62114f1417e4d783a9148d40ee0b08f62a05306e47e948fb86561c62444c8df11c215f230fc25707ca19cc2be43d39112222c2be430b8c361a54178830b07a628b4830861b11f6382c3128a3d0c461714399874108da1d5412084ed1486154440f880d1d62187c50b501b801a005c7a7c1e7018d0f4e1e9830b0c361a5431185c50e661d041b88f4ea0330c0c1ad46d986d63ab230fc36f1cee19a436843d38c360bc4830861f0c461a5482f857d05de2382185c61b0d2a188c2e282f120c20f4c47d8985145a0c2c705463180720212185c61b13a60da403b8625147a1d0423687551d86055c0ae815f142e290c18584e70cce40ea1e9d01b0c621b642de807704760f4c63e4f4f8d0e1b4236cc61b0d2a188c2e287330e82417c36c86852052418a36cc61b203618c44e3823918fa206c408869520be0bc44e68f4f203213c430f817306161b1436c86730742365c1b08c128617187c31186250e8240dc1fc8fc906be005c18582c09cdb0c0c7564b01847604cc7368b009e9f186c4e98625139611cc4e382390ea61a5482f82f101ae187c39d8733204205746098ec320160e8403181310266264c3438245020a02f42fe80c90e320cf41838f488db31d040b986c5092a19cc250835f13a23d3c28a89c50db206c427c50638c4a25b44e589c3209208ec63e881f09d2203475889cea0c309541298fc8a0bf22ac4578e0a9b1336241528f3aa0bb0b8450246958d2a02e42e1905b8e661d0434883710da10b5627682d48a931d342a4505989da28a282ac1bb03f9411e81e8652a083411c23682e114490396072822c8a9314ac2a45017939627247b8ce8113a11a5634a80b90c363fda42ac09d057d1a5605c85c3208202e442a85f70c321cec39987410ca611947b886950e321c5c1d085130a621b441b0901705c208ec2a58a251446415451550578ff23a0282acf0b1d013dc605c88550bee194c232873b0e661d0434587190e2e)))) (q (q (ReplayFast.packedGroup 6 0x18647a786cf155a188c47d8fef0c2e3f8c27485391f6a0f94250908b1625188e30e86430aa6190430b86191fc6049c83b461d8aa6068434786231fde2f6439d87330e3218942a986cf06da076c1878f250c42187428988fb06c2018c3a081a71b6a14c425c84e9085219d44af8465109136d631281db01b2154c2788db520ee040c227909e9b6b1cec3a083e100aa13640428675002629e25ecc68f17b2189c0ed90890aa61a5c6fd4bd981ae1cec39986230e32154c3a487471b6a091c0c7836b045a21945ec4db58aa61cec39986230e320ec406b87471e4a3b041b68864926731cc5c68df317f124be4988933092e24ba5feca23210a26925b8cba5086234c2424c3d3214628544244aad8026006c042469780aa2bca311c6230d2e418a311c5530c46292e01e8c1092bf18847bc8ff690970b8452546238aa61cec399884b0e36188c28981a11e4a173c2f083610c0a17f42af80b90c4e257c7938b7108522ab4232896b16b2428a556c5531fee13a47bc495f8aa61cec399884b0e36188c2e785fd0c4e036405c85670aca158c0d08f2512162ab43a4874709e20db45fe81031fca113c8168ffd0816257c19e81e31df12ff606c873b1b9e042412285391b6a41da22bc5ab08ae3f8a5c8c0532171212e55683250e2a188c0ed8bf50b9e154c0d083b50742242c2f083610c0a17f42af86271d5225ac7318465089e212c65d8edb17fa2e42731c5530c46173c2fe855f1d52076c4858e6309d23de483b4e6392161c5419281db17ce2fd44e68cbd0516310a311c5cf0bfa02e42a986230c4a3f8c4858dfb891241da5f3cbe71975331e2598b9e98bf390c6a64c1f983e317c1458d3698af42c45db4b9197220a2c5c14c118b2a03225fecf29176d2f9e5db84b519812ab62a981a10d1e24662a980fd0e921d1c01c80851b8e1cec399891920361c6a48cc5530072021407e87490e8e408a2a9caad1232154c5f3906a955b24642a98aad17cf19140834aad86c2154c82784650c863fbc47d8513155a2cc45f34aad8c36185c5564be9846618ea5f2c5ad04f92d663a88e6296632f946fd463b8c7641f22a9c553166216942c885c4966342bc2a988fb20d5154e857855320d616942e280b90e761ccc3478719074216dc38b8ff112322fa412390928aa724648578b3116b2049c82786cf1fde0d842a94be7824e42f22a9c6ef08ca144c85185bd17f62e442448589088a113c2a98cc696b3413c2328127215e3fbc289836121792cc60938b310d9e2ff2598c73b0e6642bc347871907423fc41b8904f06c225ac80684650c0a212a592cb3118222f9c5924b3196b22f9c1438b3096b32d641448c5697cf0a7c1498be697fb42bc5fe8f3e91f71cec399832311f542fe0ae87d1846a04cc3e84bfd968e0a8c5fe50bd90be271a0c2c077030927ae6b289c6909718fc4f5463b909618ea85bd05d1459287651389a907462872827c919020d410e520847314753f2e6b48e3c97cb410c8278fca96af0a7c5944b23867e048419b4349867e0d2419e4b1597ca2d5c5918b15052a2c625abcb5705420a1c5974b57a16e2d5a5f2d0bd05560a4c14f8be4a17b42f45ee8297181d42f6151828918a942ee72989c4a17316b413f50b785162caa85acd01096633e25a6c65d0cbe2d32853cb1116da12cc5b24dfb9bf62d148538b169bf742d46fd8bdaa16b0a8c1448c48a1672d141508b16a16333042598cb8a14f0a8c1458b28a06b197433f4919824e2462659ccb7167e10046594919923240d432290998c32425a703cc3f16760a245f84919a16240d43478ff10b4a17147918561030e0ec453487330e761c5c28983a10172164448c86251f920a041b68207193a12245a08bf9053e428248cd0b1206a1a3c7f885a50b8a061c1d087330e761c5c05c862701b2429c08090350b4a171431380d92162061c1d883a10e661cec34787171fe202e42c885630b6e1b3c84989191c0e4262853c5b71cce424a81ac127216240d48548619214e2bcc1da8f22a06b42cc81a900da01a076a81ad0b30e922a9c2d590ab048a076c7919034a16742b47f290a8a1631d2485786170c3219043218aa7215631a457950af9216418c05c90af091242b2857c90b20c602e48578453215142be05c90ac9233381c1b581671c79242e2d289058b1a171245dc8bb12162464172890492170bbc170890a9177232c45982e9117540b68358371205942b665b8cbd080a2cfa6dac4571b6942ae7bb821102162a24681476d80921db2854cb3f197a100c65950a78c320f84579801b214b1cec3998719030e1a2458950a390be28b2850ce39138d427e816868f1fe1381e0cd818d0292381a84ecb5b1a2e1014688504184ae410284cc40b2131426e18a8718a07719cc81d5099866a1c4c19d462d8c5a1e9a84bca31196d422e34b8598a05b1d243a3874109e214e4845902d1f69153630281270a26153284ac42f1969081e2408207147941de83b8cb6a127144c302854d9c7215327f7c73b0e663fba74cc7511d151536289896b145a1d442a688211066120431e47e18ea61f8474c508d8a36298a845c21b09e214e428084e699ef33dc1ff8cf2a10b0e8c50d505da0ba26ba83ec75307ad18ee3a9863aa0f31a6438d84c7067d3c9e1da873b0e663c9a83bccbd20e70ffc65950718b1a17f274dce9b1b75) (q (ReplayFast.packedGroup 6 0x10f42638ce89cab00ec02990011c1a39540424ee199d63a6e2c78cee9cfb1aa473e4df38a52217a6dac7570c8a42626d6c3651dc90ace16382b2951f0b1c5474c3f8a8a3b825e0c66d06192e262b185f887130e241864b57876a2ba612281fe953b0bbc74d4967890612044b34a6f955629bc1478a9c95cb1d3c0d685231dd92b5e28b84110a9e3bbc27d468588fe1a12567cbe51c2a195a564c28705122cea562cb57187d2ac627f84a2954342d45e04893a0761b12448c893112200a20c1c18304723bca52fc74117220d7252bc5d3085129261708b8893e7297c116484b8aea159c300417d82fa279c52482e514ad05f60be884b13e529fe51c83a514351dce01a8d9d0ee602ba469c2551b6905ae1e1816b11a629d6354835a94171cec1cd49fd9dd207ea420cb130ca102ce07580b2816f00cc0e780b68e7f21046fa400195562ae40008ac9051a29d457483c50e7e27f486289c093fb0f047078f6715ae10dc53f473f957200045648aab051a2722000c3c1157229d4574873f1c1e3d9c53f8ad7086e27f45058001159e0b8417483c5057a171c1918dad1541282e4fe8aab0786283c13589c680030ba41738a1b07460e9400049fd94ea2ba439f8f6714fe0f047078ad7086e0f14500473f94ea2ae455890c50e7e2b3c192873f159e2ba41918aa11be6096a39fc3c5078227f44ff873f0e6e0e841d283751416426c5624a75878a2ae47b290c515562b9453a828f13812b9655c8f65218a2aac1e28ae51bce2a8414289c095cb2ae45558ae505223d9486283c51381431655582c715613d663098f5897130d8c1358c3e96fb172c2f8484990922df40e98b888a5f26cc2978a64a187010c6f250c18caa356a85ec5450a8e070a493c58b124e40d281fc47d207d42c608b84b3215f197424e48138816038c7fe451d8a3a38fa405c8131015070e2d383f4837f070c0df50a38a82143284fc1c50dd60e6a842c3e30b26421220fc6e70e961fac355841f0af906fe0df802888b3087422c85109d1b3a342be509989761d2a84bc6df0a213bf622d845d0e763bf275ac1c51d691b9e37186e70af9424e06c84609113003c444508b89b212e427e8d210ae2128a842c5d30af941f60d0906b807a0212827c01902a921860fa8860a0833e840aa4ed585423b524cac60b0a5211cc4ca503f8ea2153a81bc6f30b0e17aa67ac24119e940b601e8053010540ae341868b14f1408e1e186a90e953ef60528fbca037121c06b80891ffb017c7fe5019876a1c7a80ac5c30b8215f2806c6a70da135666ac828298372c7460d8c249ffb16cc1fc4df19be236727cbc61b01123e5c16c4f538b163d4a7f7d02b0111036e00b80db050202227f5c66f0cd61d2a7f2c6ab0e9619bc2734c21895e30827dac0db1f4b0e3c7884f9781b60b02332c5a90501198e33286630e953e0e6e486e90bbe0e727bdc143029e396a79fc75b1b653a6e3a9824109023a6a794c6a50d4615f2793c7570d1e394277cc75b1cbe1a8c34186d09d57124c7644e7d86de3aaa3f8cfa50fe210626e5ce7d1b951e2e3c5907c9c671d447194ed78842118a760c7570e2d38ce11f84850aa117be122848701b238cc08440018bde3b8c0004e99848a23e438a81fc9d1b00842144d93807602146c981b70aea33fa719ce33090e036436b86190fd61d6432a86571f06169c7bd8d669c67121c06c8e3296e30ebc78e428b96e20a2a736c3f51f9e398e2d7874a9bf73a8416e86251f9d373e7a280291cb6014c16e4dcd9a9a390c5e74c55850a0a6462a4db584a60b7a1eac23d07a936860b381a29b0f00dc12f8cf79b0e04d2651c56b1a052fee2af8f9697b3020c027805508c10a2e651828b17e101661fd80590fd52ed602a808295bf176c2114a3f8a6a1c7a51dc2411d35281639d872f0ca912ee2e185c11bad04f625d8ae6826f1d6c32b4003827a000c09b49e18b4e17124cac751046a3faa4b5c117022a339a47dc3a5132921260e881d517690e9e4cb89ed074e278231cc5bd0c711f8667b8cfc8a77162c29d461d80662b7a2d2c6ad2031154e2c48ed68a9b1ab473641a98dca06a2250c6df207d127e359849e881716cc80a415982ba05621a5c369144502e6424868f0aa612842a680b90c32186c093840a817316942e280b90695102e6f3874117223aac0cc8605067613b427784a718ae28ec5028a130ffa28fa1a5c8fb0aa6379c0c881990816091c2d285b7094218142e2868f09da13bc2b081871fe20cec25383a118ae0d2c2328a41144e1f844d4434b8e92373c1a581088817154c03d807d048e128439d87330e8203dc75b861d0c362e44755868f0e320cec1d8840b0aee410230ec5a50b8a1a3c2b2861c8a9b049c47d88490d1e1cec39987190e2e144c7f8896b074216dc302854d08ca19147468a2d12333a6463e454d8a9a1a3c48c87490fe6373c54490968a9b23ec2a9884902064264399873b0d1e1c5c38c83a11fe216dc2a6495f92be32f25b8c95f18920a1c5fd495f852a310a2d6c5ad206d242e01c87f291f719d4424c4a120d520262298af28ceb1904485428b851630fa311cdcd16e210ec2178b9a8c3b410419d44a18d1e154c1b8873b0e66188c38c830f1fe223ec7f7861d0d9e19d41b884a109e119d6556873b0e8212e484586751012368400e80848943154c1b88f250c3a) (ReplayFast.packedGroup 6 0x29b4363893e937713a47ce87571bda196c3a586ff034d154e4c0823b0aa526467738d6106da3b9c7fe8eef010e015431888131de604242328ea11ac205cc20483c51ff208b41f085b30b5a3a6c042803b09b213a471582530cb63e7449f89bb14da080c4c88a5b074208ec1b48c12927f1b043a586910bba24fa779c3e11ff2102477388131ffa16cc2d68d611d363a840b98eef010e0154042803b09b213a47158253078a040c12287eb0bbe3bcc32d89bb0d2224fa4ddc9bb054e0a64612465b8eae196c8064ef39dce2d761b68d6094db2d7414e8dcc93772a845368a5b1ebe26ea777cee709da3a82773c40900aa3c0c57982dd01ae342c0434ee5889a3f02204c40912953b867f584a89aaf0d846ab4e9b8b5e1acc7bc4e558e023e3a685c1a1083d1be61d286f89373145c29685251371339e06c84870211313e7af899c981f16bc3538f78881310240ed441f989e342c6074409883e121c7ec846509da3f642748055010a00f4808840b00c60f9c673896d139208ec4e685250a96207c3f68408883f3fe402a83e103b61d6c45c86571ac619542d390111ef203643f484ed0ba618c47928aad0212085c20f84289193141c26648b98c321a5a458c8c911620ba445c4dd58b9e17443a54db59b6a076a5afc0d10c262d7a072ce8501c9372e09480289b6b0bc46c9c12710ad31ee30d8c7a9af30b3c7738a8687230d441c84d718b9e175474a4d57938e264c7af89d48b331a442cc4c279e063d3c32c82d88d17309c14c8d068ccf199c25446838d061a2c2be4ce99e0619624b5c5d512d5339e6738be105223092673c29d050a318a66ec0d901a6109a49fc3e104a616cc49f8d60981f313c5ee8291181d31ee3ac865698ab272451182ed12a5313e14e8c5498032d8c0634abf8e621d0432b49dd86ea3eec15a496b950e0af404e82dc927f16942be485781ae0b723f4c0d90c32121c3f5451f819e147c7858e328f5f08d428d854e8f37175453445538902154c63e465ba0561a2c6f64553903e1fb42a945978b7a1d442408dca8aa712046ea42b382ce40ca138c1270ca1077e0ef894300ee24e20efc07500e625b20b1c6b310ad027e21b8ce3087633940b1809f01460004563827103be0aca138c27119c210dc6718163013e028c21d8ce500022b1c02582b396960acc11681911e490ace081819f175509c621d8ce5086e338c0b1809f0146005c0008ac7089a1b8c24583f7189e09c42708049045a040c5a541df83be09c42018ce084e310ec672843719c6058c0528c7b03be1b8c6278271192509b62cb80c882c7196c62781df0876339421b8ce31926058c5a58049080609c46708f7f18f5058e649865b189e077c1368abf02c63002136c1df052218bc2d0858104d9058e0ef865b189e324c148862f086e338c1f1843b19ca094401e82b30052020c04281630f350ace6498c4f086e338c023804f04e231ec2ef85530cb109c614882b3058e1ebc6b882708f37324c1f1800101f621747de84250cd631ec22686d7058e277232dc1df0b0210dc67183e30876339400082530dc63384649862f08062d2c029879b0cb6300401e902d15e21fa407d885c8cb7324c55f829d0cb51fa61298d6915e10676116835b02060674043479b885219ac7df465b8dc633842cf826d8f361d842df41df886e338c21d8ce503be313c675826d0b52324c32d8017014a09fc0938d768cb733ac21b8ce30876339421e8ce900022b1c32d8d7f0f6b176c28184288dc711347fe46cb8b863ca2335cfbd1c561092136c4510916015c2d480d704fd077e1368bbf006610ec672843d19d210dc671824b03be027c22886b5084e196427e856918f625ac6738d03011a0f7c670804d0ece1ed433541df84d21b8c0ef8c7b086e338c2ef80a50aa735e415f41df811a10ec672843719c61b8c22784450aa6338402685a307b6092c1368bbf006633ac0008ac7087a33a464982b3058e1ed43d787e90ece35c41f7810f12d6077c26784fd051a12ac66e86cb1fd51b8e21d8ce50aa6338421b8ce30cb231ec046804d07b6092c1368bbf006633ac0008ac7087a33a464982b3058e1ed43d787671ae225ac0ef84fd051a24fc56f8deb19b9154e675843b19ca0004563843719c6155422685a71c2e209400b8f4f1afd09b6675855304d91ad604f8451084919ae1598c9284db313c21d8ce500022b1c21e8ce9086e338c13685031afe196e322844f091109b621e8ce91dca14e40fb85370bc21d5c13687390d6a1c62136c43719c610f46748ac700023b9421d8ce5127e14dc3ab826d19ce0f7c7de8c7b0b96023429c81c904960f8c3a585db0dfa2b7c2148cef089a114400b80210b0e19746708db50b46124c3cb80e71b261dc45a5802d015d09b67f5826c8aa733ac772843b19ca0004563843d19d210dc67182530b52154c67384fd04da24fc2b1866b1aae14da2a9cceb0cb610dc671843d19d22b1c000843b19ca39545a585a91dca1b8c21d8ce500022b1c21e8ce9086e338c2f0857f0b223a6c2e18c01034e1b2435c848919ba113c14f874b0aa6140c3cf8537105e3db232dcceb0b52094c21b8ce307c60004563865b0cba3b84677857d0bae176c6c246e38b8a193432286e30bb6177c8118eed8502385402b8d768dc7191432685a904a60f8c794857d1b6a1d2c37185369dcb))) (q (q (ReplayFast.packedGroup 6 0xe0400e8015010a01dc5a8402391c215cc1f083e50d8a008c2bd908f1cae3024013463f80ea21b22bdc22316b20f841f286c5004f38b41c083e1004e15ec44388711d361c922bdc38107c20bb4440886d0af621fa013c3811939008e2b983e107ca1b1400e8015010a13c41f086d70eb61aa41f286c50702009c00e8023002a0f8c31f81070d261b4432487bb117a247c448807716a518fe1f08381193a1b5c1f286c50aca377c31f47299f4a0cda2bdc0770af51c960398b528af70fa45a9457391c215ec73e8e5706de059c00e80230ae60054392808312623a3a392c7251cfa395c277836f02ce238471e8e2118120e041f083e50b5e1ca455086c31fb11ca61c0872a8e4b39f472b8c0909de0dbc73b816711c20f841f286c50702066439285af06420c7468087290e5724a4451908312251ca62bb8381095e18fc541472586de06640b390208c7f0e041f08cf316a2301c14d8e9a8af70dbc1f083e50d8a15ec1c083e509de24bc67c457b87c60f9475a89150af60e841d283a3126e3c9c452457b87020f841f18d65182a11947dd85131df915de1c083e519f1112e3509010879b19248544381879a396447083811f360d842bb85650ae615b4225857b074222bc1e9888b11da0d8c46c868f0d520cfc46a814911ba394c44f457b91c209041c090131d39112e47083811f360d842bb85650ae615b445783d3111623b448083630a4e236471c81670b5e0e9446e43cd91c23e6c1b085770aca15cc2b685c5089622bc1e98363079a236435481670b5e41a446e83a51201112e2b2856d0b8a0e0400e801507c2020c85443cd91c20e041f083e304823a741e5c4651fee3eea1c0c8e10af63e6c44b8c09079a0f2c1b08eab07c60f941768887117e13b42778471019e3a6c46288c30e4a30342a888b510361aa43fc844b0e561ca426b84d10416125c1c0887a8af715ec44b8c09079a0f2c7cd886d10e221fc27682a7054a22041f4863f028d222e277888a912f22e42bdc3cd07963e6c45d857b112a13b444b88c5117e3db445948978af6395c7cd88951cfa0b847734895910e0b84446457b91760f341e58f9b0aee15942b9856d07c20f942bd8887112a0a9c152836308da051c44783e9112d15ee2bd81271d2915ee1b0857b09da13bc47880230ae60b02478c3e307ca3ad447a8e59115e23b4478849714b515ee2b2856d0b8a392c2bd82b31d1e0d840118573126316bc160490f921e3bac49850999de23ac26fec52b1bf9225e3628896a0d31d5c834509795922b1240ac73b0e351dee3bd88149f3723841b488ae87730ee40d68f9a8f7b1ef4368508f8d520d72809c4651826404a842c7390e3542066a28ba3086a34ba6fec6f91bfa2eea82acd4f1a6610dc5d3480ba022202c28e5011892e1cb256bc1b115ad402e05c86509fb3122c3f04fbf8476402a7ddc46d090224b27b6c613211d3d3e1708e3891770f8460486d711753c061d78f009a3f0f841f18d1e9e17160c79e411b8cc2046a779c489092603642314eef9d6a14e20ecc1d907a91bde144828516711b5636a874f0ded35b6110874a86b31aa41ac411b82360bf61ba82fd1ada3802773c3631205248608b8d86923f24841f4891e9db3092401a808f1db13b26314844509213aae1e388e09d3723141f488be84e7168c1394dcb8e721c62145c41f05151fee28b87fa9a130f8c1f29096985f1a6438f4c1387c20f8c49f434f869e0a0243dc8b71d6a231a31fcc0910f5182e305863e981318946044c0d87d21c947584c0987c20f8c0718462976b086c10981fe96b30f841f1861908c524fe30c845a9173420443a472181c61c82345c243029207fa2d7c2ff14e9154e2af856b0b8221020dac1b5028607fa251c66f0945102623e85e516b106767fc8409078a154c45c893f0b5e1d6c3a5819d1c961a2a2d7c5af1d363f8c384cd611e050e561c3833e833b358474d88b9072a177445c8395127e3d141e28ff907c206721cacd8d102635da0cec8130b6635840b9870905823bfc1c9839503392bce4d182ed127529b62ea8c090581296e52d8c2f054e303252dc29d053234224ddc24320a924fe7508f031fb1154e2a985a71ef210248088f031c1a303c0718e2b13c2159c3848561058220d61b68c088e1301541f0800f1e4a20d45da468b89da021a2a9c055081224fc04380d70e1235841b68409127e021c06b8dfb00aa1c246b081731d363ff471585ad010a00ec79286310d16154c1e28ff918120b045438ec91c1e1774081874b151226ec1a489c910b607a438683b69377102449f808701ae37ec02a87091ac20f147fe8c091c5616b47fc8e9b1e4a0b042ee89918d821d2a49fc05507c2102449f8f0304a6038c7508d611d3638ac41a836b18123aaa49fc40900aa3ff438480d705e120d61e2824700fa20d40d080a11b963ab2345c055007a2ed406b868b0e133c0c57982dc8d170f1402a803d010a2ed406b8dfb048e20d412883e11ffa35847158e9b06d6028479c45078e96141c770465b8e121bfc3a545539dce3bbc4c88ea109b23ff40438055010a00ec6b08e9b0b5a16cc409825308120f147fc806307ce0f842748553127e040c12287eb0d1629b41b6865b0a811a2e36386c10cc64214345493f9d4213647fe8d6102e63a6c2048e2b0b5a16cc4098253078a3fe41f0822d1376) (ReplayFast.packedGroup 6 0x1404f82c908fa11a447b85ef11d10a261be860e813f095c12a80051c76236c30782e5059209441c0809f06ea0b2c07f88df05d20cb459a8beb051222aa165c01504ae09540028e3b11b6027c1ba88e50aea159c17286290bfa083c16482450af215bc16585331d1a2e1c64684371909027e47285750ace0b9431485fd04ae0f44676809f17250f461c082e504ae09540028e3b11b60b24307825101fe237c1748bef065a1bdc455438184ae09540028e3b11b60b94307872b06fb0ba446f42e58592083c12b8255000a38ec30780210aea236c47b85ef11d2109c47284a10ff623ca165c20119fe216a164c2c91156006c128825300260a2c7d18b308593095c00282510d1e1b3c19b42338c1e0b841728916841f173412b8255000a38ec30782530daa236c44e81ab046a08cc1e88c4106fa0b2c164838111ae083c46f43818702183a119c25704aa001471d866111bd083e30783bf04ae094c3aa8e930fc61f6c107823310591b566d2860e8d3702b447245cd84ae09540028e3b0c1e237c6d2866118dd14867c4826089f71d3c1ea8ed310dd0f46307825704a6095463c8c91058e3132002c00511bd0cb612b825304aa30e41ba8c3c800b183c45582e1000a15e412885670aea094c2b788fd11b613ec3a78c4117e609ac14388d707a21f8c3ed832d047239f41e944fb8daa237a1afc43316cd0cb630783bf04ae094c12a8c4118de324413582cb05920dec46b83bb041e08ce34d835e800b183c12b8255035e0e641cb87250da606940dc8233123623344888935114e0b841b18005065a13ec2908924865b205c3f28dba800b08cc466872512220dcc307826b12360b8412b825104a609545248c4117b630e461e8e010b9a024c13787b30f5a2ebc3df8799065a0014625423384ae09541cb81b904662272002c005108d08ce11983a911bd08ce307877b04660e0613588aa8467094c1288bdf04ae095461d839703720e6436981af06e6183c6d288df115623cc44e83630a4608cc57283811d9600d42c58df11c111dee46b872584ae094c12a8399072e1ce450446e98e9a1542307c8d104a609547e486e911a2183c392848e8dd31ba4455472b84ae095464a837518e51c9612982551b191ba6468825304aa3634374468b876a1a2a374c8d10c1e418439286e9110611d449547258ace15bc12882530b8a307a374c8d10c1e1214239887c8dab0e9446d41198b7a0462330c89d0746236a31fc3a507a9183e071862511a517e62b3856f0b8916d6350880a8aef148c36a41af838a06ba2b6c77b1e8d15966748fc889af136475044d587360e5c2ee8764893303647b443e58d6e26421f1c6430c96198a1f0c61b14bd0f66428803719ed0f2e35285b4877b13bc29b43818e9e1fbc1e84377802a1b943749014868b2d345a7866116e90ab64248b8e835f095c12a86eb073d0606119823110ed03ce11a852d08fe02b407941618a22142c36f854082331d4c7f4406b8b1a17e2013cb5b0806345a00ac0150702238454e88ae804708e43c58180803b100c679401582c2008c0358119035e0ab4442856d070215941f085c511c222ec4968015004e1f8427684650eaa09044874015804601ac08c8161035e0ab400e856d050215942e28015068a021483e8d0a868b008c035811902c206bc156801d0ada0a0444288bb0aca17145988ddf04110ab643a801d0ada0a041c083e10dae392c47082e11206241c120875508da1544748881f112a20342768eb1121106be1a2811900d60074011801507c223841568083035d0ab600e856d05020f8436b8e4b055a0ddc48642ad877a09ac15643bd920e0dde236872a855b0e041f0872b1b761f7c3d5907305590d160b0888511c20f841f183cb0e5506be0d786cf215106be1c08b3a82c3005400e80e7010604641f081610d9e42a417688e082c301ac00a801d01ce020c1c08b50823301ac00e80230ada0a0446588b5023221c40b0846508e2304c45f41618f9a06bc443815d070205820d7c4ed118a23846068725117d046672588b30232221c0ae83e10dae22fc1c0846d02c3275c470411987c21b5c45f861309da1ff4462406b803a008c2b6828107c215dc27684ef0c7e232c45a88c5118601ac36b8e4b117e22cc065c6130ff901ae0b086a1077a21a41c083d907c60f944388c0d00d6019c11f8483117e30245ac88b30196087445e85250a96207c40d881d101a1f2c3b5883109ae13548088345068e04642d18499118e3ad42888d09116e1b4c4678377035e1d341dd87671b02183c3c647cd91c21cae1c085728c7f15dc0118371003a15b414083810e560a3c64e457b8f9a3d0a2bbc02307020f842bd863f004e33cc00e856d0502392c395887b0aee0f8436b83810802100c67e86c310da3402395c38118a118fe2bd86cf0d8e0074011856d05020e041f083e5153618fc36b8e4b0e5621ec44388bf116a22cc45e8f59118a13a4461852510523e642018c5e90f701dc446826b111d21b61c088871d3622d445e84e9118614942598f9890531b3c1f0801d004615b4140872b04961b1c1ec83e51a3e348c6928d290cba0a5c2d08583117e22f441485be8e57318c2018c5c8c7f226c03b88ca80470db4011457b8af618fc443472587c630243f488b88af701dc03988708ae71d5451d40238ae6008c013c8cb1136)) (q (ReplayFast.packedGroup 6 0x119e232871c86630cc45658a7708ce0a9455d446788ce1d0c19887350da242f426484fb0a8a151c4b8896f07d22b52264c4c903022b842638a7702fe2a3227dc4c90662060457084c71c6113260c08ae10a8a150c27d84c909e113ee19882270a8a08640d184f08993052429c446788ce1b0c5734467866216dc29f84238432089c0d189228663108c367833115ce0ca439e873506460cac1c08aeb15a21c6457785810de6060457085430a7a14dc0e484b91e7a2b72211c6cf06620ca41918e37084510f60c08fdb15c1108e10c822103f62b9c1c08a8115a2073c0c08ae10a863f6c29e84c509721bbc5778f0b15b9106e0c08a988803007c16043d983022b842a18aa8879f1f0c400841a877300c414f892687032a340178a7685c70b8c56d42f9806a3d4a171c40114ed06b656c8ff5156506060d682e30302150c1dc838105f210f41b483d887730e040c08513043208842a18547077205440ff843d0742108c6b242e3879e0b8a21eca550a322962211ca610a322e5452e43d993ea14644f843d38072030c1e8c01701050f3e0c085130442150c277868b06f50b8e27782e2877306042a1837a8703144c39e8735076a1a3c38d437b86f6149c28a8a6686f7299428c8a6285f313244c642e38302150c144c2890a524232144c9b50a2a26ca11ec5710ac617f20d6c1ad0302146c4d241ad8302150c51a4181830206b42a38ad9085a2ada0c0cfdf03010766024804b152106b60ec85470a8606b42118ad883b310b421981d915b608c63248aea83b310d421681ad0a261d1c39a865115ce151c5408adb091603fc53b81d9154614fc2ca82210c022d5c2a285471e460fdc11841d9957603fc53b81d915663c5c80d823188062b520ecc0311032100c3cc8231152106b60ec81ad085a2b6a0d6c1ad0ba62b6211bc00d1f5907660d685d315b210d40ec8a8084631e9454741d9835a192457385690a8a151c1fa848b15aa03fc54b41af8cba197c56e8fe1158d06b60c08aeb08662b620c0c5430a8e3774575843d1501058e28188c882b31a8439640f19cfe11a4408881b0a9102fe1d28c14815739c4634827e815314ac67a407f8d221a1c2bc40218cbe161c37985cb0cfe21343d6810d13b9006e186830f1fa9004e00988ab0c1e21cc17180cd0042119c22280050742095c12a886b11fa236c0d783af113a08c446f83810a4606b43a784fb077202b405480ab03b21f8c3ee87d910623a7c70183d10ed212cc32e8c6d02b23f42009c021000a0dcc00981c9076d004e46f88ab10e6004c30782e300c601c400d826b07a5006e002825704a2094c61e8bdb158a159c19280bf07a5004e002802106e60edc455860f10e60b8c12b801b04a2094c00980f1187a2f6c594807f02ee05241e98baf14920be42b383d9189503c6455860f10e60b8c00d8251002609ac0b18b1701e201fa0b1c8ab0c1e09ac439823d05c600141d08257003609540098287079e1f8c078807f166a2ce41bd816281e305dc1e940bf98962ebc17c83d88043008400283b5113900860c08873046e1df401081c9002602fc45582890c1e094412980cd0d3603c20b1c60f019a0efc12b825304d60f4c46b81631e1223ba078cb8101e22e0a11bc8ab05121f8c43980050742237c11b83cf06c60f4a118c23d0462228243cc4191ae6367a23dc49308c1119e443846708e211ec48e446790fa221c2338878835f236c0d788f2910f0a2400283a120de237a442c6930675220e02e8ac2910321740fe487f814a177c15f487b848638d40fd487781c200a243acf23020921c61cf822d059e39ba437c243043607ec05d80bd0af91afe01f86be90db1b7c38c42cd8c260b3235fc0971405102629584088b1f16a4129858f0d7e361433185dd0af11a0e2d485c48b5716ac7314015802a1a0a2a9c0150aa521a600a8f048d97005436546e7802a1b9a420c015108106fe00a81be90cf00544fe4863802a373a0adc01502b5217600a8ee88977005425d4859802a3be2428c0151e51212600a8f7a908f005475c482d802a40aa414c0152029205e00a8fca9017005485247fd802a2bd23fdc01514f11fbe00a885c836f00540db47e1802a3d2a3edc0151e7104fe00a813e8f9b00546dc47ab802a382a3c5c0151dfd1dee00a8dda8e5700544314725802a397a37cc01516251bde00a88668cc3005442c463f802a37b22e6c0151bad16be00a8d6a8afb00546b4416d802a05b2014c015005115e600a857c895719bc27f84aa8aef09441298b31051606841288253155a2cc22b3c32700090f4e2bc85670aea15bc46b857707a5165e12b825306da0d622bbc25704a60dac58344c38e76195a10fc21f1ad910463a7863e87a30ea42bb43898e9e1be2119c23311610e061d48ae486fb0a14564432d8476165a173c36d0b5d0b963378ab085972a4c53742c982520e22163c5851da90a266d8860e841f0054162860f1cb505661278158813f425c012cbdb17e20a4c58b4005804a027c10780050c1e0a242f788e510e608fc23f88df05ce3a72144c005041e15d401084270942027c307825304aa239447488f30822320462d82c719550096164820f11ee0a2404f88df1d261f8c4118241000a159c2ba85fd11ca40fc292851711d623cc74b820f000a15e40128d670a6606ec70d871f09862ba204fc8e5041e) (ReplayFast.packedGroup 6 0x1a5443482dd003238a245fc36d1c8d22f62ca88bb9ae2180243ec0050b9a21f245cc519067122de10b8229021522d62a18600916741a42ff48b1848607ea457ce650275229e6a58c1716d51b6e30086db0af122963ad807f1147214436848a188c6122a44fc18d032a0602013c0271a19226e3f58ffd154d225e2a185230c0122565f688f891231964311488f90fa1ce4834488d8dc221f215dc09909aa0aea445c005043a085442481fa910f165476e434f8b620d3a441c75904e10d4e1348aab07020d4c2a1857890fb1a3c3ab87188f6f16543db4873850221742d7818090e30064431486b8e721cbc368486583e2079c0c0477b87fa081429b417581ae0f1405e81b920520d0c3bd863f02da15f40ba45458c362d8c01c8863078a00143cd8545037a16bc0928e0d07361cbc32b4853867e01fc2ee83e49033119c1c0833c8bf716342ea85fa8fbb31ec30047d98b26421a269c5930c020f8e2fb875907c61bec26945fb8bf60f1416885a90f9b214411847b79ae217f23d4c4e107ed1e9e1238108861300e402983088f4b2eac3b2c191033e0602184c765013215a418482ba8f47174410c479580fe400a3bec4c101851dce3ad86e10bee21440d7822b0c2e2162269c2630af10c260028029050606f418484d480c30f0c12280bd017603fc07c85af00c2134642e81808417207c40d880d102213442698727041613e2280c6e70a011da610b8229021105d609281748e97270c4e589cf01962702142cc0b19420a146294747851a0a645f145018bb610aa10fc509043d0f3e373850e83a30f041bb81ae8383045c0e88033079e1dfc09d4193838206f40144189807e06240c984c10a0203040f082c68e87105c7914431971632dc2188cb48d2f41dc34b90ac8e7b32dc84a8cbe8e6b42ac659472d890e360a38ec24300f606dc0c080d301ee04fc0fe46dd89023b32350c2151d791a6e7ea903a8d17091c06b81808d0f424c5ec467d89022524236909313ed19b61b590208cc7192432ec58d13c117a612c85e905360a745bc45018026130401f813f0181139627284ff0a02196e0d7858f101118fe02d8057030118b60f0818087232f345e584af17a505ae08180fb02ce0dbc73b81810fde05ac1c881b70142071a2f6c0a1030117a65ff8cdb05462d222d5c101066100d601a88708b1f00d4441458b806a3bda2b3c0350b1d151e01a85aa87c700d41f143e5806a0f922a2c0351af1039601a80e48a8700d46ea4507806a141a29fc0351dc1148e01a865a872300d41c84521806a27ca28cc035178105ae01a816a89f700d47f244c9806a3fba260c0351d09127601a8fea88cf00d43314447806a39b221ec0351ab1108e01a8e78883700d48114417806a2aba1fec0351b5d0f6601a8f9e870300d43364343806a3c7a198c0350f990b8e01a8f30858f00d46e34273806a1b72131c0351c45098601a8864849700d46f54231806a18fa116c0351b0908ae01a8d90844f00d46db4219806a35fa0ecc0351af506be01a874a830300d4116413d86c22af46c490b281db00d47f587b6811b00d444183f8809b014c753403583b21d1c39a854701da00d45518489009a379c328404d81da04f4540808d151a00cc0268aef03022b847ed84b915ba06bc42987831d76363c56881c907b106be076808d03022b8409e8fdb095a08640268aef035e19f210cc0ed0a8e12240268aef0b06161c1188ae6811b07640c08a9f15c100d60768547091603b409e8a81006a0134577858b011a06bc0c08ae10a86039c6ce87730f3e072441785390a7a12b46ba40ed81da2b6c2a3820681db089c56c8adb04962a0421881d91ff22b54223822b0432151c0848abb01da2582125c24b15b6060457087470e6a151c55d86570d9e2b2c82283c709922b42125c7470e6a195456d8aeb049618cc55d424b95b6151c0ec8ff915aa089c56c87a715d5089e8038fdf15b61d1c11587350432042486042218ad6158c2e241ad8b461e5a026c6c3009a2a048038ad903b2060457087470e6a151c573841b1fce3fe45758ad5027a2b6c327862c827b29ec0ec404d811a1b0c260803300990236047808d035901360c08ae10bda2b7408b81d91ff22b54361813d009a1b1c5658ae7052a092c1ef875d0ece1e643d482c704e62a8c1a1831f158d076653b822103b200c414f8261044e12b4577858b035e3d42113c54509e207641b0818115c2089c2a190210a71098613081310a321b0c1fe426183b20d84211422186622a8a0ecc3311546098456581d90d9e0ff20ecca7700620924130833103022b842a1854704423f745408ad907ba023c13184c509722bbc56e858b022e0b8c57381d90a410b8e2a385431fba2b641ee90bd15aa012c76c426384c204c4198843d044306045708543044212b426284b915022bac5778de915ba098c0d781170f3e3c6c4178ffe844304c40c08ae1043208842a185370a720ed40fd426194ee0b8c56d83311596119c3678ae703b2403c2a284fb0a320e045468aa30492161413087990f421e8c40084f107ba060457084ad098a12e45778add035e045c24e8795082e1d9a28cc1810bd22b8227dcae703b22b2c198854702ee066c1c08aa3054609843d0876f1f0e01e2233d00715b10b8e23287470e6a119c17186571ab50b8e23290bd05c62b52264c1f907b1))))) (q (q (q (ReplayFast.packedGroup 6 0x60e35d8465030625ec507836702ba2a4457b8ec30f0e1c8c3e4834704d209ac72589fe8d77294c2338e4b030625ec4ff8a0f06ce09ac3678c50879305c40ad42e19e4a09843708a868307060c3f383c908ca1aec322857305c21b5445e84bb078a086235dc889079211940c187590d760b8436a8883117a17dc2fa83c51c96134c45148898d9e060c34780b9079211943f3891f0bee17d435d82e10daa21441fe88bd078a3a3c06b88f111921e6c543856b001e007c7928c11061a3f0c19e8131111213a43aa8d65156e28547df48bd8fce1d544ba46bb8792119452f43c988ce0f242e1907b0fce1b3c1428e4b08f21f7a21eca3119410f264da818387921f9c3ad818308ca121c52f8127087a3a3c725901b0cb21aec45e86490cca3c8c3dd89a514720ea46b248bd9c9619447c788bd1c4e3cea35dce8f078a1b54093875b155e1aec0e88ac904952abe72581270ca23e3c45e8e2718360a7468e443d85c21f9c829874f12e9060e2338e4b07921f9c568846715aa10f43f386c30d72170c83d82850792381c5568acf0742060c2748aaf067d2b3e55a85c30eb6326c836896488cf1d6c1298acf1d1e186c79f8d711cea358c533846695ab1b3c5294ad185c2313c8294a538eb6195c0938a5295971fa47dc8d828fbf28045248a10887b194c145859520f50f263ad87df074200143f3843d08ca297c09383c905c225d474780d71c9627ec2a98e691c4e28d47e149fb9f1e2b2a4bac9fb12ea01dc7484acb848a3a3c06b8e4b01b640cc1a18a8694bf1f9c2b9443d8eb609143f3897714be170c83d86cf087a28c4142443d9c1a10f252fc6570d2f049c34b497799ce1b5c52f84988fbf1f7c3f3c36906c625da3efc7e71aca30543ef878908f22b1457b8a10959317742334a2187462882563c4bb0d8627c24c1c6e113e125fe4bf83690ae5060e4c1836900ee060a562c9870a5625f2561ca9b111d2af64c383a512f12aee0a1814f00512ade6968968830736ec3ef878915061d540c18ab71e65260e4c383a912d125fe1208755130625d47b6897e956f057c0e989aa95671b0c19f46fb8df618020c9c3c103252ac64e490a10a5614b44ea83b513252abe01d90409553271c4b68aa386ca270a54fc9c7139227143a68dfc953b06dc3b24a9b90b21a9483447958c2a185c3ca4a9984d209f454bcaab04c52a4e2a3891a95232eb44bd4a8f9a6a38145d04a8d98a20a5c5a84a7b8cae294e30c8696918309fc00b8500832702140c98764838312c40e0452190ba14822bbc57711812936681808d03ca04124f6c9ed06ce293221cca7b19a510b621c842d173507660ec8154937341bc52946d985fe1b62144c9b905112a0609e8f3a94f72d0c2018cc294f30f041864a778c362e42537c1a10515299e42881d0850f2fdc6228287193d29965fc8c47050e3282531c4ed1f9d2986128807e8857028c0df842a831f0b1c0c0818f0c61297e02a863094bb09542e185c10d72086443885dd0579296e213862294ab17740d74a3b86da165c3ff4a358d721d6c12a8a099ece074410c85dd14d113ee27d8b968fff1d6c2a987ff0ca21b4430a807e940741bc4f347a98726230a284c58f0f520602223c86b201a111a27dc4371a1d04ae0b383c30d661b1427d81af0256086c27584e70a1212a24fed021124927de18b832306b51ff612387fd1c7906f605082c1057e06f430d886293e7036c15e49f18eb21c6221ec21104d22aac1228f41087915166588ca908062cf2184c545061119c63388336922717d42fb85cd1225277e38085d10c0126d63ac80b90cad26ce1c0882893231ac41ad498d8d623ab24b8c58d0c0123be11185f305b9119e1608f970b52036a112c3c505ba0b647da8218842f119c47741a3842e08940d1430f861e0eda4b7c0a1058121ce12281e5017a105c439496b81ee1d924b2c5c103a208c41db496189c2118a49bc09b08c524d60c68924887b16a421e47fd82961ff2498c5430bf924be17f83b690e30f040d78227844e21c2496c6e5073d234e07b80fd007206dc05d88d28d571d6435581ae861f0c3c1cf488582e60d4444284f09257398436886a90505056e05d815a899b3dbc26649298dd6407a493c7590ca1249626080c68d57151c1fd86ab0e49248e6cb8ea0893b127470d491f8eb2402a48ec21704520412261c72f0985246e2c783fa8e1b1c0c3864917820203e40c049159f860ebc6af49138d6206ba488c36d00fe1b42487c3c505b235dc02b88f6921b015c14046af802e1aba484c58f07ed241e05e887292071aa41b6906892031d5c20d48fd8c360b1430783c50eb621440d748f986ca277a47bc263050123d60d782630d620a02438c6e50af11abe0068870841b30fc357857881e7083407948f18c360b1430783c50bee1f32078c52b01e123be24e84cc88e711cc4b248ed8082319a475c4f10eae4032470c2e31c351c3638681ae91bb3cd40d7438d871a07941db48db8a8e0fe246cc5951f891ac635886ad0af1234e2be81808a1f1b9c0df850e91a3176c0d743878bbe383c03f8386919f158453448cd896a351a465c07f0ba20f92464c7011185231e4b582d8918b1c0438581ae91871af436681ae90fb15846ef45679bca010c2c880051c8e16a445f85670eb61aa420d887d067207442ee86e70ce21bb234ac03d0192) (q (ReplayFast.packedGroup 6 0x35c42fb86bd11fa0ff436986df138a2b5c4e8422f804a01b4134803508ca121c4e589c9138e25b41b090271d9a206c3dc87f9031e270406b825313aa3d7c1d28993138a09141a1834d186627ec108c75b0aa5063e1d082cd101e3a04157840f13a23f544e283a5074627542508992806b01b401a82470122063c1b78664831f01b401a82470122063c3ac8c7b0395063e03680350ca6091c1348aab04223a3c06b8e670f4e0c241c6818e842301b401a824701220dac13d409184d22aac02982110c7d00d6012803513aa1b3c3ac806d04d22aac32b8c7b1722024201ac025138e25b403682691556094c1b08f5f132609144bb89cb204e11b41d28573138a049c0dc863f026e16a42f98fcd0f1600d20e5c269155639c475384c304c506ce27689ce834b1fa467384990bde3a220abc479139101b61b8806c81a300944ea80d113922b2c51880a881a3009423280a91391032e1e1875912261952036c6cf00d902be55e897a81231d6408382111eee130c32b86190e86236c553406d86da01b47258091004a27044b689c3132605744e483bf004a25b41b089b508ca121c4e389cb0eaa2e54068852d1f7e072c6c5409182ae01b472585ef048a1d6401289c112da092c4e589c708ca1d5434783b513924094728881b20ae2742036ce4b06c20094073822f08ca121c034c9c1115222b44b689c313aa272c4e483bf02ba1d3411d902501a2184c065852b209a3efc40d881d139e2d7c034806d0ff21dac3fb83eb1d02203c0d2811313a2103c04884130ece1d743b18771015e07240d58eb30dd62712057c1b3015e0eec221869d0bce1e32117c1571c96009408382110ca6130c0538f170bc20acc1178245061e0e744ea89c7132627143a787928567055c24c810b0ca63e3c6818aa684971d6c32b8617024e22dc39a415782ae040c12289b5004a355a0abc36d02ad06f6234857282af018c1b0802512da270c0ae815708ca275c4e341578eb6195c4bb869681470df45f88b19051e2f72030ca8d19f900960308247004a055c2e080a30c36191473840a3814601840ab81bd1d1e035c51a8eae837b055c2e085c3004a094c1348aab0eb6028c03082b304961ae40d786e7046221c471e824709323a9c73888c101aa18fc32486bf0d75055e0128253014601841258a810ffe38dc21240b58c362f92012c75b014600943a482cb123a37840ab40258146018429e87bb06fa06f405a8127004902d603080a30a7a1eec0de8e4b1cfa1c8c2e085c3048e12641a38649016a1e1a0decde11bca30640de40b586fa2c9427786b904321b9c41280b5046214da1bed09706fa0a6c14c8b2a868f01843dd853d0b86091c051849920f60d1a3ddc6cf0a7b01843ad80a3166209441b8879501462cc403081570ca2109660c8c11037b010c71e40a380c201ec0518759037a10941298f4d14ee01342d486651d1e244c0b58654884b00040de8de70a7a186432284248a7b06f40308e7d0146092c39184bb0431092e1b88060837b028c3ac8061037a092c1298f4d14ee195c32885f70bea134c29e87bb035e1c0460e47bb84a61ce435882608e8f214476f424b814606f45378060837b292c48f40a3814629dc7a6806100fa01ec3ad824b0b82013433282b31d1e1a2c20d85dd0379092e3ad80a31e9a094c03086570ca23e3c7138ea902d63a3a051c0610146185430b8619049619146f384258d9e0d1e5188284849706848018a610515028e0008e4b00c239f4125853d0f0e1c8c1a3864901f603fc24382470e8e060427787ef1f3a216c05184248f0f1f7c511474783220182391c60f11ae292446f453d83420182125c0610eb6195429e80a7068e379c2e18971159628c42e88285032e096c1254285850a1d1c532453d8eb619541a387690eb625c435c8542868f01843ad8651149629ba143c00d0c7e2c04618871e830718fc13f41578ca238dc59840ab8b1a22ea030c0610172060c35483c300c209cc1a385c10b86165c3e64061868e17042e181830d521d6c1e184ff0e5a02ac322841b104a055c03082530dce21c41438e8f01ae1774534882918323f0c1c0853d14ea216c1b08a2314723d7c4d2428783060d1c055864502ae0184143875b09fe1cb42e086a90b86094c438841b0dce20941e18ea7001a03540b78de50d76245c35f86c306911aee7e1853d10b6288c50089bf14fe3d3a143c75b0b821aa42e1825310e2106c1e18965050e09fc74785dd14d22452143c24504a60f0c00b80d502de21cc082406182ae02ac3ad8183068e13fc39685c30b82191420d882508ca1aa47258061000a1b9c367835d093e30646f08b25050e414c36186bb053240c235dccf10de63402030c75b0c8a17042e186a90786165c1b6896506ba091452680611831055e0c1875b068e02ac322841b0b82170c3548f25155a21c40ab804d1e223a3a0abce4b030602ac1a3875b09fe1cb42e086a90b861914556841b0dce03fc6f38063104a11941b6835d093e055c14390530d760a641468be08d771eec826897c850f0a1c4bf907e81571d6c0c1834709fe17046d986bb020e02ac1a381830d763ddc367908e8d77060c1a384ff0eb619546d986a91e4a2ab45c886cf06ba242c42344ff8b861aa43ad83c311690d1e0c18903030628ec0c186a90eb60f0c2a18f8f10962442135c4ff0a6d) (ReplayFast.packedGroup 6 0x1b3c0b4867d196a1a5400d843b0912113c382900107962ae40d785db00691c1636686bd0d76069c367836d02d219f465a86951e4a021c55c81af0bb6032c01a82db07951aee21d801b0d763c947e0844f14ae17fc36f8ab911851aee34a8087003603ec21d85ff01723cb234ac01b1e4a05a434a867d196a1a5e2268f8b1fc51a5602a8085007641ac00d88091f423c940b4843b1dca3b6c1b68c0f0d2e08f42ff8dab0a4629e419e44578cea02e45b9900288631d5c38d401b82d2006c147843b0d75006e0438f2502d210c41478fc10876006c84980b90bfd006e792816908620a3c7e0836d0d2a021c3b48a571f4210ec02a8c0f08ae0214835803b0d2e08f42ff8f150036231419e46f7824e076c36b8e948dcb0da41b189888daf3c6444846bb8bfe10c464e8dc512060d9a358cc270a791a7684f8fbc8cfb19f465f46978d1e17fa34ac7091e311a2e05c85228cfb10dc5c5418f831e0692095c12703b6218c1e28e9510ae00ec713856905820e541f28fa5025505a621d843d02d20d2e4be834b139119b67158e0f0e4105a60b48c9c869b1aa41a6436786ce2aa2309ca2d0be726141b489d28bdf15a42b085c48bcf3c94578822e8b573c6432c43678fce283c1b3897a8aff0cfc497833a819717747d280cb058115b634a81da8aa7119433e454980aa41aa055c1b9015505a61b683610876018c4be8a3702d2284229ecfbd213e3e32297ce1b18ad13fe39084888993278c4f483a513f1130e35b86c10a862dca258c95f193908ce1df823285c3389c5fd875705c112662c685c50ad241c2243cd4d096a3512236c5930e0a24c2234c43b0bfd0b6e7a680531e1e035c16d44678ae22e2221ecffb146d10ee0128086885b00944a541d18eb60742212c0250f6d104e07c85aa87fb001443342cb88ca0b2a1fac00510dd0fae7a28868841b0efc37b41d7841a075a068c6e501a108d611a8d9a87c70f1434543d182ce19b21dfd06100250eee2fb85f5004a004c2bc43a784d22a5a1c6c5b1035d0d761e284c884130094104434da0ca1f6a1a3c00510150cd61768572861f289c4e682ed12a90c26241856c85930cec164833e85eb003c1e8413f800a04fc45842cd9322094c1ab42cb885a2a3a161cfb70bd50ace2588d42851f2e2c65b843b197d098e5aa829b181509763ad82570c8226ca125c29d1a0908be8328846825304a40c0420d95560a4c1468a7083af2aac55a828f14e5072e09881d7113d06f600287e083671d6c368412b87260cd2078c12b01e106964f6898a831f23e44b9412b874e0ea41d189e481e3266c47d899681a30c1c1cc40cb87260cf2055c0a1058502466a48d3d072101a64de852f0a4e14a44db40359e4a2ab43738428804b009404889d50eb200d44e388ab00d2091c05583c302ce02e42a680cb08ca121c4e589c91d9a207c40d87ed0ff2034448f85b7037a03c423281670786091c03180fb1cf6060409589ce81a30f0c3ac88ab0bee17d439286b106ba06bc13b86df1ee22702065c0250122275405580b900d222ac06589b50b5239f2055c025138e01a44e180ab08ca121c4e584ed139e3ac47788ecc812300944e3874f01220342078cda1029605043f089fd1d5d02460348167078600d401289c7048222ac123875b1cfa39dc0488487139613b44e78f6d13823a3c06b82750d1605ac75783311c69024604881cb0c3609dc6d98d6306a5034601289c704821d3c03489c30156119424389cb139214ac2a7881f101a3ac40d940ab804a00d43ad818f08ce170c72580d101562702068c069048e069456540ab804a271c03482410eaa272c7b681b280d301a401288ab015612ec0688aa901722402055c025006a01a44b689c704721d6407880ab1382121c3aa89cb1eda273c347900c81571d6432b80ab0ca503c672590610eb239d41068e6881a301a401a802501a2170c2e088ab138e272423c85731aca049c1d08ac70c9217d456687cc81a301a43ac803501a21194078420d84d22aac3ac85f70bea0f8c45140f180d200d401288ab138e15cc54d888281a3195c0938619087902ae30b900310b21c44002406980d2186c83080250eb6034410680ab0b8617044e3896d13aa272439683651396270c35480f0841b0344034875b1c96186c83083c5006a195c3288465090e35c4269886b201a106c1068a2f144628945148a0f21321522106c025154600944b640d180d21d6c30d8e8f20c2009410685c3138e275406883a5138a0ae4533420d80d21d6c30d82c5006a009431480e70ca235c4300857f0b2a327412e8c06837b3ff42d3849f07e901a601a80250eb601a412981bd0b5238542e189d508161aa427f90750dae272c1068645139203c620d88710dce271407889d0841b094c32a83030df1055e08180fb030101a63ad8157041a1cb401289cb006a271c4ea874f12da08e44e080e71eda273c24f89c306ca01a2106c1bd004a25b44e08035138e055c3ad86490c8213fc4e18365159a32846298a5d05e906f63ad8035004a22ac4e3896d13aa27043a78239031e121c4e58f6d139e1ffc3ca900d0d4e17847c7869110e22a7a0abc02502ad063e3ad865711561e52036c20d035d00d61b886cf004a00d44b6823b1392121c4e5846500da09a41b089c7037a1d548138ecd024e206c3dc87f9031e270411787590ca2))) (q (q (ReplayFast.packedGroup 6 0x1a6439a875b0b261ada340c2250c230094009849f8f2a04da223c487089a111a235c75b0da21a94243844707f6113400c846a88032db469484031a99075e2ee8393080214620e1c271044a13b40eb802500261e543ad84ef162a1a646088011093a1a040e18e7d0e8a127c3084745844a075c3ad8b150d32165439a86b78d6e22d234cc22507e7009400987fe844b009413882250c821ae400981d1118e252c32484ed0b820fcc32085c30b8200040b143f387e6174c4b843f380b232ca112c6b904e213bc27685c30b82070c3ad8e7d004a004c3a2864503a2089486181a3035e08c4373869907e5089613887450c8a119436184ef09da1d6c73e80250026027c3a484bb0e320e84112876992961b123a4c6b9004a004c0e885c30b821d243a7c00104311d2637383f28e8b09c43ad86551b06298c0938cb28e8700947c78bd7011242a2396cb7f198e2e9a2f6c017150d16d64f389f5133227bc1d48e4c838709c401285b50282052c0e1894b193916d613880250d42022464e408d8b1e060404680dd00510d1e3ac83470ca9027604e85ec8a0f136c283449f9542429c1498e4e87e7270c4ea89c5139a27442da89ce87871d6c15cc025208e1942138c3c3093e1d6c0128013024e09c432b8465129602241e28d8d118e088c15c8773211e0d9c03083f2893f0f0c3ad872d0d52127c3de47378b26277c1f24735804a004c54d472d86ce3272228c45103011c961f884f08e47288c1b28a108e3715cc52c467b872619ea34ad09f0a6d19c62b989c688eb24ec23a89a687e7270c0ef896d20a227521e1c3f3211e088c1e185c10426086c24f891b0eb61aa41ac85c3004a004c18188290df202bc1c388a10ca90fce00080250e3619141f982250d290fce01280130e36191410c86b903a21b0c3ad867082e305c41f9469592961a5238dc7230c82170c2e0875b004a004c35c82310e351c8e012875b0caa049c34a471b8a8625c2358cac1196d19c63388de52186004445c46718ce21ac210bc4e9042e3c1a384c095126d1c1623c895287e703841f946f79ece295453446e58ae6254200eccfd003a2d4236bcf1d1faa2b7a366c4c70a811b1683789c68d83131c262833e8d77130406046b1866e3e4c19f46998d320a341528b2c8d332cfc1498c428d2f0a641528b1e8387186c1f5405980b2070a235c539093a058212fc46b04bd1a560ef836716751a060218c10838f00640e3467d9ade274a0d2c953139201c44be418f834a1b940c7467b8bba1bb21d3c3a7030519ae0fa80c4815b250c4c989c71392275405683a912ad08b629689c880ff0954116807e8cc7009424546318b4e246a309ce411d4d18465098363144d179e45488ad1286264c4ea89c5046b184411a45db93a6272c4c9899513990df60708ea681472fe45a0829f1941027e04f80a306fa40c22ebc025018916ae2d48eec838f005c0e3863e8b3341d470a422d8bb2177411642df843a0b7a2b6c1250619155e34085570cf5110620784408acb010c06445118c7e3a9a165c0d710a9092e3fd845a83ab397438d40fd8596092c547408590be289a01dc03b1742074c5bf403b83aa073c5e6401b8002021c00d8631007603f435f82c68077006c04380fd0c620b1c028802500722bc404282211bc21b3c361803a810b021c012801b0c62021402a80ff20ed06fe0df851083df00946c981da825307bc0f28180824b049409444ff804a17fa236c46d0bfd0e46012868b0bfd0ace34c833e81130bc4044894a812302441c884b50565121e3a287370da111a65bf8bd1086e2f1a22bc3870851113e33e8cb488771d5c3684427890e2f3a1c3c5d711a10cb60938e9503b50b8627e84a484972e7421a8d2a834f0a9c14c8c2a82d3106c47b416384622314002412b8496302a081cfc5041902be1e186a90a8502160ed81270d5d00ee84782c8806b16ac43f401b887600d401e8af100362ab42b64035803610ec0ed808702d210ec04280350aca3c0c2448622806b2bc401d8085006a021c00d819d1f423c945568169087604ac0938e950dae0f1413b8853070e13fa042c08701ae00d421d81a71ae20b7474a90710bfe240c1704035803610ec0ed808701ae0db401a801b033a3c940b4843b024e1bdc42b8e951c4e15a416083c50912118c33586eb118500d61b6801b010e10ec23480b903b6021c42b82e11d29006e01a8c9d003600f40428af100a2423c1b3401b82d23c9400d80af0cfa32d434b8035193a10ec08186c30d9217bc35c84270852113c102866d009a0d9c2f3849f083600ec0b184f0820702bc0b4867d196a00d464e8087003610ec2cc81030ad2175c2ef8e951d520d9c309828b12061aa483a82ff13aa179454f41039e4a1a5c04381031f422ab4213842910a2113c83484571e9a0cb43608693040a13c4283866d0d8a3c3a22bc85110ae0f2c2bc909106cd0cb604380531c320cb416d83951c1d0cb62bf888503762a22057ca4b015d069e2e78456815f10ec01a80af010e006c07d8f250bfe02e43ab8f2d14ae371436f906912063cd4130907905160e8455840af806a006c21d8c0f0cc622ca01ac36d0d7605a433e8cb506c2021c00d84651e4a10ec01a803d06560c8c18880c91c92329c2b085650d6210a449486cd10da02bc2b989ff138e0cb451640358d8e1b3435e86bb034e) (ReplayFast.packedGroup 6 0xe721cbc7330e761c62164c157004a3bd47e1429f83b6113c62b89b885132a0c51342858a8e0fea114c36b053e0e5a0d1c6590d35064e0be8cb682af068c03e815709da064c6f380c90abe15847bc822901ae21541969076845313b40d1807d032603242af8f790ac615840d08de7152a121c8018a4b04a2055c0cc819100f613bc12387ef0eca23841e589250c4614e40488a32832713b40ab81a3033206842778247004a064c10e822901ae03640ed82890b6e1b0c28885db050a410c62b84a706750a2601281a30326035c0ed819109da091c114821d0ee2055c83b425b9cfa0a2c3a54193848e055c08481a300fa06440cc80a704b505ae1298251051622aa0abc1a30332068403e807b09de091c23280fb02ae09446f38a950192064c2b184ed090e23840b581ef059105ae6f3807d0192416c2af82511c923aa40b58e9482af068c07d8465033206440d0807d00f613bc123802505121b0c11084ed02ae094c7a68e0d032605ac470832d0593315c3f341579cfa000416481568513068c07d8191034201f403d84ef0cca094c7a681930fde0b6c0b58289065b0094196466581f60a2c0f788ab138e27344c9819321750a2629c82891975072e4498d968347091c36b81a3021622dc7bb83711015068e36b824706e2068c128804109ea377c6f0905b090e157c0e5818d13f9072e0128e3d102e2f5c04d876883470dc436b80f909da091c01281cb0d8608840d1818d1e4612244078a06834713bc12381a31c7a368447081650cca027c0f78c571399072e1b886d701f2119427680a709de009454089c7139a264c4e989cf04821d4c63e8529103e2074406878f0fee263c4e283c1039613bc4e689930a52029c1238da11c6a270c4e48159089612544e8843f081e0582407cf5501363adc231480b8d4200fc49247fd807e24d2082c01d004e42a42008fb1114d034e123810501aa034c60c87fc8ff714a429389b08fd7288c5fe8c148c4f189c84445818b02161c6a647e9865e1c7a3f3ca1d0fbd173600285cd08611f7e8378a268fb7037c35b47cd80022192342c685168d160e2c18d4d0b0e352a2c1c5810b06353a3b6cbf5167e1db462140d19afa03423e4c02503de076c6b087928f7b2d2c2028cea84b7096c49244cd899a0ce23c3c35706b616c4738477d97ae118a27dc4fb1a311d0e11990a88daf091c34bc025020e3bd408240d181a215e2133c02504ce076a16dcf0f1c4e0b6c1f1856912dd0d766578cd719aa325c0108c74846b28e44d2895311c6239c11a8a1a841f252c107835c8d0b2cd459e8b4900422ce22c2c5851a2d19663a18dbe8b0b35346758c8b0042352a1afcb6b06be2d8228bcb6b16c210dc58142d997ea161465e42a1818a07c43be40f1818a00fc0784263938e02a44ea41c19c82243416c4197832e006a0d3cb8d198a2ee40e08cca8147028c34b826282570a840d3812a854333345fc82a1194103ce0798684871b09f45f28dff07190dee28b837a8c1321440d945178a2e14ac53545978b8618221a9c59706a515be32c86d6869b0db41a6454983421522108c56f042117662ec87868acf3e142b347bb848a241a3a3c7570e8d1ee61b88ab289a7094c2694175817605d20b5c16b1cf918263ad8a6686a71aa4488425784ae0d4a303c0051585156e30386090f2d11ce2ad848508e5048e09185631c3d1ede16e88c7043a38723d3c5d520923b3a3c9c6b7213e19b23c6c57312f51e2e7d780c51c260c323c3c2d310a91ab62b586ad20e91a0610787ab1aed0dae1b58b668a77256c49e895d07462502230c7eb08ba18841fd442b8a76332213dcd610e4209ea070c45f081603820e0c1c11991048e09181bb0d010b5e10682d7043a24b21e5c21d08c210aa098c4ad0261058e1e581628ee7068400d47719512242203cc03100f1071e0e3827e8c1b183469d466f9c5619ba06fcdfb01be038c1fb466f8cde3ff42af90388ed303e479645e98bd230d47d48b268e930a441548b32853b0aa414e8b208e8b19bc2054521829e14823a1c2a9053a2c7239bccb9198212bc65d46b79c563ef4390469b97ea32f41518b3e827f3e7409f854083870e740e14131867a04c462b46999c560822070c45d08b6038485c46819c3e048c2b583ce8cdf38ac7fe820d19460b5a31dc21d042a07ea31bc20f1aed18365b684051a9916d62c6868284f7102c13d8be500ae118a285c0dd10ed141623080dd14ad11ae3998814824b049428c44518e624212223c50508a10e760f681e303010e5e1cb8c22873318345f44397984230a21b5cb65095e2db216fcfd520760e641cb866f0c6d057611c860d0c75008e0ae802284e306ec2854225800a03441cb87ab05bd070e006904e82830dac00d41318d363dba078c1eb0ef903960f881e701c902b611282710d321cd405680f102620eda078c0ad044a1a6439a8271038600940098795118e252c65380f1026340841118742815b089413881c3004a004c3ca80ad07421a042328131029605041f587688263089434c8681004a02b41d780c504e21cd427784ed0386004c3ca875b1c6a1a8404490a9026211ac2238edb0b6904c61e08736815b09c411286990e6a070c012839d02620524340846501590e7634c82250eb609c401280131c6a1adc368886b067e1a941ce85950baa229235bc3c1044a)) (q (ReplayFast.packedGroup 6 0x10e6088043007a16541df80f1015a03d411283391dba1a243d587b681eb304401e80f1015a010c2ca80f5063e0c1c1068edd072610c207ac0f5060e040a07ac22506721c3c76e40f18b2a0c44034822481c73e3c42040cd8592268c071899f01ea25a403d893b047e03344d886e9104e1f940788845132503c607a896900f603c2071c0f512d201ec49d823f019a26c437488270fca1aa40788184819b268c0668ecd1036204411940cd932603d44b4807b1276267c4d183630669005607a896900f624ec11f8c7d104e1f9440d8811103e203415a899f13460bcc2778015136210444d080cd135205642258495214626b200ac0f512d201ec49d823f18fa209c3f2875113460bcc1ea83a11036204441082b5133e18a427789a91066207c40680150eae1a3c27689ab0d3e112c1f389ad10da17846de860b133a269c071847a856b1aa411980f512d201ec49d89a305e60612119c0f512d2005448084ef0dc21b7c4d489a1135a145471f80cc830b268c07a896900f624ec4d884110db2268208cc65f022a22ba07ac0f512760b244d1899306d20cd207ac2c9004a26bc3a89025104e1f9411d89a31326033e177836907ad01ce0af8184802b005403989a70c3208ca039c47108de0ad200ac89d00e625a4067851301ea26bc00a87fb09de26a200ac6170c2a1cec39980151d8217dc3208371114503d6039896900f624ec11f81270e6618143a0889d023203d448c85b70da213b441689ab0a3e269a08cc07312d201ec49d823f024e18141b089a30232264a07ac07312d2181403d893b047e049c07a40cf80e625a403d893b024e181406789af1bf216f44c940cf819e1d544d140cf80e625a403d893b0c32269c30d899d047e3db4066c4ed135501ce03989af05b2033449d4073804a186416d81771276269c067823f024e18140398da90ef2180c3fc88210892152c4d280c5091610d40438b0485b7009430c847485b3264c01289af0ea2049c3028233204a16f474540f5936210244d240cd8ea2049c30284851c66206c41087f90c0620cc31e80cd133a18944d380f5080611da066c48504760332164c2c9134903360668ec6859311f423f82b5935e009449d429f8036041a085c07b0036042a133c5cb056901ae83387a300d5096e03d801a840b00944a141d5804a40f2041c01b00f6020a036cf651f8e1c043858fc50baa095430c806d03aa3c5442a80170d56118a0eac0df0e41066e331848880d31754608800f150e23642ca83c5004a01a43ee861b000a165a0c9c00100d301a40c5c6490931058e0088019010501a6752806882a7075419e40698d8e01a20a2cf4904b501a624986430c96058c0348b5d06da122c0a286b70cda1af4102406982c6124c24586430c9601a42ca8311182200341a78543035e180444c879304cd01a603481630926122c321864b10320cf41a48de32152252c715819302a5058e232836102c60e841918b3113d5058e03484930316066c321864b09160dc460880110b2a1af446185430c02173436f8163042e1c920cdc5950c86192c35e889683170d84598846509163c0c4a5867082a71ea4186414584fa395454c40f195e6264a034c069007e0c94078866b018a40bc111818b02a20514321848b12c213c20a2c223091a17fc7ca846b0ef901a62498313064a01a424581451c56066c0ef894b167d051624585f50bee190c00987a705923c0c02f88990d5501a6321819b002601a4263848b0d9a13c429b83d90286053c281850b12c20e72034c64303360ca418982d903be0db403484ad028a054c25e8637068a252c5a48aff05f22c5a034c1df09e201a46b084d916620dac4e6406980d2050c0a7829e80d3122c0348e2b129610e216cc313064a0db432183610baa119424582c91ac23dfc22a8089194e330476d871b0dea32ea164c48b05921e4c42a42c98916118c3c9853c853f18dc133c94b2151098e6b0827b0a0e139a12dc2631391091e20590a88403035443a41bd848a08040a1814f037908ce24089ae836f11e40db41e58f7a33920dbc481146d064e00f8305150d05ae1d880b90f363a520b0d05f1459055e26e88e082130e0433d81ae81f73dcc51740d380f60094616407d8a4614e426d816080f700040ab814906e2055c03e80bb017a01ec00288d3102d01ee03e815703ca25ac0ab807d06e201ec05d80bd004a17e440b407d82ae009403d85f901a606dc277807d0bde0884123819103321d9427686c30d721c741f18a890c761f8431383a104321c34172812f07161bb42ff8503040e0a7a069c02500f617e436780d280f7055c119807b01ee234c00281e50ec901ee11981990466055c1238f2101f61fcc03d807d07fa042406b826702d60c6c3c382db152a0364276825a82d7099c12380fb0fe60094119815700fa042406b81db02d61f8479084ef03260cec180812d05b609b662b828b1399064e1198025048e03ec08480d703b60364525828f040e064a07dc23301f6099c0ab816b1539099e0d08233848e08cc13390ac84670b241198157017a09b419383d11ac205dc01280e71b6a0b643b643278466055c0a483d107ea0c9c18a90a9004a1f2424443f58592055c05d80bd004a1d0c40b423386e213bc1648157017602f401281492042205c1fa82330aee07e45f343cba0521a520dec1f7037a) (ReplayFast.packedGroup 6 0x1754212907102d6005c75f8a870dc2230c1b3810312da27244e189eb0a5a405c7cc416b8bfe096c03e84250baa41c47ca816b17da035c050812705ba01ec14081750206274c762822c82eb17548388f9500fa049c1e280ab06c20d3c5458523118a38747078e8305761fac840829d045a274a0b5c07d01ae028409382dd020e17fc12d80ab020208047ca8174820f17fc12d80a100fa0f1408381270f361b8446185ff04b6041c3cd86e100fa035c05083d9024e0b741e280ab043205ac44d8aa71f7a135c298850c82d701ec71b816b067e00fc59140a180f6006c05085ff03b20afc03e82d117da0f1405582550bf608247e282ff0762231433683b389be037a17fc2d1078a42a42aa80df1ac21acc76285231db62ff465342bf80fa3c0c10481d9814217fc03e80ab020203fc1008f9502ea3c0c0cd41758f361b8416889010501028612d8fc50b1a42b203ec5ff1d9e1b8403e83d9076210c203ec71501563b3c43f87a700fa02842538eee81433d9438a83d9098e3f142ca83910d7a0cfa03ec4e91eca175415f887f01561a2c050874100f902ae03d85d504aa09142ff8f6502ea3c5c05582bf1d9e215474c8181001e005c1d990291c22131c1c882ff09c607620bac5ff07c60ed406b85ff048a0f642ea82551e5611ac3cd817505b90f8e03d85ff1eca14d479a868a87b3164c7e2429f80f60a7a1e5c4830a750f067be84fd0ae21ad42548af905c50ebe226819a810700f4093801b073a1abc041437f80a6020a1aec25b01e2021a1adc039205d0cc60408f81009e014443240f5840603d218ec68d042d0aee066852d1ba50a0e2c6836a84e3080c066423384460d6c4864123818a430c01f80c300020ccc1978329063a07d40f081eb02a20cc41bf83af0982025426a82bb05d6048c71b85652032158c0ab8737194e1324119868505560182091c33100020ccc1978329063a07d40f081eb02a20dfc1d782eb0982026c04a82bb024615ac7ca8157203209c41ae41238662005c1e08333065e0ca418e81f503c205441bf83af05d6026c15d8013007e143c1418d97024617342ff835c8783157c13f43af802e02b41cfc75b12550dfe0f0814903d6000401f858a86f7340467d84af19f10cc600981eb000207844248143063a0ca41978333007e0dec19890030c6d0dee31f837f14160faa1aec73706f60d72135c1f50e3d08ce64c8cd918ee008466d41fd88c6066a0c4c001031107ee03d84c702a901ae2c6806a837b22545f68c190379059606b810a806b05241b88243078206e401a819b02ca1d9406e8da71e41059601a807b092602b47108165006a066c03d84930c32090c2778da105021d6c352877b1e01039606f8f18806b13bc135824301ca0e7c0fd85370dd601ec27682331d6a00d45b841fb83720ecc2998e1303f63e0c0fe439f84d613bc27681b90782090c1cf85370eae1b84549439f81ca13b40dc82430782246c310807b09de08cc00986eb1d6a11641f288c308420d0c2be83af1e420b4e020833e84d7090c780423383720f04253902904d608cc2528e1b0dd624a4751856b123600d2135c4a7078209ac29b84fd073e117c0fe891b0b1e15a442a846083fb116c2ec845c81cb13bc276824300f6039425381fd075e0f2a0fec4a7037207f41198237094a0fdc3758929006a3a8a072c3d903720f0412180e50eca142455340e5875e088c27781b90782090c03d81ff03f615bc15080e51d6a00e429b86a10dc2384c16988c287b306e412183c109da18c435c807b00260f6478c8ac1196e049c0e882f087b31b2435c807b07c601ec1ec8cb687c7004c09381d105d50f661e080131582356c6c1837704550f5e6a08d4f09662f420ecc52103b10f5618186ac87931bcc17942cd8bba2f5c11886e702120b32105c4970a2a082c5dd439d80f6252a1cbc005158d0e4e38787d91f1e173c4654121867e0cdc01f866b03ea01ec09040e5846e0394062438b8a0a3f721b5c5d10db50d1601280130d9608aa19ac1030b52027a0c6c07b032a063435d43278b221a0a0a0c1411c4d0c9602983138072020a185c1950ff90c1e354843a80d3003c0348f1485f313f47de406f8072407417a8843084501b63068cc1080217a412882f908163ff42d98d610dc63a840b9866f00de17542ca857900da01a42d2406f88020be46b0805f00de0264020834c80df100417c8ffd088a18343719055060e35545bc8d53175201d403787f0860f0aa42dd85bd16f62dbc43c8b0885f31d2463542d58eb20bc2116c1ef00f6006c4e282d506c2271c19685d514d2357c7e180cd0746041c23289c7045a33d216ac07b003627144e3832d055e17545348d5f1832041c7e18465019a0e8c16a8d6505ee29d41b342f39eba0dd43d987d707590b6e3d687d285b31d6432742d7872e249a164c7311b950ad604380ac855b066400d425f8b12097a119c013002200647d78880844b2f445e68433178d083601c80ff0845047608e8916830b21ac38b4159800a0f246ae410380362a0207ac2ad019903c603d8492808703c42ca8565008603d472385a90cea1714361864704ae0ce207ac04301e21654064800f01ea292c55340f58cde037c5368d6081e3010c0c98069149638ac7fe88bf154d010e2ca80430616231a021c595182200f40218323062e0ec4056888705ad)))) (q (q (q (ReplayFast.packedGroup 6 0x2f3c0158bc907fe2f142a4802d880a2c42015c3290d9e2f3c01587731622100c1d78bc480570cac1948bd3062200ac32f8bbe80570ca45e383290bc2016c234832b17a600ac379858706220f742e485f1106e20fc3ba8b7f177e2edc047824f005a368c588859b033a05045e28031176100b601680b280b7378402d804106560ca45e9802b0de6161c188807900062efc127865f018202644768ddf018e00942b081c914d20dcc81483ad13aa23fc52387d30bc616e2060c65f0de6161c5d9880301230244426867880f301e4195832917a600ac379831101a62ecc0608bbe81a701041888ddf160228e42b08fd314d1030637985870b962df441b80918f5a043432f89dc80f30c8c195805b065200ac2f0871f17a61bcc1128a3880b70cac1948bd300561bcc2f08323062200dc060807901221c7c02d8be71bbe16443298bd5148d0246048887d1ef9030e0208e8681230c44191803700f20304195832917a600ac3798bb30b9600841ba8c5717962f4c2c38bc9154a18cc7b587c080f30cac1948bd301820c4419180370056016c194832b064600ac03c8311006e03040488bd30b0e00045d985cb06ea0ebc1e08bc5179619dc2cf86cf1b9902465e986f30bc21c7c02d809105be2f345d983750a4a2942060c32906222efa03cc311064600dc195832917a600ac5df84ad00b700845d940478b0e0b0c33f40378bbe1a74534403187b606b2015c32906462f0a014c36d211d00262ac85be800f135c01340039a5e10dc5d180d30b120964001802b007e00e45e780071a9a36743cf882f001201ec05e81a3019a25b409982bf13990026001802b01a61624697842f1a6e36743ce883b000e35342e480091a2e3e9c81b4009980604e2003c0d3000600e412c81a31a5e002469f80d30272000c01f8bcf00722da42178d37005616242e484c5000e00a42a086ef1f4e097a014c1c9031a2482004cd2f01a604e4001803f179e00e45b4842f1a6e004401585891b3a17240068009098a1e643af824907ba2b4c26784d91a4a012c3ae841507de166c2d1819b18c61c8413f40098f321f0c00481171a7e12fc33384f305ba1072003c139098a034c001803f179e096401c81a3017a033403d896d034604cc4e640039a5e034c2178d3700b6353409c80030b12001c07f80c5197a322c04980010b1217240fa81f9179e345c01b826f05423ebc6ce8ceb0f3219a43d68267049a0dcc63183510619001e07f80130002026454288610392079c0f88bcf058e00dc0148d9d021e1e843c1813502ee0cc2001cd2f00b635342178d37000204e40018007179e132c08e8154800f000c06985891a5e2da40188d9d0f3a20ec3d0876f0f321f0c02d8d4d085e34dc09c84c505a23dd429c82ff000a1bf402384c516d2063400340478182022c061400796d2000412c80e700f604040d18079008e012c0df8d2509ca13c2001c0d30b1234bc5b480311b3a016c09c843303ea2f3c65e8d4d16d200c43d087830006072414d87a10ede3534571818d1b0e24840038111022612dc03c880701de03a43b5418d82fe1b1c67e4003839204ec001811502fe33ac18a8cfc80b734bc2178d370272034c0c68bcf03f62da402d82db03f2345c6fb86f30f3e20bc2ab42db818e031404c832d19790afe06981390b1212e469f82bf206a13cc7f940c38b92150429c86ef09e617ac764841c80b7096402d80c501ce068c0ba81330199016e721800103ce07c40fc80051a2e030c07c80bb122e32f4171808900b600a2061ce43095a000463380c3191619cc17e8cea83f734dc00080ff06620644150418d9a5e10bc69b8001027207d408e84c703ea00040aac18d02a904e669784331a89034e697843301a6351208dc1150cbe04e2069cd2f086e10bc6128ba3000234dc02080d3179e07d4091811d03f5034e6978437174610bc69b830b1a2e09442f080d311da322c1a78cfd077e0b6c2f2831f19d6046c1ba8d3f097e0b7c65e87ff078e293a16dccfd11da322c65e83c705b60dd418f8cea85b7380416d83aa878b14d4299903a877f34bc21b8ba3085e34dc1858d171a9a1bcc069834f19fa178465e83c7145e0b5c249434f8656345c4768c8b1a9a0bf41888cea85fb045432f82fc81a710dc5d1842f1a6e03fc5b4802f197a03e4080830b1a2e010412880011602049c48b834f039202ec0b684f51a9a16043798f3d1a7e0b8c255802900b60fac069817f118633f21a7ccbd024e03fc5b480410bc2031c0668c010132034c0bf834f065633f21a7c0ff16d204cc0bf8585062233f2185c04103f2300c06380ff01f2026465e8b69024e35dc1978bcf01a605fc1918cfc85ff1c1c2a042dd888a066a168c7131ee9047e08f85410a723cd43ab870d10d9047e2628f750e0e1bf446e411d823e04747d5415783e2055c43240c381860a8404a8156857f2bb485842bd80f60094797416582ca39c215dc0010615033e11c80ce83af1cbc0eb408983de022214ec0010825037606e8ed684ab319c03ec02500f908b60f580010c59082612987ba8403141c24e415b848a056a0ecc3bf0d0101662d3805883af1cec0eb417592da01ec4a1416b8d1a3b02083c6570326194204ec2bd058223bc04e40ab819a37644a140a18cda066a034c069182101f603e80a101560334093810708ca17fc1e283d900f6) (ReplayFast.packedGroup 6 0x10402182230542009c63840438016000402081570ac6032201dc6f3018d00ce0118003096612b401b8021005a0004005832306220ca408088ed01de377c0128245037240a40d484d50abe19f478080d7052e21940ab8c3318c100c63798587096a074c08c402d800e000c010800b0012008c0168cbd1fae1f0441d87d50f621bcc2c380d3039204041d58c8b0b9617ac17482b0805b002c003800906e60dd40778c8a804300b4195858300160024001865f049e008c1948d4b00663f5c3e287bf004223341eb80310086026c01d8d211a4e171c2cf83db0ab9010e0118037005e002408a824f005a34c41ee87670092012c63284d71a4d00c6194832b005a0f5c0018023119a12b401b808b04ca079c60b802d06460c4401d84d91a620b94049839b0061008601180030012002c0198fd7021a00b40038021006d00ce0038009005a0dcc1ba803181de3232010c041005e04543bf813b039204046468e870085002e016800b00461dcc01b80030656352c0008ba50652229c2028d39004212b446683d70336136422982e5118500860118007039e000c01b802f00120454127802d00b6030409d8c8d06821e047bf8d611a6231941ee808f00921d8a005c00700061bcc016832b0b060024011832900162e8c0e7803305e6019c721842719160be4697400b800e000c379802d0656160c004803700460ca40058065170e01a40108375173612b425a872d01a600c45d0406985fa2e1a032c6f3039e187401982f3096a321c6448065190a019e21b80b680cb00ec201806880771364074400b800e000c37980090046002c0e780d306e6383c016800b000e000c0048023039e00dc0178115049e1dcc01d844f00c900ee31780eb055208144e9400b800e000c016832b0b06002432f8023006e093c1948361001612d43968ba105f22e6c1ee85c9007620ac41d90370c5e2e2a01dc59f0b422e6426b8b8480171bcc32f802f022a093c08c811b0cfe00ec0bc884d109e29f4086883b05f63f5c1bc800b173e0be45cd83dd0b9240dc3cb862b0ab616742d08d988017200432f824f07be42bc24d84f31f7a2e6c2e490370f2e18ac2ad85a102f5000e001802d0656353a001c00306563302001c6cf00161dcc195860d00da000c7d3806680071dcc195806d004a3654012832b0ee61834200836d1ac20ebc0cd80031e0605f2033c2051291009e01280d0801700dc19580eb174e01046f280e711da001c0118037005e002408a824f0ee60cac03384010c1a323c1d78d3307ba02c40498efa800f0cac1918d1b0ee60c8c00386cf004d001e1918023001200dc003802d0166043c32f802f022a093c0618d110d9e345c1d7819b1a1e11141ee85c9011e10646e187f500163162087c02d06463462003c323005a346436783230ee6043c0e480270222427419185cb0b0e001a088cb97020231fa087c7730646043c367909c821f161c08785cb0ee60c8c3678027000f001c1d78d0e800f0c8c3b980271a2e002432f8023006e00bc08a824f07ba024c0888c59000e3a840058d13099e2014259849a82230f740498dc2821f008c01b802f00120454087813b0efe04347eb837306462e5c0778c7e821f008c19184ad096a12cc68a8001172e31fc6898ddf11da04042b08563022d030e01b8323080a1b3c68b40378ee60c8c5ad8111004600243b9832b065200dc5b686f3166e00841ba82fd095a12d485380d316c200c45b3403782221dcc191832b0652030c5b6810f006e09c2087c1c902022bea061c77306562db408880090ee600b4011832b0652197c2c386f3021e213433f84ad214e000417c8113018603bc6ef88ed0352158408bc2cb02ad044e5b08b030a2e02da087c11100121dcc0168023021a3f5c1b980ef160618740878b6482231dcc0168b6a821f0be428b80b716c1030e0808b3705fa030c5b040c786ea034a01bc6f30b0e00243b9802d00460c8c1888b67096a008459b8de1006e0d7c063410180823cda019c033039e0462077c8cf1bbd00263678311005a33b41888ceb06221dcc5a58311065633bc07781010de6100c67083af19c617246498587055218bc2f5883d107220bc3b080090cf10406188832319bd03be188877303c903a625c82e1003e422a069cfb31fad02de2e4808f1bea3b8c05b40d185523652058c3750126099a005c115049e1f1c00582fb00960d046b08d0c80cb32d459f8b8b07ba023c2e4873f0f0a1ddc09a800b00ca02c2063c1190cbe00bc33f8b6b16c22da442785c910763d8459f40c18cbe39ca007c00f1bc902ce2c38d1880d3349c64183c91731016e0e78033022a197c1ba8def0275010e01082fd1a6100b6525805b0b2a0c8c83d8043005a165402d907b0646010c367842d2159016e0c9805b00460c8c1948e37149601e444a8aff167a073c066405b80b638dc2ca806320c617f42e88069123a230a02dc0250326018c191804300b6026636790ac80d3064c1918063008600b6175802ba15a19746594023864600ac034859506e2006c1b686cf06520c4412880b3161e2c345858375005a0d840128099141a28644bc832d0046287a059c02b1c6e0ca41b880b3032601e45db40b3853e077a015c32900562f4204cce3b17f60342016c193005a2f3a03cc07d065900b60168bc880b70e740ef403189fa4022015c3290d9e)) (q (ReplayFast.packedGroup 6 0x1a5a06ac0d5053d035e0f9826a81ab042c06b80bd01b204743f080d51eb60c1481440d58216036407b80d5027a385c1968cb282cb3e542c6836b0e9d04f608580d501b2009409e83f90b6615a47ca803719ba2724196873c827b042c07b8aa682170914085411d8aea00146e881f9094223cc4728d5111d1036612280d90215044e22a8068821b049c17882d5020d04160ba90bf138503fe3a88dc10fa1026e2ff8f350135030607f80c101d2009400986c3093d03fe36380e88183190c07485930182174437d40e9804a025c11b86490c8603a40c9886b0eb60434056409794a619043a7802500261704141408d812e020607f8013010200e42be8f13032a066a040c0550101017602e8019007e07840f5808c80a3014478640e99b4e025e04a809702fd0146028804f045900f601e837e81a700c419f836d030d026e07d843a8067091403d8361003606a404d80bd017604741288de109ea38dc6ef85af0066157c0b280f901a6044c074805f0209047604d80bb017a01ec00d83610352091409e8335013e094c0b285af01f2034408986c30d7e0cfa04dc1a900f6006c122836118322fb40be8fc30136035c08e813d1d4e027a08ec9f7062e1cc439c811d06ad06a603d836680b714c402d419d88ca0b646ad419580f6004c22a8055009506366f3833a819f289c4e6802514821d4c03d8981019e1f8c41186dc822b04547e1400b90b60122000c00100150276000809c823f000408f4187800215b20c1c00105990606000831c82ff00043d2406b800201aa0bec001037905ee000820c82f300041c9417780020d120b4c001119501be000806e82b300040ac415b80020a120abc00104c50426000810882ab0004150414b8002060a0a0c001098504fe000838c827700040e141258002049209cc001040104d600084468257000410b408d80020232094c00103ad047600083a68237000428841198002127203fc00100fd045e0008456822b00040ad4113800204a2088c001070d043e0008390821b00040b440fb800211b2077c00104b903b600088c481d3000414340e380021c32069c001041103460008916818f000447b40c58002134a061c0010cb5030600083e4816f00042a140b3800214fa058c0010a31026e0008416812700041c04091800209ca047c001045501b600081ae80d300040c0404d800223d2010c6cf0041011e02a8312802b0004354854d1cfa39dc1b7807b0026011c00a875b009a01a4816831f0d421b442e188291bca1be42a1800d0ace184a034ce7d009a011c1a486910d1e00543ad854d00f6004c36180e3008e39dc00a8e7d009a0d24361875b00f6004c2a686910df2095c420404d80021aa41b780150eb618a40238e770db2153403d8013064205243688829057609cc1c3854300da13ec11a4015808e39f41b7807b002a014c02685a91bce01a47c8833e80d31a442e2404d8d520dbc8348e7d002a014c026807b008e13bc7c8831305ea04fc07a4015809a01ec73e80470d521b641b783d109da3a840349069002a1512034c001008e39dc2768e7d1d420f44026807b06021aa436c81670b521b0c19385ef0b8a2414364834902960654395818112de01a40e3886d002a329a034c66d0c6e12446ad818700da32b200ac3cb216e01a400a404d80f60bc2023c07b009a0bc4000804d024e39dc18d86a90db239f41b7807b00261d6c0d985c31cc208c402383b6809b000473b83190d52059c4fb831b0a9a0dbc03d8013009a0f442bf843b011e09cc414408f9cee0c6c18c84ed09de129c1d0807b0121013673b83190d520c6c1d08e7d06de01ec047804d036613bc27684a70123315c4b387de811f39dc18c86a902ce27dc18d86d906de01ec04781b309de13b425380df18ae19b44e68473092204aa047c09109da023a048ce7d04ee1aa4162805302ce27dc36c807b0bde0bd41608e2b00f6356c2f7831305ea241424882c11266333a047ce7d04ee39dc18c816706360e841b7807b00261d6c1f085c3083613bc12b86e7140a128c2328c570fbd011e1e88e7d00f613b475086a90db20dbc04782770cda0bc40d985c3008d023e029804d073e0baa045c2ed05de25640128a46810708e46d6406d819a01a651080fa80cf2d1c0bf8bbc80cb1ce411340618002232c0d9405b8d6e066a02cc0011185012e000824309a1012621e802518a9011e3ad861b1cee39f40cd82571e7d010e27481ca806f00dc258803b8066006c0d0841f010600ca01bc773006700dc598803b054e00ca01dc03b006e2cc4597828d006500ee01b8b31054a00ca01bcb31006e00cc1558293189100de5988b29168a0a54019c00300c100c619e8003067100be00085910d9e169c19385ad1d42204c6b0840b0c9a137c72082cd043100b64be80771391009e30c8059127d008e0ea84928043009415a400b843a06ec07640098b521662003c2530df2186c35680b480071b3c00480030cbe001c0118037005e002c01085870de600c40168033004e046433f81c9109a04044008c890076011c2e388031b92026c69084f32162321a01dc62f18e100ce37985870cbe172c04840278066008c01b802d004e04cc0e4800b018a01ec4b682a918e1009e0198023000600dc0048007004200bc018803b191203340198023000612cc01b8021005a321c25680010016) (ReplayFast.packedGroup 6 0x860458a2e800f0bc44a580071e7d003652d8048800f001c17886d5024e0264178864712e21ae405b400785e2049c09b400186c2000401280130ffe1d6c000802500260d840038795001a02bc05b85d10baa2dc4014400d80020d8400681b30d520d9a006c00106c21844062800780360d84056400180360d8405685a9004a004c35c80690b860d8400d80ad004a004c0038361004a1ae4361805d0b861d6c010801b015a16a4009841b03a21b9c022827f081600244a5814b001a015c021809304ae00046f280d318ae07a404a4045804a004c00d8361015a16a42e1875b08361b9c35c8021000a0214049825702120c040ec8a051aee007c4458317008902161b080250d72004c0e8875b0836170c00d80ad0b5200146cb82331d4235dc3368fc703362812003c6f90606001a02ec01b06c202b42d4802500261ae402e806984fa02d42d580db0e9e0744788405d86c2009435c82150426170c3ad801b015a16a40098a7500ba3a842d286f91052106c12b811103fa281202ec3030b861d6c2d4802500261be4414841b0dce17743a280428043006c1b080ad0b52008413e80b50b56036c03f90c30e9e04a43944021829e006c1b080ad0b52050c395875b0b86009400980050d52430c36180690c36017431b806d014a1b9c084833703ee3f1c010800b1db60d2a034c361004a006c05686a90d86430c0a785a902861cac0a8875b0b86004c13f800912960f540b7813b0df2021439b825700d1026625d874e810301f474a405fa0de28b200fc08100be007c0cd409788c61c841be401f803e191438485c3018208443ad802500261d3c35c86e701121adc231821d042a05ec08d80ac812b01a464e40518b8617043ad802500261d3c35c84e906ee1b9c3ed813f00a23a9a046c0c107e50206367805f8eb6030415c405d84ea0d32028c05704f20224231404d8da221ac3548a9880431d6c01280130c3639a45048d76803f00943ad801f00a200842eb81eb03c2030c39d804d015a3a847fe84e102250136060875b0d9e1942010c0130d4a025402e8790803f007c060875b004a13a427780231d420084328401f81820094026801f00323eac04088090eb6006404a806d004a004c008885d042200143288bd70b861b3c7ab86e7015a04bc0848744809b01343ad80250026202404a806d011a017c2e085c31c2e1b3c7aa8bd7015a055c0c1874480bf1d6c026880901821942026c05500be02b41b8805f00aa013427840958e721a9c0ad409193e60b02027c04f08c5022603686e7022d01460c480511f0102160128013025a187c30a8139023202cc1e784db043d01c601283d280d32fd465f8cbb19821bc465c83b9167d01360b8819a8097009400986f880830b1430787aa800b1a3c00240319ab6123c65b4029953216c414085ed121d00160188029076a0014020814910f60cfc525888e808301040a88031000a23aa020c031000a00a41da82030c0e223c29a809a800b00c401483b5000a004c020801b00961d64034833f1bca16441cb80ad001a17d43208661009901a63ac83b521860cdc05685a9072e190404983ba809700c41da80290082001417884991ab6012c650828f069501060a4887b1bce0cfa018c6cf008200140c9803105e231ec4a54031806201040028193032e000c1b0806900e21d64836810680e300146ad406997f22d0466682a30ce10106018819702920d841da80051fe201040ce82d705e21e3433886e500e2124c5a04041806240640f181ed076a00a40cb814f0292050c0028041072e012c6ad828f034a2d02025c00509250106002820f05e100c61b08029076a0014101863b0062144c29a83c50082012c4c1834708ca066c034894b0112378c336406998ae0212025c041076a00a41018003000a1bfc0c985f502ee1d641da803104060f1400286ef0392195c093861915820252020c3b5006200a410183c50006001437781c905e2356c249809480530ed4002804b007200fc0208031067e00a40349019078a00141788c570a2628fc1b0828880d30bc40c98098805300a40258011076a00fc0188e5d00820cfc002875913e2064c2fa8177021a29ea025c029076a012c0348031012e07c406480c10eb20ed40028ff10592260c16b8093012202743c540c9876a01a404b85350096000c1b08029000a144c63382f11ab604c40424097876a01a4018804b000600a40029019012e095411e878a812f1d647d78152812b2fe45dc842b19a101a6025800501ae065c0c9809705e200aa025c029076a0014025812303ea050c19b8e5d0861012e01483b5000a00c419f8e3720323fc447681f11c26012c3ab812480970ed419f8e3720320014111815480530ed400280130096087410a822300520db4034815503fd01a604a83b503ea2aec2288057045d00a60258223076a00fc02083490051012e1da836d009600fc169404b800a004c06a836d076a2174025806901ee07d429a8121006203242c8835520d103de0b983b5176a05442784069876a1f34034901903d63fb2025c1670095035611b800581b200141da80d501ee1a3c7f6871e81ef00141da8245036a035400187570d1e0db40a940d581b20ed406a81e101a2091400280f902b2054407b400581aa03640fc8535017a001405d80f90f9a05b407bc07b09e10366122807b0036))) (q (q (ReplayFast.packedGroup 6 0x1763b980450082400c00d84ed09de292c000819900f6058c009833f00de01743a387570e2a174c08c80f11ab6069a02ec001003601ec01884ef008a00540b181990ee6292c020806317f6119c76e8e27000e38ac145805398ae0192022c7731496010400d819900f6004c2c686b90d9202dc02280530f71005600a801a80a719d403586b901d90116074800d0c11010602080690bfd0106012801b0342004c3618045008205e41e9805d006e03f44e440458b26006c361805306ba190c0d0819b008a1cd47dc406593b627a4184894680a70c4c12d80130d86006c0d0804100c600dc1ae800102f201740cd8edb1e0625144ec830913cd010600d807500a6164c0d0807300820192039c2530ad601cc14040758002014c70c83250e221c3c07a40738ae219a44c6406984b60004388870f010e0f4c0cc80f480cb050401280131f1e05a202ec025006e021c0c8819f03320bd42e987351f8210a47dc859306b606cc03289bb01560172032c135157d01760008b8a80a3014424187048083010485c400b804a002a02cc493196d009e4918358801b096c009875b0b82170c0b18087055a1b0c35c86cf001a1914438818d002a02c2006c0590d72096c04384ed05ea170c2e0875b002632dc013805d0caa1854006405d8d72170c2e0803b011e1b9c28083bd01fa012202cc5c104b6021c27686b905ea170c3ad801308ca0164013c6190112009a02cc25b1581015e2328d5b127e2b0202ac7570301014601281b6809f000465b404580aa013a021c4ad17ce38bc39b4029805206a401f40298dfe010c0128028808700942c690630e9d00fe0008c9c8077190404c40298bfe1aa407d830680431b2435c8088803b0004338400b800a17fa003c4ef09da386a000c6d50002009403d81ef065a01e40ed801b04d20b3c00e8007145a274c1b4800b143e0084066905d1c8a3594067846509d203941034021804a00147a08a4708ca01241d280a8801708ec01282b7001603340028f41048a3f0c05e8343148e11942d7816d0dd2285c2bd8a42801700947af8a4707622232003c00103de09a403d801b000e0bbc00580cf09d2273c36e881f0f9600ec60c802905ce0082014c029019a00740008025000e076c00580cf0dba206c3e7881f101a0bbc27489cf02be037c19682af138a19b41d181ab13960e0c3938f62807700a40668001000e002c06786dd103a1e3c40d87cf05de0cb41578079014e00ec53489c50bba3b444c789d50a2605aa01dc001004a076c093800b019e00a4349832d16c63004080803f019601641ca40298002009400381db0016033c36e881d0fee049c07382ef09d2037c2a981ef065a0b3c03d801b000a3d047e1867d13aa029c3b480490a561102010c3671e86270a005c0070002009400e807b0036076c24086dd103a1e3c01480a700423d040054029800e0bbc0008025003a07bc0ed832d059e01ec00d80e71f8630640668e45138a0b9c1b381048043001c36e881d0fee207c3f6848105de0084024400b819a002c29483c703b900860538001004a049c2928443087e3654207840707ce1da2003c9c7003a000401281db024e08ec3a8802908ca31f440f8789000e00845078ebf0076000401281db019e00740f7832d059e01ec00d86d509e201dc08a8e6b019900ee4e3801d09d201cc5144021938e2bdc00e4007803a08ec014846518fa206c3e789c7000201ec00d8079054e0a941b3800716ee240c8028020800f00040f7802503b601ec1b382770d52049c75f89c70066033414c82a506c20cb4157801b00f201fc3a783270da600ec60c8afd000e29d41738b1b05ee28640e6838480772d8c14e80ca8053271c000807b003601e41968127053e3ddc01482a506ce0b9c31a86a90d921bda014c001053e271c03d801b007600a46f086cf014500ee23e80488053000403d801b00f230140018d06803b000403d802512f625b41778984801704cc29480fe800f049c7d2838f014a0edc071800a8003000416a82f10daa049c04c8651020e2a6a000c001061e252c27480df09de006c178875b000e049c0cd8f030d6e19b406e86eb00a2106c02c83670039000602287550482001c178875b08ca252c36a81270aa2207c40e87890fee00ec4a189d50a4e00040148057008603ac02e86510bc2110c024405d8eb6170c2e0874f038201942ee80908087149c3aa824108ca154440e8831103e1fb43ad8127008619442db840c80871d542f08389138a00d406683a90085015e02b896c800312b400a800708ca0bc431484f1106a051400085e6807701143aa8241000e11942a888270fca207c3c482f10eb61b54093802105da149c01d805d129a005420d893906ee0da405f894e80bb0d8c57b83ed017e24e40668035129d00ee3aa8241000e11942a888270fca149c176881d1062207c3c482f10eb6049c328803b0bc200a41c48363129e0fb406680351272015e0ef8082808b001c2328a2f138e25443a6823f0a4e153c40f87890fda1f2c03a8045141e2bdc4bd8057054e0a447a1905880af1194206404592a2271c03a823f0e9a001c23285270a9e206c40882f10eb61b54093841b0da600ec2db85c30b820ddc0a386e714320f9c515851d036213e48258a288077049c178875b129600ec3288277015e0d4a021c0f3009100a64e182ed1299) (ReplayFast.packedGroup 5 0x3640088015001600045628cd4801700fc03d800509fe036400a800311560044005818f0e4614ac6a3400b817602f400284ff04b616bc06886bf001500560128005000619f2008c0bb017a03e4012803500f600143e685af031e004401d85e50e45004600284ff000232fa005c00100cd000e001800100661194012800b000a32942b98c3680071b3c001825b0345003e06689e700820ea44fa400988ca1a3c004800f002a41a4008803c802b0d8400e400f8d1e02e43a780250bf2001436f86b9002a010c0b286cf001e01aa00ac009002311941d080308013096c00480030d9e068a004c0b90d1e096c0128019001200dc04f874f0d721644370800f1c6e00a40768c19211e1594266400f8b2227843a780111de6003c3da40118e9e1b7c0228de500220152004c4e90eae02e434780251d42398400a874f0d720c9c48286df0dc201ac38180a11c2a00241808319025500563ab804d0102016c00a406b8d8230ba00cc75701721a3c00c803d00da1b7c83480050087033c000807b004a0884021810f023d00663ab80b90d1e01ec000806b1206040c834886b201a00dc19786a3018e006429780ce80d700943a782210dbe1c0c02180ce80d3119400e405384520dea01dc07b057a25f2015c02b004a004c01d402b800200ac3ac80251b061ac2015c645004a004c04c401b8056000465b801b032500ae00d805f1ab5006e0128053000201ec00d80250055014e0298069031601f403d846506c217847e4803700d6274a029c00b00a501ae000896d138e05744e040698b6a096c03e80010d32091a029c07d08ca0d842f08f231f2a1b3c01a80cd00a600047e4803713820e644e3405380a609fa025ce150eb60f54025841a80cb15842b885d30495018e000907680bf0dc400080250ee6077c59f40599ab6016201ec45100520b2201aca2d006a17cc00080510ae500d601a807b12c500d601e80cd00c600f40668001145a017c1d28035143d00f62778a4103920004516805f007a37ca031c005148d00f651690b702c20e841e38a2d019a018c10d803d130a0d941738a1680c728b47628a1706c6274a01eca2d0eaa01ec6ad821d038a291428d87af10be207c40d8361101a20442768a4300c629040a682b31c6a379c4e9803d006d018e10584f708960f9c2078a1711aa1d041f484631479017600090a880a738ac0cd404586661fa2020c049140500c600086c4802b1d5c0c24007808a005400d807b02c606643b98a4b0002010427784ed200621ac003875b023209841364007803613bc022801500f6058c0cc8773149600040208063006201742af85631c4e001c1458f0300a5)) (q (ReplayFast.packedGroup 4 0x1c04b90a8800f00140168009001a00140568ea1002e002c009827b00221194361802b003613ac26b800f1466150402940058026001c0028001089d005e009801701c2002a00bc00d0159004e006801f015a002c009844d0039004e010800b0b52186400c80170b86004a00cc5a90c3209fc715866d0bbe0062010c00d00ba002c2268a52803f002c3678051009e1134000800d21510076028804e800f01c402f801f0eb6001c04685c30e76186c02580ac8027004c010401b802600ba001c003004500662cb80138006004a00ac00300b100460b3800d2041000e0128001000606dc65b400d80161864006801f0072011c343400d801a0022005ca310336013a004c0050785001e32a8005804a004c002800708ca28c4032800b12e20022005c00708ca00145188619004a015c1c5801300ca17dc3ac86df10a201b2004c00500c5001e0038001000a0f3465b40058036001400386190012006c3a785d101de009c6b080ac8013006c004840b0159002630c80250026006c1d980df07e20182002cffd000e02b2001c0090002000c066800513aa28bc03d898708ca0da442f852d147100160008003019a119471288270fca3b4c4e38a23019a119471288211066009401a85e50c71000e0028361000601a2002c07b007e001400184ff1156) (ReplayFast.packedGroup 0 0x801500be00340028049167e005c009800d000a02b400580030092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26668 : (runProg 6 (evenMask 217) (s26668,get4 s26668 0) p26668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h48 h84 h86 h88 h90 h96 h98 h100 h102 h108 h112 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s26668 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z721,(R (R (R Z5318 u22 22) u86 86) u102 102),Z721,Z721⟩,⟨(R u36 Z1825 36),(R (R Z7217 u34 34) u98 98),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2804 u86 86) u102 102)⟩,⟨⟨(R Z189 u100 100),Z4028,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z967 u84 84),(R (R Z6064 u34 34) u98 98),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u48 (R u36 Z2047 36) 48),Z7436,(R u48 (R u36 Z2047 36) 48),(R u48 (R u36 Z2047 36) 48)⟩,(R (R Z2991 u26 26) u60 60)⟩,⟨⟨Z394,(R (R Z4312 u22 22) u86 86),Z394,Z394⟩,⟨(R u90 Z1264 90),Z6720,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2328,(R (R Z7651 u34 34) u98 98),Z2328,Z2328⟩,Z3212⟩,⟨⟨(R Z588 u44 44),(R (R Z4945 u22 22) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1470,(R Z6903 u88 88),Z1470,Z1470⟩,(R u49 Z2542 49),Z3417⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3761,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z750 79),(R (R Z5362 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1912,(R (R Z7251 u34 34) u98 98),Z1912,Z1912⟩,(R u127 Z2849 127)⟩,⟨⟨(R u65 Z237 65),(R Z4146 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z985,(R (R Z6194 u34 34) u98 98),Z985,Z985⟩,⟨Z2121,(R Z7505 u88 88),Z2121,Z2121⟩,(R u63 Z3037 63)⟩,⟨⟨(R u65 Z440 65),(R Z4600 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1324 90),Z6760,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2357,(R (R Z7734 u34 34) u98 98),Z2357,Z2357⟩,Z3229⟩,⟨⟨(R u108 Z611 108),(R (R Z5076 u22 22) u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1500,(R (R Z6997 u34 34) u98 98),Z1500,Z1500⟩,(R u49 Z2598 49),Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u48 (R u15 Z768 15) 48),(R (R Z5400 u22 22) u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1948,(R Z7309 u88 88),Z1948,Z1948⟩,Z2886⟩,⟨⟨(R Z295 u102 102),(R Z4226 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1074 u86 86),(R Z6396 u88 88),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2169,(R (R (R Z7530 u34 34) u88 88) u98 98),Z2169,Z2169⟩,(R u124 (R u108 Z3109 108) 124)⟩,⟨⟨(R u90 Z488 90),Z4767,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1341,(R Z6799 u88 88),Z1341,Z1341⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z7757 u34 34) u98 98),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7108 u34 34) u98 98),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u124 Z2678 124),Z3557⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨(R Z888 u26 26),(R Z5795 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2028,(R (R Z7356 u34 34) u98 98),Z2028,Z2028⟩,(R u49 Z2932 49)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4272 u22 22) u86 86) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1187,(R (R Z6556 u34 34) u98 98),Z1187,Z1187⟩,⟨(R u108 Z2224 108),(R (R Z7588 u34 34) u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z531 15),(R Z4868 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,(R (R Z6840 u34 34) u98 98),Z1394,Z1394⟩,(R u113 Z2526 113),Z3320⟩,⟨⟨Z702,(R (R Z5247 u84 84) u96 96),Z702,Z702⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7178 u34 34) u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2753,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z727 15),(R (R Z5324 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),Z7229,(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,(R u63 Z2811 63)⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R (R Z4058 u22 22) u86 86),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z973,Z6120,Z973,Z973⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z7449 u34 34) u98 98),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,(R u90 Z2998 90)⟩,⟨⟨(R Z403 u88 88),Z4348,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1273,Z6730,Z1273,Z1273⟩,⟨Z2340,Z7675,Z2340,Z2340⟩,Z3217⟩,⟨⟨Z593,Z4990,Z593,Z593⟩,⟨Z1479,(R Z6948 u88 88),Z1479,Z1479⟩,(R u49 Z2548 49),Z3434⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3765,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z754 79),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1922 u102 102),(R (R Z7256 u34 34) u98 98),(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2859⟩,⟨⟨Z249,(R (R (R Z4189 u22 22) u84 84) u86 86),Z249,Z249⟩,⟨Z989,Z6228,Z989,Z989⟩,⟨Z2134,(R Z7513 u88 88),Z2134,Z2134⟩,(R u127 (R u124 Z3051 124) 127)⟩,⟨⟨(R u65 Z449 65),Z4624,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1328 90),(R Z6765 u88 88),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u48 Z2361 48),(R (R Z7740 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u15 Z620 15),(R (R Z5081 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1516,Z7035,Z1516,Z1516⟩,(R u113 Z2624 113),Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5455 u96 96) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2001 u47 47),(R Z7317 u88 88),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z2897⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4242 u84 84),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1141,(R (R Z6454 u34 34) u98 98),Z1141,Z1141⟩,⟨(R u108 Z2178 108),(R Z7546 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u124 (R u108 Z3114 108) 124)⟩,⟨⟨(R u90 Z497 90),(R Z4781 u84 84),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1369,(R Z6805 u88 88),Z1369,Z1369⟩,⟨(R u48 (R (R Z2475 u44 44) u47 47) 48),(R (R Z7765 u34 34) u98 98),(R u48 (R (R Z2475 u44 44) u47 47) 48),(R u48 (R (R Z2475 u44 44) u47 47) 48)⟩,(R u127 Z3261 127)⟩,⟨⟨Z671,(R (R (R (R Z5199 u22 22) u84 84) u86 86) u102 102),Z671,Z671⟩,⟨Z1621,(R (R Z7130 u34 34) u98 98),Z1621,Z1621⟩,(R u49 Z2706 49),Z3572⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z3906 u84 84),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z917,Z5820,Z917,Z917⟩,⟨(R u48 Z2032 48),Z7380,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u113 Z2947 113)⟩,⟨⟨Z359,(R (R Z4282 u22 22) u86 86),Z359,Z359⟩,⟨Z1191,(R (R Z6562 u34 34) u98 98),Z1191,Z1191⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R Z7593 u34 34) u98 98),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z545 79),(R (R Z4905 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1411,(R (R Z6845 u34 34) u98 98),Z1411,Z1411⟩,(R u113 Z2530 113),Z3326⟩,⟨⟨Z707,(R (R Z5261 u84 84) u96 96),Z707,Z707⟩,⟨(R u36 Z1770 36),Z7187,(R u36 Z1770 36),(R u36 Z1770 36)⟩,Z2774,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z742 79),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1873,Z7236,Z1873,Z1873⟩,(R u63 Z2824 63)⟩,⟨⟨(R u1 Z212 1),(R Z4086 u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z977,Z6140,Z977,Z977⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7490 u88 88),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R u124 (R u90 Z3006 90) 124)⟩,⟨⟨(R u1 Z408 1),Z4466,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1316 90),(R (R Z6738 u34 34) u98 98),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2347,(R (R Z7690 u34 34) u98 98),Z2347,Z2347⟩,Z3221⟩,⟨⟨(R u108 Z600 108),Z5039,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1490,(R Z6956 u88 88),Z1490,Z1490⟩,(R u113 Z2571 113),Z3456⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z760 15),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1928,Z7288,Z1928,Z1928⟩,Z2874⟩,⟨⟨Z269,(R Z4194 u84 84),Z269,Z269⟩,⟨(R Z1045 u22 22),(R (R Z6310 u34 34) u98 98),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2143,(R Z7519 u88 88),Z2143,Z2143⟩,(R u127 Z3062 127)⟩,⟨⟨Z459,Z4684,Z459,Z459⟩,⟨(R u90 Z1332 90),Z6777,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2380,(R (R Z7746 u34 34) u98 98),Z2380,Z2380⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z5087 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1533 90),(R (R Z7058 u34 34) u98 98),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u113 Z2635 113),Z3521⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3847,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5679 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2007,(R (R Z7333 u34 34) u98 98),Z2007,Z2007⟩,(R Z2907 u88 88)⟩,⟨⟨(R u15 Z320 15),(R (R Z4254 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,(R (R Z6496 u34 34) u98 98),Z1168,Z1168⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z7551 u88 88),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,(R u124 Z3119 124)⟩,⟨⟨(R u90 Z504 90),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1381,(R (R Z6819 u34 34) u98 98),Z1381,Z1381⟩,⟨(R u48 (R (R Z2479 u44 44) u47 47) 48),Z7799,(R u48 (R (R Z2479 u44 44) u47 47) 48),(R u48 (R (R Z2479 u44 44) u47 47) 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨Z689,(R (R (R Z5203 u22 22) u84 84) u86 86),Z689,Z689⟩,⟨Z1628,(R (R Z7135 u34 34) u98 98),Z1628,Z1628⟩,(R u113 Z2731 113),Z3596⟩⟩,⟨⟨⟨Z158,(R Z3984 u84 84),Z158,Z158⟩,⟨Z940,(R Z5974 u88 88),Z940,Z940⟩,⟨(R u36 Z2037 36),(R (R (R Z7401 u34 34) u88 88) u98 98),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u113 Z2956 113)⟩,⟨⟨Z374,(R (R Z4292 u22 22) u86 86),Z374,Z374⟩,⟨Z1201,Z6600,Z1201,Z1201⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R Z7633 u34 34) u98 98),(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,Z3194⟩,⟨⟨(R u79 Z556 79),(R Z4931 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u124 (R u90 Z1436 90) 124),Z6866,(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,(R u113 Z2534 113),Z3372⟩,⟨⟨Z712,(R (R Z5280 u84 84) u102 102),Z712,Z712⟩,⟨Z1808,(R Z7203 u88 88),Z1808,Z1808⟩,(R Z2778 u22 22),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z746 79),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1894,Z7246,Z1894,Z1894⟩,(R u127 Z2840 127)⟩,⟨⟨(R u65 Z226 65),Z4100,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z981,Z6164,Z981,Z981⟩,⟨Z2086,(R Z7498 u88 88),Z2086,Z2086⟩,(R u90 Z3010 90)⟩,⟨⟨(R u1 Z424 1),(R Z4544 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1320 90),Z6752,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u48 Z2351 48),(R (R Z7695 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3225⟩,⟨⟨(R u108 Z606 108),(R (R Z5064 u84 84) u102 102),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1495,(R (R Z6992 u34 34) u98 98),Z1495,Z1495⟩,(R Z2593 u98 98),Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z764 15),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1939,(R Z7293 u88 88),Z1939,Z1939⟩,Z2882⟩,⟨⟨(R Z273 u22 22),(R (R Z4210 u84 84) u96 96),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1064,(R (R (R Z6362 u34 34) u88 88) u98 98),Z1064,Z1064⟩,⟨(R u108 Z2163 108),(R (R (R Z7525 u34 34) u88 88) u98 98),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u124 (R u108 Z3105 108) 124)⟩,⟨⟨(R Z483 u26 26),(R (R Z4735 u22 22) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1337 90),(R Z6793 u88 88),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z7752 u34 34) u98 98),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z647 79),Z5173,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7088 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2654,Z3536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z864,(R (R Z5724 u96 96) u102 102),Z864,Z864⟩,⟨Z2016,(R (R Z7343 u34 34) u98 98),Z2016,Z2016⟩,(R Z2911 u88 88)⟩,⟨⟨(R u79 Z335 79),(R (R Z4264 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),(R (R Z6540 u34 34) u98 98),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2217 108),(R Z7564 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z513 15),(R (R Z4798 u22 22) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1389,Z6827,Z1389,Z1389⟩,(R u49 Z2515 49),(R u127 Z3292 127)⟩,⟨⟨Z694,(R (R Z5213 u84 84) u102 102),Z694,Z694⟩,⟨Z1659,Z7170,Z1659,Z1659⟩,(R u113 Z2739 113),Z3613⟩⟩,⟨⟨⟨Z162,(R Z4014 u102 102),Z162,Z162⟩,⟨Z963,Z6008,Z963,Z963⟩,⟨(R u48 (R u36 Z2041 36) 48),Z7412,(R u48 (R u36 Z2041 36) 48),(R u48 (R u36 Z2041 36) 48)⟩,(R (R Z2987 u26 26) u60 60)⟩,⟨⟨Z383,(R (R Z4303 u22 22) u86 86),Z383,Z383⟩,⟨Z1247,Z6712,Z1247,Z1247⟩,⟨(R Z2318 u47 47),(R (R Z7646 u34 34) u98 98),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3201⟩,⟨⟨Z567,(R (R Z4940 u22 22) u86 86),Z567,Z567⟩,⟨Z1454,Z6882,Z1454,Z1454⟩,(R u113 Z2538 113),Z3392⟩,⟨⟨Z717,(R Z5297 u84 84),Z717,Z717⟩,⟨(R Z1814 u100 100),(R Z7208 u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2800 u102 102),Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3703,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z722,(R (R Z5319 u22 22) u86 86),Z722,Z722⟩,⟨(R u36 Z1828 36),Z7225,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R (R Z2805 u86 86) u102 102)⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4038,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z969,Z6108,Z969,Z969⟩,⟨(R u48 (R u36 Z2048 36) 48),(R (R Z7444 u34 34) u98 98),(R u48 (R u36 Z2048 36) 48),(R u48 (R u36 Z2048 36) 48)⟩,(R u124 Z2992 124)⟩,⟨⟨Z397,Z4320,Z397,Z397⟩,⟨(R u90 Z1265 90),(R (R Z6721 u34 34) u98 98),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2329,Z7653,Z2329,Z2329⟩,Z3213⟩,⟨⟨(R Z589 u44 44),(R (R Z4946 u22 22) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1471,(R Z6918 u88 88),Z1471,Z1471⟩,(R u49 Z2543 49),Z3418⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z751 79),(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1918 u102 102),(R (R Z7253 u34 34) u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z2850 127)⟩,⟨⟨(R u65 Z238 65),Z4164,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z986,(R (R Z6196 u34 34) u98 98),Z986,Z986⟩,⟨Z2130,(R Z7509 u88 88),Z2130,Z2130⟩,(R u127 (R u124 Z3045 124) 127)⟩,⟨⟨(R u65 Z441 65),(R Z4617 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1325 90),Z6761,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2358,(R (R Z7735 u34 34) u98 98),Z2358,Z2358⟩,(R u63 Z3233 63)⟩,⟨⟨Z612,(R (R (R Z5077 u22 22) u86 86) u96 96),Z612,Z612⟩,⟨Z1503,(R (R Z6998 u34 34) u98 98),Z1503,Z1503⟩,(R u49 Z2610 49),Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z785 79),(R (R Z5405 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1950 u34 34),(R (R (R Z7310 u34 34) u88 88) u98 98),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2888⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4228 u84 84),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1075,(R Z6400 u88 88),Z1075,Z1075⟩,⟨Z2172,(R Z7535 u88 88),Z2172,Z2172⟩,(R u124 (R u108 Z3111 108) 124)⟩,⟨⟨(R u90 Z491 90),(R (R (R Z4768 u22 22) u84 84) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1343,(R Z6802 u88 88),Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7758 u34 34) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7118 u34 34) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u124 Z2684 124),Z3559⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5797 u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2029,(R (R Z7359 u34 34) u98 98),Z2029,Z2029⟩,(R u113 Z2940 113)⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1188,(R (R Z6557 u34 34) u98 98),Z1188,Z1188⟩,⟨(R u108 Z2225 108),(R (R Z7589 u34 34) u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 Z539 79),(R Z4873 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1399,(R (R Z6841 u34 34) u98 98),Z1399,Z1399⟩,(R u113 Z2527 113),Z3323⟩,⟨⟨Z704,(R Z5251 u84 84),Z704,Z704⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7181,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2756,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z731 15),(R (R Z5326 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u36 Z1843 36) u44 44),Z7231,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,(R u63 Z2814 63)⟩,⟨⟨Z194,(R (R Z4060 u22 22) u86 86),Z194,Z194⟩,⟨Z974,(R (R Z6130 u34 34) u98 98),Z974,Z974⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R Z7450 u34 34) u98 98),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,(R u124 Z3002 124)⟩,⟨⟨(R Z404 u88 88),Z4360,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1274,Z6733,Z1274,Z1274⟩,⟨Z2343,Z7685,Z2343,Z2343⟩,Z3218⟩,⟨⟨Z594,(R Z5011 u96 96),Z594,Z594⟩,⟨Z1480,(R (R (R Z6949 u34 34) u88 88) u98 98),Z1480,Z1480⟩,(R u49 Z2550 49),Z3437⟩⟩,⟨⟨⟨Z35,Z3767,Z35,Z35⟩,⟨(R u79 Z755 79),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1923,Z7275,Z1923,Z1923⟩,Z2870⟩,⟨⟨Z258,(R (R (R Z4190 u22 22) u84 84) u86 86),Z258,Z258⟩,⟨Z990,(R (R Z6254 u34 34) u98 98),Z990,Z990⟩,⟨Z2135,(R Z7514 u88 88),Z2135,Z2135⟩,(R u127 Z3056 127)⟩,⟨⟨(R u65 Z450 65),Z4638,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1329 90),Z6767,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u48 Z2362 48),(R (R Z7741 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5082 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z7043 u34 34) u98 98),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,(R u113 Z2632 113),Z3510⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3832,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5478 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2002 u47 47),(R Z7319 u88 88),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z2899⟩,⟨⟨Z300,(R Z4244 u84 84),Z300,Z300⟩,⟨Z1142,(R (R Z6456 u34 34) u98 98),Z1142,Z1142⟩,⟨Z2181,(R Z7548 u88 88),Z2181,Z2181⟩,(R u124 Z3115 124)⟩,⟨⟨(R u90 Z499 90),(R (R Z4784 u22 22) u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1370,(R (R Z6808 u34 34) u98 98),Z1370,Z1370⟩,⟨(R u48 (R (R Z2476 u44 44) u47 47) 48),(R (R Z7766 u34 34) u98 98),(R u48 (R (R Z2476 u44 44) u47 47) 48),(R u48 (R (R Z2476 u44 44) u47 47) 48)⟩,(R u127 Z3263 127)⟩,⟨⟨Z677,(R (R (R Z5200 u22 22) u84 84) u86 86),Z677,Z677⟩,⟨Z1623,(R (R Z7131 u34 34) u98 98),Z1623,Z1623⟩,(R u49 Z2707 49),Z3575⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z3911 u22 22) u86 86),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z922,Z5846,Z922,Z922⟩,⟨Z2033,Z7396,Z2033,Z2033⟩,(R u113 Z2952 113)⟩,⟨⟨Z365,(R (R Z4286 u22 22) u86 86),Z365,Z365⟩,⟨Z1192,(R (R Z6564 u34 34) u98 98),Z1192,Z1192⟩,⟨(R u108 Z2272 108),(R (R Z7594 u34 34) u98 98),(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z550 79),(R Z4910 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1423 90),(R (R Z6846 u34 34) u98 98),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u113 Z2531 113),Z3327⟩,⟨⟨Z708,(R (R Z5265 u84 84) u96 96),Z708,Z708⟩,⟨(R u36 Z1771 36),(R Z7188 u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R Z2775 u22 22),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z743 79),(R (R Z5345 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1874,Z7237,Z1874,Z1874⟩,(R u63 Z2826 63)⟩,⟨⟨(R u1 Z213 1),(R Z4088 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z978,Z6144,Z978,Z978⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z7491 u34 34) u88 88) u98 98),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,(R u124 (R u90 Z3007 90) 124)⟩,⟨⟨(R u1 Z411 1),Z4488,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1317 90),Z6744,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2348,(R (R Z7691 u34 34) u98 98),Z2348,Z2348⟩,Z3222⟩,⟨⟨Z602,(R (R (R Z5057 u22 22) u84 84) u86 86),Z602,Z602⟩,⟨Z1491,(R (R Z6961 u34 34) u98 98),Z1491,Z1491⟩,(R u113 Z2572 113),Z3458⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z761 15),(R (R (R Z5383 u22 22) u86 86) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1932,Z7290,Z1932,Z1932⟩,Z2875⟩,⟨⟨(R Z270 u22 22),(R Z4196 u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1046 u22 22),(R (R Z6312 u34 34) u98 98),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2146,(R (R (R Z7522 u34 34) u88 88) u98 98),Z2146,Z2146⟩,(R u127 Z3063 127)⟩,⟨⟨Z472,Z4700,Z472,Z472⟩,⟨(R u90 Z1334 90),Z6778,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2384,(R (R Z7747 u34 34) u98 98),Z2384,Z2384⟩,(R u127 Z3250 127)⟩,⟨⟨Z643,(R Z5158 u102 102),Z643,Z643⟩,⟨Z1536,(R (R Z7072 u34 34) u98 98),Z1536,Z1536⟩,(R u113 Z2636 113),Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5718 u96 96) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2009,Z7336,Z2009,Z2009⟩,(R Z2908 u88 88)⟩,⟨⟨(R u79 Z328 79),(R (R Z4255 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1171,(R (R Z6534 u34 34) u98 98),Z1171,Z1171⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z7561 u88 88),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3124⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1382,Z6820,Z1382,Z1382⟩,⟨(R u49 Z2509 49),Z7816,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3273 63)⟩,⟨⟨Z690,(R (R (R Z5205 u22 22) u84 84) u86 86),Z690,Z690⟩,⟨Z1629,(R (R Z7136 u34 34) u98 98),Z1629,Z1629⟩,(R u113 Z2732 113),Z3598⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z3986 u22 22) u86 86),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z941,Z5982,Z941,Z941⟩,⟨(R u48 Z2038 48),(R Z7404 u88 88),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u113 Z2958 113)⟩,⟨⟨Z375,(R (R Z4294 u22 22) u86 86),Z375,Z375⟩,⟨Z1202,Z6628,Z1202,Z1202⟩,⟨Z2295,(R (R Z7643 u34 34) u98 98),Z2295,Z2295⟩,Z3195⟩,⟨⟨(R u79 Z557 79),(R Z4936 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z6867,Z1447,Z1447⟩,(R u113 Z2535 113),Z3375⟩,⟨⟨Z714,(R (R Z5282 u84 84) u102 102),Z714,Z714⟩,⟨Z1809,(R Z7204 u88 88),Z1809,Z1809⟩,(R Z2779 u22 22),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z747 79),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,(R (R Z7248 u34 34) u98 98),Z1896,Z1896⟩,(R u127 Z2841 127)⟩,⟨⟨(R u65 Z227 65),Z4112,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z982,Z6168,Z982,Z982⟩,⟨Z2107,(R Z7501 u88 88),Z2107,Z2107⟩,Z3018⟩,⟨⟨(R u1 Z426 1),(R Z4550 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1321 90),Z6753,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u48 Z2352 48),(R (R Z7696 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3226⟩,⟨⟨(R u108 Z607 108),(R Z5072 u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1496,(R (R Z6993 u34 34) u98 98),Z1496,Z1496⟩,Z2594,Z3489⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R (R Z5390 u22 22) u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1940,Z7296,Z1940,Z1940⟩,Z2883⟩,⟨⟨Z275,(R (R Z4212 u84 84) u96 96),Z275,Z275⟩,⟨(R Z1070 u86 86),(R (R (R Z6364 u34 34) u88 88) u98 98),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 Z2165 108),(R (R (R Z7527 u34 34) u88 88) u98 98),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u124 Z3106 124)⟩,⟨⟨(R Z484 u26 26),(R (R Z4752 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1338 90),(R Z6794 u88 88),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2397 u112 112),(R (R Z7753 u34 34) u98 98),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z648 79),Z5175,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7091 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u36 Z2663 36),Z3546⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5735 u96 96),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2024,Z7345,Z2024,Z2024⟩,Z2912⟩,⟨⟨(R u79 Z340 79),(R (R Z4266 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),(R (R Z6544 u34 34) u98 98),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2218 108),(R Z7565 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z517 15),(R Z4838 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1390,(R (R Z6829 u34 34) u98 98),Z1390,Z1390⟩,(R u49 Z2518 49),(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨Z695,(R Z5215 u84 84),Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7174 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2743 113),Z3614⟩⟩,⟨⟨⟨Z172,(R Z4016 u102 102),Z172,Z172⟩,⟨(R Z964 u84 84),Z6032,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u36 Z2043 36),(R (R Z7413 u34 34) u98 98),(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R (R Z2988 u26 26) u60 60)⟩,⟨⟨Z386,(R (R Z4304 u22 22) u86 86),Z386,Z386⟩,⟨(R Z1259 u26 26),Z6713,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2319 u47 47),(R (R Z7648 u34 34) u98 98),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3208⟩,⟨⟨Z576,(R (R (R Z4941 u22 22) u86 86) u96 96),Z576,Z576⟩,⟨Z1464,Z6883,Z1464,Z1464⟩,(R u113 Z2539 113),Z3395⟩,⟨⟨Z718,(R (R Z5314 u22 22) u86 86),Z718,Z718⟩,⟨(R Z1815 u100 100),(R Z7212 u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2801 u86 86),Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3706,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z723,(R (R Z5320 u22 22) u86 86),Z723,Z723⟩,⟨(R u36 Z1837 36),Z7227,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2806⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4040,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z971,Z6112,Z971,Z971⟩,⟨(R u48 Z2050 48),(R (R Z7445 u34 34) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u124 Z2994 124)⟩,⟨⟨(R Z400 u88 88),(R Z4328 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1267 90),Z6724,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2330,Z7670,Z2330,Z2330⟩,Z3214⟩,⟨⟨(R Z590 u44 44),(R (R Z4949 u22 22) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1473,(R (R Z6922 u34 34) u98 98),Z1473,Z1473⟩,(R u49 Z2545 49),Z3420⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z752 79),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1919 u102 102),(R (R Z7254 u34 34) u98 98),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z2852 127)⟩,⟨⟨(R u65 Z239 65),Z4180,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z987,Z6204,Z987,Z987⟩,⟨Z2131,(R Z7510 u88 88),Z2131,Z2131⟩,(R u127 (R u124 Z3049 124) 127)⟩,⟨⟨(R u65 Z446 65),(R Z4618 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1326 90),Z6762,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u48 Z2359 48),(R (R Z7738 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u63 Z3234 63)⟩,⟨⟨Z618,(R (R (R Z5079 u22 22) u86 86) u102 102),Z618,Z618⟩,⟨Z1504,(R (R Z6999 u34 34) u98 98),Z1504,Z1504⟩,(R u113 Z2621 113),Z3498⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3829,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u79 Z786 79),(R (R Z5409 u22 22) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,(R Z7312 u88 88),Z1977,Z1977⟩,Z2891⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4232 u84 84),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1129,(R (R Z6410 u34 34) u98 98),Z1129,Z1129⟩,⟨(R u108 Z2174 108),(R Z7539 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u124 Z3112 124)⟩,⟨⟨(R u90 Z495 90),(R (R Z4775 u84 84) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1364,(R Z6803 u88 88),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7763 u34 34) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7128 u34 34) u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2696 u84 84) u100 100),Z3560⟩⟩,⟨⟨⟨Z146,Z3881,Z146,Z146⟩,⟨(R u90 Z910 90),(R Z5801 u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z2030,(R (R Z7360 u34 34) u98 98),Z2030,Z2030⟩,(R u113 Z2943 113)⟩,⟨⟨Z349,(R (R (R Z4278 u22 22) u86 86) u102 102),Z349,Z349⟩,⟨Z1189,(R (R Z6558 u34 34) u98 98),Z1189,Z1189⟩,⟨Z2229,(R (R Z7590 u34 34) u98 98),Z2229,Z2229⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z543 79),Z4876,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1400,(R (R Z6842 u34 34) u98 98),Z1400,Z1400⟩,(R u113 Z2528 113),Z3324⟩,⟨⟨Z705,(R Z5257 u84 84),Z705,Z705⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7185,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2767,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z732 15),(R (R Z5340 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),Z7232,(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,(R u63 Z2815 63)⟩,⟨⟨(R u1 Z200 1),Z4064,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z975,(R (R Z6132 u34 34) u98 98),Z975,Z975⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z7451 u34 34) u98 98),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u124 Z3003 124)⟩,⟨⟨(R Z405 u88 88),Z4440,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1287,Z6735,Z1287,Z1287⟩,⟨Z2344,(R (R Z7688 u34 34) u98 98),Z2344,Z2344⟩,Z3219⟩,⟨⟨(R u108 Z595 108),(R Z5024 u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1481,(R Z6952 u88 88),Z1481,Z1481⟩,(R u113 Z2568 113),Z3446⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z757 79),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1926,Z7276,Z1926,Z1926⟩,Z2871⟩,⟨⟨Z262,(R (R (R Z4191 u22 22) u84 84) u86 86),Z262,Z262⟩,⟨Z995,(R (R Z6256 u34 34) u98 98),Z995,Z995⟩,⟨Z2136,(R Z7515 u88 88),Z2136,Z2136⟩,(R u127 Z3057 127)⟩,⟨⟨(R u65 Z452 65),Z4640,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1330 90),(R (R Z6769 u34 34) u98 98),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u48 Z2363 48),(R (R Z7744 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5083 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z7051,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u113 Z2633 113),Z3517⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5607 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2004,Z7321,Z2004,Z2004⟩,Z2902⟩,⟨⟨(R u15 Z308 15),(R Z4250 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1155,Z6466,Z1155,Z1155⟩,⟨(R Z2187 u98 98),(R Z7549 u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u124 (R u108 Z3116 108) 124)⟩,⟨⟨(R u90 Z501 90),(R (R Z4786 u22 22) u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1375,Z6812,Z1375,Z1375⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R Z7767 u34 34) u98 98),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z679,(R (R (R Z5201 u22 22) u84 84) u86 86),Z679,Z679⟩,⟨Z1624,(R (R Z7133 u34 34) u98 98),Z1624,Z1624⟩,(R u49 Z2719 49),Z3579⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3976,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z926,Z5851,Z926,Z926⟩,⟨(R u48 (R u36 Z2035 36) 48),(R Z7398 u88 88),(R u48 (R u36 Z2035 36) 48),(R u48 (R u36 Z2035 36) 48)⟩,(R u113 Z2953 113)⟩,⟨⟨Z369,(R (R Z4288 u22 22) u86 86),Z369,Z369⟩,⟨Z1199,(R (R Z6566 u34 34) u98 98),Z1199,Z1199⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z7595 u34 34) u98 98),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3175⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u124 (R u90 Z1424 90) 124),(R (R Z6847 u34 34) u98 98),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,(R u113 Z2532 113),Z3352⟩,⟨⟨Z710,(R (R Z5267 u84 84) u96 96),Z710,Z710⟩,⟨Z1783,Z7200,Z1783,Z1783⟩,(R Z2776 u22 22),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),(R (R Z5346 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1875,(R (R Z7238 u34 34) u98 98),Z1875,Z1875⟩,(R u127 Z2834 127)⟩,⟨⟨(R u65 Z221 65),Z4092,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z979,Z6148,Z979,Z979⟩,⟨Z2083,(R Z7494 u88 88),Z2083,Z2083⟩,Z3008⟩,⟨⟨(R u1 Z414 1),Z4504,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1318 90),Z6748,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u48 Z2349 48),(R (R Z7693 u34 34) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3223⟩,⟨⟨(R u108 Z604 108),(R Z5061 u84 84),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1493,(R (R Z6972 u34 34) u98 98),Z1493,Z1493⟩,(R u113 Z2574 113),Z3460⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1933,Z7291,Z1933,Z1933⟩,Z2878⟩,⟨⟨(R Z271 u22 22),(R Z4204 u84 84),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1048 u22 22),(R Z6354 u88 88),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2155,(R (R (R Z7523 u34 34) u88 88) u98 98),Z2155,Z2155⟩,(R u124 Z3099 124)⟩,⟨⟨(R Z480 u26 26),Z4706,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1335 90),(R Z6779 u88 88),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2393,(R (R Z7750 u34 34) u98 98),Z2393,Z2393⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z645 79),(R Z5160 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1545 90),(R Z7084 u88 88),(R u90 Z1545 90),(R u90 Z1545 90)⟩,Z2645,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5720 u96 96) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2010,Z7340,Z2010,Z2010⟩,(R Z2909 u88 88)⟩,⟨⟨(R u79 Z331 79),(R (R Z4256 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1174,(R (R Z6536 u34 34) u98 98),Z1174,Z1174⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7562 u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u63 Z3127 63)⟩,⟨⟨Z507,(R (R Z4792 u22 22) u86 86),Z507,Z507⟩,⟨Z1383,Z6822,Z1383,Z1383⟩,⟨(R u49 Z2510 49),Z7852,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z691,(R (R (R Z5207 u22 22) u84 84) u86 86),Z691,Z691⟩,⟨Z1630,Z7155,Z1630,Z1630⟩,(R u113 Z2733 113),Z3601⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z3988 u22 22) u86 86),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z960,(R (R Z5990 u34 34) u98 98),Z960,Z960⟩,⟨(R u48 Z2039 48),(R Z7407 u88 88),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2961⟩,⟨⟨Z378,(R (R Z4296 u22 22) u86 86),Z378,Z378⟩,⟨(R Z1205 u22 22),Z6632,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2300,(R (R Z7644 u34 34) u98 98),Z2300,Z2300⟩,Z3196⟩,⟨⟨Z562,(R (R Z4937 u22 22) u86 86),Z562,Z562⟩,⟨Z1452,Z6873,Z1452,Z1452⟩,(R u113 Z2536 113),Z3378⟩,⟨⟨Z715,(R (R Z5284 u84 84) u102 102),Z715,Z715⟩,⟨(R Z1812 u100 100),(R (R (R Z7205 u34 34) u88 88) u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2781,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z748 79),(R (R Z5356 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,(R (R Z7249 u34 34) u98 98),Z1897,Z1897⟩,(R u127 Z2846 127)⟩,⟨⟨(R u65 Z232 65),(R (R Z4126 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z983,(R Z6178 u88 88),Z983,Z983⟩,⟨Z2108,(R (R (R Z7502 u34 34) u88 88) u98 98),Z2108,Z2108⟩,(R u63 Z3031 63)⟩,⟨⟨(R u65 Z434 65),(R Z4590 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1322 90),(R (R Z6754 u34 34) u98 98),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2354,Z7730,Z2354,Z2354⟩,Z3227⟩,⟨⟨Z608,(R (R Z5073 u22 22) u86 86),Z608,Z608⟩,⟨Z1497,(R (R Z6994 u34 34) u98 98),Z1497,Z1497⟩,(R u49 Z2596 49),Z3491⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3814,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z766 15),(R (R Z5394 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1944,(R Z7307 u88 88),Z1944,Z1944⟩,Z2884⟩,⟨⟨Z284,(R (R Z4220 u84 84) u102 102),Z284,Z284⟩,⟨(R Z1071 u86 86),(R Z6372 u88 88),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2166 108),(R (R (R Z7528 u34 34) u88 88) u98 98),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u124 (R u108 Z3107 108) 124)⟩,⟨⟨(R Z485 u26 26),Z4756,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1339 90),(R Z6795 u88 88),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z7755 u34 34) u98 98),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z656 79),Z5177,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7093 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u36 Z2666 36),Z3553⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R Z5791 u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2025,(R (R Z7353 u34 34) u98 98),Z2025,Z2025⟩,(R u49 Z2920 49)⟩,⟨⟨(R u79 Z341 79),(R (R Z4268 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),(R (R Z6548 u34 34) u98 98),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2219 108),(R (R Z7568 u34 34) u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z518 15),Z4848,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1392,Z6835,Z1392,Z1392⟩,(R u49 Z2524 49),Z3317⟩,⟨⟨Z696,(R Z5219 u84 84),Z696,Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7176,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2744 113),Z3615⟩⟩,⟨⟨⟨Z178,Z4018,Z178,Z178⟩,⟨(R Z965 u84 84),(R (R Z6061 u34 34) u98 98),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u48 Z2044 48),Z7427,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z2989 u26 26) u60 60)⟩,⟨⟨Z390,(R (R Z4310 u22 22) u86 86),Z390,Z390⟩,⟨(R Z1260 u26 26),Z6714,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2326,(R (R Z7649 u34 34) u98 98),Z2326,Z2326⟩,Z3209⟩,⟨⟨Z577,(R (R (R Z4943 u22 22) u86 86) u102 102),Z577,Z577⟩,⟨Z1465,(R Z6887 u88 88),Z1465,Z1465⟩,(R u113 Z2540 113),Z3397⟩,⟨⟨Z719,(R (R Z5315 u22 22) u86 86),Z719,Z719⟩,⟨Z1817,(R Z7213 u88 88),Z1817,Z1817⟩,(R (R Z2802 u86 86) u102 102),Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z726 15),(R (R Z5321 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R Z7228 u34 34) u98 98),(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R u36 (R Z1839 u34 34) 36) u44 44)⟩,(R u63 Z2808 63)⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4056 u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z972,(R Z6116 u88 88),Z972,Z972⟩,⟨Z2066,(R (R Z7447 u34 34) u98 98),Z2066,Z2066⟩,(R u124 (R u90 Z2995 90) 124)⟩,⟨⟨(R Z402 u88 88),Z4340,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1268 90),Z6727,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2338,Z7671,Z2338,Z2338⟩,Z3215⟩,⟨⟨(R Z591 u44 44),(R (R Z4951 u22 22) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1478,(R (R Z6936 u34 34) u98 98),Z1478,Z1478⟩,(R u49 Z2546 49),Z3432⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3764,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z753 79),(R (R (R Z5366 u22 22) u86 86) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1920 u102 102),(R (R Z7255 u34 34) u98 98),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2855⟩,⟨⟨Z247,Z4186,Z247,Z247⟩,⟨Z988,Z6212,Z988,Z988⟩,⟨Z2133,(R (R (R Z7512 u34 34) u88 88) u98 98),Z2133,Z2133⟩,(R u127 (R u124 Z3050 124) 127)⟩,⟨⟨(R u65 Z447 65),(R Z4620 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1327 90),Z6763,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u48 Z2360 48),(R (R Z7739 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z619 15),(R (R Z5080 u22 22) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1510,(R (R Z7000 u34 34) u98 98),Z1510,Z1510⟩,(R u113 Z2623 113),Z3500⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u79 Z789 79),(R (R Z5416 u22 22) u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1978,(R Z7313 u88 88),Z1978,Z1978⟩,Z2896⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4236 u84 84),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1130,(R (R Z6412 u34 34) u98 98),Z1130,Z1130⟩,⟨(R u108 Z2175 108),(R Z7543 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u124 (R u108 Z3113 108) 124)⟩,⟨⟨Z496,(R Z4777 u84 84),Z496,Z496⟩,⟨Z1366,(R Z6804 u88 88),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7764 u34 34) u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3260 127)⟩,⟨⟨Z669,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z669,Z669⟩,⟨Z1617,(R (R Z7129 u34 34) u98 98),Z1617,Z1617⟩,Z2700,Z3561⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3886,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5810 u102 102),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u36 Z2031 36),(R (R Z7361 u34 34) u98 98),(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R u113 Z2946 113)⟩,⟨⟨Z353,(R (R (R Z4279 u22 22) u86 86) u102 102),Z353,Z353⟩,⟨Z1190,(R (R Z6560 u34 34) u98 98),Z1190,Z1190⟩,⟨Z2241,(R (R Z7591 u34 34) u98 98),Z2241,Z2241⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z544 79),Z4886,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1402,(R (R Z6844 u34 34) u98 98),Z1402,Z1402⟩,(R u113 Z2529 113),Z3325⟩,⟨⟨Z706,(R (R (R Z5259 u84 84) u96 96) u102 102),Z706,Z706⟩,⟨Z1765,Z7186,Z1765,Z1765⟩,Z2770,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3721,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u15 Z741 15) u47 47),(R (R (R Z5341 u22 22) u86 86) u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1871,Z7235,Z1871,Z1871⟩,(R u63 Z2821 63)⟩,⟨⟨(R u1 Z201 1),Z4072,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z976,Z6136,Z976,Z976⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z7452 u34 34) u98 98),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u124 (R u90 Z3004 90) 124)⟩,⟨⟨Z406,Z4460,Z406,Z406⟩,⟨(R u90 Z1315 90),Z6737,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2345,(R (R Z7689 u34 34) u98 98),Z2345,Z2345⟩,Z3220⟩,⟨⟨Z599,(R Z5028 u102 102),Z599,Z599⟩,⟨Z1482,(R Z6955 u88 88),Z1482,Z1482⟩,(R u113 Z2569 113),Z3452⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z758,(R (R (R Z5372 u22 22) u86 86) u96 96),Z758,Z758⟩,⟨Z1927,Z7280,Z1927,Z1927⟩,Z2872⟩,⟨⟨(R Z268 u22 22),(R (R (R Z4192 u22 22) u84 84) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1023,Z6292,Z1023,Z1023⟩,⟨Z2142,(R Z7518 u88 88),Z2142,Z2142⟩,(R u127 Z3061 127)⟩,⟨⟨Z455,Z4664,Z455,Z455⟩,⟨(R u90 Z1331 90),Z6776,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u48 Z2364 48),(R (R Z7745 u34 34) u98 98),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z632 15),(R (R Z5085 u22 22) u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u90 Z1532 90),(R Z7054 u88 88),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u113 Z2634 113),Z3519⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3845,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5660 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2006,(R (R Z7322 u34 34) u98 98),Z2006,Z2006⟩,Z2906⟩,⟨⟨(R u15 Z309 15),(R Z4252 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,(R (R Z6494 u34 34) u98 98),Z1167,Z1167⟩,⟨Z2189,(R Z7550 u88 88),Z2189,Z2189⟩,(R u124 (R u108 Z3117 108) 124)⟩,⟨⟨(R u90 Z502 90),(R (R Z4787 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1376,Z6817,Z1376,Z1376⟩,⟨(R u48 (R Z2478 u47 47) 48),(R (R Z7768 u34 34) u98 98),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,(R u63 Z3268 63)⟩,⟨⟨Z688,(R (R (R Z5202 u22 22) u84 84) u86 86),Z688,Z688⟩,⟨Z1627,(R (R Z7134 u34 34) u98 98),Z1627,Z1627⟩,(R u113 Z2727 113),Z3589⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3978,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z939,Z5962,Z939,Z939⟩,⟨(R u36 Z2036 36),(R Z7400 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u113 Z2955 113)⟩,⟨⟨Z370,(R (R Z4290 u22 22) u86 86),Z370,Z370⟩,⟨Z1200,(R (R Z6568 u34 34) u98 98),Z1200,Z1200⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z7596 u34 34) u98 98),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3177⟩,⟨⟨(R u79 Z555 79),(R Z4929 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u124 Z1430 124),Z6862,(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R u113 Z2533 113),Z3357⟩,⟨⟨Z711,(R (R Z5278 u84 84) u102 102),Z711,Z711⟩,⟨Z1791,(R Z7202 u88 88),Z1791,Z1791⟩,(R Z2777 u22 22),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z745 79),(R (R Z5349 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1891,Z7245,Z1891,Z1891⟩,(R u127 Z2837 127)⟩,⟨⟨(R u65 Z225 65),Z4098,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z980,Z6156,Z980,Z980⟩,⟨Z2084,(R Z7497 u88 88),Z2084,Z2084⟩,(R u90 Z3009 90)⟩,⟨⟨(R u1 Z415 1),(R Z4542 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1319 90),(R Z6750 u88 88),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u48 Z2350 48),(R (R Z7694 u34 34) u98 98),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3224⟩,⟨⟨Z605,(R (R Z5062 u84 84) u96 96),Z605,Z605⟩,⟨Z1494,(R (R Z6982 u34 34) u98 98),Z1494,Z1494⟩,(R u113 Z2576 113),Z3465⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3810,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1934,Z7292,Z1934,Z1934⟩,Z2880⟩,⟨⟨(R Z272 u22 22),(R Z4208 u84 84),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1063,(R Z6360 u88 88),Z1063,Z1063⟩,⟨(R (R Z2157 u34 34) u44 44),(R (R (R Z7524 u34 34) u88 88) u98 98),(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,(R u124 (R u108 Z3100 108) 124)⟩,⟨⟨(R Z482 u26 26),Z4728,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1336 90),(R (R Z6783 u34 34) u98 98),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z7751 u34 34) u98 98),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z646 79),(R Z5164 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R (R Z7085 u34 34) u88 88) u98 98),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,Z2647,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5722 u96 96) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,Z7341,Z2015,Z2015⟩,(R Z2910 u88 88)⟩,⟨⟨(R u79 Z334 79),(R (R Z4262 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),(R (R Z6538 u34 34) u98 98),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z7563 u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u63 Z3128 63)⟩,⟨⟨Z512,(R (R Z4796 u22 22) u86 86),Z512,Z512⟩,⟨Z1388,Z6826,Z1388,Z1388⟩,(R u49 Z2511 49),(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨Z693,(R Z5210 u84 84),Z693,Z693⟩,⟨Z1631,Z7156,Z1631,Z1631⟩,(R u113 Z2738 113),Z3602⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4006 u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z961,(R (R Z5992 u34 34) u98 98),Z961,Z961⟩,⟨Z2040,(R Z7408 u88 88),Z2040,Z2040⟩,Z2965⟩,⟨⟨Z380,(R (R Z4302 u22 22) u86 86),Z380,Z380⟩,⟨Z1235,Z6648,Z1235,Z1235⟩,⟨(R Z2317 u47 47),(R (R Z7645 u34 34) u98 98),(R Z2317 u47 47),(R Z2317 u47 47)⟩,Z3200⟩,⟨⟨Z565,(R (R Z4939 u22 22) u86 86),Z565,Z565⟩,⟨Z1453,Z6881,Z1453,Z1453⟩,(R u113 Z2537 113),Z3380⟩,⟨⟨Z716,(R Z5289 u84 84),Z716,Z716⟩,⟨(R Z1813 u100 100),(R Z7207 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2790,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),(R (R Z5360 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1911,(R (R Z7250 u34 34) u98 98),Z1911,Z1911⟩,(R u127 Z2847 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z4128 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z984,(R Z6180 u88 88),Z984,Z984⟩,⟨Z2110,(R Z7504 u88 88),Z2110,Z2110⟩,(R u63 Z3036 63)⟩,⟨⟨(R u65 Z437 65),(R Z4592 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1323 90),Z6757,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2355,(R (R Z7733 u34 34) u98 98),Z2355,Z2355⟩,Z3228⟩,⟨⟨(R u108 Z609 108),(R (R Z5075 u22 22) u86 86),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1499,(R (R Z6995 u34 34) u98 98),Z1499,Z1499⟩,(R u49 Z2597 49),Z3493⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R (R Z5397 u22 22) u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1946 u34 34),(R Z7308 u88 88),(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2885⟩,⟨⟨(R Z294 u86 86),(R Z4224 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1072 u86 86),(R Z6380 u88 88),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2168,(R (R (R Z7529 u34 34) u88 88) u98 98),Z2168,Z2168⟩,(R u124 Z3108 124)⟩,⟨⟨Z486,(R Z4757 u96 96),Z486,Z486⟩,⟨(R u90 Z1340 90),(R (R (R Z6796 u34 34) u88 88) u98 98),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2399 u102 102),(R (R Z7756 u34 34) u98 98),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z657 79),Z5186,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7097 u34 34) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2669 u60 60),Z3555⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z887 u22 22),(R Z5793 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2027,(R (R Z7355 u34 34) u98 98),Z2027,Z2027⟩,(R u49 Z2921 49)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4270 u22 22) u86 86) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1181,(R (R Z6554 u34 34) u98 98),Z1181,Z1181⟩,⟨(R u108 Z2223 108),(R (R Z7578 u34 34) u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z519 15),(R Z4858 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1393,(R (R Z6839 u34 34) u98 98),Z1393,Z1393⟩,(R u113 Z2525 113),Z3318⟩,⟨⟨Z697,(R Z5246 u84 84),Z697,Z697⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7177,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2745 113),Z3616⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4020,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z966 u84 84),(R (R Z6062 u34 34) u98 98),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u48 Z2045 48),(R (R Z7434 u34 34) u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z2990 u26 26)⟩,⟨⟨Z392,(R (R Z4311 u22 22) u86 86),Z392,Z392⟩,⟨(R u90 Z1262 90),(R Z6717 u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2327,(R (R Z7650 u34 34) u98 98),Z2327,Z2327⟩,Z3211⟩,⟨⟨Z579,(R (R Z4944 u22 22) u86 86),Z579,Z579⟩,⟨Z1468,(R (R Z6891 u34 34) u98 98),Z1468,Z1468⟩,Z2541,Z3412⟩,⟨⟨Z720,(R (R (R Z5316 u22 22) u86 86) u96 96),Z720,Z720⟩,⟨(R u36 Z1824 36),(R Z7214 u88 88),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R (R Z2803 u86 86) u102 102),Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26668 ok26668)
