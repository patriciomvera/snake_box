import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s29383 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1335363) (lf 90117) (lf 90117)) (node (lf 12953329809) (lf 6862999539014284247086) (lf 12953329809) (lf 12953329809)) (node (lf 14564270217) (lf 14967046180) (lf 14564270217) (lf 14564270217)) (node (lf 16577880243) (lf 828743700665794580) (lf 16577880243) (lf 16577880243))) (node (node (lf 900799099506311300) (lf 13825761358) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1974447) (lf 109963377180726) (lf 1974447) (lf 1974447)) (node (lf 1531274456545771540) (lf 891817741928415288) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1056887) (lf 14496170020) (lf 1056887) (lf 1056887))) (node (node (lf 5570207763) (lf 105562780467216) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 981894675970031688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 134155385585746) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 945857082320977976) (lf 3424537) (lf 3424537))) (node (node (lf 15944730714125) (lf 13825064984) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 105012487913480) (lf 1564859) (lf 1564859)) (node (lf 16108011720) (lf 1098989368880218120) (lf 16108011720) (lf 16108011720)) (node (lf 3342667) (lf 134153706799174) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 123156241842200) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 131953073193006) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 945860936248999974) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986667575) (lf 1098987170662236180) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624369291) (lf 113262784577614) (lf 13624369291) (lf 13624369291)) (node (lf 133602945179827) (lf 109963645616186) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 120959097602108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056415) (lf 972878685722312742) (lf 2056415) (lf 2056415))) (node (node (lf 46731190542357) (lf 138548129792016) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023605) (lf 16107044948) (lf 66524816023605) (lf 66524816023605)) (node (lf 1153045214564941984) (lf 6789032397843495747592) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309861) (lf 118759604486200) (lf 3309861) (lf 3309861))) (node (node (lf 121506840682637) (lf 1080987063388209176) (lf 121506840682637) (lf 121506840682637)) (node (lf 680003) (lf 909832137485139980) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 828739301008506892) (lf 1941613) (lf 1941613)) (node (lf 3539287) (lf 134155183292496) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10000343173) (lf 981891931620196380) (lf 10000343173) (lf 10000343173)) (node (lf 32438747488267) (lf 8265006135112823734324) (lf 32438747488267) (lf 32438747488267)) (node (lf 62127843434569) (lf 945860936517435434) (lf 62127843434569) (lf 62127843434569)) (node (lf 8255135803) (lf 882796790993436708) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 131954482544752) (lf 1171471) (lf 1171471)) (node (lf 33538930286613) (lf 900825484228100160) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407855771) (lf 108858027147334) (lf 138003407855771) (lf 138003407855771)) (node (lf 8657969249) (lf 1062968270456193062) (lf 8657969249) (lf 8657969249))) (node (node (lf 1677910023) (lf 1008892084880637976) (lf 1677910023) (lf 1677910023)) (node (lf 33539064487979) (lf 138554572243056) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 118756382900232) (lf 1892515) (lf 1892515)) (node (lf 3309875) (lf 108857020432444) (lf 3309875) (lf 3309875))) (node (node (lf 778263) (lf 8043600157037493141532) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 1004396185324437524) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 7748515293456293724172) (lf 7449731119) (lf 7449731119)) (lf 3309923))) (node (node (node (lf 11208417415) (lf 12483584058) (lf 11208417415) (lf 11208417415)) (node (lf 15839084684) (lf 1080962874132299828) (lf 15839084684) (lf 15839084684)) (node (lf 63228026183699) (lf 97862910869554) (lf 63228026183699) (lf 63228026183699)) (node (lf 14020102025499227553884) (lf 990893079265738788) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 7600842263877932630150) (lf 9297861653864642740240) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424767508531) (lf 1008911877701107776) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718556701) (lf 14496292944) (lf 68725718556701) (lf 68725718556701)) (node (lf 3326217) (lf 1098979476093993010) (lf 3326217) (lf 3326217))) (node (node (lf 10330428900450345582600) (lf 981884780365135896) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311931) (lf 1008926171352268890) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 972878683709046792) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 972888583340376132) (lf 3522881) (lf 3522881))) (node (node (lf 1826959) (lf 10469670940) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 105014500835364) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200723024) (lf 747678906030800916) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3424633)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212048072720) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 6863008546213539004462) (lf 1335331) (lf 1335331)) (node (lf 12175328519692063694914) (lf 16376127524) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 9224480056519836713138) (lf 882786895388966932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 109960827576452) (lf 14362632278) (lf 109960827576452) (lf 109960827576452)) (node (lf 1974417) (lf 123157516910646) (lf 1974417) (lf 1974417)) (node (lf 12618104422856248672278) (lf 945860937456959544) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1007711) (lf 118761349333028) (lf 1007711) (lf 1007711))) (node (node (lf 10403094675) (lf 7600959357463881646096) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558581) (lf 8855446071655795523656) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 129757339123820) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 134152767111224) (lf 3391773) (lf 3391773))) (node (node (lf 51131384569877) (lf 15033171992) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 1004423672310235144) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742763) (lf 1098993766926794760) (lf 7315742763) (lf 7315742763)) (node (lf 3342673) (lf 118760812445770) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1089541) (lf 878297595318222876) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 1008901982096457774) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 61028197556295) (lf 990896932522786854) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781943) (lf 118757188567060) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206973497100812292) (lf 119857706909780) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 6863008549520194945170) (lf 117660227125306) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14564376776) (lf 16376389692) (lf 14564376776) (lf 14564376776)) (node (lf 2023615) (lf 118758396362790) (lf 2023615) (lf 2023615))) (node (node (lf 83418980840614172431630340) (lf 9298086833846011674640) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543129) (lf 123159664394326) (lf 4362543129) (lf 4362543129)) (node (lf 827459) (lf 6789068426640514777096) (lf 827459) (lf 827459)) (node (lf 3457321) (lf 972892980581646392) (lf 3457321) (lf 3457321))) (node (node (lf 990879889489084564) (lf 6862972507520915324956) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1728707) (lf 118760074739724) (lf 1728707) (lf 1728707)) (node (lf 1639371844329750628) (lf 118756651335692) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3490139) (lf 1062970472834891868) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 107214061338670) (lf 13221666949) (lf 13221666949)) (node (lf 10994736874783047434250) (lf 900818887158333492) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843434513) (lf 990896932791222314) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980598971) (lf 134151558971428) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301739535) (lf 927820693310210064) (lf 5301739535) (lf 5301739535)) (node (lf 11363464596172608667668) (lf 12885590080) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 9224371956933029609626) (lf 134153706922054) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050849) (lf 7231952432688632627242) (lf 17249050849) (lf 17249050849))) (node (node (lf 12282159251) (lf 819754091852234776) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124557991190806554) (lf 963883578008715342) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990819) (lf 747672310303211528) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 14496170044) (lf 3424567) (lf 3424567))) (node (node (lf 1319063) (lf 8264979100320919928860) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 882810540257738772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194287) (lf 134149814485004) (lf 16175194287) (lf 16175194287)) (lf 3309933))) (node (node (node (lf 1122313) (lf 12885426211) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594852366) (lf 9298140896832749518900) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 118760075051058) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139105067245789) (lf 5369200676) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10035389073414974177288) (lf 810727103401459728) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730989123407757334) (lf 113263120072776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766813) (lf 129749620613200) (lf 139103053766813) (lf 139103053766813)) (node (lf 3293453) (lf 882803388868755506) (lf 3293453) (lf 3293453))) (node (node (lf 6107389979) (lf 864793387331960856) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977629) (lf 12818571324) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892519) (lf 891787497708158984) (lf 1892519) (lf 1892519)) (node (lf 3227973) (lf 990899676335702084) (lf 3227973) (lf 3227973))) (node (node (lf 2214830097) (lf 131951865233436) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453641) (lf 105015708942372) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974511) (lf 1098969578475929620) (lf 1974511) (lf 1974511)) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 107214597963800) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 105564793733166) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 860285396503117862) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135041812513980596) (lf 118757188403220) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5033517067) (lf 15033720928) (lf 5033517067) (lf 5033517067)) (node (lf 32439150206995) (lf 8265123229802647207990) (lf 32439150206995) (lf 32439150206995)) (node (lf 119311441748119) (lf 134153237889080) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138689183988937637950) (lf 16376332324) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161207443) (lf 8855337954478412857360) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 119860592590926) (lf 4362543159) (lf 4362543159)) (node (lf 12987084341976450695200) (lf 1062972122370768988) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3359007) (lf 8707746009480191049784) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280076) (lf 963883575726948376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705568800) (lf 860268902083624972) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 1098999264485015560) (lf 15906726091) (lf 15906726091)) (node (lf 3277139) (lf 1062968272872112202) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630585349) (lf 864780749122306076) (lf 4630585349) (lf 4630585349)) (node (lf 3825524773) (lf 819754093865517108) (lf 3825524773) (lf 3825524773)) (node (lf 131405532717199) (lf 134151559438374) (lf 131405532717199) (lf 131405532717199)) (node (lf 1693423836756623416) (lf 972892978165727252) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 86321394720907) (lf 1008923977362178134) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 138550948364346) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 118760410701892) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 882796791798988838) (lf 2105473) (lf 2105473))) (node (node (lf 810733704834072708) (lf 1008885489422041104) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288719541) (lf 123159932829786) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892581) (lf 666607517010395144) (lf 1892581) (lf 1892581)) (node (lf 3260715) (lf 134154915610680) (lf 3260715) (lf 3260715))) (node (node (lf 270363) (lf 6715425576528734748700) (lf 270363) (lf 270363)) (node (lf 11953940559313576148996) (lf 1062954524816015372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104396091627) (lf 7231925394598193938444) (lf 139104396091627) (lf 139104396091627)) (lf 3375457))) (node (node (node (lf 4764803079) (lf 864791194952532022) (lf 4764803079) (lf 4764803079)) (node (lf 15772016811) (lf 119858847760436) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192721) (lf 134155385258026) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846250171) (lf 118759201587236) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956875) (lf 79172890460176) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025301) (lf 131954281152576) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057755) (lf 118760813355082) (lf 68725987057755) (lf 68725987057755)) (node (lf 17248821441) (lf 972885283060613162) (lf 17248821441) (lf 17248821441))) (node (node (lf 14429905047) (lf 98961684070424) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 1008919574282502222) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693605) (lf 6789167505832317108232) (lf 7315693605) (lf 7315693605)) (node (lf 3178813) (lf 118761349333052) (lf 3178813) (lf 3178813))) (node (node (lf 1269911) (lf 105563585773596) (lf 1269911) (lf 1269911)) (node (lf 127008023060679) (lf 118760074805268) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911023) (lf 828743699055018004) (lf 16040911023) (lf 16040911023)) (lf 3441009))) (node (node (node (lf 1677860873) (lf 105558753960000) (lf 1677860873) (lf 1677860873)) (node (lf 16040452267) (lf 102266795671606) (lf 16040452267) (lf 16040452267)) (node (lf 981902380672499858) (lf 1004423675128807474) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141304224653533) (lf 16375054372) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 9731956877) (lf 819734302656217104) (lf 9731956877) (lf 9731956877)) (node (lf 101717107859607) (lf 123158724870216) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520860) (lf 118761349439570) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3490065) (lf 1098989371698790450) (lf 3490065) (lf 3490065))) (node (node (lf 14698127515) (lf 927847081589604376) (lf 14698127515) (lf 14698127515)) (node (lf 11658900734477227950108) (lf 860278797419986952) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16577781927) (lf 134149545885704) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 1098993770953326660) (lf 3162439) (lf 3162439))) (node (node (lf 4362346521) (lf 927827293198991388) (lf 4362346521) (lf 4362346521)) (node (lf 13490512069) (lf 107764957872164) (lf 13490512069) (lf 13490512069)) (node (lf 2105585) (lf 6789203541226405904404) (lf 2105585) (lf 2105585)) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 1335320) (lf 1335431) (lf 1335431)) (node (lf 10773348927598900822020) (lf 113261375242286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053962173398212802) (lf 891817740720455718) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554908639412) (lf 972885281584218132) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13624254603) (lf 1335416) (lf 13624254603) (lf 13624254603)) (node (lf 92487031319405306755432466) (lf 105565599039546) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571270) (lf 115461539381308) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105567) (lf 1098976176753754150) (lf 2105567) (lf 2105567))) (node (node (lf 7748434236364146507923) (lf 119856431841296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 138552290541646) (lf 8120639543) (lf 8120639543)) (node (lf 123709890961569) (lf 134156257165407) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522847) (lf 909828285167910968) (lf 3522847) (lf 3522847))) (node (node (lf 121506572230805) (lf 113257751363608) (lf 121506572230805) (lf 121506572230805)) (node (lf 1597507) (lf 860285394758287372) (lf 1597507) (lf 1597507)) (node (lf 16846250187) (lf 666609714691473420) (lf 16846250187) (lf 16846250187)) (node (lf 3359063) (lf 134154512121936) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 89620667334684) (lf 2483200005) (lf 2483200005)) (node (lf 162731479318564) (lf 8264979113515059462196) (lf 162731479318564) (lf 162731479318564)) (node (lf 1071978770998050958) (lf 105014769451050) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 206716776947768) (lf 134154915315732) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 9731940485) (lf 1135026965952036954) (lf 9731940485) (lf 9731940485)) (node (lf 33538661834789) (lf 9298167921729048674362) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439131) (lf 1062957277017636932) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658067521) (lf 118758396526630) (lf 8658067521) (lf 8658067521))) (node (node (lf 810733704834072708) (lf 864776894657298456) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416630964) (lf 131956428636256) (lf 12416630964) (lf 12416630964)) (node (lf 1876131) (lf 1098959682065825800) (lf 1876131) (lf 1876131)) (node (lf 3522863) (lf 107757508788284) (lf 3522863) (lf 3522863))) (node (node (lf 221207) (lf 8855247889082935050268) (lf 221207) (lf 221207)) (node (lf 109964384813188) (lf 122605478903828) (lf 109964384813188) (lf 109964384813188)) (node (lf 1135039063399416036) (lf 1098979473543856140) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490145))) (node (node (node (lf 11208302727) (lf 107214598209590) (lf 11208302727) (lf 11208302727)) (node (lf 1400973) (lf 138550545711156) (lf 1400973) (lf 1400973)) (node (lf 12396716473473078722576) (lf 122607492366386) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 68727732019293) (lf 891813885987192868) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 13892706443) (lf 7084252365015470014480) (lf 13892706443) (lf 13892706443)) (node (lf 134152566751380) (lf 927847084408291392) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725718605853) (lf 134153976143946) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227907) (lf 134151827750954) (lf 3227907) (lf 3227907))) (node (node (lf 10330320810210796666888) (lf 837769590141796376) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126004372998013082) (lf 119854821228628) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1876165) (lf 7231952413996934955016) (lf 1876165) (lf 1876165)) (node (lf 3408193) (lf 16376332348) (lf 3408193) (lf 3408193))) (node (node (lf 1237135) (lf 7600959364060951412764) (lf 1237135) (lf 1237135)) (node (lf 8486466157489772093634) (lf 1062954525352886292) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13577380161132323242064) (lf 118757188206612) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3539313))) (node (node (node (lf 79791760533807327459983364) (lf 1080969474624847936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218744414351) (lf 864791189650931766) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995625029) (lf 134155385323570) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153060609606975708) (lf 118760543928356) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10805715081) (lf 837748701165731856) (lf 10805715081) (lf 10805715081)) (node (lf 135801968418983) (lf 8043708267617806041160) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 1062972121699680338) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 1099008063396741170) (lf 3293461) (lf 3293461))) (node (node (lf 14698111115) (lf 105561169854488) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 882810539452432392) (lf 516155) (lf 516155)) (node (lf 131956832239816) (lf 8117450172732132589576) (lf 131956832239816) (lf 131956832239816)) (node (lf 3162443) (lf 1098999268511547460) (lf 3162443) (lf 3162443))) (node (node (lf 6510092321) (lf 8855446047466539712540) (lf 6510092321) (lf 6510092321)) (node (lf 13490512009) (lf 6375997476) (lf 13490512009) (lf 13490512009)) (node (lf 16846332147) (lf 828743699323617300) (lf 16846332147) (lf 16846332147)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 878287698908119056) (lf 155653) (lf 155653)) (node (lf 15100813457) (lf 98967723868206) (lf 15100813457) (lf 15100813457)) (node (lf 972888033719779464) (lf 120959097602084) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846315731) (lf 972878684514353172) (lf 16846315731) (lf 16846315731))) (node (node (lf 900799099506311300) (lf 13826023502) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174817455) (lf 113261912113206) (lf 16174817455) (lf 16174817455)) (node (lf 1761367) (lf 909832140437930040) (lf 1761367) (lf 1761367)) (node (lf 1056879) (lf 120952453726244) (lf 1056879) (lf 1056879))) (node (node (lf 3422740499) (lf 864770301345923088) (lf 3422740499) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 1008916274136907848) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843423) (lf 120960776134748) (lf 1843423) (lf 1843423)) (node (lf 3473689) (lf 118759604322360) (lf 3473689) (lf 3473689))) (node (node (lf 33537319477269) (lf 688152) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564855) (lf 74773166686216) (lf 1564855) (lf 1564855)) (node (lf 16107995336) (lf 118756383260680) (lf 16107995336) (lf 16107995336)) (node (lf 3490127) (lf 1098993771087544390) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335443) (lf 123158389325848) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 11677925422) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 1004418176765280294) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 7748542319452104507412) (lf 16577880279) (lf 16577880279))) (node (node (lf 13624500363) (lf 981897981551394894) (lf 13624500363) (lf 13624500363)) (node (lf 102816485367955) (lf 9298059835337991585850) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709622509769) (lf 129755190755388) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056383) (lf 8707691956389057855526) (lf 2056383) (lf 2056383))) (node (node (lf 46732801155093) (lf 8265069165716397735952) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 983124) (lf 3825639449) (lf 3825639449)) (node (lf 1153045214564909216) (lf 7231754255613330292744) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326245) (lf 990893079265935416) (lf 3326245) (lf 3326245))) (node (node (lf 121506572181645) (lf 123153356161048) (lf 121506572181645) (lf 121506572181645)) (node (lf 1614019) (lf 76972189941772) (lf 1614019) (lf 1614019)) (node (lf 68727060930667) (lf 76969840771084) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359067) (lf 134156257165392) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 1008913529384468508) (lf 13221568645) (lf 13221568645)) (node (lf 58827831894059) (lf 8855301945472603127860) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523123217) (lf 1004418177033715754) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980599027) (lf 91264834125860) (lf 16980599027) (lf 16980599027))) (node (node (lf 1140973579) (lf 702640708586242064) (lf 1140973579) (lf 1140973579)) (node (lf 31339638464533) (lf 8043681241621995257920) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675210) (lf 1004418178912763974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969217) (lf 134154915463206) (lf 8657969217) (lf 8657969217))) (node (node (lf 3691192343) (lf 810743593928343576) (lf 3691192343) (lf 3691192343)) (node (lf 94902964506261946789871642) (lf 16912449656) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990891) (lf 1062924286098178056) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 111056043720764) (lf 3326259) (lf 3326259))) (node (node (lf 778255) (lf 819740902141902876) (lf 778255) (lf 778255)) (node (lf 98530627489893313900199942) (lf 860285395295158292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194347) (lf 972885281047347212) (lf 16175194347) (lf 16175194347)) (lf 3342691))) (node (node (node (lf 13355901063) (lf 13087752250) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 1135006070466052148) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 122607492530226) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 14020102025499227422780) (lf 1062950674377408548) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1187857) (lf 6641611572038928285712) (lf 1187857) (lf 1187857)) (node (lf 65424633258023) (lf 9298167925027583557696) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839366271999406669852) (lf 14967046224) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3178765) (lf 97861904072754) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 1008906378532012056) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 1080987063925211232) (lf 33539064504349) (lf 33539064504349)) (node (lf 1958119) (lf 8707691939896383438856) (lf 1958119) (lf 1958119)) (node (lf 3547567) (lf 1098989372906750020) (lf 3547567) (lf 3547567))) (node (node (lf 8191210140627507527822) (lf 117658213859356) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1646665) (lf 105014769303588) (lf 1646665) (lf 1646665)) (node (lf 1657395039200706640) (lf 7231871355800711905300) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 981891930814890000) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 7084387489496965791790) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 16375341092) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104664576181) (lf 891794094777925652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1138699) (lf 14362894422) (lf 1138699) (lf 1138699)) (node (lf 131954281660560) (lf 131953610063926) (lf 131954281660560) (lf 131954281660560)) (node (lf 12618104422856248573974) (lf 118760075100216) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 974959) (lf 134154512121892) (lf 974959) (lf 974959))) (node (node (lf 12013707411) (lf 900799095949033488) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 1135017065582624840) (lf 3825655861) (lf 3825655861)) (node (lf 1843297) (lf 16376332479) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 882806687403638840) (lf 3440925) (lf 3440925))) (node (node (lf 51131384569869) (lf 16107044888) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 134153237495816) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7181262891) (lf 990910674404868104) (lf 7181262891) (lf 7181262891)) (node (lf 3162451) (lf 990902974870585418) (lf 3162451) (lf 3162451)))) (node (node (node (lf 872488965) (lf 878300893853155356) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 6863008549512073887796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100949364644900102929465358) (lf 1004423674323501094) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577650871) (lf 990873288056635412) (lf 16577650871) (lf 16577650871))) (node (node (lf 1206980094371930122) (lf 119859854393428) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8929061901273753084066) (lf 123157785346106) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15034163400) (lf 891820484734795844) (lf 15034163400) (lf 15034163400)) (node (lf 1958111) (lf 990883183661121574) (lf 1958111) (lf 1958111))) (node (node (lf 83418980840616371454885892) (lf 79172890951696) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120705081) (lf 131955757547606) (lf 8120705081) (lf 8120705081)) (node (lf 942183) (lf 666607515668217864) (lf 942183) (lf 942183)) (node (lf 3506473) (lf 1098993770148020280) (lf 3506473) (lf 3506473))) (node (node (lf 990879889489084556) (lf 7084333436405832597532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613893) (lf 122610043158540) (lf 1613893) (lf 1613893)) (node (lf 1639378441600868458) (lf 134149814124556) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3539291) (lf 134155184308316) (lf 3539291) (lf 3539291)))) (node (node (node (lf 882786900221427845) (lf 1008913530592428078) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 10994736881380117200906) (lf 113261777895476) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192777) (lf 1004423674591936554) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315739) (lf 828755793682972708) (lf 16846315739) (lf 16846315739))) (node (node (lf 3154239499) (lf 79170474541072) (lf 3154239499) (lf 3154239499)) (node (lf 101716973740181) (lf 117660629778496) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 134155385487430) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050817) (lf 828755795293700138) (lf 17249050817) (lf 17249050817))) (node (node (lf 14429642899) (lf 864790088797028376) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 9298122896727891165262) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 972868788104249352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 120952453726268) (lf 3506487) (lf 3506487))) (node (node (lf 1319055) (lf 8855274910680699322396) (lf 1319055) (lf 1319055)) (node (lf 118211393167559) (lf 1004411578487455764) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943823) (lf 990910674673303564) (lf 16040943823) (lf 16040943823)) (lf 3342701))) (node (node (node (lf 1140924423) (lf 12886237248) (lf 1140924423) (lf 1140924423)) (node (lf 11142328850567594819598) (lf 8855446060660679245876) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222074355730) (lf 118759201955890) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139105067180253) (lf 14496006180) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10035389081661512728588) (lf 8264952072126085890064) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107957927) (lf 13422461000) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218653) (lf 16375218239) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326221) (lf 972885283597484082) (lf 3326221) (lf 3326221))) (node (node (lf 10537361555) (lf 12482723864) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311925) (lf 16376127583) (lf 68723839311925) (lf 68723839311925)) (node (lf 16040911047) (lf 74772159889416) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 1062957271447371844) (lf 3260741) (lf 3260741))) (node (node (lf 4362346525) (lf 10469965852) (lf 4362346525) (lf 4362346525)) (node (lf 44535120437257) (lf 122607894986788) (lf 44535120437257) (lf 44535120437257)) (node (lf 17248952557) (lf 6789167512429386874900) (lf 17248952557) (lf 17248952557)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 105564055535640) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 864786791604420654) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 860288695038050342) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554908754100) (lf 1062930883168141332) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 9597722763) (lf 15033983072) (lf 9597722763) (lf 9597722763)) (node (lf 63225878470707) (lf 1008906380142968886) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415303) (lf 107764957872188) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105595) (lf 134155183292452) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 113259361976336) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 123159127523406) (lf 35737953558553) (lf 35737953558553)) (node (lf 106390194929471084095471648) (lf 134155183317084) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3408159) (lf 1098986073566511160) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663780156267462668) (lf 981897974504865816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953526433) (lf 105012755988492) (lf 12953526433) (lf 12953526433)) (node (lf 15906726059) (lf 1099008060578168840) (lf 15906726059) (lf 15906726059)) (node (lf 3342675) (lf 134154915758154) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1409392645) (lf 900827138327379996) (lf 1409392645) (lf 1409392645)) (node (lf 2617548809) (lf 819754096281436212) (lf 2617548809) (lf 2617548809)) (node (lf 131405532684431) (lf 134155385225254) (lf 131405532684431) (lf 131405532684431)) (node (lf 1693423836756623416) (lf 1098993767732101140) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 9731940491) (lf 1135024766928781398) (lf 9731940491) (lf 9731940491)) (node (lf 1482805) (lf 1135009369000935482) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357895706) (lf 118760409915460) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067577) (lf 972885282792177702) (lf 8658067577) (lf 8658067577))) (node (node (lf 85771907383428) (lf 9298167898639304491024) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565532897460) (lf 131956025983066) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925349) (lf 7748299118475156291592) (lf 1925349) (lf 1925349)) (node (lf 3309867) (lf 1098999267706241080) (lf 3309867) (lf 3309867))) (node (node (lf 270359) (lf 7379508363183486566428) (lf 270359) (lf 270359)) (node (lf 97926681115941660810297348) (lf 134153237528588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980484331) (lf 1098976175008923660) (lf 16980484331) (lf 16980484331)) (lf 3408225))) (node (node (node (lf 4765048839) (lf 878307492667850806) (lf 4765048839) (lf 4765048839)) (node (lf 12550758539) (lf 123157382692916) (lf 12550758539) (lf 12550758539)) (node (lf 12396716473473078771784) (lf 860288695843356722) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16846119099) (lf 134152364376100) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956871) (lf 6641530507245635469328) (lf 9731956871) (lf 9731956871)) (node (lf 101167217918100) (lf 12885884992) (lf 101167217918100) (lf 101167217918100)) (node (lf 53332555816989) (lf 118760812568650) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162371) (lf 972888581595545642) (lf 3162371) (lf 3162371))) (node (node (lf 963870385950048390) (lf 1008905279020367896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 855786745484361882) (lf 9298167932724164952142) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6778560549) (lf 7231925392399170682888) (lf 6778560549) (lf 6778560549)) (node (lf 3277117) (lf 134154512121916) (lf 3277117) (lf 3277117))) (node (node (lf 1269903) (lf 8265006121918684200988) (lf 1269903) (lf 1269903)) (node (lf 118210990497927) (lf 118757188689940) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040714415) (lf 81367887282196) (lf 16040714415) (lf 16040714415)) (lf 3457393))) (node (node (node (lf 40133852274697) (lf 963875884313002048) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419407) (lf 837769594302578742) (lf 11745419407) (lf 11745419407)) (node (lf 1089988771729391762) (lf 1062954527366152242) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 139104664527069) (lf 107757508788260) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 9731956873) (lf 819734305072136208) (lf 9731956873) (lf 9731956873)) (node (lf 135802102669479) (lf 131954818023496) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232520860) (lf 122610043732050) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522833) (lf 134152364621874) (lf 3522833) (lf 3522833))) (node (node (lf 12550627475) (lf 981890277923356696) (lf 12550627475) (lf 12550627475)) (node (lf 11658900736126696718364) (lf 801715506838388744) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15503777959) (lf 882780299124572168) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 990910678431400004) (lf 3211591) (lf 3211591))) (node (node (lf 6509830169) (lf 1008892084881096732) (lf 6509830169) (lf 6509830169)) (node (lf 110514274869385) (lf 108864469516324) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990771) (lf 801722101559345172) (lf 1990771) (lf 1990771)) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 548888) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 11677630510) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 909832139229970470) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 1098986071150592020) (lf 2023543) (lf 2023543))) (node (node (lf 11476787339) (lf 1597560) (lf 11476787339) (lf 11476787339)) (node (lf 92487031319406406267060242) (lf 864793388674187322) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8191327264458147414166) (lf 122609640030268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105535) (lf 828753594928267302) (lf 2105535) (lf 2105535))) (node (node (lf 1220629) (lf 123154966773776) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 14362001492) (lf 66524279136281) (lf 66524279136281)) (node (lf 1153045214564942040) (lf 134156258107500) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178789) (lf 972888582535069752) (lf 3178789) (lf 3178789))) (node (node (lf 121506572230797) (lf 119852807913496) (lf 121506572230797) (lf 121506572230797)) (node (lf 565315) (lf 860288693293219852) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 7231790286609372577804) (lf 16846250155) (lf 16846250155)) (node (lf 3408215) (lf 120960775323728) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630683653) (lf 107212853379100) (lf 4630683653) (lf 4630683653)) (node (lf 162731479318536) (lf 8855274923874838855732) (lf 162731479318536) (lf 162731479318536)) (node (lf 1071978770998018190) (lf 882810541734133802) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2056315) (lf 1098999265290321940) (lf 2056315) (lf 2056315))) (node (node (lf 10537279629) (lf 1080987066810892384) (lf 10537279629) (lf 10537279629)) (node (lf 33538661834773) (lf 9298239979323086733370) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139083) (lf 134153573490756) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034801) (lf 134151559315494) (lf 8658034801) (lf 8658034801))) (node (node (lf 98966516703364) (lf 900805692213133336) (lf 98966516703364) (lf 98966516703364)) (node (lf 12886417590) (lf 15033368672) (lf 12886417590) (lf 12886417590)) (node (lf 1925351) (lf 828737101985251336) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 118760409694268) (lf 3162419) (lf 3162419))) (node (node (lf 221199) (lf 6863008536317934354460) (lf 221199) (lf 221199)) (node (lf 1026930679425286276) (lf 860278798225293332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1957999) (lf 76971183144972) (lf 1957999) (lf 1957999)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 981884785264377910) (lf 13355786375) (lf 13355786375)) (node (lf 1941675) (lf 963869282075836468) (lf 1941675) (lf 1941675)) (node (lf 1728595) (lf 882810542271004722) (lf 1728595) (lf 1728595)) (node (lf 68727732019261) (lf 909828284765110308) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11745222791) (lf 85771570872336) (lf 11745222791) (lf 11745222791)) (node (lf 134152768102548) (lf 105561170018368) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725987057749) (lf 134155385520202) (lf 68725987057749) (lf 68725987057749)) (node (lf 3285391) (lf 1062968270724628522) (lf 3285391) (lf 3285391))) (node (node (lf 10330428900450345598996) (lf 864791188308672536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227823600260169882) (lf 981902374564741206) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 7305739390291907379208) (lf 16443613413) (lf 16443613413)) (node (lf 3440961) (lf 972886384317087812) (lf 3440961) (lf 3440961))) (node (node (lf 1564823) (lf 900805693018800156) (lf 1564823) (lf 1564823)) (node (lf 7896134315035445444742) (lf 134153237594132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657395039200723052) (lf 990873288056274964) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 13423108168) (lf 110510650499207) (lf 110510650499207)) (node (lf 8781505959233624260750) (lf 8043645207327418089526) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 105015708975160) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153060609606910172) (lf 134153706717220) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 720655664502898824) (lf 7896044212248988041232) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968320663) (lf 8265069196502723313736) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 134154512121919) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 882806686598266936) (lf 3326229) (lf 3326229))) (node (node (lf 14698373275) (lf 13422362648) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 882780300131205128) (lf 516151) (lf 516151)) (node (lf 16108011748) (lf 1098986070345285640) (lf 16108011748) (lf 16108011748)) (node (lf 3195211) (lf 1099008064604700740) (lf 3195211) (lf 3195211))) (node (node (lf 10805813393) (lf 9298167905236374257692) (lf 10805813393) (lf 10805813393)) (node (lf 14564270277) (lf 115461539381284) (lf 14564270277) (lf 14564270277)) (node (lf 16443662547) (lf 7231952420594004721684) (lf 16443662547) (lf 16443662547)) (lf 3441023))))) (node (node (node (node (node (lf 90119) (lf 10939924496) (lf 90119) (lf 90119)) (node (lf 15101075617) (lf 810743596075876398) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 122610311200804) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 8707691946493453205524) (lf 16846315699) (lf 16846315699))) (node (node (lf 109960357789828) (lf 1335380) (lf 109960357789828) (lf 109960357789828)) (node (lf 1581201) (lf 12214501430) (lf 1581201) (lf 1581201)) (node (lf 47834326425623) (lf 105015709139000) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056863) (lf 129749620490276) (lf 1056863) (lf 1056863))) (node (node (lf 5570453523) (lf 9298023783451228373008) (lf 5570453523) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 109959216529480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 122610312216668) (lf 1827035) (lf 1827035)) (node (lf 3490073) (lf 990893079265771576) (lf 3490073) (lf 3490073))) (node (node (lf 33537050976269) (lf 14362001432) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 118756383383560) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 134149546049544) (lf 1925227) (lf 1925227)) (node (lf 3211601) (lf 1062968272603676742) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 131952334995480) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 138550143057966) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535523139655) (lf 118760074952742) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880247) (lf 972888580119150612) (lf 16577880247) (lf 16577880247))) (node (node (lf 7453250302387237781643) (lf 1080977171206242382) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213615283) (lf 113262180548666) (lf 133603213615283) (lf 133603213615283)) (node (lf 123159866687688) (lf 16376127548) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023663) (lf 1098979475288686630) (lf 2023663) (lf 2023663))) (node (node (lf 46732801187861) (lf 8855364976076177129488) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 16912449620) (lf 8120639541) (lf 8120639541)) (node (lf 876645) (lf 1098955284019249160) (lf 876645) (lf 876645)) (node (lf 3375401) (lf 1062950674377605176) (lf 3375401) (lf 3375401))) (node (node (lf 720662262378037388) (lf 131949449314328) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630403) (lf 945860934504169484) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 882782497342259212) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391835) (lf 134154915823698) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 11678277678) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 864790092555223092) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62128917192783) (lf 118760074985514) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980599019) (lf 118758396182564) (lf 16980599019) (lf 16980599019))) (node (node (lf 1140973575) (lf 864770297587499024) (lf 1140973575) (lf 1140973575)) (node (lf 33538661720085) (lf 9298059838636526469184) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191345281055680184474) (lf 122610043633734) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657838145) (lf 1099008062591434790) (lf 8657838145) (lf 8657838145))) (node (node (lf 5838675991) (lf 11677319192) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 963883575726997582) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 134149545689096) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 118760812396604) (lf 3391797) (lf 3391797))) (node (node (lf 86441664369572614215221262) (lf 7379535384781250838556) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217785703672605851654) (lf 860288693830090772) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194343) (lf 118756651696140) (lf 16175194343) (lf 16175194343)) (lf 3178861))) (node (node (node (lf 13356032135) (lf 1008913531397734458) (lf 13356032135) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 8855401024664405458996) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102157552558725185994768402) (lf 945860937054306354) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 114852675792889672121417788) (lf 134152767078436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 44531361882121) (lf 95667175669776) (lf 44531361882121) (lf 44531361882121)) (node (lf 93696104730989123407855654) (lf 1080969471739166784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139103322218715) (lf 120952655151184) (lf 139103322218715) (lf 139103322218715)) (node (lf 3195149) (lf 118759201669170) (lf 3195149) (lf 3195149))) (node (node (lf 3959660571) (lf 1080963973643681816) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860085) (lf 9298240000213807661152) (lf 68723570860085) (lf 68723570860085)) (node (lf 2023655) (lf 1098979473275420680) (lf 2023655) (lf 2023655)) (node (lf 3178821) (lf 945863679390908484) (lf 3178821) (lf 3178821))) (node (node (lf 1318945) (lf 119857237147676) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 105015306240036) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194349) (lf 972868788909555732) (lf 16175194349) (lf 16175194349)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 1080953530431176720) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 102266258800686) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 16376389668) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104664461493) (lf 909808493555843092) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2885787659) (lf 14631067738) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 12214796342) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 122610043519032) (lf 119311441748167) (lf 119311441748167)) (node (lf 974943) (lf 120960775323684) (lf 974943) (lf 974943))) (node (node (lf 14161191059) (lf 8043681215233716191248) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813337) (lf 13825114190) (lf 31339772813337) (lf 31339772813337)) (node (lf 12987084341976450695248) (lf 16376332383) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3490077) (lf 972885284000137272) (lf 3490077) (lf 3490077))) (node (node (lf 85837127537679366701088780) (lf 983064) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 96718788228421268288241696) (lf 134149546172424) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040960235) (lf 1062968268442927112) (lf 16040960235) (lf 16040960235)) (node (lf 3195219) (lf 134153975234634) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1409359877) (lf 819744752848519196) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 7084369478396991160372) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532717255) (lf 1062954526560845862) (lf 131405532717255) (lf 131405532717255)) (node (lf 1112522164304265398) (lf 1062930883168305172) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1206980094170578948) (lf 123158389325908) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8929043885775664726162) (lf 131953878499386) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794139) (lf 107758515519556) (lf 1794139) (lf 1794139)) (node (lf 1958079) (lf 1062940778772791334) (lf 1958079) (lf 1958079))) (node (node (lf 99516339626131) (lf 1134986279256752144) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023577) (lf 14362280022) (lf 66524816023577) (lf 66524816023577)) (node (lf 942187) (lf 7231790284410349322248) (lf 942187) (lf 942187)) (node (lf 3162411) (lf 990910677626093624) (lf 3162411) (lf 3162411))) (node (node (lf 990878240020267148) (lf 95667980976156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910847266882) (lf 990896930777956364) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1639378441399517284) (lf 6789149493632830849036) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3277149) (lf 134156258050156) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1105927) (lf 12080930868) (lf 1105927) (lf 1105927)) (node (lf 12550791339) (lf 12080283700) (lf 12550791339) (lf 12550791339)) (node (lf 53331750363153) (lf 1062954526829281322) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315707) (lf 118758664650788) (lf 16846315707) (lf 16846315707))) (node (node (lf 3154239495) (lf 1008885487810838544) (lf 3154239495) (lf 3154239495)) (node (lf 134702591025331) (lf 119859653066816) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810525) (lf 111057050402890) (lf 1810525) (lf 1810525)) (node (lf 17248952545) (lf 972878685990748202) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282159239) (lf 900818886352863256) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 981897976518230094) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 8707610875103090622472) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 129749620490300) (lf 3522871) (lf 3522871))) (node (node (lf 1564833) (lf 837755300651417628) (lf 1564833) (lf 1564833)) (node (lf 127007486189767) (lf 1004413777510744084) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943791) (lf 1062968268711362572) (lf 16040943791) (lf 16040943791)) (lf 3285391))) (node (node (node (lf 1140924421) (lf 12885450816) (lf 1140924421) (lf 1140924421)) (node (lf 11745452199) (lf 9298167918430513791028) (lf 11745452199) (lf 11745452199)) (node (lf 133605361377491) (lf 122610043469874) (lf 133605361377491) (lf 133605361377491)) (node (lf 141304224719085) (lf 120952453562404) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10035389081661512728584) (lf 8855247882485865283600) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 101717107957911) (lf 117661166649416) (lf 101717107957911) (lf 101717107957911)) (node (lf 138553499295962) (lf 16375341136) (lf 138553499295962) (lf 138553499295962)) (node (lf 3375377) (lf 1098986073163857970) (lf 3375377) (lf 3375377))) (node (node (lf 10537361547) (lf 1135009369000722456) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 666607518017028104) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 118756383096840) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 134153572581444) (lf 3293509) (lf 3293509))) (node (node (lf 6509830173) (lf 138548935098396) (lf 6509830173) (lf 6509830173)) (node (lf 1477224663142154248) (lf 12818284580) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1974509) (lf 765693304540315668) (lf 1974509) (lf 1974509)) (lf 3219847)))) (node (node (node (node (lf 1138823) (lf 107215269134360) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 9298023799943902789678) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 105014501015590) (lf 120410416439435) (lf 120410416439435)) (node (lf 134706416615604) (lf 134150351192084) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10403029131) (lf 16107462768) (lf 10403029131) (lf 10403029131)) (node (lf 92484965266054652776169490) (lf 1080963974181027894) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441649815) (lf 107758515421244) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105591) (lf 134156257165348) (lf 2105591) (lf 2105591))) (node (node (lf 14161240211) (lf 9664364560) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 131955220676686) (lf 66524816023607) (lf 66524816023607)) (node (lf 12987084341976450596896) (lf 134155385667676) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440927) (lf 972886383511781432) (lf 3440927) (lf 3440927))) (node (node (lf 85837127663781805736230924) (lf 1008919572671741976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17248559289) (lf 860278797688422412) (lf 17248559289) (lf 17248559289)) (node (lf 16040943819) (lf 666609713080860684) (lf 16040943819) (lf 16040943819)) (node (lf 3391829) (lf 1098999268914200650) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 10940022812) (lf 2483134469) (lf 2483134469)) (node (lf 3825524745) (lf 102266661453876) (lf 3825524745) (lf 3825524745)) (node (lf 1071978770998051014) (lf 1004400584847409194) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 206716307161144) (lf 990910675210174484) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 10537246859) (lf 1008926174237950042) (lf 10537246859) (lf 10537246859)) (node (lf 33538930286643) (lf 8043744288718243676218) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439179) (lf 122610043617348) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067569) (lf 1098986072358551590) (lf 8658067569) (lf 8658067569))) (node (node (lf 98966516703378) (lf 1080943083460100112) (lf 98966516703378) (lf 98966516703378)) (node (lf 105565532897460) (lf 14630715482) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990885) (lf 8117233999950018412552) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 1099008063799394360) (lf 3359023) (lf 3359023))) (node (node (lf 270351) (lf 98966515908636) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 134155385012236) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980517101) (lf 828739302619283468) (lf 16980517101) (lf 16980517101)) (lf 3440993))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (node (lf 15772115115) (lf 131953475846196) (lf 15772115115) (lf 15772115115)) (node (lf 12396644407632502259728) (lf 1004403883919212594) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9298289549712696230074) (lf 101159096746020) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892722831) (lf 6715317483540607893520) (lf 13892722831) (lf 13892722831)) (node (lf 134152768102578) (lf 138551351017536) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725718605909) (lf 122610043666506) (lf 68725718605909) (lf 68725718605909)) (node (lf 3187075) (lf 1098989371161919530) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 1080962874132037656) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078634) (lf 1080977168320561230) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1941733) (lf 1098976174740488200) (lf 1941733) (lf 1941733)) (node (lf 3350935) (lf 120960775323708) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 8855301932278463594524) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 122610043224084) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855513644349823500462) (lf 882786895388770324) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3482023))) (node (node (node (lf 4899086345) (lf 963877535526600768) (lf 4899086345) (lf 4899086345)) (node (lf 16040452263) (lf 9297996782744185028662) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970752647314) (lf 1062972119552196658) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9445872513900345131228) (lf 118760409694244) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9731940489) (lf 7084387473004291375120) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669463) (lf 13422755912) (lf 135802102669463) (lf 135802102669463)) (node (lf 138553297944732) (lf 1004423677276291154) (lf 138553297944732) (lf 138553297944732)) (node (lf 3178773) (lf 1098993769745367090) (lf 3178773) (lf 3178773))) (node (node (lf 14698111123) (lf 1008911876090232856) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 860288693024784392) (lf 1564735) (lf 1564735)) (node (lf 16175128777) (lf 7748515291257270468616) (lf 16175128777) (lf 16175128777)) (node (lf 3227975) (lf 1062968272469459012) (lf 3227975) (lf 3227975))) (node (node (lf 4362346513) (lf 1080949679992766492) (lf 4362346513) (lf 4362346513)) (node (lf 14564270279) (lf 111063492804644) (lf 14564270279) (lf 14564270279)) (node (lf 7718199347) (lf 972875385979420692) (lf 7718199347) (lf 7718199347)) (lf 3539325)))) (node (node (node (node (lf 1204363) (lf 1597464) (lf 1204363) (lf 1204363)) (node (lf 3691372583) (lf 117659421818926) (lf 3691372583) (lf 3691372583)) (node (lf 1053955576127045770) (lf 105014501179430) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8121147479) (lf 7748524305053594992660) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624270987) (lf 16912769148) (lf 13624270987) (lf 13624270987)) (node (lf 102816619602099) (lf 8265006138411358617658) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571222) (lf 14497079356) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 7231952430489609371686) (lf 2056439) (lf 2056439))) (node (node (lf 46730922074131) (lf 131951059927056) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362543157) (lf 14630469716) (lf 4362543157) (lf 4362543157)) (node (lf 1013431976714764448) (lf 5460866824533992112136) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227941) (lf 1098989372101443640) (lf 3227941) (lf 3227941))) (node (node (lf 88521223348365) (lf 981902372551442456) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 105012756185100) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 666609716033650700) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 129756868477008) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 963877533110681628) (lf 4630814725) (lf 4630814725)) (node (lf 162731479302152) (lf 105565196386356) (lf 162731479302152) (lf 162731479302152)) (node (lf 8781650092016033906830) (lf 909832139498405930) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615707) (lf 1099008061383475220) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537246853) (lf 1080987068958376032) (lf 10537246853) (lf 10537246853)) (node (lf 29140480991253) (lf 1135009369001230394) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733373595) (lf 134153572704324) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034785) (lf 1098993768940060710) (lf 8658034785) (lf 8658034785))) (node (node (lf 1237015) (lf 10469212184) (lf 1237015) (lf 1237015)) (node (lf 12886417588) (lf 138553498501216) (lf 12886417588) (lf 12886417588)) (node (lf 1990887) (lf 882780298319003656) (lf 1990887) (lf 1990887)) (node (lf 3227955) (lf 990899676335603772) (lf 3227955) (lf 3227955))) (node (node (lf 778267) (lf 7084369465202851627036) (lf 778267) (lf 778267)) (node (lf 1026930679425286276) (lf 747678908379611156) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584211023) (lf 118756651532300) (lf 7584211023) (lf 7584211023)) (lf 3539297))) (node (node (node (lf 11208351879) (lf 1008913531129298998) (lf 11208351879) (lf 11208351879)) (node (lf 15906201741) (lf 981883680853753908) (lf 15906201741) (lf 15906201741)) (node (lf 50033618231379) (lf 1004411580500721714) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926889492541) (lf 101160438923300) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 13892706439) (lf 702640712344371216) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 8043744292016778559552) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 115455096930384) (lf 53332555767837) (lf 53332555767837)) (node (lf 3293443) (lf 828760193340211250) (lf 3293443) (lf 3293443))) (node (node (lf 10330428896601853558792) (lf 12214255640) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026805) (lf 9298140915524447191126) (lf 35738222026805) (lf 35738222026805)) (node (lf 15906676933) (lf 7453313342881852227592) (lf 15906676933) (lf 15906676933)) (node (lf 3473729) (lf 1098987173883461700) (lf 3473729) (lf 3473729))) (node (node (lf 1826967) (lf 9298059818845317169180) (lf 1826967) (lf 1826967)) (node (lf 8486430125394151096454) (lf 134150351478804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657386792662171728) (lf 134150350995476) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3375481))) (node (node (node (lf 110510650499205) (lf 13423370312) (lf 110510650499205) (lf 110510650499205)) (node (lf 1581231) (lf 864791192066850870) (lf 1581231) (lf 1581231)) (node (lf 46734814781461) (lf 122607895019576) (lf 46734814781461) (lf 46734814781461)) (node (lf 1139548161054703836) (lf 118760812396580) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1204243) (lf 837748703581650960) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 8855365006862502707272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778331) (lf 134154513014866) (lf 778331) (lf 778331)) (node (lf 3375385) (lf 909828284765143096) (lf 3375385) (lf 3375385))) (node (node (lf 8043618171440365453450) (lf 109956800512024) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 891817738707189768) (lf 516143) (lf 516143)) (node (lf 131956832239816) (lf 972886380290555912) (lf 131956832239816) (lf 131956832239816)) (node (lf 3244363) (lf 1098989373040967750) (lf 3244363) (lf 3244363))) (node (node (lf 12953329821) (lf 9298239962830412316700) (lf 12953329821) (lf 12953329821)) (node (lf 119310502109321) (lf 122609640030244) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443662515) (lf 7305739396888977145876) (lf 16443662515) (lf 16443662515)) (lf 3506559))))) (node (node (node (node (node (lf 155659) (lf 13087408144) (lf 155659) (lf 155659)) (node (lf 1008911880453062800) (lf 8264952088618760306734) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979639883) (lf 129755190755364) (lf 58829979639883) (lf 58829979639883)) (node (lf 16309182643) (lf 1098979474080727060) (lf 16309182643) (lf 16309182643))) (node (node (lf 109960827576454) (lf 1597524) (lf 109960827576454) (lf 109960827576454)) (node (lf 1974465) (lf 117659958689846) (lf 1974465) (lf 1974465)) (node (lf 12617996332616565440534) (lf 101161445752888) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1007735) (lf 16375218212) (lf 1007735) (lf 1007735))) (node (node (lf 10134659219) (lf 109960827043856) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 1135017065582329928) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 129756869156972) (lf 1827031) (lf 1827031)) (node (lf 3522841) (lf 1062950674377441336) (lf 3522841) (lf 3522841))) (node (node (lf 51129237020685) (lf 14630469656) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 122610043125768) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 8117513223126915891208) (lf 7315742795) (lf 7315742795)) (node (lf 3244369) (lf 945866977925791818) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7158066364012550996100) (lf 10939727896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 8265123225404600696878) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 61028331806795) (lf 122610043371558) (lf 61028331806795) (lf 61028331806795)) (node (lf 16577781975) (lf 945837291111841812) (lf 16577781975) (lf 16577781975))) (node (node (lf 1155085) (lf 117660831105108) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 12482936890) (lf 133603213598867) (lf 133603213598867)) (node (lf 15034163414) (lf 16375341116) (lf 15034163414) (lf 15034163414)) (node (lf 2023647) (lf 882796790993616934) (lf 2023647) (lf 2023647))) (node (node (lf 83417800140907063963435012) (lf 927820696129224720) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279119897) (lf 119861129461846) (lf 66524279119897) (lf 66524279119897)) (node (lf 942181) (lf 666607514057605128) (lf 942181) (lf 942181)) (node (lf 3424553) (lf 134152767275064) (lf 3424553) (lf 3424553))) (node (node (lf 8117288054694580748428) (lf 6641611578635998052380) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1663171) (lf 1004418175020449804) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 76971182948364) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440987) (lf 1098999269451071570) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221601413) (lf 13087653934) (lf 13221601413) (lf 13221601413)) (node (lf 10994736881380318601250) (lf 109963242962996) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 53331750412305) (lf 118758665084970) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980599003) (lf 1062940778772611108) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154255887) (lf 9663873040) (lf 3154255887) (lf 3154255887)) (node (lf 11363446580124630417428) (lf 113262583201856) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 9224371956933029675162) (lf 1004423676470984774) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050865) (lf 1098976177022189610) (lf 17249050865) (lf 17249050865))) (node (node (lf 5838921751) (lf 1008901980485435416) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 8043744299713359953998) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 6789149491433807593480) (lf 1990851) (lf 1990851)) (node (lf 3359031) (lf 115454224498748) (lf 3359031) (lf 3359031))) (node (node (lf 1319067) (lf 102265050841116) (lf 1319067) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 105013293056020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175194319) (lf 990868890010124300) (lf 16175194319) (lf 16175194319)) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 1135014320964337722) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852390) (lf 8265123228703135580212) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438002440724053245970) (lf 1004418177570586674) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139105067245805) (lf 107756703416356) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10035172900632860393480) (lf 98965710602256) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 9298239982621621616704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890977949) (lf 122610311200848) (lf 123709890977949) (lf 123709890977949)) (node (lf 3244301) (lf 134152364458034) (lf 3244301) (lf 3244301))) (node (node (lf 6107144219) (lf 100063611633688) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 105014501302310) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892551) (lf 882780298319200264) (lf 1892551) (lf 1892551)) (node (lf 3195205) (lf 118760409792580) (lf 3195205) (lf 3195205))) (node (node (lf 2214830105) (lf 123155772080156) (lf 2214830105) (lf 2214830105)) (node (lf 40136939708425) (lf 122607492284452) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194349) (lf 8117315071340380995604) (lf 16175194349) (lf 16175194349)) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 107212852920344) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 837765196256067630) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 860280998456541222) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554908754148) (lf 81369229656084) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5033271307) (lf 14631329882) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 100063611879478) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804250415315) (lf 1062954527768805432) (lf 135804250415315) (lf 135804250415315)) (node (lf 909407) (lf 129756868476964) (lf 909407) (lf 909407))) (node (node (lf 12013723795) (lf 8265042144118633463824) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136309) (lf 117661569302606) (lf 66524279136309) (lf 66524279136309)) (node (lf 12986944728738600452128) (lf 16376389848) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522845) (lf 8117450199120411656248) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280084) (lf 16912449560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 134155384979464) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846266603) (lf 134154915217416) (lf 16846266603) (lf 16846266603)) (node (lf 3227987) (lf 1098993771355979850) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2483101701) (lf 878301993364799516) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 100067638165556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 134153237741606) (lf 113813078204559) (lf 113813078204559)) (node (lf 206716776947830) (lf 134150351355924) (lf 206716776947830) (lf 206716776947830))) (node (node (lf 1206980094371930116) (lf 981902379597906006) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8929061900174174208146) (lf 12483231802) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398278219) (lf 945863686705791044) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445859000902036996286) (lf 134151559151654) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 99516339626117) (lf 8855446040869469945872) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639513) (lf 138552827412566) (lf 8120639513) (lf 8120639513)) (node (lf 106994141370981130044981282) (lf 7453151213295266594824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244331) (lf 1062968271664152632) (lf 3244331) (lf 3244331))) (node (node (lf 990879889489035404) (lf 7600842270470639566876) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953868501719538221060) (lf 1004423672578670604) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1639378441600868452) (lf 1098969577939058700) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3318163))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (node (lf 11745452171) (lf 117659824472116) (lf 11745452171) (lf 11745452171)) (node (lf 62127843385361) (lf 134153237774378) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846250203) (lf 97861903990820) (lf 16846250203) (lf 16846250203))) (node (node (lf 5301985295) (lf 1080943082922508304) (lf 5301985295) (lf 5301985295)) (node (lf 134702322573461) (lf 123158187999296) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555817045) (lf 1004418179181199434) (lf 53332555817045) (lf 53332555817045)) (node (lf 17248952513) (lf 882798990822244394) (lf 17248952513) (lf 17248952513))) (node (node (lf 14429642887) (lf 12080021528) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 8855446074954330406990) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 1098969577670623240) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 16375218236) (lf 3359035) (lf 3359035))) (node (node (lf 1826977) (lf 7379562406379015110684) (lf 1826977) (lf 1826977)) (node (lf 113812943986823) (lf 81370236452884) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911055) (lf 134154915250188) (lf 16040911055) (lf 16040911055)) (lf 3375473))) (node (node (node (lf 1677795333) (lf 13087801408) (lf 1677795333) (lf 1677795333)) (node (lf 11745452175) (lf 7084387493895012302902) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970954113218) (lf 990896933328093234) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141304224719069) (lf 129749620326436) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10035389081661512712200) (lf 100065222246416) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 135802102669491) (lf 119860189937736) (lf 135802102669491) (lf 135802102669491)) (node (lf 123160135155868) (lf 118761350226002) (lf 123160135155868) (lf 123160135155868)) (node (lf 3457297) (lf 1098987172675502130) (lf 3457297) (lf 3457297))) (node (node (lf 12550643867) (lf 12885426200) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810909) (lf 105012487553032) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577781959) (lf 990866690986704904) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 972892981386952772) (lf 3342661) (lf 3342661))) (node (node (lf 2214797329) (lf 7896134290838605381660) (lf 2214797329) (lf 2214797329)) (node (lf 119310502125765) (lf 14965768228) (lf 119310502125765) (lf 119310502125765)) (node (lf 17248952557) (lf 1098971777499217940) (lf 17248952557) (lf 17248952557)) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 286744) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 109962840309806) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 882810541465698342) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135041812513980596) (lf 882786896194338836) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11476770955) (lf 16107724912) (lf 11476770955) (lf 11476770955)) (node (lf 92487031301390908245950482) (lf 7379562422871689527354) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 6375997500) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 765703200144965670) (lf 2105583) (lf 2105583))) (node (node (lf 14161436819) (lf 117657408552976) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 13825409102) (lf 3825655833) (lf 3825655833)) (node (lf 141302345474265) (lf 134156257845356) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490079) (lf 1098987173078155320) (lf 3490079) (lf 3490079))) (node (node (lf 86322065875085) (lf 1080977167783411736) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 860280996711710732) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943787) (lf 6789068428839538032652) (lf 16040943787) (lf 16040943787)) (node (lf 3539285) (lf 118761349333072) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630618117) (lf 13087506460) (lf 4630618117) (lf 4630618117)) (node (lf 3825508361) (lf 837768492375031860) (lf 3825508361) (lf 3825508361)) (node (lf 999912930287337614) (lf 860288695306485802) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1693423836756623416) (lf 1062968269248233492) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 86321394720901) (lf 1008926176385433690) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638579237) (lf 981886981401952314) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139091) (lf 1004423676336767044) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067553) (lf 1098989370893484070) (lf 8658067553) (lf 8658067553))) (node (node (lf 98966046916740) (lf 9298239956233342550032) (lf 98966046916740) (lf 98966046916740)) (node (lf 105565532897460) (lf 138553095848026) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876163) (lf 8707529810309797806088) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 891820483057057852) (lf 3506479) (lf 3506479))) (node (node (lf 778273) (lf 8264952078723155656732) (lf 778273) (lf 778273)) (node (lf 125357748953282) (lf 105013292859412) (lf 125357748953282) (lf 125357748953282)) (node (lf 16980484325) (lf 972878683977482252) (lf 16980484325) (lf 16980484325)) (lf 3473761))) (node (node (node (lf 10134560903) (lf 13087719478) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 12080578612) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716465226540187664) (lf 105015306321970) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2072701) (lf 882806686598234148) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 6862891436130552741904) (lf 11745222795) (lf 11745222795)) (node (lf 1098979476296319124) (lf 7896134310629814681664) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398294557) (lf 1004423676739420234) (lf 51133398294557) (lf 51133398294557)) (node (lf 3219847) (lf 118758664962090) (lf 3219847) (lf 3219847))) (node (node (lf 84626873552489231146975240) (lf 98964099989528) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1126004372998078618) (lf 9298239990318203011150) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2007269) (lf 828737102253850632) (lf 2007269) (lf 2007269)) (node (lf 3375425) (lf 129756868476988) (lf 3375425) (lf 3375425))) (node (node (lf 1826971) (lf 109961632350236) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 1004423673115541524) (lf 118211393151111) (lf 118211393151111)) (node (lf 1974385) (lf 81369229459476) (lf 1974385) (lf 1974385)) (lf 3506545))) (node (node (node (lf 4899151881) (lf 1008911880586788928) (lf 4899151881) (lf 4899151881)) (node (lf 16040452239) (lf 105565330604086) (lf 16040452239) (lf 16040452239)) (node (lf 8929206034056095482002) (lf 134153237839922) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153060609606975724) (lf 134153572483108) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10805715085) (lf 102264245534736) (lf 10805715085) (lf 10805715085)) (node (lf 100617327796375) (lf 138551887888456) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553499295900) (lf 1062964973599031378) (lf 138553499295900) (lf 138553499295900)) (node (lf 3277077) (lf 134154915561522) (lf 3277077) (lf 3277077))) (node (node (lf 12550627467) (lf 1080969471201902616) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 105012487749640) (lf 532543) (lf 532543)) (node (lf 16175112393) (lf 972885280778911752) (lf 16175112393) (lf 16175112393)) (node (lf 3424585) (lf 134154915708996) (lf 3424585) (lf 3424585))) (node (node (lf 6509830161) (lf 8043744272225569259548) (lf 6509830161) (lf 6509830161)) (node (lf 119310502125705) (lf 12818448420) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577896691) (lf 1098976175545794580) (lf 16577896691) (lf 16577896691)) (lf 3359103)))) (node (node (node (node (lf 1335435) (lf 13086916632) (lf 1335435) (lf 1335435)) (node (lf 30239724199943) (lf 123156980039726) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173196812426) (lf 91265841102886) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8121147447) (lf 972886381095862292) (lf 8121147447) (lf 8121147447))) (node (node (lf 11476885643) (lf 16913031292) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 8855301948771138011194) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061472918) (lf 14967046204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056431) (lf 828753596270444582) (lf 2056431) (lf 2056431))) (node (node (lf 29139004497941) (lf 9664659472) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542169) (lf 15033172052) (lf 35737953542169) (lf 35737953542169)) (node (lf 9445746397716005191840) (lf 630578717038575624) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260709) (lf 945857082321141816) (lf 3260709) (lf 3260709))) (node (node (lf 121506840682645) (lf 1008926169741606936) (lf 121506840682645) (lf 121506840682645)) (node (lf 614467) (lf 882810539720867852) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 972858892767887372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490135) (lf 16376332368) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 981874339434151964) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 864790090139303988) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 93464864358442) (lf 53331750412361) (lf 53331750412361)) (node (lf 8389615675) (lf 828753594659684388) (lf 8389615675) (lf 8389615675))) (node (node (lf 702640716170477700) (lf 123158389522528) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 33538930286629) (lf 109964048269376) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003407855819) (lf 108864469598278) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034753) (lf 990910676418134054) (lf 8658034753) (lf 8658034753))) (node (node (lf 1677910035) (lf 927827290380009496) (lf 1677910035) (lf 1677910035)) (node (lf 1531963) (lf 16107110512) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 74772159692808) (lf 1892547) (lf 1892547)) (node (lf 3277107) (lf 134153572483132) (lf 3277107) (lf 3277107))) (node (node (lf 188431) (lf 100066027552796) (lf 188431) (lf 188431)) (node (lf 125357547602052) (lf 860280997248581652) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584210991) (lf 882782498147827724) (lf 7584210991) (lf 7584210991)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 1135014320695902262) (lf 13355835527) (lf 13355835527)) (node (lf 1941645) (lf 1008905279020630068) (lf 1941645) (lf 1941645)) (node (lf 63228026216531) (lf 1004413779524010034) (lf 63228026216531) (lf 63228026216531)) (node (lf 68726792364093) (lf 118759604289572) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 13892968591) (lf 8043483056850111528976) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 8855446067257749012544) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 14497079376) (lf 68725987057693) (lf 68725987057693)) (node (lf 3318163) (lf 972878686527619122) (lf 3318163) (lf 3318163))) (node (node (lf 10330428900450345598984) (lf 100061195714584) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 8855446081551400173658) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443547845) (lf 828737103596027912) (lf 16443547845) (lf 16443547845)) (node (lf 3506497) (lf 909834882237677636) (lf 3506497) (lf 3506497))) (node (node (lf 1564815) (lf 113260167282716) (lf 1564815) (lf 1564815)) (node (lf 8486466154191170060422) (lf 134155385077780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13577380161132323242064) (lf 6789149498030877360148) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3408249))) (node (node (node (lf 79174032212100) (lf 981894680869027912) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433745) (lf 9298023804341949300790) (lf 1433745) (lf 1433745)) (node (lf 51132995510293) (lf 882810542673657912) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153060609204256988) (lf 134153975185444) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 3422724115) (lf 9297996761853464100880) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 963880277192114248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 134154512228434) (lf 778327) (lf 778327)) (node (lf 3408153) (lf 101160438956088) (lf 3408153) (lf 3408153))) (node (node (lf 1286173) (lf 981894675969933336) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 891787499385962504) (lf 1581247) (lf 1581247)) (node (lf 15436906696) (lf 1098987169856929800) (lf 15436906696) (lf 15436906696)) (node (lf 3293515) (lf 118760544010310) (lf 3293515) (lf 3293515))) (node (node (lf 15100813469) (lf 1134992876326813724) (lf 15100813469) (lf 15100813469)) (node (lf 13490495625) (lf 14497079332) (lf 13490495625) (lf 13490495625)) (node (lf 16577880275) (lf 7453313349478921994260) (lf 16577880275) (lf 16577880275)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p29383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8c38050e98ad208b2115c57304551c4e38981c4a1cf155c2bd853d0c211c9e3f187268f3f1eec3cf47498fc61d22872c24d06a5438e0b781a4a1c3416c39250df80ba035c82950dd8aba0efa86dc0650ae60f8286cc2170c92190c15840d781b6035c01343b387360eca86bc53f0036414a86ac4fb0d8a14427e3c1771f8d11ce1d48472a1a7137485d50d183d60d7c867c165031d1e960bc80d103c51e8e35e84ff219611743d187a50ff21fcc3d8879b0a2206cc24450cd8aaa15fa387c7630e1d42ee0fc90baa19705a4320845d0961432632483548a2b13ec28a43bd80860ef2252c5070a061292863c5690afd17162e285c30a9543163da87e18fc61f82861c4fb03da1374288495b865e0c64195895aa18315a42bd50b580b23e9e020807e9ef338ec7bc847d1f4d11ce303847292f342d44bc4f538d8e16d433b4ebd9bd23af423e8eb49e7f38547a9847d1e7d11ce08b8472a17f27ac26e8b3aa17b1b1c81a90a50a9542ee27d86c50a2240fc1c750b9874e16742a550b7934601c4498435787020d5a85ac329062e29f24bcc967062225e2859c10d08e942c6009801b00fd42be0208133215b005c03f50ab8a0e140c25350a980b208b2853c5050a0e11ba852c5710ada1aba14bc211052d428e1d4810d08e542863248356a13f2b4c4f5835f155d40d63639034872f1b2c1cb509d875211ca84dc04101093fae109856904511cd67f58734a133031c135435987020d6284bc3810c920d6284ac16f035529161898a328b9b17442e6854a875f0e6c1d74a33841e023412545238d9a148a4abc589041e023483c824b06273f8c37143098612255c1898a2d065a28ca189c313063629124abc30912ae252418a894aa1271ad43314fe1873e162c7f09091841e0244125508f8a9e0ed23b6c7af0ed91be63d786f8a11b17c42f486ae8df71d5437d4fd18ae63f42845c69f0d420f2c21a5089824a063a21cc50301aa10e2843c37f0da208141cb50858da21482841c6cb0cf542062df837d018e09a283fc6b9071941f627d86c108a2144a33fc0bb016a19fc02e8026a0f70e6c2a783b0a0f3023481250778aa21624107808d043209247f1871aa0e71b4483950758122092239dc7eb0e7541ce28182050a453a7606a80fa9c833a7411b82351c813a7674e82331cad3dee73b85511ef541c67d1906f8a9e3db2836c11708ed0b9e1bd82e6a07b0ddc81e506b80620ec2834c3a500be037c1f0422b8426019413a822aa0cf0bac7e850658132106a831c17102da106a830c5071fae009c0b581e2a0bf11442228912a0bb1d5c82dc7f90e6941660e681df01f51c263f98708a0af187c81d50558c8a190c2a55053842608aa828c09908393f461098fd0a09f0dfc1cb504d8aae15ea825c64709d219ea824c5bf0bc1411e2df821d04d53fbe28480df1fdd411604c841ea08713a433e504189f607e481e8513207f1d7c3dcc7bb0f7140f60fc8390a0770dec10e85bf04d606fc17450398c8205a41a250378702194481ac5c30d5d40ce28283810ca61aba1ddc049077506be3038117055906b60d681c7035d40c62b08053078d40be04f85410a7e14ec12b8173004d40b62ab8f30a057192435750298f8e1c72813c7990ff21bf2812c02b01ca02a2811c6d50ec908661058035043140862c385a8a03f16242d4501d876216b480bc7690f8f1f6c3e3472da02e1cb280dc62b02a20c0280cc20b04311de63bc90178fd61d9280ac015001a020a2f5c5eb0bca1aba809c62b02a21272808c1ed038a144438887f90f61403e095871f0def1f3437b500d8ef21fac371500b808e0eea804c1450c3a401e0af90058c6e400e38287bb0fcd400620080869fff0dec0a1861f05d23ff631b813b8e8e1fe43ee41358c8e131a044c13b001e04d2043c0890016021a7fdc5030a453fd61d38ff48b5f15a41788061045916ae2d785250b553fe67f881309fef161c2d64ff58b3a028c20e4ff387460fec1de4ff18212041c0f14fef8ba610e27dbc5090ba610f21dcc3a3077119fe0cb819d016a078c0838fb68cfb19f4349867e9f6f084c05f8027032e06747db4fcf842e0b3c7e74fed8a1210e27f5c7f90f9d3fa63f587788ee30e8c1df46d58daa1dc27f3c10b026d3f7e1d18fde9fc71fac39647918dae1dea3b9c5891fc51b6e36d87908e7f1b6c39f46d78dae1dca7f2c3a307793f8e3e285ac9fc3103436f87329fbf157c1df477f821604e236fc6df0efd3f7639e872f8fb61cba7edc0ef1fb31edc377c7d50ddd3f5e0a5814f004d3f560a68149004d3f4e3238171098d3f46032822c871f0ddc1c74619813609bc12b46138596042c156430d8c3214d4309430986120c34193830f12b50c361848a7d061a25e2184c32106120c7c4b34f299e1a11e47944fcf821617f41564fcd839207440d54fcb82da05c420f4fc98396074c0d54fbf88f23caa7decfbd1f923efa76ecedd1f960ad415f8e4e9f973b8c15b8e689f9339c415b8ee69f8f1a6c349825306b13ef67de82b5057e394a7e2c88f08ba222a7e1c69b0d2605bc1ab4fc1895e223a7dfcf091f7b399415c8ee09f772bc422889069f73112c2208b129dbb3b7472e82b91dfd3ede03081e29f6b011c1df4fb3808a04e27d8cfb11f6600ac0178d949f673ec469380351a393ec601680330072347a7d7c1f90719) (ReplayFast.packedGroup 6 0x14528cbc24d212d46560b5816d004d464e0a1815ea32305c40d5518f83c60bdc13d518d80ea43928c5c16f212d46268758160a30f1a5434e867aa30b1bac3e551838c8a460612b8260a2ff458483e517d8d92192433d517b8c461aba215c5c1085545e632683570c03180435751778b8209a28bac1fd212945ce3af87b90a2945c601b80aca2df016c040516d8b36095a8b5c65106b145a632384e50cf541ae06385bf20d5459e0b2835f032144d61b69134a2cb088c18191638d4a09ea8b0c7b70fa641228afc6cd0a41199635c838f0cca45763e68758a22f07e488b515ba212177a8acc51522af43ac0af51558e461dba8a9cfd90a2945467ea8302a29f194c265514d817202cc013514b89ee13228a4c621028e122a8a3c451222d45160639140a287011405f5141871e446c075470f8e1e1fd289fc569227b0164829513b8ad2414a89cc55d076d44de0a2815ea26b1ae41c746ff8dfe0562899c171099144c603a80eca25f074c07d44b38c7a12ca896c551225743cc81485aca25301a41e08402a24f416c134512582f6194c26451238242063a2f1c3cb08761a9424f45dd8bc61a0c2ee512183d6447e361838ea23b139c290511b8de21d7a883c4eb220d4466362838ea22f1b141c7903f0a25445637780eca227155c2bf51118fa61782887c647099144363b087d8a217080c29046ff8e121bfa884d0ff0a29441e0ff8520a20b1c143af5103a10a020a258c1670c7a117425851018b7a178287fc7b90fad43f682b80eca1f70a1404350f98b8209aa854c569215143a62b3857ea1cb03b482b85e0a1bf1b6c3b550cba0fa42f67ec80eca13307fc7fd508f8dba1ec2842c05500ae078a83fc5550af53f6e2288fdb20f941d60e287c2a0d703ac2ef90578de61f62820c5c7087540d62aa90c0a03b0f2c24f5011819203b27ffc1170c0e0aba7f0c00b002e04e27d7c213217919fe022867e92f313ec808495b873640723ffc21321d11e8e30e87a28ffb0c6482b47fb8426437a288c6bd0a211fe61bb90408fef0c6c7ff47f3870243923d2c5050f491fc627e90ca8fdb191481a47eb81223f821dfc3a7077d1f8e1be90988fb7256c4bc47d58a0642123ddc37720fd1ebe1cd908e8f530e6c83542958b1641d2108c21105290e461bb839084d30df41344247841e091a125c20f04950926107824888230e7c208451389f6144a1e3c39d078d0ba61bd82e884d70df4135426586fa0992206c39f08190b961bd82e484cf0df41334245841e091214dc21105350a6610882988ec70ddc7d7438d86ee0e321c5c37707150e261bb838887630e6c1d843ad87360eb21dac39b0769119e1d0846687870e741e143c5873a0f121e4c39d0791118e1d0846288d70e84235446587421192259c4fd096510ae280842a8e2b1d8c38a47618ec61d823a6c7630e991ce63b187388e0f1d8c38346f38ec61bca0e2c7bb03891c363dd870c8f071eec3c147558f761ea2378c7bb0de11c163dd87048e471d5439146eb8eaa1baa370c7550dc11d0e3aa874280131ebc00446e98f5e1ba23e9c7d50fa51ca63ea87288f3b1f8c3ce47778fc61dda3e6c7f30fe11e563f987948e8b1fcc3a247bf8ff21efa36ec7f90db91e663fc87988e9f1fe43a747478ff21d1a3d6c7cd0f591d4e3e687528f0f1f6c3c3477d8fb61df2373c7db0dcd1e163f687848a5f1fac29746d38fd61b4a3c5c7eb0f151a463ff86908f871ff434847c18ff61a423dfc7f70d2114be3df852e8e331f0c29747178f8214ba0e2c71703891c5638c81c48e231c540e246dd8e220712004c6dd00111b6636c80088da71b4c00450f780921dc21a4c37906910d0e1bc8342868b0de41a2434786f20d1a258c4fd0961122627f8488890f13fc243448b89fe122a205c39f0815103e1cf840e88130e7c2044469874211a287ac4fb0a21143627d850c8a1f13ec28750dd8746437286ac1f921a943261c090c8877b0e8c1de41358a0a04d2291c5030a450e5e1bf8396a153084c8544fb587463ed285cc215217142861c090a0a1670ea485950678ae6419a83ec1f720f940f6362903ca123162c8485063874e418a832c3a720c941b6303906ca08b0e9c82250f38aa2086281cc379207141461d39050a0630e7481843bb87460eea805c3a320153fce2ac8ff29fa713a47e9427b870a09ea21ec509087943c61d38fb48987141426143b787460eda210c3a70841106e1d3841a88330e9c20c4613842e184a21bc509086d10d628484348877142421d42ff87060bfa181c38306050c161c1830488df0ea4237435b87020d6a1aac38106a90d4e1c08352845b084c1164229842608a2117c213045d186610a86188553085c15442ad842e0ab223bc3a908ed11c61d48470844f084c11343df874a0f7a250c5070941127e283849e893b141c24e42fd87060bf2180c38306010ac610b82b08557085c15542af842e0aba12bc21504ad0f861d283e087bb0e941ee43d9874a0f621edc3a507b510761d3841c883f0e9c20f4475875211d224cc5070931126e283849a8a3f140c28f44cb8a0a132a263c505098d131628284c4899314142644fcb874e3f2a28ec5030a39146e281851a8a43140c29050db874a436a853c3a9214d404e2839012835f085c0d7501b8706406a2d7c2130b5d43be0248fdea1db056c875c7b50e03)) (q (ReplayFast.packedGroup 6 0x18462a18610985b484c5f44c29856a2fb2612c00b002e04da60ec38107060e1460e822698431c843b683b0983b005c158853d0451306e15582a90a7a005c1174c1987020e0c65d922918b5025e04b8256982f02340544c158daa1d943d44c1387020e14608c59d0146095a607c6f902552f861c1837f0fb52eee2c5840c972b003c3b84b718a02033c0e24b678ae601941174b0987060e147f54adb8b224112509c551203240a47fb43fd802a02fa199c3b516121dba004c00917762f8419982b3183a284c1fe8c16942700240668bba8e971c6c390871d1fd21ba43e3840d015211242d443fd8aa600f480c87210eda0ec41f183e507d630648e08b7084cf46740c740cd8ab243da065c4b52089002661783fd24622f8401c800906660acc066871b0e421cec37c81270aae099c1668c1518220d7c1b682990a4e17cc065860e877b016c1ef42679826099c08d8333077a1d2a438c0910b16103a1decc2517c20ef411b8b7087fb48ac133811b0666304c0aa8b71184a0ff43a5cc1708fa30847f982d2819b2f8401c83330566033480c4267985e099c5b88be107060dfc11b833b18250dd61fd858086e70acc80c426797c200e419982b304ce305c2a983730e4240621b9cbe10aa600e43b683b484cf157c1de8c248253157c7da400997c20024066c553182e153491b8c2480132f84133803906660acc80c87210e3e1d4c6178c0f00122e5406583731829032e5f08333056600e480c871d0f8e30540c48c290ce630b460d85ac80131be49188be10072082c19982b316ce0e041ba8383070a0dfc094812b03ce2a6c5098a7910e205940a18adb23fe1d2c0e280cd01960022607c65724662e566128267185e48ec60b855717c20ccc159803920321c843748381070a0fec3078fe50a8600340238257172a48d49138c0ea477155c23e8c21247317ec307523787f60eda91acb95246a099a919cbe106660acc133803920321c8437c9231246604aa91ac185182948ce1c0837f15360d9c60a5231820203fc6108ff3182148be1fd922d8ab20eda915c38306fe0cea7f9c381070625a608b860705611a462c885b88cbb15641fd900a8cb715647da426797760ccc1338c11059e30ba170c0491fe5099e60a8be106660acc5b3838106ea0e0c1c2837f245630b42a88969172a00d4879871b0e3a3f8c3e38c1b0b5a488c2d4865b0cba303c2eb8c2f05160b440718c130d2229bc50582e104cd306e2c48c1b181d25a660a833307020e0c1bf8259181e0d045378c2f05a2304c18b89688b4f1f1c2d3522b84b63054607834107020dfc54c47398e421ba4054469197c20ccc159855121e6306c390871d0dd21f1c05783670b59099e2df82670e721a42914c5fd0555489e04680ac98370e041c285850b0e095c0518c1aa44b195c30b5223868228ce2c48a32a4431b9c38e521f83463eca90ec6730619486e2fd86730c2d486602883c6a42f123485151b1891a0fd48a0c56707bd2bf6086813687fb157c1dec3fd07790cce1c0838306662bf4608433397c20e0c1bf914106660e0c517494b87fe46c2199c38306fe0ccc4a54b098e4640624a5cb0906fe252c60952158bf642ca4a5c311062e252a909c38306fe0cca584cb0918220e0c1bf8be122830adc1998c1296130e041c18afd855617f46174afb86f218fc3df49118d86243e0fa9140921324444848afb0892243a484c451088a2422488c91115fa111c58446018c0a1802908c55f2015483e2df844f0bc148361018522a4170744265442b819e10aa068c0d101a6009a88dd11b0721482631f83448fab08143ea52078c520c12902c1ff0a3d480e1018ffa81d707dc22380ea828f18840a382e8a403051430e84888bb31ed43db87e10fa618dc34585d885470a8c1ab4349851a0d228ffc31b028647f630f82e8a3f706240c58d9ea3f3054425051f783e6057a08ac61d0c65044608a811103c547d64c784df127947ce35e915983e645628d3c1f106d61ae418f838ca3270e040b781e296ab03742e391a696a305bc1ac493580e6464a493c92716c624d42238b54924f249c228844916a1249e4988445124d47c62e980df087547be15991db1f7944660fc9118a3d747ac48f51ed82de42828f5cb3b08a22cfa8f4c5fd0c29422682d87570721160e0b384d7211116062c085310b0545fe35a845109b645fa8f3c4510d8213748bf519782de465a8a9c1f722a603b2847c4fb028a423c28a51e58ab618428f1c1d906094786039815ea3bf1a74312862b2146131a8eec14905f9476e08582a8a3b3054424f474d8e9a1a428ebc3a9074e13128eac16f0351474e1578300a3a313248e7c1d31fd91c4638087108e1f1c3c33151cd806e0ec48e5c0a923931bac3b751c780121cca8dfc1ad1f9206ac8df80faa38b1a8c33d51c383fe457a8e0c05b213546fe020807b232946f60208136a377011c86e51b98ca246de12a8358a2f30e048bc50858082421401351b5808246ce842807e9adf35bc75582331cd946c602183b89d5b1c043ad83909cdf3ab41198e6ea31307b40909189218546be3848190a35b3fc409b51ab82e2139c0d551a98a66150c30a51a7879e10ea8d2c5570c2917763e985dca34704840c651a183de01c4076519f871e06448cec70d0ebd03ae06480eaa33745541d951078d92441a8ccc7990f62) (ReplayFast.packedGroup 6 0x1c6436985850116095a04bc183024e025c5e4803918b60ae412f8cb90aa2406438d8fe30e760554065c0ff00120d042c4895f0421025e01e8553012e0acc16c90190e421c743b687c7048a2f0c06583b508fa11fc6328c6f0bf6155c3a8860e819700f42a982b320321c843b680cb0769091601e85530566406438d873b1fc61cf44dd824504b22efa122c3411402091c122852d000e0a62500c34104be2f642c48a2d0496001c10849bb807a154c15990190e361cec7f1800901fe032c1a08211053214b44afc21d048d032e01e85530566406438e87c704b211fc23e8553188231242fd85570c1e195c3398c4d0b5a16142c380cb18791cf615983378aa60cce01e8332812f0e0404b833717860ae451b83410e790cde1628a4c812f0e0c1bf809718fe0cdc62947518cae19cc63986f78b1216b204bc2b90dee1cf423e847f1376154c01e895f012e406438e87c70ea126ee2c98c4f188231244acc55b2435025e68b8cf7189a17ec4ac80968ea3161c3a8495f92be304c04b91a919b1257e6278c41189230f42fd80cb12b314cc30a47518b5a195c12c830d189d1cf62a9803d177e164c04b8bd90b0a14cc2a190190e3a1f1c2d6922517b51bde15c800907020e0c1c286f68df71d843f446f78682280410e8a2a8307049c5f88b930dee30b45f48183176e0b44604418385662fb45f281cd03aa046c16c818302fe06a45ff86fb0cae2f141a0873d0e87155c307474185321d0c38c473d807603fc2f985fb05322fec3a0847d181d1bee07f86fb180e164c2ad867317c6183c1a085f306e20a6439d87508df703fc37d85850b12257a37dc54f00761bec4ad847d07c625645fd418380762fb439e847d17f62ffc2fd818317c6164c04b8c070b0a14cc2a7860f0cae256c1f18959895212345fb83e517e5060e004838107060e141a0818313520b8e10e89ba83070d04004838107060e141bf8121030625645048a0b141e0b8c539c6bf14df18cc3f48761072125661c0838312b228b610e800893871afc1c8473d81fe0acc39e852d0a4e2de437d8bec8e7b2fb415980ff13862f8c1a0803b05321d0c39e49c38b26025c60385850a9e1bea39ec76f0f5e2de237bcb930dee1cf45f2800905be0c1c1c0838306fe2fb453782d3145a2fec5398a7d08f20d7c60181a3138529be15a800905be0e041c18a2b068209645f14a2d97da2f941c0838305a60b545398a8f0682164c5f1473d97ca30a412f8be500120b7c183838107060dfc53c873d065a0c245378a2d14fe30245478bfb17da11e41b38c03034626f2516cc0717ca195c5f682d506822a3c5f18bfb145a17d408287c50e760a5a39eca7904be2f9400482df1812301c5478bfb0bea041423c829718061cf40d187c715362fb453a8341178b2f8c04b8b8b8a66150c3074a7587020e0c1bf8a6f14ea0db44dd4a9b87020e0c32b8bed145a2f8c1a08958945b153c04b85850b5926c61c0838306fe28ac516835f13612a3e60386a30d36075408685fb08ea2a3c60184c918262f8c33d838107062fb432f834114e92a3e0d18bed07020e0c1bf8a71937e29dc1af8a7094f32f9400482df060e0e041c18bb708fa2fec60485fb17da0b4c5158615068214cc4afc09717c51bde5f2800905be0e0c1bf86f714f20cb454746f780120b7c1c1895e8a531bdc3b583b4824f3fcc093852917e22e4c5fd8b8b056630241678bb7187611f412f8bb717da09645f18c070b121bee01d838106fe0ed43b787690df61f1c09585ad06da0d9c54d4b8b87020e0c15585fd18112de612f8c068a53049c7f9838107062fc460485fd05620aac16780fd17f62edc23e803b0a9e15342938529001208341c083830bfa0ac4155801705662fb45c98c070b262f8c5bc86f50f16119c2348483095a2b6c5fa80910da6013c0298b6f17e6159c1fc83de96f304ac0c491c11805049e1468009024e154c60c41278012490c0938b79178a2ecc5c59252978b2f147f98009186e11f467e8b8b0462322261bd22b186d32c6007801d017d32be1f18086986f00f4004838506fe08c412f828b191e09642eb8c370b120ed480b85a8978b31fc9158bc496f32f845bc4c3b81fa48fa5bccb7917362ecc5c5c38107062e2a5bcc009046603d45bc4b8b8bfa0b341554b7987060dfc5ba8b8b059a0cd2093d243051a00245cf8bc91876049c1198b7898ff08c40044c19983232ec166925496f303d45bc4c3b85663062093c0391fe632bc14683810706406439086f9183232ec2fe82cd056231fc007801d002e049c0bf80be82ab096461d41278202049c0aa8cb116f210040405255846231fa121c221048614ba929c2311735490e1c1838123b60b2c1469242a4a314d429e857ea48700241189242812f0e041c28096a49f00fc07a80808b270e041c28593012d49361c2924b86fe0a2a814d0290b51492638a87a124012e865cb8c131741491e8c28ff68f231e442065059870a0dfc82c828aa48b17ec84e4a138cbe284a921c38319223f3c6294cbf87ce0fac65f400996120022920c54304ad48fe080838107063fcc15885fd19f91cb639683b0a47b14ec2dc523585b648d416a523b8ab6183c2a185b8a46f0cec169523587020e0c919c10b056148c60a281152453400c0ad51ff8ab64706339860e9f6b0e0c1bf87db06762fa2617c4b508dd))) (q (q (ReplayFast.packedGroup 6 0x5840d9815ca52706e40c7529192f62afc1968af492ef0cbc4bb528f80c208b272bce571a760fac72e528d9ffe0c12945cd411d020fac73a528980ca414a802c6fb071924d630f900512694a1e0f88244a50b018c24a83de8593048c16452838d6618ca940c00d002a021293fc61f028641d293ec05900ae0c1293dc6bd03e6145293cd0170f5d49de6a283e71cf54356091815a9723042c1564763a1aa40fc3b140af97221452055c61f0c6d00060578001015549d61fc805b151d49ce1908f08a4e307ec0d2526f8f7e1f74319526d8a6a14c41758a01002e0ac233fc2130cfd1d061d087408e7f17d439f473185761cc2847c1f3211d256e2a7895a994b02346524a79806a29e25cbc6b3172d28ae0158a2a926b07bc49a514583ea45128fcc1ed23f12de61c08b789fef153c7fb514783ee451a258c4d70961144627d8510a08f0df4823526b8d7a1fda934c55324d11d4601e8750a23b07fc88e513583d644d28d5c1ff23550a5610782948ec71b143b14fd38a0a3f4a934c03d07610cce2a9847f0665499e04685890491499625a841ea37f07ec8df509b80b60fdc84d51d98c564762931c5570802431a930c5630aca1aba92fc5fd059a1852516c569145949762ac900aa4b7187c1735259849a2e62491c4e7238524264918908a4af05c42634d7d83fe14725a7c6a50d3e18242e24925924a0fac1f48f5a924b35f41f28d76924724944918443089e2d3a491c925124611044974925889a112c21f8924a4a7017c0f15243a486246c2218b12a487113421f8912a47f48fc226844b123948fe48d844f167137d691f8df50572376291fc2c50576394291bc1fb01a6078a912c601055d486e28480d503c5484e0f8815aa3f3134c87a48c383d607d40f888c2926328a40638930936f0d741af89b6a3d3167405184e9083d47962e5854a8ff31b143fc51c9840a1b4428f51c1814212f420f519f83fa413a8ccc5bd1791459e0f59166a2bb1af408a4c5199b6301c628512f8d7a07cc8cc9200a22313444c750ff859a0ab2853c7990fb9403e01f900e87e704a41f9506d84da0d62815c3e31fc9403e02c8c589fb70bac15680171401169e2d387689a470b2c7f34d178596042c63ec045026d316607a807e98ab315415b82bf18b1315663e82b918a929f623c8a7c99fb42ac65a4cf78a0a14248324cbb83ee3f6a65cc15b220a0e323a0c1050bea1d02652c18b0159328e1ac8c3699430bac1134c998ede1bac60b413182fe04c2649c0a704c132262128c2c98ff47240564c73808242b409b44f182fe13c2637c61f0f7d08462fe82cf042131960fc86c5072240fc86a44618da611842974c5b93d6134c59d4c57888e03248a94c278a0e142461390db1989313608582ae989330ac86d8cc69883111461cc6c11872143a61ec5030a0a135c26e8b30987343fc2ef40cb895e032a61bc5fd02160b3c15747c18c5e1f843e04c2198424062616c0530ac20f121f9c04721ba0fca614c1f30d7a30665c890f4981f0cbc80443f38d421a6428185050cee13b21edc5070a12016c1f983da9813157487b4c078a0a1424601c0a30b3a10825fdc5fd055d13c632b84f097ef11144c54bf58a0e14145d24bf38bfa185a5f1c0cf22ed2f6636185bd03ea11245e1cbc307212f26360845120fa2f1e87f85e0978b1b9c36c4bc3a2221d725dfd15d0cc52ede8558baa9763141c2828470975b17ec8534471821a11c25d2c3a920d92e862828509173f164420c4b9d80b60f6a5cdc6c909d64812537c61d0d7e0cb45374b998ca605ec1ac4b9789f6136c2888b91a18a18ca5bcc6c720552dc60e3912e953715a4500474b811e161c3a54a8f8ace0f7237ac78b0de929fe32384c294fb12bc58e4a79858a0614807901894eb164420e4a378ab20edc02183fb1b1d28c62ce841e945b09b48294a2b81ca02ba50ac08f0151283e27684f7141705c42654a09811e161c2064a0185d608b24dec6490ced26ee17582ac93571a7434a895f8c1a19da4acc62b23f11d4601a802f1a4505de129817706a51cfe08282b90532088480c473180720d0407f824b0e623f8c39f871b0532149c80c4719859e47a237cd0df076916b62c992530011164e168921288d317ec1cdc4b521650b7e01e855307690a4e2a9803d203109161c682438df618ca110c73b0e35087e0f5919e819704142fa8468812f060c093809718ae324c5e38b9d007a154c15e90190e421db40658ca30f5e087c12c8c38843f2f1c652847d193217ec0658ca3007a154c62b82bd20321c743e38589043e16b20aacb710f85032e01e855318ae2f1c15e90190e360e6c2c98c390196055423e847f193232844ac8ca4842319cc8f24155801208341c08383070a28c451b8a050526090a065c38306fe48da04bc183024e07340ea8097173e2e645c881a5007a154c15c80ff20321c6c390871f0e3a1c8c39d86f90ea61f1c10882d902aa0a642f980cb1762156c8ff860f175a195c0c4837081971cec07f82990be63f8c0658ba11fee087e32b874282ab03fc1cd8383070a0dfc1a08b971742087c095847d08fe2e945d685fb23fe2ec47fb8361135605544de421f86822e845cb80ff07360e0c1c2837f03120d9c1af8bad1fee2ec43398a7f142a05561498009041a0e041c28154842300244d882df24262e6a0aac221043e) (ReplayFast.packedGroup 6 0x3a6e74d8d57046639529ccd36507222b7c59f45df8bbe4d92751c29d2191398e4ac84a69c8f0b341824d4d82421e6a6a1cd4d1cc6391c6a14d4d9d46391c1188d4c9d47358c1198ea29c8f08dc11a8e46a72f3b041198e8e862741e41899266a21b443492d511f8bbe447a537c1f114dd4d3e9a78af28bbf44342ef4bbb81222eea100c201072d3a9611b82331d494e5611a8e48a7272c8458f84451619466e1498553007a466a9c6d38d067506ce14481b325dd4556149915524d14e4616d932905a94e3e16d938d85d60b629c5c56d20a54e262b6827520a506ce2db81b29e573c4c23e8f2a9b1334e46bd847d1b114e1e23e8e8aa70b128425353838ef210329c0c17b21414dfe2aa857ca6fb04cc16c537b9ac2397c1198ea0a6db0d7c9b64eb990f6224422588949d3f360c74082331d71390e74f8d499c86352469f4e43846a08dc7214e9f9d3e39741198d5ea6f3172c82289d49a9308c46a453498c0e4d229bbc54f1ef54c6e04887309283250498d53758d3e1a5c33d53738d822f1a9b8c9e90882277a9b7c4d316394db60b2821ea6d704840f3831b260d4da659084dd13d14c8e0f8832d26c94c6e991931aa6bb1afc9ae8390904307e40f88820a6cf07c40f5893aa6cb1b0c1c8534f888a2ba240ac315065a2572408c811065a20522efc6c30bbd45ce8b9903ca653042c09951a383ce468a92dc6c30bb53dfe0e481d901f52ae61d283a30805250699181f103d625024fdc9fb06c20db44e449fb95720d7c4fd4abd85620b624ffc5d113fe182c9a749ff8d3e1a5c33b81b30c1617324e6d329167d2416482836106da2732482c9ff06be2af2355c8d912090d1635686ab0b2e095c7bf809b03c506e692d81b90689469e8d3935d8df618d2891c4e1224523d630e907491b34d7446c836711e94d8e1e584a0a6c3182c16c48d786d20d7446b535f89ce44ca9aec36106da235a9adc6fb02294d661628e2ea6af07c40f388d8a6ab16342dc535382660b4a9a8c1f90a294d3e2c6934d8b6e152a9a5c7cd0cc102be35e861d015d4d2608b8474a68f3db47c083e71b094d169218906a6270a749898356a52f4a5c7fd534388a22b421e4c05307914d0601f8080a67f071c290533d8d3e1a5c33b533b8022007c05f5339879e019a1fec00b07f94cde09681a49023205418a88109b3f376401a8d9e82ef0a740bb53358c160a8416a53338d860e327bfc09f1efd4cc6255902ca65f00f401c8e1895c7274c54e836715c54cb61b089c6a6573bcc15c8e86953f043409949c586c22712521c3cb094d275606a8436937326e45218a9f06c6275256fc6bd0d7e2b7a994c445162d4c9e35f824481a7034c03353258d3e0d5c7bf52878d7e4a1a991c1f903da07cc49c4f7f8b2e095a492c9251b063d9c1f38f7ea643155c976531f81a605340334ae795ce27541b38a9ea63b182c7a94681a5ca1a0298dc97503ce274a98cc01504ad4c5e7c48f671f2e29f47cd527395a22b3c2228ac6956f059c0b28ab694770dac93949b9a62e26e41af8a3aa62f0da41ae89ca812b025404981e2a5e318749785315853a4284989c1d106014b8e0a892e306094c4600e8132a61f0cb498446dd8dba1bf2986c4d302ce25e2974c79f0ebd214e0a2861d064e4ba240ac8150636214a7fecffd24b5160e1b48582a43f042c90f446d88da1822985c1f7088e14523ddc1eb06da1eec37d92828dbb059c36e479b83ce1e6c1c65309824207c41b684e10f761e6e3ad875f0e021c343cd53078286187c914431f863e295a982c46d1fa54bf6356869f0d561a942e28faf042a085c97e530395f61d5a980c30105fe053482952938d6e047c26f9292a5fb4bf418241558286187c0aa52ffa1d643d297ec1d106b52e5e0f98b96a5f7048491452f982de4bde14e8356a5eb084c10b82fea5e7431431a529383ce43d43da87b30e021c243cdd29302b51e5624087950f354bc657d863f06ce1fbc33152ef8ac615ea976c5630af147962e791e4854b0a941ab450f89ba048428790eb02b132e618f8cb8a5d7400c9094cb983e232e2974c123245132e608f836919714b9e0228132829f127424c814f07b94b961d483a509314b8e10b83a90c0e152a970c2a1060102ae18a80aaa1db07cc09090ed21854b7e0918160a5bb048c35d81608d033f5c24f46358c721a0431a52db86c218fc33152d981c2078a96bc21d1d794af624f92bd09314b5622e8f98832704840c952d389d244ca5e2cbc5015948a69148632a5a31af428a52cf8946148a966c29d20354b2e0a88304832b06546a2474d80b610da0a3c37b0c421d340a352c98d6e136c87a52c788ba1222962c1fb24354b0e26f836d0ec54b0622281f322b54a960a1831b254a02aa95fc4a323b14af60a58474a5770a7485052b9853a428495bc1d106094ad60a1925a8917187424552b38f9a1f7a958c6c10a294abe0a1815aa55b1b04286495f92be1bf2955c4e509914aa630f831b0c6d456e360915a8e231c440ad52a381aa4a8a953c61f0286401a952d00302bd4a8e04a809924364a1421b52a18cbe3cca94fc5570ab235ea1e4c56107914a760bd817308e94a6e0a88302a533005c04052978392127a94ac1c91ff5257e3a382e8836307ac1b687ba832b34e415e8d548327064c0d8819483671a7c34b895e82c318e43f3870502bb)) (q (ReplayFast.packedGroup 6 0x47925c2c04d08760f2c1ea911290ff13f427d801110fe22d45c2920301010ede2af83b6a03b407421d83cb24160edc21d83d707aa0f2c7f68413074e013427c84fb286250bc2a5942d0bee076c24e542f89f60044a17889110f648340408b84a8630e9c2fd84b50a96146c448520b8aae013280ec04d0aae013490585fb0d4a4b942e585cf203a152a905c6a52416509a80ec4fb203a07247fd8890a03b171c35284fb203a50be448889510f6480c2278804a85b192c3578fed0c46104c2a553ed8d2e1a549f6542b8d9a15e28cec1bd036e13fc56589e3130a0db489a919d224505d60ba8026a853140427d8b12970b32cc1f58b84a4171a7c216920b093910be0e9842f0995509e24d849903b21a9421d4e9d83f63a7249ac31b12690e368ce838ca7af4f5c2a55425879a173c21d54238a0213f4588542180822a7aa0fc4fd16614ad621a84370d4a4aa60ec84a0a39f074c265514f8c8e132a261c4c3098a1a7c8e7418f8242063a64ac74b21e51bfe0bd914e831f06f40db81c106ce063c64a86fe82774aa409d92b4992b0fac64a4205840a413a99fc6c909ca4cfc955541d96464fdc4c1464b8c96193c2a5541b8b8e3fb29fbc07727ed1bee34681b70d0a0cb431b86fb26c9506606a843aa7ef0cbc9fb541189fe13ec59453fd8142107a9fbc68d036e07043429006a6231a9421684a0a1bf171c9765031801a4c4268ccf7f0941344e2b286230a95343627d8b1e99ff13f427d8b30999309fc9444cbd8f5a138a229c03708a61de41d84ca7a7ee0ec2208c50109fa02442c5841098631b249014c0b8d92146a3bdc7850ef52f7600b8132971b003403f4b6b89f61e1c57584a3163d1e1e27f8b1a8ecf011465881328bd7128c83944538a0213f468c440980b228b21dec6d50785024e04980991fd90ed628084fd0b0e1022026c04d197a15641de8b8d076a140427d85eb0eea1e1c22985d7218230c41198c0a8bd70ef45c6804d197a0ed428084ff27fa013465e8559076a13fc863857f1862159c8188cc8877b01344a58cbc809b34341da83bd009a0ed428084ff0eca1b541fa840128210ef69348c0a809b01345ee803b076a140427d8d0d077a15341d887670f0a426c22943bd809a2f741da803b09fa13ec1de8d1308fe0ebc3b587ad09c6062465343bd809a2f741da83bd19fe2dac28084fb0bd61d9c3c284530bae13f427c84fb15de2bc425b851727993466047840a8bd701345ee83b5077a33fc01d8b6b20f6346427e84f909fe13ec5778af115da12dc28b848f0bd64f321dec03b08fa0ebc86f940e876b01345ee83e3283232f401d83eb07ca2e346868cc90ace0ef42468cff08fa503c36d876b076a154c605541987c648b2a07c4fd09fe040423253fd87e24ff2026c04d281d505e2ac8770a82b1b3428d5411971a4ff66648c1580a20f0a026c50109fe302c2a9804d171a50449fe8cc900a230541e153fd9a1a302c0268b8d28220fd49fe909b8bae1602026d09b0082302c28084fb24d21d943b386d50f0a1154071807f0a0213fc026805b078633229fec50109f64ff2a09c5f508d5426e1f28d0d21363322a08c3eb281f32f41708d0ca81b17d414b540b88f20cdaa04c6c10a254d169a28af1088e2ba2a03c4e50fa9303e0f78071181d28c60518a30a80b01942b983dca807189c24f54018a7614cc2bf53ff8c0617fc35753fda4d24fdc22953fb83ce07a446353f992f601c448353f78f0e1da29fac5f90bee1aba9f9c1f527cd198631e84d50cc144c60fa8443226143e6096812f01ad323606790f89917323464581e2a6b71b140fc935b0721409e090815b204e12229f8c7090eb20e228b9c6c303f2112c8b95105865244129a6c5b326994fbe1e091f0a7d307d49f453ed879640740ec843aa01b28548068a08a7d707d403893e9a23603b2882c07123ee441481e53e78c3a29ca245c145091547860f791e0a7cb44149b253db8d824f6a9f1c3cb23e14f8635d80c720921cd482353df8d7611449ed87b50f6e1f843e9862f27bb1a2c2f053db83ee114428a53d9865a40f29ebc01f083d4f562df80c723194f4e1f193d1a4ba24929e7c56f0d5d4f369308578a797084c13d5163a2c60c129e4c1f5071d4f1e35d85e0a78b07d49ae53c38bf611ba9e0c5670af124462248910a77f0f641ef805f1fd94ef6195935ca777072c0e980bb24e24cdc09780d0a77301241dc53b78aea15dc82a53b582a24764809928925194ece0fc9172a763005420f53af8ace0fe42be53ab8aaa14ec2bd4ae3874a4eaa151c0a318220a8c01349fd86c227f24fdc9fb15c51e8e26787a2a6ef16849bb535783de4d5a56fc6bb15bd4aae32392aaa63b190c98e52e18c4a4b8295ac31b25694b4e32392d2a53718ac94d52898ae64a22230c3a108c14636227918ca31f0e148c75373a6e64ac29d6ceb3046239d29d5c56b0a954e969d593a515a54eae195832f12dd326664c83b098b7316c59a53a586522632971c7270eb52ab65688aad06be27a27dcd2e3202510fe9d28fb9087e2c52394c09f0696044c0be45d58ac61752381c7290e054ea61e591d8a74f07c44c453a59f722ce29d1c05927154e8634f86a5094207442635371a6e2275a9c3d3871bb94e7e19589a2a73b080c74e539b86be2aaa886c56d04513aa688693649adb3aa46b682331cd5) (ReplayFast.packedGroup 6 0x5d60bc8174885f04d4a1442058cde183a09ac04d026a10bc10284fb1676482c30786cb0d8e2b3c59c86fb131110be09a86c9040a0134905860e848b080c28e420589fa081459a842f009a04d42fe82050d921b4412284fd08ce0c1c80d84bd065a0c544b044bd92e60c6c53d4467826a10bc10286d109fa119c56642458d1a13f40db868509fe2d7456e8b5b097a17dc12244bd89fa13fc1b6836113ee3f0c55a44678d1a237a217c4fb283e081623381350d261a5c02685fb085e131c0e881d308761a5427f84fb1652081424e4467826a1a4c34b804d0bf610bc92b84c703a610ec36686c90da2119c1e5853d0a6a15e2217c42f282204d4026866f0da210bc27384678f0e13fc8ce8b2e885f04d402685fb0a92151c29a853d0d2e1a4c34a842d079610bc7f68415097a12747eb942b009a0edc33784f702fe00a42fd85fd0be613fc18682b3025e31ac6788cb317a603fc23e84670dea04aa25ec517040910b6954843a840b0f2c2554135840a04d468643d58ab616e2102c3d50ade17e4227804d085a04d427e84f9163a081459084e506fe12f22fcc5f9026a2daa2fccffb0392072c2f185f9026a2baa2fccffb039621fc0e6856f026a013427c844f0bf2221c4428b210b8e155ca1645f9826a13f458e456f826a15bc90189148adf04d427e84a30ade266c58093f716b115be251842d099a04d434686890d0a4474272856f13b6242c4be8b05160e0cbc31987df0f9a198c1b68285158115be09a941c885b04d488589150a361f5409a8b6b040b1a340db81c10d0a260c5648b2300e608121eac1350f0d08161969006826b04d4216870f220e17e409a83d5085a0134102869f0ade14843ea81c710e6475c26385fb213a008ca1748738d1a13f40db81c10d0a13fc2fb92fb133915be216870f026a13f427f84e5164d0816387842d07aa04d427e84ff040a0c1c43984e5210e15ba439c135085a146c29081cb08760fd425445f789fa13fc2b7cadd065a2672102d20b0e1e10b409a84fd09fe0814a038b26840b1c3c2168135009a13f427c84ff121a2b7443a887309ca4cfc10284130a4217dc2a581cb0ade10ea486c68d07aa237e34286330fd21d840db83908e1f10b409a84fd09fe1c3c88e8b268e1f04d42fc842d07aa04d427f870f0d1a06dc0e0868509fe261445ac1212452205618390868f1f0cc4843470f95962cbc98789848bf313fc4f144c38bf217ec92b44bd8b8e22d2205c17b0dfe11cc205442d826a5042208c17b0817194c1ab43d78fea0e3e3b0838e87ab04d427f8b2c840b191c27286af039a14820c7c36d082104d627e818f166a063c67f8135039601347fd84a3076e081409a81cb1ff6128c0c780d507aa0f5c20583e5010e2dfa205c08716f50f5e1f583e919550f5634684fd036e0704342897f121a237c0389006840b04d40e58ffb0a42077c02684f90866124c9fa86af0cd21d0a0c7c13503be072c02684f9040a4fd40c7852109ca1d0a0c7c205026a0f541eb843508260e9c31381df09f201349fa818e87af1a7424b842e87ab077c0ec84f90d5e0f5c1d283d5009a13ec44885570c950f5e25084bf08690816352813503b210cc250804d0bf60ea424f85c7040a128c99042058b96173c0c7c04d09f622441eb4135809a06dc34284fb10fe102c09a818f079610dc21d83a7082610544488989167608142fd83d78aae152a102c8910d4a0e9c4ac93a109422a2425e81c91fae0c6c983811b0242279c05e81a4831f0f5c255813587ae04d40c784a3081644743468689037a06dc34282051fda10dc2e3848d09861bfc266870f27ee263c4b5893d13160d9c84992b30c5d08161eb8135031e102c251911d0d1a13e43c7843b092610b44e08205131e24f44b787bb102a0e0c4cf42058d1a1a240de81b703821a1410289ed138e27441968361250d27061bf87d509761aba102c12124520c1c19689c1040a2b524e0c41106ce421c54c441189c21042387caf713ae25ec55084e106ce10463879122826b102c1eb84a30269063e20583d70946063c09ac4e50a42071c09a848d1381063e1eb840b223a063c2518411085a27063c7843a885b124c216903288230f5c205911d09461e3c208899f809a13e445ad3f50e8510461bf909f16d1063e02684a3076e10dc99f848d09861bfc266898d15ea27ac5a1818f155d102e2058fed086e171c1e593210099102e20583d7009a13f427d83a70822128c1e588b5285e10ea46fc307065a0814561487f8b9e0f5421d44118f1e10ec1ea84108f1f01342e393208823444c026440b87ae013434684fd0d0a13ec2fd840b08221e3c27e8b348f1f1a140e081b709fa1a3402685fd0f1e21fc914898690ff0cbc43f478f89fa013457785fd0a8612ac3c7898690ff0c1c80d831912c11e3e08d84fd02421e3c183832d0636406c53d919f13811e3e34684fd036e070434286330fce1c140af91e100d21e3c46f904527391e3e0ff90451f960692208c4a30796267c5b091f1208225645138b5f15220c6c31987dd20b61d1c81d440b9fda10dc2e383cb0a6a4bb21ebc04d0a0213f427f901d170a1a942e983d70be617f42fd9427093a10b40e88cd319e231ac082846b0f1e1df4208840b188e022c99243d78d4a4b942e5804d257a0f2c1eb887f0abe3f940088ae290ff013443f942f8aae)))) (q (q (q (ReplayFast.packedGroup 6 0x334414c85fb096a03f423a425d86e22ffc53c8c69193a1cf46838d0b0ab600f42a983ab0012076c0ef81cd03aa2ea404b825d188a0d0439f823119de322c2fd82d10c2d0dc65ff8a7918d2327415c8d0b007a154c39e8d07075600240ed81df039a075432b867315f22ea404b825d2032311438f83410ea61cfc118837119de322c0bf810d05a23eca57ccd0317fe29e463482b91a1600f42a986a303aa4064a0583330e4233bc5e886e9242a32942648c1318892b7612d8c4494f3342c7f98cef0756049c2a98381186e2f4461d847d14f2327239ec3810706342c56e8c691fe630dc2fe8bff19de2f44155847d0e792b765ff8add1fc61c6c2a7803d1602406256ecbff15ba31142a7803d1602406438e87c715f2029c1d580971a161bdc64e83410cbe1cfc8488d0319de11a46684b0195f2029c1d580971a16076c0ef81cd03aa0adc2c98c8a95f32b746228ba917fe327491182b91fc61c6c8794add95ba00f45ff4add993a0e141c08c1119a2342c2a78add04b22ea45ff8ae5811e161c15c90f322561c6c3908fe90dd2103c05684ad06ce485439f8cee95bb32741c28381182233441d58bd105762b74053809695bb153c5d4808f030a02b4374872120322ffa56bc50722f52b0e30082b0887314d42dc434382ca0d0a0dac27320a503be101809908721a5c35685cf2546480a074c0e9036a03ba55ac6bb0eb61d743f087d3155f4f7431b471586f6050c38a4a91931229ee5fb8980944f07441ab421f8d72059c26c821e9223032448849f78c4a0c0c18282a106790a9632682a493e3192484149ef879627520dcc365037127660da91270f9d2706195903c933f0cc494d499d8b7e1b049ed8451178d266e25b846e90eb154443a49939e56381a4c8c323065e295a4bfd34912b125de165833c90df21bc4358026903b207440c802692e725cc18f898c92e70c84196894e92c3057449fc1f11d59243635c86bf16852426082940c91bf0414110940c916b164420f45ad8b5a2e4a3c2ceed057a386a37dc3e30b010c3e9069107061e1b962aa88730b710c3e37d83f9061d1b4e01b8ca708b112f6195897688ab26941948ae4861f07fc7fd84bd241a1bec88390730da602ec03d83e301c605fc28593a508aa0c3c29b8539205a465419e82b324e20b44372430fa74a1a5ca0c8873083202ec1f180e302fe1dc42bd853d0c1e0c3c19e82b30dcb373c00086e90e4243cc748445582fe3e746e68f8500021b943c28455084a3e44518826090eb00d464a48738a7614cc2bd430f9b6e397c7978f211e1a3c5478d808f0b0e109418747878a7e14dc2bd470f8a8214e42bd46fba41a160237ac21527951b768098fd08da7483403e85808d1b4764944929a8d130e1436685c90d5d17e614f82fc8bef15642b383f10afd174635f814525d604522bcd195034915be5f8800924564952171c00907020e0c171451d8066061405644f986ce2a621edc38107060b2c154420f828a4412080d34d0ced020e4f08b2509be2c7a023c0471809013e107808d0da5011e023804f09f232dc281850919ce020c5c483ff01ea2422041c4f9196e15640238233185615a4080857c808f011c2a88578808f013c27c8cb7008e156481585ed09f232dc0278ce70bae33dc66b80471a22161c2d487c50daa3fa428e8b8907b60ffc07a8cc70106109402c8c2d185514760278ce719ee335c2838509046630ac86d8cc7084a2eec2e844f9809e154c27c8b890a3a15bc2eb87a90ed21f1c2f68d11203e174612c8c4a8adf13e45c48233185615a48268d1489f3013c07a84f919ce14242a9803d009e140c282856f19ae301c56d8c4b1a220ec43b487c7203e175c2e889088adf13e4673850924ea15bc66345d1880234121d0c0151719013e02783a1171115e62f68d108743140c682840109550e7e8e587a8809f013c68a410187f63412027c1010a0e14240278051189104065d786a103ae0e7c66b8c07189602345d68cf5074215e408081050bf22f5a1cfcbaf073e023c2e88cb70af204042fb45f9994631c22bcc03504161b6437385788bef43bc5eb45d1806a154c28e87a90ede1bac2bcc0a901ca339a2b7c42524d21d9436a8fe9185a30ac2b4805920a62eec1368c4a8a3b0f8c283850907ce063c66344f98a12339c1f283eb198e49d45c4430fa70649a2147c3fb218d040608080ff18e22fd467a41b9861e0a3c30f863f03721f7494144c383fe148a0dcc7470e9e06e2217d28901be50121ecd3db207e4d92102c4d50fe1070636e815a837b0e142e886ae826b07ec05d81aa809b1404026813509fa081421784ff168e128c57c8b4d27ee264a0c7c56707b101360c7842f026a01340de9107223a05c426186930992183c2999051235506f60c7842f0faa04d43468501036e070434289df13022c34563856f162d063e21784ff0d0a07040db81bd0a021a243468135040a139c272818f09f2276449f93f713e113e621784e509f214722b7c32d25f513e62178685038206dc280868d026a260458688b5162d063e2518b4b13de2d144c88b49116a063c56b4205840a04d4a114205885e41cc09a86890a0206f40db868508ce081427c451d826a1a2428081bd036e1a1410244f9826a140421789df097b139c6be44678d92139428d4205958e2c644c0818f161905e67fd82050a39) (ReplayFast.packedGroup 6 0xea45ff87c31147187430f88c11115202e1af84cd004a006c010801322421d7c38690d1024220723d1c8bd0f460a2445b889b04161af44058b9311464c2c3de876113811e8e44988bd0416311444d83a50752221c3d1888b12b230ec42b4c45899e221a61dc31518c922f645e837911360e941d48c45110e224c44b8bff111e201c3d184fb099e190483e8c3b1115311e30f8856988b2ebc4418501117a0de444d83a50752221c449889717fe223c3d184cf088a190444592ad187725643d88c6f10ad30ae1d283a70752388c71384251c39213e1d283a7109d301687585109007079c0f788028ef30e9c1d487bf15f618f43bc4bf783ee42f25e3c29d05a522c61d283a90c3a187c45848af89fe13f445746338d7a0e941d4863322ba187c5e3483d874a0ea430e861f107921969a587b2853317d414c484f81aa10f2425c37706fa2da44254787847e09823bcc8b70dfe2192399c0c9018e2fda133c26727911c5e012801b0042004c40e46f9a52a126a36fc63d0d72198a30bc1d70d5d032e01e85530df2032a292cb6910910a66082834105323f74848446187ca10944cb87791411117e15f8292826313fc27e846a810b04c41f18ab90036004c04244079ede11ec70c4295858a38e2105c28710dd04c6098829504160e8c79d92690ed21f1c7ac85470a6e185c1d48f51074e3d141d18f3b0cae3fdc7ab86731eaa29fc7e0439988a24582105c131052a00941d18013074e0e641058f6124d21dbc3918293058a04dc7124399804a0e8c00983a91ede49a43b7872305260b1409b8e30841704c414a884f0416151c012839907460e941d383a9057e0b146028e191bea380c70f855324d20abc15687650eda1bfc4ac82eb0daa223c4458de508be158461684070e2d04c614a86df1c9a1ccc73583a51cf20e9c73e83a31cea009400987871b52023c230851d015a04c46ec44618dc61bac7f4876f0762149404784608f0f1b7c12c8e4c8e670e8c73a803704b236a236fc3a71cfa0a542a380250dbe1ccc848833f055e39441a08e6a8dbf0e9c73e858b01220e9473c86df08c310342128e80852b0a541599155074a39e41d38e7d1d0210942308baf110511868588ab8852b0e8c73a82b315720a5438d8461203200d46e180f5216111861d18e750aa23dd42f68786852b0e8c73a853f052a15447ba8f770bda413214ac3a3074e3d846158e7504160ea47b783a51eb60e6414a90d71d664eb42b08f0d0a5e17d47bb82cd1dd50a567f48fe31856082c13182951da209b412c8eb31b86014c2b08035011e11842074c2b8b0e162c7ba825b1da10bfe14e82ff05fa1a74513472d806e1cb49334ab9957214dc29f857e980b0094009813697ff16fc2de8bf7908e2d7c4414bf18a9e16a480b87a897af0e8c1d48bd39eee38e423e8fa497a31a7433b4bc790be25644594baf874a0e9c4ea4ba9874e0ea48a74b93874a0e9c5a54b8d89ca29fa5c4c6bb019211242de90e4970b0bcc1164b7f9fb241f2458c85d12b222c25bdc88b0e2a23064ac8856917f071c82748bd917a22fc36088c0917b1aec35e88bc96d707f41cb4b6984fa21ba41ec82f12b220f25acc6bb181d29fe1d383a914fd20ce41d8b5910652d8614e82d4969b139c5a6486f804a006c010801310dd2d7e2e983a5074e037c21e4b5d83a207240d44b59901e0f8c00d83a30026200c040807316b22d6c6bc847d1a692d6e23d84791a592d661d183a91a66361c23f8d74969b05c48eb4b4b8b8e10d25a4c3a5074e031c0648b4890b30e941d48143028a2162453c0df1f6d216642c8959114d2d264508fb710912d1e0b5812d03512d16301846e960f13844f34b059e4e3a1c15f8f4e857709746ee82bb1ca52c0635784bf06e12be6338866b0d5d163e14e833c8b1b16342c786ae95cf050c18d91f695cb025496c4add87a218ac7dc4abb857e3d624fec2d1067912ee7f784ba93972b9c4fe89cb06da2aea4fec35f13f929e60d18d7c937b04b416c49b18e3e045c80949a99cea3a2423e8dd8882f036420b49a78d9626f24cbc03707611dde25a84f28ea702d48184417882e3fb21eac67307a91cfe22389968e7b093413d43ed88964ac43da877708960fb2398c1f725a11c7e31592ca8dbb1e1473b46118796506225dc6dd21b50efe2cc84bb083d0dc69ff847485c717ec25a847484bb097415e82c51dcd097670a82b91bed060606485010eb61d7c38086f1038a055c0c080e6849714cc30841db993a09742b781cd03aa092c5e88d0b05c6076c0c2812917510b8e09481a483b7076c17189b100120e1410e89a685c7092c5e882c517fd092e12e856f21de342a0edcd0b03b631a4159825d0ade0e041c181290abe17f45d482b117fe003c86e83bf1a0e0dc466841db97fe3274146825d0ade1c7c62281db05c62f4416c803902522ea4046824b0a4a1cc2171c25d0ade302432d826083b7076c68181cd193a1c7c6228341070207541c28bd10352062417141db839a00240ed81df03aa08c464582d11a151c7e38f803504b22ea238fc38507023044668825b1a0e3274159855120321c843748d0b0aa209742b781291752023c28e8ae517a10dc643a8cde85c70b8c4d4425d9a162ffc53c8c69007a154c39e8d07193a097457c8add04970ae480c871b0e763f8c046834104961cfc848852d19de)) (q (ReplayFast.packedGroup 6 0x273459d453783f21114292c5bd045d143608a90a7091510a60d1809922850ea68838742874f297c22888e8874b1ae45df838a874716241bdc03112b50c866dd8f4b030e383a173c217042a194c1ad422f8d862f0a105c5550b7108165b881a4838307c49f29212810b07dc228906a804b1b149d940218392413a00dc69f0cf1004e10583a9074e021437f822f0e2e07040f9889b0d7a006c009883b107a008460c4013910e021410291ed051a1c5c0e0889b05ce0c8400d8547004a14dc00983a50752185409b82ad1cc62f5a190c085040a192497c885685cf1af430f81431ff902160428862845f021443183a9074e1bfc44d871705ce0cb4117889b0e2e0cb40e088ab09a63192173c3a9074e1bfc44d81c10d7a1c5c5b4820b045e1434455885910924c3406380cf0f5508be44d81c10d7a1c5c00d83a50752430c3da87e121da462409e80691572129c250861b0c6d082e38b832f1135070600d889281030c849f940218042133c26e88408043210c26b88b68037009400d8021002620741d283a90416081436481c10102128c37c41c1874a0ea41058959040a021444d853710c6221c3d388570c92109c27e837b0c3e050c18d883703ce04840b3815b0e221bf43a382e7051a43241ab81d109421a944278883019e09344234081874a0ea41058959040a226c04084eb110e1e9c42b8807100620dc27e837b02860c6c39981210381020643e801b002602041178205010a009429b83a310c6221c403842700e604cc2148b5b024234d2214c025002604cc41944278c921b2427591ed03fe05bc33c8719035108be1058205074a0e9c1d49107256a109a105c205220e082c1178427910620dc443802500360084009881d02660484615422f840a1e9c883883702ce082c4458b8d115e226c012801b0042004c1d283a716be275421b8847100e03041be81e9103a0514924420b8a4a221a102c89f0f4e082c443889b0d66198c28084270a8e14dc30783a5075218f43308205045e33ac3f7842911461efa117c3a51f01082e44d86b30416198c28084270a8e14dc30783a5074e18cc117884b11622174411831b25061f747c68f8108521de2117c633003614fc31f8b6910de08bc84385470a6e183c21382050b0e221c04280250746004c1d283a91eda3e047cc906f1d7611f410685611c5e04dc16582b30e823bca31fc6331136109c2a385370c1e0e1c408833b1e4d18ce1d283a912b218fa105c20b0a161fd2105c89b084e221c31984db04161ed43f088570c3e0c6494146339136109c44383a9074e021443386ff1172133c10587b50fc218cc2a385370c1e0e9418c885f12b24b5445947a7810a0e9c1d488630dfe223a331c3a5074e0ea431f92b5110518fe44384270a8e14dc30783a91f32149631f8fc48a1b0ddc1be8524884f221c31f850d009a151c29b860f11360e941d383a9113e223c359863d0cc611744458959256a215c441871706f6187c18d842724dd198e026889b074a0e9c1d48f8319f610944418b93256a225c44587170f861e7c900463f810a0e9c1d4863e8a1b151c29b860f07460e9c7b18085074e0ea4286863f8dfe218a286c5470a6e183c1d483a71f1e0e947be83e51f261434447887d08ba128c445450d8a8e14dc30783a707523e3c23c84ed074e3e52105c6bd0a1908161d38f8c82ab19247a941398d3a19e2042c89b0fe21acc1d283a9010a04e45a68887111e05544ac888b0c3a08143d387e10c5d055644387f1010a04e444d8b4d111e215c30f84d509fa1acc31f83790e2e0c6c94187dd0fbe1efc3e68bff25b6082c44b413991361fc43598663107a04e44378361101e0cb40f89005250504e601280130266198c1c38b69105220ec2a3853702aa183c00d83a30a7e0ea409c882f045e4b5a09cc663101e151c29b81550c1e20ec09c889b07460ea4198832f132504e63f886631076151c29b81550c1e00941d18013075204e441583651e7d02163f8889b074a0ea44438893010a256462380250036008400983a50752256442b881d06362e5a3fac3a507522564042c4a701091fc60aa889e8f5722845d788088cc70554331863f113d198e0aa8663113e1384443466382aa226c1d283a9113e1acc1b386630fde1fd482d8761226a2da44378847050a0a1c40388970e662ffc82388c102aa226c44f888b0d6613fc9784155913605545c68a7f099a1eac3f8828510de07ac1af832b217622c499347f182aa0ea47e988368f5705541d48fd3106e00840aa80131752074c0b18b8d06f2226c012801b0f56224c40386bd03da430c39987bd0fe2207427d83a50752423c5bd47f1874a0e9c223843711051eae0aa8a7f099a2ea40e98163171a0de444d88ad10122d2435e897910b2207a3d1c6bb126917060f8936482ab223c3d1910702aa1f542e0886e871f1afc1c745c191361afc012801b0042004c4438837103a135c1af838f865a35320aac7a3220e223c44d84cd02aa221c44b88371726220c14088470b82033c10581690c8213f41bc80250036008400983a507521afc0f5835f071e222c4ac885724fe20721c7c6bf0fe20e3c3d54155910e1e8c8838837111e226c4058b690d7613340b4864109fa0de4012801b0042004c1d283a707522ffc42387c30eaa1fc44458959256a207442b888303ce05523e1c6bb074a) (ReplayFast.packedGroup 6 0x92e2a8876f0ed21c8c3e382930dee0acc32b824a905f36347ba83eb1f3920b62a085690ace019c013482b8c8e19da2b5c1ef00e643f49e342a38ad64f3a009c013054520a6009934c904f004c4ff410180260402325c0130c9520960098d1282eb004c0ba4579802615e2411c0132329208600993ba903f004c87c481d80264542409c013276d204600991e4901f004c97e480d80262d3a405c013237d034600980d08b9b004c2e6480980264212403c01322991fee00987fa8b8b004c2e2480580263eba33fc0130cfd200e00990609003004c82a47f580263f523f8c0131fad009e00980268a97004c2a547ef828a1b148ac47eb8e3e0cea30bc1d50c2d1f360fa8390827b1ae409e4537865614da065c479019511862a7846087b307e41ec47a7a4864d123a0c0c922611cce36293508e33180c4cd46898a061a222fcc1490bf1105e2e5841687b7042c1ed404d809a2f3a376c04d19591b660268b828ccb01346724641809a307a31fc04d190d18e60268bf88bbf01345d145a5809a33a22c1c04d199914e60268cdc8a1f013467644b3809a330206bc04d19c1004600982630022035a1c5c1e70a1d0dbe19392de85cb4de4a0c42c986de4a4a0a3c4ff028d09de19792dc84cb16f49604241864e0b2210fc6b30c7108260b59336838b037499c416983d6160a055c6bf0155040e2a785a480d71e9c38c8265043e1c3c36384b30b6a412c1448287042a0984053888d0c8205a427d85d70cae00441be8209100a21ac40080c703ee44643af87570de207143a780e720720d1c036806b0cca040c12086d90b55099613b838b0966099405d821f042a09842d08289050a038c10b90c9002221843a0889506ba16fc2ef82e5109909de1328539043e08542598289050a085c864910710d621841ae884d036609dc2a2c0d51fd914e6009821f0966152429c85450a823f2c9eb813589d204d21c5c4b304ca087c142910707150b96259821f042e084c18382d50ce61f6c7e682fc84cb18fc435826506520cac41342658e32201400887a7207a1d6c3ab87490fc2416c13286c5042e084c42a871f11121ccc31b889884cb031c10e82650fc60d0434582e48d0707d437686ef20b61d743f1868307211e9e3d388908f8701c407347ab850e0cea042c6c101091e9e2599107043d12ce259870e8f431b248b44779809a30fa3acc04d18c112ce14484b28e8321ac14288048e67187444c46d98f8e1b6238cc217042a087c86488608df3013464b438b904221dc0f98812843f0e2c10f8733113a18fc37c871910d51be60088263051621844358805111a1ae49e487590f9a1be444884b32386133496d46f989a242ea1c5c63f10d61c3c44e821f051208541c582612676248c430889106c21be485d438b84be0e2a399c2890e1d1c6644e836110c11be626d88848ccb084c73744b3842a4cec173438b842a0b9e2f68260843f227410b821506a605bc41a863f043e0db4435421f8c7e004410f821d0715087e10b821506a605bc1aa863b0e320b9c428885b105a07ac26c821f0df219921c5c63f067e0b9c10b821506a605bc1098e9702c600443998831107e1ae4188838b0ebe1d5c3aa905b191a1d043f584b28e83135441c473385ce1ccc27084d911511cce1098eab05ce085c10a835302de13d238cc217042608541aa83530d3a4ada38bd16127b51c4610e926a8dff07f48c846f98b42324a37ac21d208e438411d4023846a391200fc71f094d004642282810022007c422802304ef2244440844511290046422827f0032084c008827700fe390a331c0c927d109de1838845003e008c13e8663101a229445d8879104a032436282768cc7007c42280231122220429b886a8c4307e4620448983ea4d921bcc71f095108be195822e86b736b46d082331a410c560ec827a827b0d849e4401f908a09fc422801f050204f44028023110221ec06488950b7a441c44e827d0d6a21ac0fa918c827b2014011888110f6032441a81e9050222542de827d10d61b0c8c6401f900a21141098215003e4cec18a88950b9209ec0e5813c862b20d418a889d108a008c44084490b7a07a410a827d0b7221ac430835f223e16841304315908a008c4408449019209f443591350ebe1bc48d08818803f2014011888103fe007c275889d027a225422486b51032008c44080c904fa21ac13bc32927d504f614192cf10d64e9444c93f31111007e00f91c31129008e06f85d30de9007e40282170046006400f854504260854008841d110214042de80c904ee1c7c44483150dea458c34f813d03a24d7c1ad881d111a21840f7889906f219040b486bb11e90c5610b82130e3e22240118019003e085400881d303b20c1430d869d26be0d6c44c881d111a218435d814503de0de4320816920e909de44085bd0a0207fc40282170426085442a827704f6074c244851f173647243588693113a2264435835b0c3e07d418a839126062182244c8050046006400f80110946222444c881d063607bc9f3827d10d509de42a8881019214042a2801f083a07fc28183850046006400886970d3e09dc902935f110a128c40e888d1112054c0a281ef0c4211740f1848902c61c543d0466180e2057231fc5390a820a1c2bd46339d5e39c41198d7085cf05ec17345b9842e085486445478d3a1a5445f83568a7f))) (q (q (ReplayFast.packedGroup 6 0x1abc1c0825691eb17b42c04691884a4032341c5550d2104660a4811886230c4410e8682919b034407d483f907e49ea460cb9926910fb60f9807707d922fe12e8e70904b209434048bd8826193c8e7843c80430a7401048bb802209ea45cc06100ba078a45bc1d320c63f2c2e5843a916728b413048b1888a23321cfc031073d22be94d8472915b007409b48ab832e078a454ce3b1c6611e470d48a58c9219e242ec85d18c9228e04f81e291430cbc31a489f83fa438a031c41d083616642634047808e018a44ec0472365213e023884e8547011c1514845808e211244cc04715c91636023858c910b011c5804371808e0dc243ec04715f121ee02391ac90ef011c56141bd808e06f2438c0472449216602393cc812b011c04a4833808e4ffa404c04727e9201602391028fdb011c91b46af808e498234cc047211919fe0238b788c03011c300452d808e464a088c047022114ae02388088a3b011c8da4509808e463a283c04722f1141602387ec894b011c402440d808e4292204c0470cfd0f760239036878b011c7f8438d808e1aba0f1c04703c50ade0f5835f071a43420b4c1eb06d24fc40b44297865631920eec047032e3fe2054c04700c60f72003c007000602a20ebd0a10c1d063e29e85ff227a0c12023d0ab180220cc2a98047006e075c8558c210a12063c93a887d10660f946624047976e077443e8833031e142467b9275008e2f345e583e5084a0a5c93487651fd22eec12c8bc0852f07745dc40478d32011c0d1818f007e4b9c00b8c5883bb20cc0eb81dd08fa0cdc44241dd8a12063c93a8899106600ec43e81dd20f61d9436a83c5052e2eb46618ccf1912308c931889c852f0f14419803b1132077483d876519b6340414b82b6878b20cc01d889903ba41ec3b786eb080a33dc1e28c51176a023428e8ca8878b33dc6038833007622640ee907b0ede1bac5d68c43174e023428e8c9a83bb077444f8409175a2e8467c41dd831e07742528d0e852f03fc43e8509031e49d466584251132075c36a873b1fd232241e28c33081a0a5a0eec509031e49d444c887d175a330c21285070eca1b547f483c503ba141463343c58a5a14ac1e24507975a2264419926917f9141607f8509031e49d4661889910fa075c36a873b19120a5c611840d85ba42a2204c89f175a333a0eecfe90daa14240c79275113221f42838505051a2e944388cc3173e21dc2068c8903ba1024611440d90fa141c282887717762164212887a878b103400283c483bb0774621489f8a0a142468d8b9f19b522766878bad19e5226e196935a913320cc43e818f0a0e14241f183e5173a42ac662487da156338a42fcb17123e111c59d483399fa252c0c7473985121e9a297d0f3006a1ce2281d1570a210fce064883283c31584297418fa156063a0e7c56910f1063e34c804703c2073c0c7885f196a140c1f980fa8a07338c5c38c01005e075c282850910fa2eac072850319aa2e8420d8d09011602a491090f28a0703942848913084a140a43ec18f10be32d434c83f3008d217e5c38c010756100c1e085038466309a0c7c5030a12338c3d38ce310fa063c66281e1039e03ec282850920ca217c574487d87c6063c43e8cc4912f100c2b3857a912b09b413048938a6a15ea448c2811fd5223e1958904911b4304182488b90f21604444c5670805221e89d888185024302353c2870b011a8629e861483bb2fd461a41d783ae155c0ee86a724be42ac63641d78d4e0acc6068c7919520b145ef810b237a2e3c6068ca9058a2f7c3538c7903ba0acc35081d70466220461948858a06141c2538c0091030bac7f5906d23b50ade5fa8c7883bb0adc0f081dd039e075c8558c8a8d4f0adc1598881057230345f58557051a07743538339067a0c1414390c0910342ac64f42b7856e42ac44042b7856e155c18386a103ba075c353888525ea0c0418185fd186e15a48db854a856f0acc44382b7021646f46068237171d0ade15b8c78910f30341618bde910b0c1c7e78c5517ce0ad45f742b7856e3032441c56707c1220660082c317a921f65c383e919c521ee5d28cc28afb15a42be48798bda41fa0c7c5070a12063a1cfc0e5073d129620084a490ef141c2828c5f174a333a438c5070a0a31d45d28cf88a8f151c4ee486f894e100a435c2810451217e2128cd490b3317c631842518b91a6642f869910b1219e4b98ad312de0c9c51e4699899a073c0eb86990351217e281850510be219c5984699899a1a8434c85050a1219ec5d88b9f181242ac65a8cf314fa3352433cb3d09aa2c7a431cb33099e2c8242fc85f09b6133c59b4861a222261a26cc85d167a2cc426c89e690bb21744f684d113c9217e59284d11639217626984df166d2166282885910b7216c26e936e90b7279426789e090b3140c4f38503187a2c7a42bc0c922ed215619391a690a313948854547938a273a010c3310a8e4c4c18086930041213e01f91b2909b07c435f92a68c474a248ec414b8c46052c24d484b8aae2fca424c6c10bc11dce4388fe90ee5211e0908d3880c7018c929417b82f6194c97b48459012069a421c823034d210656d841f0b3219ea41fc7bd0ec24f6241ec0dd004d20ee0df815e907320a412a89ab0a9520de05e80b50fe120d69448fef280920ce22881f72195188e24c91d90c460ab2418c2811821) (ReplayFast.packedGroup 6 0x2f06089810f17820aaa524c595083d0c2e18589668cc724545908ac9161a1b0c33149db92fa292408f89da93eb32a493449f386fe01642b8913d274633542ccc6cb184516562ca859891bb27d446e845113e532d66708cb499c7112c5754ce1a0be24742238b14994f10fc6534cdf949629542228a52919f07ec871415d82ba07cc97f431f865a0c7a464c5bf1d5122c646788b11191337621b843523e2072c0ec834492930c644a44cdb918e262c228898899af2954473845114a53356298923c996f00f465b4ad787062b5a669cf4b1b8e06147154cd1853a4e02667cdcb030a38d2666c1b326a9332e54f8958998f06cc43e4cc589d206b225ed2410561115625e84549987268c18b8a929983224c3a14bc3806e2f0a65bc0350072366a65ac91b1626112459c4cb382de310a601cc03182132b65188411182132ae7148dc5030a3d22654d0231859300e2088c02994f4d3c57848938a7a224a652c4791f492a5e1b68a9699472c7c48a845116411fbe9c987ee993f45547484c9d9e7645547354c9b842a045c4b48253004d325e0e681a4992b3dcc8aa8e8c99273d9c8aa8e809917204421d4c8793d2277c22289e698f30a741ab8c758d3a163a638c53f24e62a4456f89608873150c21c4c6f801e42b23f7cac9163e2c6c3f7898298db367c0198da892ef0e84020807f06b225dc93e4c6b839206921cfc3eb073d2136196884c98d307cc86a457980d615e2633c1f127cd31860f38c6098c7154437b482780d6209a2e8c32d0ba122f62e588bc97ab17f487f48a58d962292428c6c910a1212e166884a8c0b18145ea440d843610320c0c1ef0301099e0f482668bb31aec2ec4bf18b122fc2630c145204d18862de862098bf1aec8804add95ba476262ec62b2769202e035880a98b324044788ace973706840cd884e95c3284410e8a7692070cbc48142a7858a381a0b9c173054d2a7658f8b0d088e24521d6ca9d15c2153c1d687690f8e407c8108ed295c33b047c88f851f3a024476d4a9d9da23d847598f5b01223d9a2c5ce4d0b163a022cfc06b0b3d29069d289d2938b271479349999736084c17e492b88f624ac7b8497586560ca44cc481d92ea0ca41978ae086b34bd440e42a780d60a9c1ac4a398226078a4e9cf0d1e2a36dc7978f2108c23c6a4e4c06b01a126de4e489b714820d8c54e49b7936e0da451c49c993a626dc4e44c5593122b3c59e89e726122c7a628d30916790af66fa8e111cd60af47724c4b8cfa20ac2774c49812e2e8a153c255054e0d5a623cc11054a42e2551c35f1545167e2e2859e988b07cc4b74c43813e095a35bc50b0d6d219608883708d6f020c26d84dd13d9144e35b88650a25189e313838c988317248864c3f9172414a61ec5fb05b130ee2bb854a986b02c405b802698671af497990c2985720248d24c278c922e92611c6470719063e9a4818f08e93036096812f004d2fb66958de10466374a5b7c00916ee08cc5f642358012303411a823116dd30866ba89091aa5307e3e4876d0f5230669348d3a981b0024603cb7504662fa2600ce411ab10cde72f83371e192ffe11b82311a952ff610d8229081b00242064bf98e3e4a244ac4bf5802e0dc2311c6230e3d2736829801513992fbe10180fa97d72d9c2c74be783a202943fa4bdf85b22f5e2398bd297ab0d3c08982b08b5b16b404b415382a6078a5e7c2d921c60ac25e6c3c502652cc642d8b31163e135c4f34bcb9012183a5e1c03b1b292f061c081e28b1f0c0c2c78304977f0bc419d4bbb878a4b9a5dcc7f506751e46298853d0c1d162e7228e791cfa02462c58091084a1e446444bb780d6009a5dac3830a962d9c30093008ef7294c6328a3c88af1094504877b08ad25d69cf89749763027c0134baf89de20ac27b4bad8e3e50148ec4bab869a0b525d4c5650c592e9e0338822974b1b1c33b4ba39012180416c4ba18c0a0b525cecb1f0ff22b224e2c9c51c5d2e6e5b38300972f2d9c1824b93892e0e322cfc59f0a952e3e357904c971b15a445c8b008c6f1aec31b49478aa64ddc74a442b928e10ac4ca4b499692358a47cc56728050f761c0838d07ba23e20a9c01502a52e1e419909c9007038440143df808e0f7a5adcb5b14ad2e1645c8226970707ec0d34ad796ce0e32496c2f30719052e0d7814a925711fc45448f98c9a152a313cad70c4e152a478c447158d06e649688e9125623c40dc88f888db192c2364b7b90662de6088909c96d33ccc23f8f1296cf18a4312854a8b3316641c64b5f8c5a0e320a9c01d02a52d6e4aa8a65225e29aa5a7c6010c252d36302865494ff29fc5a68d6907ca359a5a6c3e907d63cda5a4cf1107d63c9259bceff1aae0fac77d4b259aa23b2c1f58ec8963b01ac36388130ced15c62b88b84960308b441187f503c52be60e98ae5839606a256dc1a10336078a1d3c3a714c12b0e9c6833c9573155c2fe90b8854f0a9c2a54a7f9e8235ac1f38f38948b19b440449ff93ee0cea4f2c2eb16cd2776085802693ab03dc07881e28e9b01543a649cf948a305a4e6c64b0841131e0ba84c6938b0b0c74349c18cbe3e8a4d5c57f067a0cec2b28e469337154471e449b8fe2126a371c0351429013e60b804f0dc525e630082ac8e830ae477a44218b321082260c4c10c2d0c461888740926b192c264435186a2095a482c57f2802)) (q (ReplayFast.packedGroup 6 0x264c6a68b87223a32c2624c7531b5202240ce85208b2b029c366828900d60acc04880990b2a10a68a184292385165604b8c490b2902460488dcfa2aa3002426c97b27f22afc57a884d1501221624788849b9b42744c94c5397d20ae46294dcba5423cd25d4c34d1751371e20884ec9b870f946bf4ba1974234ca6d6c5891aa536a60d191429b432404463891f11ce21544904d0d9a1a12ac6874d9ba02e0ec25f3c1d917cd315e35e8c569b2b4a6c2534d0d850e17b468784a725361f6c60fc5f10bd20f8c2eb82351a1a352c5584b6996d2381a4a4c235183e195c6a5462f8fba18ba185c30b1291024672c8e4b1cba38fc0488e5a8b4f153c2d3907a9b0f0a049444d79817a02d41ac4d75812a02fa6b5c25920ca167a6b4c06b10023d4a6abc28120a52a9e4f08ac906be2a9a6a9c551205240626a6c83308dd352e40487429207352c19489029a97231419588d092e325d44b84d3b84aa152a699c2d524660b6a68dc12d0811127e8ec849e9a1f343c14382891a36156486393a526f5346e9d28f0d1ac23c841f593f89a2b431c0114d13850e4e92688c2371d01343e685857705021dc4005913b0045343632b8c1f9a8630042d5854f183d342e14084032512008a5eec01717b934264c588c708922602683c31912b92ea62cd8654926724cc79845958a962ea42ca4d058ace0f7a681c64b06e1340672f91551e1932a665481e299ff10ec06e913a99fb1abc2a5402380464dea67dc559218133e65b3830299ef174c67ac0df04f533ce8b5854a99e30c5c5464ce580e2246a5ffc397038e425a5eec01502fa22e25dfc00b17b92e6e9808fea9113222483f4b89915e25a2587c10f05612b7e9448402957701c40f78b8892c70c644b1449fa51e127a011cbff00452ac66b289ed9d4a39924d4c8b9227525de2df915a8047008c6a0493395763a42192c10f055d0c2e4c88325061524ae21a84370d4a478a2f7d36507222b7c5b1418f82a2063c1fb442b952210aa2f3cb23159224544c18b1b0d7e303a03dc07b080f0e0c19d43ad992a26a48aa840680f701ec050430f95622b541af89ec81f32bc46328abe8143021c03ec2890b0101ee03d80a107f20cf403e80f91296096c12c82b307c615d42bb85f10bd2202485c893281f30a24800407d814201ec19e82cd06760a241d0806b00fa098401f900f00fe2ee493e89f70d2a1a745cd867b0e8501f62ad85b50bce17bc5e5407b814224ac19d833d075a01ec166807d07f203e4187840118623302187c27f04b60acc03e80f301ea007c7ef806b07c6224c2ab8c8b180624ca07cc0f901e60bcc5df830f03c50eb649580f504c224ac19d833d014201ac2ad8ccd075a48ea495c0a107f201ac1d08c6f051647c419e82cd125640044bb825b12960cf415983e31fea24ca4bbc06b074231bc145833d059a24ac19d82610ab624de43c90c125de0c54903492b867600fc8078259177224da1d6c5b319c9028619e80a107f20eb419d900123b10eb605083a100d60fe419d8b0f07fe10042ba857712ee00fc80787f513ee152c1d6892b215d0eb62f885ed0bae0f8c12c82d905de2f5c2ca83ac99971afc8448be292ef028458785ed199644fc2bb840107fe0cec1fc83e319e20f8c19d82b300d625dc1308b670b3a24ca678c5ed056633c44994b9b807e0e845cd80be99e3098416c829d106133be15082d899970a045874c71a70e39da587c33b0566028463783a100d60fe41f1830700d20a2c8f883ff080221cc6658cef007e403c12c87f500222c3c638916299df0a2c8f883a1083a24ce4998c9299d332d46494ccb88020ffc1fc80a1051647c419d830700d2096c58782d918e32f5c3314b5388e60b62587cc6f074201ac02090b505961fd449bc01122c524ce49991551cfa3a3c73c84611b5124ce73a8f611b8621d47ba458d92021124563420b8b1a082a494cf6922aa3a0a3f7c9370fde24cc2248b528fdf111422889288f4b01040cf8199113914be2228b0e8143028419e430f83a20c14136902f227902863f7806b014201f403d80f901e60fe41838ce9004e027c0f187a50676054407a80a301160acc0718c71061e129c2974c7181ea01f403d80f90af2046c0798437051201a4638830f88020c3a3d2c0f901e61fbc03e807b0f4914be7ce8e810a5e37123f7c0f504c2028612d807d00f601ac07c80f301ea02842bc83c5004e208c1fc87ef01492ec68aa8e868fdf16441448555041604d409b8b9f199a50623d2c06b06760cf45d88ce926f90286035807d00f603e407983f906760cf46748027014205441fb8ccb0f4a4d2416c40a180fa01ec03580f301f20cf4674802706760a241fc830700d204cc16c82ed05de11cc0f180a1086e33b466385b70ee222a420082450fdd33b614486e4935f16fc2de89ae99d70494091893c99d30f1408782d8917f0aec45f46638cc62c3448a8449164105d60ba84f499cf0a849b04ce58cda199c56b4bb185da043c5d881e2944f0a74513858e98d707446354c619236287c42b8b128b9710dca0c85cb23811cfe45884510e7d2d961628292897712ec9444b5788ba31824a4c94914ad28e64bf84a6926f24dc5b2844716ad043e0878a3887ef404c1fb8958925700fc0cb819d113922a67bc892b11512526197894899c3165420c4ca989822192611c87d19a9) (q (ReplayFast.packedGroup 6 0xcec49b804b05b24e3c14f82ed0aaa1a0c83f92ef11760a2c5b880d1014a20b249bc33b04b60b2c51f828b0aaa24da51fc18f04be155483f90c11efe481a304c2230b6e16cc3358671147e18241454a5d8d5e41fa304c06b06762b5c5b382750b9a0a8467389f70c121c7c81881d1094e11c493292aa947f01ac0d98a0595ae0cea4fcc951147e20fc52f434f80d616dc4008678864b078c1a78324935f1fd418248cd96222ccc2248918911b3a4c6248e768cc7198c48a80711305088e111818f00d6096c12f888d0aaa430497787d5067a0cec165829f009622ec14582031199223611187d5031e01ac12d825f0aaa0cec86092ef10e62232494c833214522a6974848a899313247d5488d96ce0c140ec8f7f0809222e5518ac490b72d9c44647839cda455479e45ef97be0a2a268ca6309a22972264cca51eed11b626784db14d1101613d828a8447088c202442b92fa01c44854405831e222a1e8c29d0675088e20286e507a2097c7e48fcd035a16cc2db806b04b60cf419d84a7095604b409782cb16ce0c14405828b044608940138823105202942368c5c880b1b9450283d1060e101421584dd10b64da44e8864722e60f64012867913ae236c22284a70d2e18444ef442b87a20cec202830718ca1b942db83d1031e096c12f833d094e12ac15983e30856012c16c938f053e4bbc45d828b0c2249cc494442b894e0f44639833c880b0f444a086e50b6e28140c7825b04be16841838a8519e6343419e84a70bde1d7c3ae87830fa631cc25584a7009622a416c938f091a0a7c51c864725de22ec145861116e213242028d0f135e048421549af93f226bc92d4d0f9bb6379c1198d349a1b0f445674cf387a225045028307217e4d745674c73859633ca262c1710989007e00f833a950b0f4419d4a058956129c1e8833b0dca281412f8a85035a04b409782cb0e3e202c12f8fc90b6601ac12d828b044608944118027105202949828c5da7c61062542c3d10676129c0a8806b0dca16dc2d98b67140a096c255818f04be1684183894121824bbc18282cb053e012c45d828b0c222c7c5908a1b0b7e456c75492728c0b30743024a0587a20cf2313c07112c10f4612d825f07260a141ca8a0505660cc41e8862718e60b6437285b30cf2190c32390b31f562a14598923f03563f2c98b4b459cee35ec1198eb48c4f09f45a2442d9aee3acc1198e7487a3281419882b3072a0a141bf806b04b6097c25384ab07c6317463982d90dca16dc2d986790c4e1a7c32188010c8e0f44859842d09423f345988cb51251189e34e86a50c4d31ce16588c11151317613e8a0506622d1614283ad99460eb2502c28504fa31cc52b839500d6097c19c8d0d140a1b942db85b30cf222945b386430c8e31745a28bd3011231347e690350609281652f8a610d822812686c339072a01ac25384ab0dca16dc33c88010c8e0f4451c8cf3a06a1c7a64fccf3269131ce0c7888b04fa0ce41ca839306fe01ac12f84a7095605443158c73060a1b942db86791002191c1e88a38940b260c52f8a05074e327c5304cf397323ffa64fd16124f531ce94482eb12b222fc0868089026e06ac0b88fc900164e2c432460584522e14302840c989311e4745418f80f6063c8398401152530f65cc84f4983f39246168e7a85333ce47678ee91ebe0a647b241af835e22fa5e0c0371b4d27ce7ac8ef705723a420c7c18f00f512662c893fc855b2f04156420ba3e23f4467b418f831e0f8c87d418f9526082c0c783f7866201ea0c7c07b031e156c4498614831f096c105827d050a31bc0c783f719ae324a1fbc25b04fa0a14637818f18e62f946518cb5275212620c7c4a7031e0fdc0a8862b13e62e649464bdf99ee3f444534a93a1f601ea105c07b041643ea542cc9f1eed2306460896889332f5c45f43ad943624545428b2327c22c82105c07b0416100419c82b31925082e142839306fe01ac105851d1f4e074c02d85551126322c65a420b88020e54142833918de0fe42aa887911264bbc2b2820b050a0eb2105c37f041628a21d6c4990759082e2cc820a875b0acc6518bdf23fe0eb2514d349187a11d2498ca93145224c48234be59e9e4d647434ad9959e4e6c4f34975843600240d0819b11722ed24b8c97515b20cbc4b84bb58342066c44c4b499b3616a215ac2b5057e2f92265c64b09952c1e2c28d528b2b1adc5838b3c8a0f141c69d8594966f25a43299348964b200433b40a9808e078c05480d9004d25262b39112914749e42d5484d89ba319236ecbb11e15179e04d88a28b2b141c6794429821621c20cac00f170d02462f68287274a343c04882871a1a0a242eb8c1f24a212a494d884d1cae2d243a88595056646942148155220e0aac0448f270dba0fac0ca45958aa2406438e87c70b56195c3a18f271aca0fac7894429861a36846dc8f2701ca3592048c287274a096468782871a1a1b3414485d701224944254929b109a2d2472b8b25166e154480f87cb0e4610a415982c518924694703442985263002048c2810bd2343c1438d0d0d9a0a2403583e30aea15dc1fa84a30b2a0e0c5da85430bce02446248c2b1326373423991dc8123096414482b3012202644a4842905b525262f486cd0bae25222cacd0d1a1e128c1fa85770aea0f8c12c85e9014e0a1c36682890bce165462480971856) (ReplayFast.packedGroup 6 0xc8466942c1835205ac0b8847683cb3efc78941cd9cba45547854139a036129a06ec36b1e1102969a4846f08ea1c7c13981108037097c00d8a0101ba07940e681fd0662224c56b401b84be04e405280dd03ca0b5416d81ff0412421c035825b09d20a2c1c282c10b6e109c36484eb003621da160c2db025e335421c8d3316a214b434f928f1175029612f80dd0272079416d80a505a90a867e48fcd174e06aa052c12f03fe0824843806b04b613a414580a5111216447e585d30a1102965f380a522ca009a112c53d0c4a4c0209cc0dd0dca2dac16081e5181204bc15983e300d6096c8c582d5027208943ed8d3312d214f47e982a10bde32d436e42a1973e22d42e982a0827304e437242a1854233d2160c2db03c90a9e10d800908110a8600a822c83cb0794372420b8542082c73882c11bb90a8678482a71cc9079606e81e514020734365837f04be19ac0d641e581ba441c06e8b6b10ce07945b58ae283cb04e40f280dd232e3ef44498c4c83cb037409c838504be06b4338866a835f00dc63f413981ba2dac14540dd8dca06bc0f280dd06fe1b2c09c41e58dca07942ae82a104b603740d785a1069e0e5c0e381c9212e43dc1fd83ee83cb1b9406882a101ba09f40d785a1072e079418a8be514a612144c88f26890b25544bb894287df15ec86088930aca23e4181830b055622fc242431581120a860d782a1069e1b92150c2a10dc904e63358138854303741cb81c904b62ffc2db82a10d3a2e84860830285430374365837f14b9089614f82a10449037637281af1a1e0c5416d886704b60a2c57183ef1e1233dc4e288d701ba2e6424c9096862b0c54044452f849a313228ace5523363bea18ac3150a2908962db88290b9a089412d88ba862b0c543724515851606bc68790af177e1ffc12d8cf7091732d472143ef996a2712105c2c3057e38520d7c6e5035e41cc10586c905160e140e682d505b6042c18a852e841707340d788671e6106be0d78c73210d06be0d7820b062b07342db85b300d62d9c12d933510520a2c2e68225062a0c0a105c089039a128c12d83fb10ce082c45f8c9f13262c8459189831592278458d86bb028a32e2105c8670946319a0d7c1af07de073416d939105aa042c02090d904be1b2482c8a5c835f0fec1f7808909460c240e6825b0516082c3318c67035e264a1f7c8a5210d0d3e1a78a0101a215742458cd7117e14541f787710016003c4dd825b126d1456500834f09160a5466b448b81a20fec452834f0b662804068855d0b420c1c46c8623052a121652b8a530d7a145439887b50bb21e745ad8a6512aa122c242807122b1188e56e91d913ca188a14acf59052a3a4246cc27d039922961a783388a5f436452e434f940223640e686cb069e14f4452833101a215745ca82d8827304e4365837f0a5e32d246cc1cd06fe1b2c33546ab8d56236447f835f11c134d689c80d098cf295c6338a4e839b073419e4c67929e319c51e4c7387f603420e6c1cd0dc919e65a08449163116362c68ad0839b343c364825b01a2157487b877105b2003c0e6801b0cf243649c7828b18e609ea0e6c0d1245e343c3648ffb039a19aa2e7c3cd0b9e10d2052c16d01492e565ca82b09a1f343c1454d1ba6862402687c33d04b62804068837506764e3c67b8c5d996a3e7a500cc0901a119ae3358a5c81bb3fbc94480dc86433174190499588e205c44ca427984f2089a4ddc9bb0a7a2802686c00f253132a6248848f195133ce41e843a85530e041544cbf83963fea63ac6c922152f7614e8c7506a92e065ee905296fb15bc5c083e507d62df25c0c56f197e2e02652c34d08511d063a08e8a98e7072c29045d19202247c2e88916926f24dc19c40e19822337202fc05f01c131760c4818b1b392166333866d10b12b9621d88b715c9207e40f888a8a2b23b42ec88d30a2a23aa2bcc1fd0af114560f68514989311bc5e94c2393ae2bac26b8aee8ff720cc3fd4c1b859610425efc33b17720c125e7c1ab212a310a5c9c0310076349a588ca63177d2b8e52a88e7147a0f645294a97816a02f4013477f8436002468d443785d6306a084c0451f661dfc084835281bb10dc21a80dd2715265685184710a7a24d2445c1d303960692192c2ed05de0c9430b81e28a8f151c4458a97067e0d9c2a348b19162265422489a095af08245e7483d81b220f2562ca3d13a20d8c54c4aa39d4e08cc6b34a859b0a26e61198eba936f48fc7dd8af291af335c4db89b908a2235c480452f80360d3c2cc83cd086a10ec06c88b4831f2cac2978b2880371a5c00d41398d2a04e2068c0d1247603443368667031e097c82c8b8e94eb0a1419e437986f20ce2111d32b1e9d034611180d1067129a613e833c94c7067c0cc81e2915b003445642238706088c0358555275641fc9778b67184528fe75e8d89046631c249bc4a70e3e327c4ac4889973e29d48d590308ff742cc25b8b9312510346068837f0446155483f92ef0aca308a341cbb11ce63ac41198d728c1301ac0fd882101f5034606885808adb0de419d40d181a2063c44440d181a21b92274c821103e0a2a068c0d1044613a4338866b09d616cc2db84a70ada0b6419d806b15ae28e46738ae28adb01ac2db85b30ce219ac165819f033204b4097833b07062b5c0a8871f03c615b43fd40d18c12063c035825b04be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167c2a191a9056a09441698091183a129417c889084a30a1c128833a856b106c15a425180d6026c40986c70aea15dc2cf85c3050e101c1c685b50cf63d4c18391a90a86106c26683e32096441c31584a71ad60acc143828904c208fc12887cd1925167e2da806b0a964c745bc4477850244ea20dc3bb00d6026c4098f53083604a42fb86dc8837441c36382870b6a026c03588131ea60eec140841b16aa44ec2e385770aea0f8c2eb86570122497c20388090a96161400f8477085a00c42d3939688ef36346bb8d41265e169a20dc28907f241040e981cb03be213c44543bb8d8e16d4035809b102619ec7a985770aea412c14390f70346067c0cc82610bd20a0451883bb056a0fe421a43bb87760e0c5fe809105a20cd21ddcc2b187e106a04dd22d07760a24043809a87770a2423b82810b6a15a47f5913b029a0054889867d184e2e944ba9182813711dc14386c700d6024492894010136155c2e283bb0cd2281204dc4770b6a1b1c8258091280249441838289220e0a043d3809b050e01ac33e8c27174a13343518b9d0b3e226454780152301226634e84ab100b4af4624459f817a02d40cd81a11772226400b847509562f4a23bc5c7013616d4363904b08ee222c1308a311fd911de04d922d0d8e029c04b84771ea61abc8894477813611dc91680a7012e06840cd80b5017a171c143806b220e0efc2cf81e3087a20dc682459f8512201491685c700d6037c41e89a9012210d42cf8d048d3724542268b1e8b3f12ac4d8833a88ef171c2da86c7209601ac33e867b035a155c40084770ace2be421e409b8b6a1b1c82582891482026c877869b230e4dd433f8505171a241405e819d032e20142cf4b8d9482026c1dd4a418b6a1b1c8258289220e19f46138ba5267a068c0cf81990d46191448282810f4e0ad44d484ab1d3d24161308a310c323fb204dc1a3245a16d4363904b0cd2155c1308a310bd20a045208fed01362412520c2b50b3f155c2bf90c70d42106e1688090877701ac36385b50cf619f42ab8813218e0ad414383bb012227f45ae84d087770eec90881ac82d7074c0b5882c856b0a2436385b5050e412c15a806b00f64c744a59275010e40041d088130aea15dc20d859f04b2290215ac94b050e16d419e82b496f30ad4592c28706790ad615a86a50d3e1ab434c47cd90be316435f829712361f3463042b5850e441c59286c700d62de440985751ea630ac8d4838305692de614490c716b7021c0484b258aee219c99842b58d8e01ac592854b185615fc18485fd0ade0f8c63d8be9056a4552580c867094e40b2571c98316422c345918abb12292b7e35d850c94fb12440f142a180d60a82522d227230a1bda192c12f00950ab619282ac8bcb14d42988fda8b631b1c2ab86670b6217945228cfc94cf3bf47808f0514fa3bea4f2c9e514cd2b760d18bba90cb12dc4324ad78512021a551c7b7037e4452536c1bf22a518b6368837f10121f542ab8bcb0c2a15d4334838d0f1e18b2242c0c70b7e121237ac3170de9299e25183cb27da32fc21d4a658d8211148848c5e93cb0f2c34b86a509464a5a0adc1f3180a056a079cafd20260ce203ec0f307f201f2079c2890b020f8c387889314ca297c4f2894b01e603d4071828500f6299c6458f2f1e4236dc7868f150a9e118401b89971e361dbc7fa86eb182e3b32533c28500f6297c4f2902c94cb297c4f2894b01ea096c14480e301a23c846db8f0d1e2a3b3472f80370aa60f9464c4a5f850a4e92529c28915220ca493942ff8fb60bfc4334a019e1e455473049e5851210042c049dd996e2f0a4e6c9cd274e2b3a4e6c1f91889272614483d510fa0e0c91a8308938b21f463a49bb9e523cb24d5d2f3259122be45788c0932b2bcc483844915d11f3682e87cc92ff16d4068497985e608a24bbc8b90ae123860fd81ab025a04bc4704947928e47ec66749479c2236f40c38f5489e7428420884f28fe32a8c73343d387a61fc2102c1fb040924e65898be3143d1fc63f880d2892312445bc49378c022ea41c6492d9126469247fd1ed1b8d23864e48a6286a309fc1a846178c921b2433b459b8e3e481c1f043519886098204fc09f0c2e166c1a848d9900e03ea46bc9931d7a08c463848cf9c023c2c23e8f1e916b25fc80d48a5928e3dea444c21300ca009a350c5310d41220e13a892c8d371a6c8e248419a8a0ae46aa4839a2822492414cb3b18be2c4a40fc3dd08511e7689f8ade81cf06fc07347319202319448d47038e06057a0a5d1d902951b76445904085530aa44bc46b78faa0cf2338c8c3127105ce00e817304ad19ae0fa911b01cd054e12b8c430136054a331c6b718a919865298a4d09b62962311c7531b5117664418402835f06bc4cb41bd8bda006c37288790cce19b42b281bd249629721e6c3cd1915027604e8c8a89ab08dc6c4446da21e2cc2213c42708da29b426a8a668b9b082c6268fbc83bb07540ee45b9a3de082a2ccc06b103d0ad615a8c528b230a24666413582e204d213cc05d04f115ae1bf85988abb02ec4674509842e27721ccc6c1073113ae1098b8c89d3084c58044d18aae26aa009c2150025126610989cc83bb071c0ee4485889e15aa23bc099108110e62dc8838820301ac080442789a2297a204c9950a6a428a1f7c20b17223ef21a7c3cf19e50c861978660862b) (ReplayFast.packedGroup 6 0x103e0538786880b101499689d0880b0db427c40ada1e61c84374871b1fd200d42c3808f081e44b405684ad09e106560ca877087c3217c1958c5887ab16048638090877701f41fc916e8087010c6aa807d20023bda0e7c07d07f2021a021c0431d3208cc7294043839e0a042c083bb0ad2073c140827f06ce3be40218d551ca615441f187a919f63bb21ddc569039e0a0413f83671df2010c6aa8ee71ca600bc1368ec70b12154413187650ede1da47f187230f8e091c80c836518c50d9e0de937e8087073c13f80431df20d160de80868087073c13f805904da3b1c13180431dc201fc729803f008236cc6fb82c320ed010e02c8a9307c601ec72982851f4e01fc45f804322aa3bb20e7c345039e36cc89d801705b21dfc9734345839e36cc89d8017068a33ec2c08eed07c60d9c1538fe086cf0d9c7294345850e0cf44338ee0839f44fc6aa81cf0ad20d1443c8ef8868b0acc72990f31de61c843b686e91ca6154489f8d55005e4a24777913b002e002c10983e920f2265c3a58ec71dda3bc467d83591805073e72981cf068a08dc77041cf839e3be4131826d1d8e0c4c7794345839e029c13092891dde44ec00b800b14ea073c77c8213068a0a2c2eb83591de6300c07283e908ae3bc21a2d13b00ba15a44bc85af1ca631dc1c983951352027c2f483450b0233ec77683e30a5a3f841b3c8bf22a90d662f48cf286a301f48004303811a1cbc37387c7146602b41b386f685f316242c38ed4858322e43ff427b8aae101c3a14251811e3fdc8c29170840b35e47e6830283ab2dac9d241a5a0e206ba0b5c20b0ef5029619e8b00813732d41e58cdc804f009c12f806b004e05ac0cb819d013602ec05e80a5249a02d488381a326ea075429585572182461c49682d116d60d640d28cb505f10696035883d03490756096892c82d705ac04d8205004e02ec052924d0aae01ac439858111264bbc2bd90c1080e15942b380bb220e09442e78cb503a90946572905083ab02f403580b50d024b4c0ea82c1262d075605d81d482d7026c01380bb017a02949268557016a01ac439858125de15ec860840708022d740b581a903ab072c0fe81a584b2101208cc69517a102968218027013621cc822809b04a2224c013867d0336068405d924d109e06940d19043267a02d405e820500d6441c05286cb04fa19dc4d4869d023210d484583f508de2f4c6518e9e823306840cd80b5017a02ec08c84030ace011c40183e0823302ec1fa84a7106e12845fa8bb4814b224c926828b1fde32d40ea88bb04f60be41a880a5023228e4201435187ea159c4d8906885f30cec7214251813616020eac27309d5069612c8026826b0cf495d833a804f441c09a85310a6a15542ab867d099a009c0cf8199034a0a1403e827f077630fc7bf88e1274a1dec19e83ef25362c020d2c1350aaa09840ea826d013614cc2ab81a5267a19f48218a31004e04dc88382510836122a0eac027026a15542ab867d013649342998261034a4cf48218a310b0204dc0cc819f07c614c41029107051630fc5b589a704ae22b420d82b307ea3fb467441a584de0f5209bd24d0f49009e04d858107c604d42aa855720860984518933d0a660814883888b026e009c2008fed196a2f946494027826a14cc2aa813718d6222c04d85810aae19f4266904304c228c499e8205220e012c013816f03a9009e0258c6b111616041f1826100d606940fe828b04da093c1288067087a009c65a8be5274a1dec0e682d9053e0cea128c58107ea3fb465a8e9e83ab01ac8838823188609b40e28067196a0fd47cf4137a4e215741a841358136075417c8135249a129409b82510f4a19f209bc09b0b02129420081d5008204d417c82610af615941f190c1040a2dac1458fa7049e005c1ac81370fb60acc68044a581360be409a924d04c215ec2b392ef2182075420d8b6b051609bc12784a50917410c1308a3109151296977857b10e601ac4968407025e04b47e6882c89172dac14588a7220e32d49d28f268837026c9268261112616044398205220e09448218a312166106c2018cb507c6129c4ac833905661a0a20dc43d114e0f5630c89a7051504d604d857b0ace15942c0889303aa0814883813500fa42cc44b807d1a32129a1ddc38300122f8419d8c0685f3026c2bd85650b024bbc4498873040a25fc0de8b6b05f20f5443e89c919210be6405858083ab0eec0d684cd03aa31ac4458cc5040a026c03591070af64304977892d0aca159c43e826105f228c40258067087a15e44119271196a0cf44338f26877706b426681d518d6222c6628205013601ac88382d305b24d242c0857b05f215942b384a110dd0be69d7807d0b0215ec44984010aca20146458915161a2c848cc8b1e83ab075464b42d38cde19a4357857a840b48b42ac82f912960b4c5b5809b220e0fc41dd8261040a0a2c13691f10915101e3378669101233f2102c0cd04090b4e04d85811296156417c82d3077706f4604820485a7156417c82d304c10be605e877085a7156404d92ef06ea252c883825b04b24164128867d019a47a4102888b1fda3172128c92d05a206b43378669171d026e035910705121b1c2da82870136204c33d8f53099a106c12881291fbe48bc4a582610502002c11f8a2d00460c1c15ac7cd1d3d09461dd806b0136204c7a985770aea)) (q (ReplayFast.packedGroup 6 0x3c0a11ac43d037a09fc01382850b6a168411a8867011224b410589b514aa28f450181eb119108d62db843d037a1644142807d0b6a15ec44993a52182159422b86670cda08d41c64457887a06f403e825f06b60acc12d8027246a0b5466388af140207944f0818b0a2910f62da858081db03b482b8848883700bc01c8d30880b1aac4fd844d0a8d020e2ca808286d30da436186b916810da656886b515a90cde257877285770cdc69c82bb1c0e08dc6ee42bb866e34e415d8de9046637721b1c28700f50aee15d828108090aee2b4822905d6010c15d8e3d0bda096c1b183691bdd0aee15d856904520bac02182dd2276005c9448e2112f2084c19b8d3917b617a42f886991c5e0fa46ee88bf005e154480c871b0e421cec3b6890920f638cc70d85591a0510165ed827504da37bc1b1833f080a0da4021436386c640d471e436388360aee6ee83371a7200bc2b4822905d64a2471090c10ab2386c2c083630ede1c8c70a82bb0525106e2d083371a72098c1368def0b123774017899b048e3f8c38d9019056643042f288be880b0bac54d926d002e21dc2f890c086d30d0470a4363a2520f8c1fd907b1c350d7e159833c866f01f48008e388613086c00483fd00ba018456d42ff85a212ac0449107061907960f28f3283b7068c33e412787020dfc09380bb01ea01bc5b74127a49a049c0c4c94b030748ac11a412784be06242eb838107060dfc053856f024e060c452922b0b720b5414983090e3a323c3e39021203e33646098c4e83130e0c1bf833b031201f400480a721de076c0c1418985fe164c0c442ff8b2608d20edc38306fe08cc3ed8b74831342bc02dc07d00b6021c0de8261033a065c09bc84f06a2076a02dc25b04b201f41d08137004e098402d917504fa062202dc261004e04dc877804100fa01fc02d83a1216a021c7e4833720820a047fa8b8b04ae0bfc20089d2866f098409b90ef008201f403f805b010e0f8c85a8fcd051647c41268c3705fa1f6c19b91ab196a3b740e64337826e43bc7e6807d216a0984145824d186e0bf43ed804100fe016c8f8921506a226ec19b8edd1afa32d209bc35f00fa04da1afc289010e0e843d28385070206f4013826103132e2c12b412b9b963c2201dc0ff031211fc01d852902550d262ad85b110b10c3e686934109564b9c02b805503fe22aa0a5c14b08e50ab613885d4855318041564265857245520a0cc13190504fe34e8695081a25e2057c69505de0aa2037c165015e0d7c037896e815f25ac037d09f06c602bc037813f0eb501be037830702ca079c1c8413fa13e02bc0b2835f0e021f840a088f7027e0c820a0c405061e01bc84f80af04ca050456c86c902ca0d7c1b183072406128c08a8aa8828305941af836300de0c1c0a08405061e0d2447b828903662ab429b889b154a1844554434980e225840c48c6484cb0594057835f00de427c1838aa106c601dc4b0813f82422a9a057c41b0b0210141878141069206cc037841b155a427c1b1830702ca079c1328ad9015e04fc56540af8a1a02bc1e0941924e50996037841b04ca0c1c0b28405061e1b243d09203154e2b342518acb0c3a2d5a1a4c41b155a01bc84f8363060e0594480807116b22aec5658ac70692279456c9189154d0d2620d858084cb034413281bd227101be202830f00de16d41a48265037a16021a4d09f02ca079c9de406fa13e0d8c0b2806f154e4dac1a48a7086c71aec35f841b15590d260b2909f03ce4ef49d28165080a0c3c0a08aa70242183484f81e708362ab435d92311596430494d406f80de0a241a4835d85121bea037d09f02ca05049d2835d06be1afc037807712c2046c16d435da74a1014187867d099a427c20d8901155a01c45ac836315964a6c10d823b0e561ee483e843d159d0d260a08873274a01f415982db05aa033408592e704c209fc12b80151cca44ec6e7406fa13e2a841a4835d11ee10141878b1d00dd0d76202830f163a2ab433e84cd15320cb4244875f0f722d6455d907d15522a944f28aaa80df09fc556909f15320cb435f816503ce28341c8875b0eae1d243f0905b0ffa04545388aa90d1a128c0374349a13e2a641968aa102ca079c202830f0b4216d45568349119228321a4c27f037905964f5893d13a207c49de4141958a05044e3835d136905061af8369146901be4e68ad9080a0c3c625867d099a427c28887b50fc21b1c55686b1267a2a9c037830718ca18dc08a89d112de1a2c5659189179201dc4808abf027f18445328ac680df1014187867d099a427c28887bd0ec21ecc38487b10e9e1ed43f0870100de4f6449e835f12d501be84f8405061e19f42668aa710da2a644e8896f02ca04848d18321274a30a408a815b23121a1c5658141027e01bc80d804f069110f620d8aad213e2aec56389e50b01106e84f8aa713a204841448901274a18d4801832087db01c40b0436394e2427c4e886bb26d62a9a132c405061e0fb418389d115320d8c51e81b30b6616dc035833b04ca0e0c5b389c487db01f49d28265080a0c3c2da89d112de079c84f8aad0d76168454c816504fe097c508939d0b7e2b1c2ed8501019e1f443e787d90fc2416c38a8115191a29c4565821b25350996202830f0b6a25bc4e88a9906c628f40d9909f155a1aec2d08ad904ca2b1ca0c83c107da143455f86111595) (ReplayFast.packedGroup 6 0x202e93b8e7683d307a418648098d3e0efc7f64805a10e0a2a401c56b11691ff61fa83fb009e100404847fb84fe286a3f6c4a3240507a649686c703d10d2603583488a3f15a45cb871f039212a428f447b88f60aea21ed18726ea10d42b586aa8013002421e448b8012122a2cac0090b290bc600482f08f9b002458747b380124b123d2c00917990c3e004830e869300241a4478780122b720cac00903291dee0048864880f0024203427b801209ea2d8c0090b610b4e00482d285830024160477380122382154c00905511d2e0048bba892300242484749801224da39dc00911051ce60048c3e8e5f002440f41538012054a396c00919511cae0048d748e43002452e471580122e02384c00912511ba60048b108dcf00243fd46e18012298a27cc00909f110a600484288dbb00246a646af8012352a054c00901511ab60048b868d570024524410f8012043a354c00919c11a8e0048bca8d3b00245d143df80120f7a34cc009117113a600484e88d2300244ea40478012011a346c00911390a8e00482a28ce30024422437180120dc2326c00910f9184e004887a8c0300244384095801202522f3c0091065175600488088b73002490d45ad80121fb22b7c0090d5d14be004869882230024088452b801214aa28ec0090a3914160048504878b00241e2438d80120e320f1c00903c512f60de8260841f242c5818ac112fa083c57f444180122dea21bc00914f910ce00486c70c8e1aba1edc009032e30340ce8046873b11fc15d43858012179c12b438180e225ba1bfc739194d0d2e0de8d3484e3187c13890030c6d09c60f392ae842b0024165810b015e08541c1837f05da179c12d8259070a09c41ce889310e631341a6834b171e0e3429581e325de17542a68559084620f4218843300520b2c1c1837f05d616041f18893189a0f6c53a8381168a0ec43b286d51fd2307c1198ec514123ada1edcdab1a4a08cc6d7439d801217a46528698870b0b2c53a85f1072a224c297828a86ff0b2c1bf839506690e0e1c9833c84e30024126827108510e0608580af06fe160417681bd1b260e0463e8260870300244398259069a0d2c69286af071a078c2bd85d5253e10c42198d811b0a11846bf437f8c260f6c2f48892867f07cc0f389e6862707ac4b74311889e1104489429b82fe022410c830d057508660bf8219130633ac4a74219823e048452641df85720862065cee31e8e3ce473480cb1e85039e2f885e90bda01ac1ac8b4b087600fc0e9826109d620c2027c5c723e233fa003c1891c121564003900b031238241fd8e10800f06247048d99000e252c69540079c1e062470480070bee382a003c0e51ba6039c7098007046e37e40348bed21e600d40c48e090ab2013c6f681df0d2238320efc56903be42e2027c051073a03940738e131ba6001c11b8df921e60acc0348bed006a16244ab8313009e0cfc13184371be5077e004856904da3fac608813f05d6193445f86992099001e03480e71c26374c01a81891c1215642a8871b0e421cec3748e0f01ca1d2c83c80071c1a37b45f681df0ad209b485c8feb182217cc16e82eb067e0a6c6f942918a9e1cb20c4ce1103120d44695417380d6152c12b864d02e506260c48dd283d300246154189831238420efc2371bf106260ef818907ea361c2c041df80d2382c1f3823717da37e42b4915505660ce419e82eb050e413445f418984663782073ce0f01ce097c6cc40e781ce38242f6855501a2096c6fc8ded1ba602342a9839f1a5601f40de857d04623782073c5ed129640d45f6407380e61c1437880e723c1060e2e384af1695050649f921280130624004409783d24d5c338404f939e0a4402740099f6a025c00485ad176500261c1837f0676060c346856f0aa6002410d814116ee02445ba845f0e421db42ab856f132e0f8c9e08b7c8283025c2b783810d5a077c1c1838506fe18042f6826118223fb493a87db190a323c0a084611901060e04b856f00120e0435681df07060e141bf922b0b72060c03e86010bda09846088fed22aa2b841f190151a1a12f416a8a4b11ce28bc1888a028d1b08cc0044601870a0dfc03e828a8bb70f8c05041278b1213c204bc0a7024e025a2e5cb091351170e2b48b9a844b084c2e285c9044a31022d9c07d1f4d167e6ea8de306a208cc6964597a7f201d403b88c68b2b02bc2fe884b17aa2fec3378669071a203c5c74593850a2afa2c8c2870ad915e638c8bd288f73eac23d8fa48abb07ac4e145379eee11fc7d5407f80fa01fa1e3c3c70a5b120c617407981ca00ac37086eb00f2001481241e1873a078220dcca7220e4dc2178c2f1170900b620d8dd7005a34fa294c23f1731145682d87470ff908ee18b821d04750f6e1ed8b4e855b165c156434f8a9e40820eec6a912ed006600c834e836b074c0ee40af8d4a02ba02ec05d0369075618381d48a0f0eac4ee44f9910a2e1a278c54f169113ae0358506869f002c1a744af8ace4efa256c1d30b95129655191f2813b107c04e8418891717b452e44898d761ad458541e983ce07a40f588c4887b1b242518b5e846b16dc2da843d037a01f41428027046a03441fd87712376002c13f8b712276096c84b845780de35b211ac06b087a06f413f825b04be009c142807d0b6e16cc11a83fb1efe2dc484b806f0ee2002c89d8cf90fb6))) (q (q (ReplayFast.packedGroup 6 0x9646cb44699ba200f423e8d9704be38142c48dad09e211a4105447d88fa34a42458deb073f3744046c08d0aa60e7a245c47d1a5203941f58dd1046649a46ef876f1bf215a437582650dc637c415d8ab91bfd11f605084011c0511ae15985570cae2fca234c3e307ca25246fe434580fa0d12223c52f112510360fe91d485d308743f1868b05d10f2601b8031007a347a092c3c9024a24ea1a4c34907d6370a1ffc57300ca13a2073c3070be2467c3ed840d2536039c1a8809107f612a2073c5f1060e0ffc8cf9099103a103423487db0bf20a2448182b308d602841fc894b07c615d40738971088e324a235c307081a008a234c2890aee15645ad440d8be20c1c8cf85690502361c89f840d08d24a442bf8559124911a62f88307233e103484c881d1b0e013c14489030bd207542bb86a31f3e111c4b8440d8be20c1c1ff919f0fb615a41409053029a005c6c3805d0bd217b40ea840d0aee11a4351830705b511a603586e105fe470c731440d8ad2414c00a940122262d8416d82570efe09821ffc28710cd0cfe0a292c68317136c4c14165a35e062a064c9eb0192278c0b283ff0512236c49e807103de44dc380875b13860cfa1ffc9eb13d203244f183ff11b62d6449e43ff93d205944f580c913c6187431b87e90ec20ffc14289d087ff05942e0893c82cb0ffc4f540c982ca10344f583ff0192275c4f5893d050e27a4232c44f0c6a1f9c38286f108a747840df91a0867f0a1c4e840c993d60cfc46d80c913ce114c4e8893d065a20fc1ec8c65088e27a44ef83cb169611a423289be88d30f2c2e3862b12b22cc433184bf0d8e0e32232c0c913ce114c4e889eb127a4f643ad87e10155118e197861f15ce050c10e895e88a70a1c49e89e90192279c19f88db05c627aa064c5eb067e236c4f289df019227444f5893d065a1afc231866b014e114c46183910eae416c14089ad10ae08fc25e4463867e24f403888da88a7274419f89eb127a0cb446d89e513be2f644f4433f851227a449e8453067e1a5c3088463190d0cfe3f689eb127a0cfc14293bd13a1114e4f5828913d224f4232846913ce49ec3da87e108a64f1a234c93d051227a4231c7ed0da2118c4e84465927a0a244f489eb0fae1f643dc876124f6279c3f686d126462742231c1f113d60cb49b2845f8eb61f8445044538d1627ac1978636881b0a1446d43ff865e24f2092c121024a25321e4c121024626ca1e1c0e3037a426a1dec05500ae1ba21dad06300c50ece6c38090829f053c24e81d9283505f60be81e2875f0e3432586aa86933db47ae83e91af50c3e05e804a815b3d347348dbb015a3d0a17fc4f90d5a0dc449a848f09810bee022810b054e4ca2171c4510d7a01c41978a6d23e50b7e14282cd067909462069052842301ac2e241df9fbe003c92241c38cce19b42d887208007000c3e041b780062bea0c5c0030e25061e00187be8263182c3068810820b441c25540fd8e760cea06bcf770a6e0e7471a405b8d362baa028c2a9117d01362ab85d50a95000e06b800307ea252428740038966000c06b4005821a0a9c8a140038a1e155c00183510db1000e026850f000614e400286ed00620f9c02886d50eca48e41a4805a809b10041f1850f000614e400286ed0db200c402886d524721d94026805ba0f61692026c50f0cda199c2454005809a143c2af900b000901361f183ff000a143c2af86d910ca46ec87887750b4a0ed42c1400390961bb406b800308f211f402681310f1a1b5c0c5404d809a001428787590cca0b3c90f400380061d9436a878b281e06da001c50f09fa13fc0c3940f02621194231800301fa149c2f983b307c60f9c06b805b16da04145b9405b809a001401f850f05fe016c09941b781ae062e1e480050a1e0bec200926300fa0c3c5de41878f1a1b5c02880d70db21e3436b83c90a1e498c32040058a1e061c02680050eb217f4082c2cf234900162ef818b0b4a0014287884f0a9e070c07e81050a720b8c2c181b708a5070e2ef818b0b4a00142878187009a1be4427854f0c72077c132871b036e1e2c0e184690a71070e27e84ff2825062e0e1818b0a71070e16f80048317061c00286f90a1e01341088759109e13f427f81050bea11ac3c98723243a0b4431f845f0c71001637c80050cca213c2ef84fd09f6062c42c84e2800b1be433285df0316213c23c853901ae061c026850f0bf6485c259881f0c72213c2ef850109fe154c93481af0eca00141de41878bbe213c01b84fd09f6061c2d281c30cca11fc1e187ae8387143c0e185390bbe213c0c385a50a9e17ec01b85572472195c334866f0ade01ac37c854b030a291412887790b3a160a0c3c50f038614e42fd91ff0a1e156c0e185390bbe213c01b84fd09f6199423f818709c61eb43b583af07c60d2491c42df8a1e156c33992388387213c23e940f0db60b7a0dbc5830c7214045048fe90f8a1e04375868f036e070c34285510dc6463481041a789ce05c40ff81a6826317d40828130876b1df41da48658a0213fc60a48598f5a0b7e3b582df0c71207e1f1881e909f1bb4425d22f01ad21164f28b1a8793140427f83c8897312e421b48338bce1c24859848f096e0e3240fc3e701421b621e1c76b030e32f217dc6d900a3140427f805107ce0f0a17ac2fb05ea0242407c80f065e341a407ccf11319) (ReplayFast.packedGroup 6 0x25ac0368007068e482407f8248816f029c0428167131e16c405d80b1016a06dc4b7836b06c2253c4b5816f173246e41a9841f053a17ba058c8c7036e061c4c48167131e16c44c5898109c603ac32f8b7e810b061c0db896f1312059c4c785b1131602144c0818b0c4102160538187131216c44c580b1128a021405d88c68163037c2e98cf7027a07ec05b80b107fe50621d2c0bd0efe0674309413d830e16c466d813d030e06dc4e6898902ce263c4c388610c7a144a09ec1870b62336c46381b712de059c4c7898b24b225ac09e85dd0eb906de1428167131e061c4c485b1118e262c13e894522fe260a0c3c003102a4e94001c983000603240b3829b074a26340c389850c3a263c2d8898b0d6a04543ee87e70eaa12c44c381b70e8e416c3cf878f12ba40ec8a493ef128906de2d8898b02ce263c35a89810b7a06dc4b58b991fea102a0c3c527030d0e9600180c902ce260c4c7898d09c225bc1b683a50d0e1eea001c167131e1714001896f103226342ed807d017617045f78821129e0cf451d45db931a4f1446345c580064e922e0c07d01760c344108bee800717042d8898b0b7e0df4293897b0da2059c4c786b50bd644744c68985130e187431e80028a574a0429545278b621bea28ac167131e0d841b6896b019205bc14e87f282cf26340b3896f0a2a441c0648313277914564e693bc87870324044852682cf263414283c3130a18740b343c384fa25142e2830707861f443f086348787231c2d8898b0d7641249078cdb030f17ac4bd41678b62262c28a827d128a16fc1be8285118e0f0c35d86cb0bb61f9c3ee87e50e1a416c0c387d3210218ec824920f047e19ec66d897b097a13342729107014e261c064821902ce4fec0c645db8b62262c35d85c5060e18c228ac5c5066225742d8898b0c3e1aec2e283070c621f7428a85c08b8b421c4c48b6b019216c44c589830402231c8f385c184fa25122d8c28712de0a24463898d274a4f122d2c1ff0191160e91785528ab741cc29c4553850e14e69d2802e8a6f23bc54484511515149e10c825a87af0dac1eb450f86fe50644db44fb894611a2161c1ad09f50afe32e809083130b0c15f81888a03098425e90cc89ff2b44227890089fb01bc64e43558aea30ea12ac25506a911863948260879317a40264035879200f401a8dbe87932f04739402b87921d4469e802b1b490f966cf803918d9049e65b8da50066375201bc0371a42097c6b182591aa235642a780910ad2175c80f87c90eda30646b283e3222500de0488d590bae17b46c38d631abe356c027846107ca35747fa8d51006e049c6b144fb862a0322243c14508ba1e5424344f1828a0702188c99506222c54221891c88d726dc5a587a687af1ae41eb86de87d314f429a9053172d0ef603583b39026420a1b3c2d906790d96839807a868b0ef403f4291891a0fd48d8801724a24272132c5e52181091e2b384fc846b09f412b84bc83d322d441a929a824b0f8c11a408d824a276a03cc4ab005f00bc6b0807912963c3203cc0791e5e00bc6b08f21011a175c0f4803f04b20eec72f8ecd1e2a00f42c483e509e107a66db8f2f0a9e0eac7818e5f03d2265c68082650ed23cc476f87c708d616aa0f4d02d07c60f948748f14811b3c840178d61205a4ebc78a83e500fa397c93487650daa023413e9073227e3a846168423196902361d580791e4200bc6b0902d275e3c541f28e5f24d21da43e387651fc63404797807d0516098c04682591d9a3c0c2c48c6306ca091a046c02f1ac240b49d7807d051647c413183ab00f23c8478a83e51a020acc7978db705223b3415681e9126501e601783451ac100be0178069205a3452017c07907c6023479782591d9a16241b38f0d1e06397c01780791a02256c15982b9058a197c76f825b243e3cb21b3c06907cd023612f807980f202341b381bc811b01e42f68069205a13ea03cc06907ce3cbc72f8db7005601a47868023076641ec680876f05661bac790808d00f228ac766817f023e28b47f0825a81ff03fc8e343e7a05a008c443800b282d0ece6b083b31e420fa42fb8f1487670f8c6b08f0d07ce13fc1d98f1489ff40b41f393c11e2913ee2be802286cf01f481682892182008a16bc73f1161084e03087ff05ee05240a884ff06ce084c27d80610b5e44ec67d889304c637343fd82d714c225444748a5b16b2295a27fc06108ed0a3e2ac828e86cf155c0308886842715a4030913b145a041c0ec81c9042609fc140836704c22a5c3a544fd87ea4a1227dc2b300c244ec13a81e90ad208b417b85af1f7913a6014872b1f61138e4b7898b118e24444c04349807a2e4a09bc349268d03d607a81368983088c6918b04897f29bc52740518566014410542ed9b0210946bf42b19682114459e410f85b60b6408782ed056112ce16282ba891700e41628a1288fb07ec421446988d2480c0de44698bda1b2437240e1a3e203821cfd0df086903b60fb80ec84b7380412d8dfb245e380a12dc4691c0a0d14694825b04be37ac1cf8d9688d311a42eb847d1a520fac6e891550466082c6ef8557218111f62ed8dd108d2175c93491550eca0acc36a847d1bbe122c6f5820b0aae4ebc6fe8c2d08460ab40f4448b9ba249a43b487c7056611a42eb820b18c6195c873447d9ba245542b4904d041511a62348deb08fa)) (q (ReplayFast.packedGroup 6 0x124c2544415818e1f0a207c2cb08510eee0908006869717b41dd834a881b2fac19d40fd871a04fc14180fc87ef0e4c10343c9850e01ba1e2c00501110eee09282891a690e862f883c8857b1354743411383a6071c1e2811305b108ee20984f4841f08ec0368285122a09f450d81bd15d60a1c5908485164506f6036823b050a0a1c48a8b21037a083c58f423b959201b40f893bd1645083e1718b22837b038c590806d16462b8c5ac884480ef10ac03b8075119501a6035835480ab12dc297403f80aa0284200855b007d015e43383c280ab02842008365007f01b403e803f196a26dc1fc91f100d2015429b8143062e06f402b8a2104761c9482d874705d106f603683170286246c47281f30e0608ea02bc451143e031c37a405580fa00fc4db8cb507f247c40de828b074231bc036840123d60cbc01783f7041e0e4c66b840d052a0af42ab90e70b2a10f201fc03f0646155c03f805700b201541dd806b10e64bbc0798cf907ee01ec10782a987260aa21ddc03f00fe015403e83a118de0c8c2ab8351077601ac4a5889310e641349778c8b0c1e20942b281db083a0b4c2b59245262d10367d38fe10a3a22dc3a6432386a23e7a01fc03f06a200bc03e808706a20c8a01fc03f008200341a880a1081a32ac064440d80f6227c03e887304690c8e1f1894b00da0c8c649440b83fa1034002909488130cf4017440783e222a44e143ad881e09a21cdc55705a633021bcd289009d0cae09281bc8013155c3a1880100110aae092913884bf15f472142439a660aaa0b5c2b30b9904960928cec81f71b2c19e8867005d02b62f886cb0276160433786c90ad20174266840101f602b40fd833d10ce02240b540ad8be2160420086cb02763dfc1fa86c90d2a02b49c2413b8ad20a2c1368500815b0acc2b4805d0be216041fa843b11261b2c33786c90d2a193426686b1027604f49c7811b073642cc3708cd1019201b49d2806f015a1e6c939413b8d9617c4439870f112609ec28b858107ea0dd4358833b099a0f8c15982db05aa0e6c14684350fb601b40e692730a7e0a5c09d8a88845f0cac11783910d16090a10bc1fd02e21bfc00281a8841f0e5403d41db8fb60cec01740f390e6216a057c2cb021602bc10b400581e616040ed819d032e03d4002806b06f2018a0edc19d008a184c10780f1000a29e402280f31a46068c01381da841f0ce40ce8197008a184c4568d2300d6068c8ef89af04e6172a0edc30d13e6109c66b8f9a81e7001402281db01e600140ed87ab00d606748ec8151012a0f6a0edcb250512065c0ce851d000a0b4412f81db14f201ac0d18045041e0de63a983da841f0acc14493d300c60ee41438c95041e2bc426d8af680c7196c2014005800a068c25386b70ea60114691819d0346001425385210d2a1f540358197181a1a645ef400580d6068c0cb819d016a20dc0f180631a2e00141d6837907b6128434a852086f30ce41bc842f12b10eb603184aa800b018c25580b51a2e02ec002806303460a663ea856c80c70114251865d01760f8c0ce819700d620dc0f180b505320a1c03183ff0a3a043457e8005107a0acc65a868285330114691833d025a0a9c3f5406384b2011469184a307c602ec0ce819700d620dc0f1865d016a068c143827d07fe2fe419c83ad056604b4446883d22aa32d4031829881a309842f680d086d7102426242f18d764122106c1d105e1078610681e086271a4c1b5418b8a62062a093c507024d0956328825483cf079c18942ad8bd20ab209ec1d90279006600b8018836b01140da43ff85a20224013830c87df046499e867d1066129c1fa84a0874f0e9c4fc409b813626da10bc2170e5d0f4e0108bdc879b008463c43a580160f4a1ccc38727310dae34f877a868f155c20342498ee649c20dbc3e31071062e29e83cc830f0acc1f741678e5a110209ec1c9092103fe43387db053a0bf2075c7cd05b1037e26f80c88183037c14480c10a160dfc075817101fe50642a284151d7207ec02384cd0f6604f40078107017611f209ecc35027903fe28584cd0182037c07581710d3e03fc92b413d83f619c474e40ff83f60dfc06a8111099a02ec74e8b8300d614aa075c0df051203249b484dd19c5037e060850b06fe133403589b70b8e037c32386c723a2104c07585d50aae10cc2a540eb8d8e16d433a40df81be113457b84db15d5037e49084db1229030606f82890182112c43140df8182113448c84cf1229030657784cf15d502de98a80b19d4618a4312843880db061c4c4816700da47d40db896f131e03241b690ba80db061c4c485b100da030453d406d82ce263c0db896f016201b41b0896b049a251405b8187139a26242d8898b0ff250241cc8a5f118d03060c385b1010a336a058c0b7036e25bc0c389890b62262c8a39117118e29ec042c1fb01aa02ec058406d830e26240b3898f031603040fd808500da061c0db896f131216c44c586211302035405840c1810a061c0db89cd12de26240b3898f0b62262c4638cdb016e451c61c87f906d616fc4a789450a2a1f6a05bc167131e061c0c58988816301f407d40858b420984036c1b712de061c4c485b11316059c4c786b5102e206c05380850b4602ec4638cdb016202dc88c9145228e243c3af8757128a218432c80c10376031406186f10e9e33dc92c80e9074a) (ReplayFast.packedGroup 6 0x1ec026803b1d3d040e2ab857b0f22155c2bd856525de4304054800305a615ac01f8b311b163a341198ebe82030cc41418fea81fb095403740bf8aae431c00186a7017e1604366929509a102fe05f8557218e000c050837f1d3d02fe2c085570afe159c29e90c700d60a1c64581d909a102b62ab892d0d4218548d48549074102a60358027009b155c3c88b8b074215ea018c2d7065e249a001c0030b02000c88986a10ac61504a00853d04f615a401882cd0532000c25540318006444c2b4810480132cfc59684f115a5000e01883f500060024056804d017e02a41f091f10ffa0a2a054c0090006013405f806b038602b40548031077a03f205fc201274901360568009000600c41fa8557017e0a2497794190a7e080402640bf815a02a4004803100d6070c05f83b301fb1b2c03581c307ea413465a818b01b210f205fc003080200dc056806d139a01c448f935d120102b60548009000610042518c750faa441c056820e815300240018031080213341cd820f05121ff405484a3210e441c056c06d274a032401b812100e21742054c289050e217c1f080be801333042ba806b17160e82001c00900063302026c9cd26ba49ca001c009209a15941cd889310e6155c97790c100d60ffc1a5830700620fd4001803b05be0a1400f400380061f54883917d041e032403783ba801301ac1ff834b060e00c420083f507f60f8c2eb82890bd217c42ba804d0baa161405486af041e195c2828813015a0ea425180030012146431680fd01920bd427481210b3e17442d380711a6d02b62668289060e02b442f8287017f1cc49e28c58815b17a421a8413004e13ba054c34b0bd215d403585f1009a155c35191870a0902760f78414807732d48f8828b086a15ac04e403187ea00c48f8832b0aae01ac01d80bf015241349778873112615942e79419013a0a2c2b58cc0815304043fe4031806200ee20085571a92344c8604031865610041fd83e3017e00ec01b80ad1e32161c78580310a9e0ec43b487c706f616a40e686570bae0acc873403b80d604041f183ff07360fec0548103125a153c15982cd22aa375c7418e690076393a081ce171ce63d7c7b4848b1e7104061ff840107f6175c2f485f10aea01342c2802d020239cc8d482b31aa504062a783ff08020f8c01683b10ed21f1c08186570d5d02fe1fd83e31e4a3dac1ff8e2d1d0a49a43b7872316ca3d32056c3fb1e1600c47fa8ecb07c6153c3d48769015a36d4828824b1cb902b61818efe815321cc1cd83ff20a20b0a01bc0a907c60cac6b1802f07f60fd46af8d591ab6153c60c87650ed21b543e380371a8e32246168d5d08463fd46a885890dee078432b85f30e8500de2b48037209902a62ab83b707a900de2c1803680c302fc09385350152009c03080ad055d018605485350aaa4cf408c8061004e170c13f826d04c204041fe87fe824f155429a80a9267a046419e80618ad2009c13e856b22763fac38a801700c20e4c8e940fb86623faa05fc0bf05aa0b6401380ad0aaa19f4054853301f6049c13692e704c1049e89d80150612460207dc5af01f504061808867042502fe29a80a924da090c01380ad055e4e3c17b85590aaa02fc143827d0d96421c2c083ef0f3902fe054926d0a6a009c0568243055e4e3c17b85550cfa02fc07dc56900ba09fc374913a817f02a42aa8533017e04ec1308281263228b205fc0270ecd02b62aa800f003a005c89d8a2d04fe02fc13040a98aaa14d42b48155134e02a499e867d0b0202b412c80fb07ea425c0e881190c2e4a749c240fb82aa15544d385690a6a02a499e867d015a16047e38559004e1e7413f83fd22861ffc9c780fa815b16042ac813b015a09fc3ce40a98c920402043c3e30512021c2b485ed2226009c140815522763fac00a940104ae02a49c7876704c102a61f180870ad217b488985e9050e1b1c1408feb2276053400b81550c020cf408c8300810f049c1f1814f0bd201aca008287010e0e841a38557280201ac363833d06760b3428f84aa810f02a414483e30bda009c92886c710564974658876707c60a240438475041e165c6c4414f8152049c1f18ad7057d049e2f4814f024e02a42f683e324ba249408c86c724ba02449289401051219fc1c68647004e0a1c19d833d02fa072c1fe904528362a3a0bec56724ba02440be81d303b20f7c182849d1362103c514417d8e96025616c810f053e02540be40eb866203aa0a7c12701520f8ca00806b0742159c9e8412787c62b5a082c351076e0242054c3e301520a249168b5a81530f8c916828907c6021c2f683e300d649440d680a90d8e20ac08c81052802175c32b8925105e159c2a5854d024e4a2c2d587cb050e1c8c1b9833c820b0f8c2f4940124a2028485989250ace04149df93b1036d0416492856707c610ac0a740a9a45e0f8c1448087015229fc0d685ed184e04141e440a9873e0a241f181050152091e28c83f681530f8c2f685e9051206b4363882b184e04141238567010e02a4207859081530f8c025828700d60cf419d82d9053e1184054439f835a0c562f6867c835b0f8c2f4806b2802494436383470aae01342198567013a0e7c21782cd05a206b4064831506fe0a6428d442f8bd20f8ca00806b009a159c2ab839f0d6e0dfc1ff82c288570a240aa88310a0110a6058838c884f)))) (q (q (q (ReplayFast.packedGroup 6 0xec43b487c70296175c7d1901f1db206b65f28179842a088a0a5c04d1e4e00b4140913f009a08c475d413b8bda175c7d18d8517e23b62093cdc900063712020c0410689027e106809f03c50446253802e81ef0074006813a80cb1a5424786ac80b3014c01c8ec300b201947f58281024d019606b82f323b215e4297812680b33f4402c938f072a0cf202cc57300ba08ac03285711fa22f4c06b838d06264e3c1c1405380720d440e78ec3007e035c02c85690ae242a489f849f0af217c439d403983f608cc02980f7022201ac6bb803f17a6175c2f485f10bce02841fc83550b0a2f4c0a582bb00720d2c6a98fac82970acc0a587848223086c1a88b4481ef014c10d8993005e2da40bc80f7035a30042f485f11a1a0152029c1fb0466086c02983e3022202846c7411186a228fc148813680a70a3c0fd811106960e74119821b055e0ad41a88581147e224c1fa8052855f17a42f882af056b0a548aa42af86960e74119821b06a228fc2f3829100a700f46bf8d931b221584029907b13ea1d9417686d5078d044614781fb0436264c017817901ee0a4404885e90be2044478b8d0d09f227d42128f1c851f07ec1198f9f06a236120fdcc711d2239941a88d4503f60f8c73b8e8706a20d241a58e9520f61d9436a8291051e39ec6448e7e851f0e747498e7b096a158490c848308de1c642ff844683f739dc74883511a8a0d2c638839d06923a547498291101639ec9288e8720f615843b286d5191248642968e7e80ab1ab41b8848f00a906d61188d4e82f316044498178835b00bc2008c0082f3235c0d68179022106b694d847323ba42720bcc2db0615044601789ed0802359207bc07d156100061448581009a01f46c28001005b01347434001800202e401680bb055e09fc07880f700d604444038179153e0a1411b807d009a0fd4793833b15864c7a0bcc79d009a26e4743402d809a3a1c000807d009a0abc09480f701e20a1413f80bb017208cc01687a51d7a0af47f588cf271e29d2016c3e323360acc5f281b503f50006157807d051e00b409283e301c604a40eb83b10ede1bac0d68da71bae05e400041ad82520a3c1f181ad22a90a3e14782b3009a0abc09483e317610a3e03e827f050a3dfc5b882b522760a3a15ac5ad1fc10abe1d5810085330eac026907083f701f4159828f009a172c89d8be503f63f82147c33d1c850026036817f070e0024251820f21a6207459d9309071e2cf4266846c801301b41448387274a0a3c107812126120024537838f165e133463a428f870e079c1c4875f0f721d6c3f0817f051e1b143b192c323f2133414c8115165e443c5934299899a2d0c8878c5a851f2ce45948b3b0d86045213dc07b2739095626e820e8497083c03681210191084e49c8735105108063a482d883c312e423a41df95a2288458a8b3f03e2332a0ebc04d1149074688390e30ca906de9c88088826704cc54f81072709053e4e08fa08203053c09481d10ad201ac17081b7007615641a581d70596196c9dc83f119f6040419d82f323b2077c40685f10a5e0f74443828104c200548b641df821a4274301852e83af06dc1a58c250112001445941d1829e04a4170894b1d3d06de4a582e11b060b84688894b07cd053e094894b029d06b60268be482f30614734414f829e04a40bc828106ea3a7a0bcc5591101053e094814f02f206dc0d683fb1d3d070e005800d20a614ec29e81d704ad06b602681ad03860e541c9813f0ab2172c86085e9013d070e56181ac836f06dc00683b8836f06b42ac804d0afe50042c08257050e0d9c2b2834d0a5d05e60a78179035b01340be418b860226648c38b8a82fb3a1c6c282371e4d05e60a7806b025205e474f834b07f649741304179825201342ac834b0ad244ec7f59289027e002c00b82eb051e4304297835909323e8c7a482bb1d0e010c76c82f926363e320aac2eb07260e54302414f929604a60268f6c8233115440e844b2521040e9ca89ec81fb00147d9407f842a0982026c003007603f4142802f02520cac1f1804d01fa1b2c00190730cae01fc2ab8103218200ec035827d072e4bbc2bd88730392072c1a385650ace15bc47c818b13e215ac8b6842100621b747c48f9d1f363b5c7cb83370aa2162a026c06b009901fe006811900fe000c0949417080504ee12788ba8253040c2c0407f802a003403f41278806160208cc1030ace4132082c6c10b7e17844ec937282070a1c07ed3a50076000c01740ed8b7e031c22880ec81e7349c68e8d2f10ea34da05fc5e925dd02a6140879c807700ec05f83e300d602a400180f30aea41cc19e82b3059a03f409483a104aa13f207ec003017e00ec079907313fa0f9419e82b30aea175c03580a9069601b406481bd02420e8471b8b071bb103ce001803b20e601ac2ab8893067a0cec16680f3039205e201dc06b0aae00ec144807d05be43042bd8567050a0cec079931f039207640a488d8807702fc01d857500d60e8405682cd0152000c07e828704aa0acc1f1812909f903f600180a9007602fc2ba806b074202b416682b307c6040c64e828701f9040e00180a9015a0b4401d80bf0aea01ac1d08103099a0fc44a584f709de0a1c282834b060e0cec8ec81df117a0bcc1408261047e0ad2081c947019100ee03580030aae4304449857b25de21cc2b285670206) (ReplayFast.packedGroup 6 0x1fc46b7847f041d021602b833d0676289c037400b81e2080c02b874b00762b0a004c05700160a2406a8085139601f40048203007618cc02b803b0ad22b0c02e8786810b015c06a833b053a104427a400b80160d74042400b899a015c183800b019203540d8836d0ebe1c3400480a7015601b2042c0850192015c06a800900d6133405c80b301de2b1c13f8a1106fa033c12c8bb90d22058c08c8c3d00dd046603681e70012029c15981650cb6051456584a3193903be05980b900ae2ee434884ad079e05d2005c0c915aa035400586c300ae002405384cd09ea4db4060896c81ab0cf402b400b80ae002c27a806f01830f44208400b80ae002405381eb099a0c1c999875f0eae1c3482d9167032606440dd84f50ff62acc2df800a8177015c14280b780120cf2042c593010a023403680c915ea4c3c1074085810a2bda055c193041d023602b80bb024a29d2042c285157e02ac042820310a2015c142827b05ca30c436480d518ea03bc40482a3250a16e40b19107084e0e340d9808d014e308c183936726ca1d7c386818d019102ae0428851220e308c3648057050a0c1c0008289083601b455f820f15de1b0c090816903820adc5238143154206cc5408649085102165788057050a0c1c060800080f301140db406380020a240c7405782fa0a1402b83e300f20a1402b83e302fa046202bc0850176018c02b4085815602140cd40ab80fa018c055817d00ae3a74144836900da2734433823f04fe000466f92730a7e077c1c8875720b624e422288551631018e031817d027202ec9d280ab016d04e603193a5015604940be80b780020a246439273152202dc107412580fa182205bc84d18a10216092826080c74e94017819b01560acc9d2808500c602dc0be84a6816f01f47bf80d502fa18444f785e326221ddc04183fb1401018e0cd80ab274a02140be80b9016e0f2c30886a500c60fec00184f702662da41074063879601f403140b7a74a05f408840aba74a009c1e1800902fa066c0d08acf004e03240928b3b0aba1d5c3a7875b0fc2195c03e802f015619745448139016e0a340378aab027e3c1c77d83a3068506860d98027019201b40be8001051206849398ad115a61844a0c86c115960f0428641a1909a083a060c0c101f10186026806083374a440be807883134a2445a417d850a05f405c80bb009a4e4402b417d84fe05f4101807d16e2172a0bec07d020701340818d65036a3512081cea5020504fe0268d70813f09b409f828b06620e4c1ca8279221a027a0bdc62b100504de038802881ff01342f68b1d01fe04dc32d802705120ff492782810d8e17b489d8cb109ca4cf41b88623029728fc10741378bda1b1c0138baf01ff013418a40d3835606a45a382a7040900a6252927a801714a4134400980fa3dfc5b8824900020a24159828504fe00a4183834b04c20024664800b01a614c4299805d0452414c5f782eb002a095c09a817b06ae1a7c21d84d9019210fc93984f30f060db442e8b3c81a70a24860400b805209fc004834b04c2034c03e8b710ee243dc00582271942070c9c740d3801200a403e827f050a3dfc5b882490a62157c8298bbf15850026014800901a5038e12b801d20622af2069c34b00fa0a147bf8b7104920acc19d83cd00fa09fc13082850512038c2bd858110e615342ac83e304ae022c03787f122aa47346d140098a7600a41a5826100fa09fc1428f7f16e2092400082890ace158ca0c80d318220e14101850f190e49cc22b806f0011034e03e8f7f0a7614c4142806b081900a603e80ff0a6200a409282ab07a900a60a5804d01fe14c429d806b00fa3dfc2b48cf91a66158c2b3941901a60b5416d828516e2092415982611756094c2b78509005201240eb817d000201f414480e3190e3fd421f8a5324e6350c1ad8e9b18020db409b91551cb505f603e82890fb6160444b820f0946145c0a7c47303c903fe07f8125219903fe0a5807d04fe3dfc5b8824900d6053c8dc854b01fe08a48298bbf178d03fe142807d1efe0a2415980ff0ab201342c08c0107c64554732414f829e01f413f82610a66095c0068f7f16e209240269390829f0a242bd414b80fa2dc415285430a7a09fc1428f7f02960d2c1308257002a414c4ff414b8a7a0a240a58261024a4dfa0a5c07d04fe2dc415285431efe092412b800d003a4d4c2fe9390826f491c50a411980020a2408c409986fe00b201ec287274a00d61a8802e805b00b40268322805b04dc016814b006a0222016c04d0bda3e8c080804d17ca00b4149871d0f8e175c1a78281009a00f47d0817d1f1a2a1409f8099077e14ba0a5c04d1d0e052c0268a8482970a0489d8035009a15a41148bbf271d00d602685ed006a04dc05e80b5020200f414485d717ca3a1c149871d0f8e3e847d1819b03420d3c7c683bf0d1a05f454281dd0a5d00d6080804d029600d4743414b81ce00f40d180051e4500f608085ed0296013409b8045005a00f42eb82591f463b642608dac8297052c016803d0bda175c0038e2d0cbe228c1ce80031c51052e016811b06660b145f2818900763bfa09bc04d026e3a1a09dc14f1e9d03d60ce819701e904de0808035809a0eac01a82811b0a04ec09b9289137104ee09d9155035a05f201ac289195e00d4016894b22aa04a201ac94b025217b40269071006a)) (q (ReplayFast.packedGroup 6 0x15c56781f7025a00cc55f844d15a64e940144033825a01b402b8acf03ee081c0198ac720221bbc3db927b15a500ce567805700da00645688207025a07dc95880930f6a1edc0df80c501861c04377815901d200cc02b8acf040e21a4436820f023a0e2c5e2420791e200641034219860e01620fdc6bb03ca1f643f48aae83cb1bcc383845283b7071409f41d9838a362410741d3843203220dbc0bd0649060e00c8182803717b400d402b8bda00aa032c6a500c900de01d803681b3420c06c804a835b13ec025410f8392043a0d5c31b04e101ce0f780728353012c625419b80962eba0b9c5430549058e158800a825b0e0402b4053860e014c11140f588d2012a073cb692146079206cc34b210d0296257892481470cac47a409388a22fdc9ed404b8bda1b942f6832b03f616dc2f6834b0142097a024c3f50aee15d445a862b036d006602485c70032029401d8287067a0cec025809305b20a7c1454093814a00ec07a80a3050e04b40258093009213dc06c40938b8e024c2bb85750092505426186cd0a46072ca0d828f09ea104c073404b814a0a1c09685770146171c00c804b282a130c29181c90396506c0b1888713fd058e11d806880970294143833d067600ec024804b19de01a2025c0f50146029401d82870676012403d804b067a04b42e38019082e2edc06c829f137a13da096c03b020f15dc2ba8d6881eb028c2f680a5050e0cec03d833d007601242eb85f70cb641040278b4b1f62074c0e581d913ee148c0348585082603d458e84ec81eb0acc0d58b311d1a354c7d440d981ae06f2052c553014717b407287fc809317b401580a300921b1c36684f701061b3c2e3801900da16cc9d28d8b00e208c2051c0a501ea0364a0d80a3051103d602486cf0bda171c00c827f10ce00ac2e3801904fe01243678408814b012436786cd0d2a171c00c8093008a2edc0d48107021a03d4002812d26c6058c05290f682c7171c00c8477012101260b185ed0b8e00642bb8887050e00ac2d98d0b0bee01240d64163850215dc2ba822102c617dc32d9041169608ac14480d90b3a05ca0b1c2210bda0a1c19e82b30b8e15dc2ba80af050200ac00c8887009a2c740b180d904fe076a0b1c33d0bda00aca0d8163000a066c623826082c7506c19d90310f4a06cc0b1827904765052110c5ed050e0cf415985c70aee15d4057828100560114024812f0512076c656941a83b70a1c2e385770aea0f8c0e984eb09f906b6820822b03b2042c17e81da81cf15dc03481ad0d3a0cd2072c0030aee15d401580e5164a039c253848f05b208469a481b7834214ba073cb2501ca000c01584a316a5039659287ab0056000c1fd8351271e28fc0de402b800600b42eb82e106a206dc1f185750aee0fd414380e7067a0cec15982cb05ba08142f885e90452398c285802b114a084411080e50da611643c48723203239da110c8a51b56455480c8db111be3702108c02b114a35148aa901904423082102c00503d3063497340e78be206dc2ba857706a20b8404881e9050e089407383f5045208120f4c1e9042108a60868833052508164ac886a81cf039c1a8811b000601b410280711ac908960db835105c202442ba8bbf1aad06de14381b7067a0b2c19d84a9095615b40a8856900ba089437091c2844b06dc19e82cb0ada2efc23b41e99882172411282f725c2309482941b786a20b8404885692802000c25484ab03d208a402281b70346470a0f4c6cd115a0224612911d045a107c0f442298ad2500414082a70452414c9669318813f09d40b240018002027a018c0010061017e000805e855f000427f42478002091a035c06b06d50aae000846a854f000428042a580d60fa211ac00104690a8e0008804852701ac17f429180023392147c06b075d0a2e0358a968513000425e413180d604c2142c0011a1101de0008076812f000404b427f80d6303213dc06b07b509e60358b9684af0004188424980021012122c0010c4508c600087308137000404d422b80d60d62113c001074d016e000805a8447000454e401b8002006a106c06b098d081e0008d1a840b00042e84203800216320fdc001136d07ae00088cc83bf000466b41dd800224c20ebc06b0995073e000885e838b00042cb41c380021fba0e0c00111b906ee0008cb4837301ac24d41b5800231620d9c06b177106c600081b8835b01ac5b341a98002450a0d0c06b0c95066e0358822832700049fd419180020ff20c7c06b0d0106360008cb082fb000485b417580d620020b4c06b0fe90596000828a82c700041034139800223a2099c00111d5049600088fc8233000447d41138002238a078c00111c903be000890681ab000449740cf800223ba05dc001123502e6000891e816f000447640b38002245a055c00111cd025600088d2811b000446840858002235203ec00111e5018e000891c80af0004480400b80022482004c9190003023402b803b050a02ec32d82890b020cec00480b904fe00041799289158604cc3ce4001817601ac02b8285067a00ec05c80b317721a4408988070512160419d8009060e000403e931f038a0e941e09273152214fc2038062801302ec00488510406015c078874b04b20a1419e833b19ce3a8c01d809480130a1402b80b70012442c349869504060914078800b0e961974042807d000e) (ReplayFast.packedGroup 6 0x130c01d810709e9006600c8033002e00f401d830700b206f200cc00f0066005c01e852303960724839833b282a17c402a85750aee00642f4804f019a02bc20186e90dce12ec2cd4017801e17c42f48033060e013c050801700564ee484c90731ff6025c064833d0676015c0e5806d038a0b2ca0d8bad0091005e9168287009e005c0e2806d00a64944a0080a1001e00b4019803b0bda0cf419d82b301e6016c0e5915f095218ac10781d90a5e048425b81d10191016e02780a10066005c0e285ed005a0cf415980f300a6003c2f885e9007601b410781d9024216940b34053814200cc01d81c51b1d01261bb80a501de2bd45748aed138605140c0400f80662c9414380330092133401d8307001e021c08380f8801f003c019807b059600b42f4804f0676014c15588350e3e12ba029c00f0092033401585f10bd200cc01d804f0aee15d4201819b09da1b9c0d08a0a8093003c066804f00a60264a0d802d05560124007802b006617c42f4803b002e17b402d84c90bce125c859852f224a193c30c826080a70124007802b005a17c42f480330076013c00c82230992179c03490b30c9e14bc89984972842100a024c00f005600b42f885e9006600ec027818304461c24264400f801e0244054400f8092505c0078053003200b411183fb0be217a4019803b08f6024435640a9899a014c00c802d039e00cc183806d050e06d411886bf18ca303c59440918066014c02483fb07e247643d54053a45a0126024802d0bd200cc01d804f00a60aac41a84af041e0c1c02c848d147d014e016803300760c1c2f680190446039402c4049805a00cc01d80a112960064029403d8bda0392019c287007a160c048803301524e942ba800300560124366820f13262da42f4805d0a32059a024c0910b0600cc9d280a9006e01b410d8057003200b414881cf00e240f4362926b0eb6033c3f08049022a02ca048c0a101d1013e06b8019014203040488d87009e035a060c287067a005c2f68261106203045184091a45a0242074c287038a015c0368329006d035e00b8ff505cd030e420813e802f005c01e8363002d01de34e80ea80ab10041b24017850e005c01d80550cb6006401683070bda01dc00280e509860164111407780ee005c01d80550cb615d42bb80190bda06340c880e506764b9c2ec82d9202618ac1084077867a005a02ac01700aa00ac07f8077050e5004928803b067a0cec16c829d05de14bc32a81db124601ba03bc4ab00ab015403b828125124f4203bc281050e01541bc809900aa005c12c85f11fd60bac01d80ff1ff642640e38353018501561438017067a0cec01d805502ee0a7416c804504b206cc1e94055802e0cf432d833b00aa00b407f80e9280200b401d82ef059614bc5a68077202612dc06b805a80ef2f5c03b8d8e81d300ec19e82d9000a09246b64055802e1b347fd9099038e072419d833d079a0152061c5471eb1015601d806f1eb1005e14393a501860a04048812d0bd217c4026913b023a03a400b899300aa00ba096c02b005d04765b480e9806e082c7328f1323360fac01640c38cba00ba01bc0371ac902ee143899f0ad241349c780c3017613dc365819a81870cc480d829f133e054431581fd025e01740f1816d02e2222451c818e8177267c0618569209a4e3c0258bbf22764f8c05d81bb0275030e4cf858105060de404c40bb818601b405c832f0175030e0618b3d16824f7c5a140c386622dac06480c30b021b2c1988b6b079606a4098817a818701b403880c316722cfc62b8b14818701c40618b3b162e09541f940c385c62aec58940bb841e02ec0f989ab001630cc06140c58d760cbc1f640a7950e2a2454189e51501024e143880f0126441c10780a715162a345ac8abb150e2a0c4f284651501029e064812103de01c40a181570dfa416c3a382e9018a029c13e8a20818b09f451140a7824206aa049c28703de01c40498a8916722cec35d92a48127203c1438071014e050c04980c3804e0322049c1ef04aa024c0c28cbb0a062cfa053ca8b05c62a32049c1ef02ae056c3808b3f0f6a41f2039c6c304cd015e03680298052024c9d2805700e207bc0398acb15a618745ac913715a21bf42f68799041e0cfc0744093a74a01cc565814500ae01c40f78ad515a61874359900680eb1acc30e833f0f3218ba039c093157e01b40398ad1055e2b4c9d280c480e7024c050806d00ae2afc03a807301924e9401b8d8f0056211c107409380da083c56980730192015c09080930e161c041904093823a029c03980c9041e0484569802913ca2b1c04992bf02a218ac02b80c30b1e19249448abb0d122b4208ec029014e083c0d680730192135c074c7a11599030e06481e7153201bc86740a795a6083c03980c90242024c01484a32026116c02b8ad509c212043cb8707064101ce01480e9018603a401493a5025a01b4569910715aa1acc0ff80930c56015c36692cf12462afc221821f02c22b1c3f3811b0b8e01cc1c6940124a2029c0e840e980524e940368ad3220e2b540ff8057018a2b449678abf03ca1fa410f40c58052015c55d81fb0189030e10182af0185031655f89e5158d024e53b87db0676024a061c9e5157d024e036814300ae07bc096815f0dfa1d1c014802f09462afc0508ad30f4647f4568821b0067160c048402980da))) (q (q (ReplayFast.packedGroup 6 0x290c02f802984de0982008c08901520f8c9178029009605fc00a88ad0022083c03483cb091a035c1da8129024e0a640d7808f1f1611e47c340698052129a008c005004e0c340084029805200243ea802a8053022403687d500ae219c08d81ff0a421ac40e28960802b022400a8a69002a0ce40148005005622b41ca80a90656098461284a702a22564034871f02e60944859865322d901a600a800501520cac03f4029802a0014054832b04c20ffc02184a3235605e4054832b002a0ce41ff840108e209845188c250086046c89d806d041e0854495803d0c6603cc22e8740802b02a400a801d801204c200ac0150112010c00e802b03fa0c347de80d5189a061c0b785cb1b290076021801504fa015c00e804d1609007602191f1063a013406e80e8802b009c0444011808a3f9c040400d87c602a2004c20f04fa015c1fa91f1018203541fd8003065600442518401000e00349d2806d005207c40ff814500d20054266801d036e010c1eb8008803b09f444a8103067a03442cc8209049e06cc0338bb6802b039c19e80ab036e0a82006c007083210740068015003a4274058820d00521a4c88e40b1800e139c014d3a5041e01b402b890d0496189c01440118006083c058827d0946197405a80bd274a004400281a3029e0202058c27d0cba128c200818d25ce01cc561833d05b211cc0a54011880201cc561833d067606cc16c829f00222edc1fa806681570cf4049877f1585029e0a4814d051631aa030c061016d029639e802a812b08640394093912a00aa048c3950551021e0468cc2805300a406493090015020616a8fbd008501f603e832f00d901de03983950726014403b804280eb0b64021407384160b6c021406f8042010a035c0db05161662034c1a709ce01aa021c06900de010a034c06900e628f40039073061a02ac036835100e23612039c0ab03ea01a40038a57121a01d4039808680eb01a418f8007121a295c05581f508be0e42039c06f045d01a60398139010201cc50d806900ea1b040378716810309f452b810700e701a40408a3d00e601d403788670ff1020613e80810226250c034807505c6295a039c069099a133c03980930cc101ce034807300ea28f4048809512e60f62048c06900ea01bc51e87330f7a1d840fc8661147a295c0ea89c2810301a404084cd099e0564048809381b2191c52840918cc2020603a806f14ae01a495687b70fa60bc2039ca5700d207b403a806f09ba50243db87d301020a5c17880731479020603493df00eb03bc0348a570122021c0fb8991026d01a64a98991026601a40378075147a254c361807102ad01d6034813300de254c13e8a07018e468437887d705e2295a01ac035006d01be52b806f015501ce13e811280df03bc039800714b201bc5278a3d0faa01b4107829b00ea03242738a5080e71124525844f13ca291a037c44914ae01bc0368a4b13ca12fa037c44f148d003e3c7880f00da001c285800f00e6002c01986bb00dd01ce359806f019e1fdc10e827d01e101be0f78071254a402402c8abb08ca029a007c06d000e2d0c54680b900922cd40f786b50c7a09f451185bf27aa08740a38af50bd62cb2003c6c900de3fec0e38007220e302c266846720e6219c0078135078500f6596803d018a02ca004c009164e2cd40408a5080df001c883808903a6000c15d40078146001a007c20f00de01b2003c0cb00e619a410791070192133405286c900da064c003806f0126045405892b9001e0e3208ac05700921b0c107806d02421f6c54681430281024e02b832d14e6186c1c688270055001e88380c900da04843c7908707fe001c08a815b0126016a0adc06d02421aec9b580c5019d045604980b880df0324090806e80e7032c10791070192133405286c90c2e19dc322864300da048408a824501c601be02b806f071e012405c8ab700e5038e3c7908701c6098208ad1070192083c03681210d9219dc32186450c2e0b64003806f0f1e421c07190d9031a0982071c0e304fa0cea065c0a50d92441c3ea8c0b0a4207240e5917d0cfa19ec8c3860d02ea032c251942527861aa403680c9041e01bc0908007059e43bc168818b0fb6299a065c60d0cf605d48c384a9245e21fc354811500da0324107806f0242001c7a59215059e032a052c0a30f410236197896280a7014c18b80a480fb023418b807c813301c404c415984c600aa0abc1f107221d6c380883b27d105165a1805700da002c01981f1065a051458c80f90a49051603689e514de2cba04fc123041d003e007809e8003003c000413b801e2bca018c00f006100fe007803e8263003c151412d801e058a08ec00f0509045600782568137003c04d4107801e089a07fc00f112d03e6007867881e7003c0f540ef801e077a075c00f073103a600781c281cb003c0e040d7801e06ea06ac00f112503060078872816f003c86040af801e15ea054c00f0b01029600789a48143003c4d04099801e0352048c00f016d021e007895480d3003c5354063801e259202dc00f00c501660078a8a80ab003c5b14053801e2a52027c00f144101260078b3e8087003c52a403d801e2caa019c00f168100b60078b328057003c0b24019801e099200bc2b90085003e00b8577001e00cc01e8523038e013c2ba8019282a17a42f89073067617dc8ec819503ae) (ReplayFast.packedGroup 6 0x98c020402984c600b200ec2b3003900261318028800f002400340118566004202ac04300d6001a027c2630425012e13f804280030004748404984c61e72023c001111901161318bce807b47c40034037853e010a01ac2cb008500ce1278006806309bc003402f825e010a015c0010479009600082388043000474940198002399200bc02502fa2ad404c80a080070004001400d82aa09cc13a8090800700e4724400181460004001804d0101000600b8001001a0014021800300760b62006c001002e010c001803b03d20b62000c00b002e010c130800d22aa000200bc003007e0acc01083c504c200ec06080170032030a010c0030076097200dc0fb00550006000803f00762d1200cc23307063abc2b48895145a1ce46598fe0802f005c001c00b0005004e48683908007006c021804d004202a406a802f04da00640018073002605ac0848288805f006c0108a690079006e00d802f007e02a40189067080500c6159804d00360b2c0178095001a0112017c2b3015200841fa91f1001200348aa80d70251006e010801b009a0b6c01780a900260354121824d006900be010803f003609f402682db053a02a4009802f00c2008a017c057007e00cc11b802e8037013416d800f0566008401f80a907c6006c00483f523e200dc11b80311b0900de33e812b01d20732019c13f111e00da010c03300420d2c023810b042a03f41304047804200ac0aa8033008600fc02684b30c6500ce01082cd05960acc01f802b001a0cc40aa8049008e06dc025919b006628fa025c03f1689012601082b3059a0b2c006802b02aa00fc04a919b0859011e010834b059a0b2c015833102aa03540548395072600fc0238a3f022e28a4460847312d22cdc94e8065086e20ac81985eb055a10c48a5404780420acc166800d00560554022c03f23362d12019c8c10c0e11cc09e848d04b2326c44580668043008401980110039008602280210066010400980a8808300ac8cf869503fa421c00784a701a605c402a400380060102010c04d00820084022cfeb007b00fc0814021805600cc010803d008a4ca201ec02b015203048188234806b01e41444033809a01ca016c04900da011c02d8007008e01c4197803500560164063850b009600f4027850b00961334016937500ba037c01940598b760cbc038803508c61af4016815d00b20cc404f8042805b142c02584cd00ba032426f84d3006600b48c3856a80bb133410b802d099e083a027c5110f621edc82d86ef075a0272023c0070b7e00f49b9806d065e011c35e803d0056013c021805f061a22843f387b921ea133402e850b009626ac164812b0816039202fc50b009627c42668511218a2282023c04700550176285812c808f0174023804f80da0cbc285804f066202ec088404f800e1c4422880ce808f0174228806d000e1c44197804300be0ce40278047010a048c5b581b080bf0174021845100da0cbc00385bf00be083c13b812311421f9c3ee87df0e0a416c3a28c69037e09a4135821b04660904163828d06821c7c08c405f808601b435e803d10a6083a02ec03d000e16fc9b94055866206244cf405384fa001a028c055065e028200ac01508a2021a027c043023e0c9c023c02f0022096a020c04312660044039403d83e601b2003c007143e013c078806d05c6288a003ca2300da013c0038a250d6a03c46078abb065e287450c89e508ca285a014c0c7208e259c0ee807101d9009e06385bf0e6e416c37887cf23420bc442489a2802700a412c80f500520304009826d145a024c65981fd0d31004e00e8029004e030401e855701020104009827d0a71004e097802b1966421c8cf81fd0d262f3c023827f0026094c5c48a0e8083002c01f8402807b002c01f80fe8053007409780f501aa0134040826103461d4c13d82fb032e067445781b90052467c90293a5022100a604086950d26034c5a88242803b010c05689328017156487b804d00e60eac080803b01520fec07a85590cb603340058393072a098405f80af018215940148619134e40cc14a801c805301dc02889a720660076100804280170cf400e80a907e20fec01591f100ae033401d83070ab2252c05b80bf015e035419d80f7014a0b64087829f105a035c08e8a37000e35b40f8807100160d849ae8124803b02a41fd802b0cb603d4014400b81f2002a00ac053065e0c64031400f807a068c0cf817f003a030400882cb01520cac02682e1001e0104253805f003e09f41f18261046a304404d808b0029010600484a3005609843c78152801f00f400e8011059602a460d88ff0012003c015403d803a030406a80a906560134008803d000e0024015824509ea306c071403d803a004416580a907ea0134253803d003e0e540cd403d977e091c06a85af0ae215a4250805d021a078200ec0a9003a00f4020805f07ea129c5df87ff271205ec27b405f8ad201740cf81990dc2129c0a882c0808302a401e802b0656013404082fb112900f60208102802b04a40d281268023010c02f8007061a004400690870056015c433800901ba2bda008c05f000e010c00680110276122457a820f00da07141b74011802a017c008808909ce0c1c26683c10236128c107806d007a121c59a8adf0059017e00880150112017c3708495094d017e25580110112068c456804b002a)) (q (ReplayFast.packedGroup 3 0x304130804501060082000c03b0001000e0038005007622fc006800b060e000a003c0050016014c00d83070076000e001820e800b01ec0ac80070016005c00280d1006600c410a803b0656024c06a835f067600bc025871f02d21ba48518047041d001e1af8159002e00ec01a80130002001c00f401380ae0c1c10d8061012e004c9718024802f002c00b830f00760cac0ac804107ea02ac1af833b00ea00dc053805500ce0a2c5db803304c1005e02b803b060e002c0ac8041000e0fd401e894101d61d6c3938025005600e411180168083002c01d8095041d00a60148050801b0acc006401b84c6006c021402d8086) (q (ReplayFast.packedGroup 2 0x4002908700a6002401480030102042c00583f5000e01bc01692e700020014843832b04c208fc07080d7020a013a005c00500a600040058049004500260008018800f00a403e8015004e26740468008800b013400093a50031000e039800180060814195803b000a014c00083950726000c00785210cfa) (ReplayFast.packedGroup 0 0x15200fc0268003000a0004008801c800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29383 : (runProg 6 (evenMask 217) (s29383,get4 s29383 0) p29383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h58 h76 h82 h84 h86 h88 h94 h102 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29383 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3939 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),Z5419,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u116 Z1864 116),(R (R Z6216 u44 44) u82 82),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2953 113),(R Z7111 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4590 u38 38) u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5608 u38 38) u102 102),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6458,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u63 Z3233 63),(R (R (R Z7273 u44 44) u82 82) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4850 u38 38) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,(R Z5769 u106 106),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6672 u58 58),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3434,(R Z7637 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z676,(R (R (R Z5021 u38 38) u76 76) u102 102),Z676,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6002 u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),(R Z6862 u58 58),(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩,⟨Z3670,(R (R Z7781 u58 58) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4106 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R (R Z5478 u38 38) u102 102),Z935,Z935⟩,⟨Z1923,Z6270,Z1923,Z1923⟩,⟨(R u63 Z3037 63),(R Z7144 u58 58),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4624 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1265,(R (R Z5663 u38 38) u102 102),Z1265,Z1265⟩,⟨Z2241,(R Z6518 u94 94),Z2241,Z2241⟩,⟨(R u127 Z3255 127),(R Z7338 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z472,(R (R Z4875 u38 38) u102 102),Z472,Z472⟩,⟨Z1407,(R (R (R Z5799 u38 38) u102 102) u106 106),Z1407,Z1407⟩,⟨(R Z2504 u104 104),Z6719,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3495,(R (R Z7668 u44 44) u104 104),Z3495,Z3495⟩⟩,⟨⟨Z712,(R Z5051 u76 76),Z712,Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6070,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2753,(R Z6905 u82 82),Z2753,Z2753⟩,⟨Z3724,(R (R Z7829 u58 58) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4172,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1037,Z5538,Z1037,Z1037⟩,⟨Z2036,Z6326,Z2036,Z2036⟩,⟨(R u63 Z3140 63),(R Z7178 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,(R Z4724 u124 124),Z300,Z300⟩,⟨Z1300,(R Z5710 u106 106),Z1300,Z1300⟩,⟨Z2340,(R Z6575 u104 104),Z2340,Z2340⟩,⟨(R u63 Z3272 63),(R Z7390 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4917 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1452,(R (R Z5815 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2533 113),(R (R Z6759 u44 44) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3560,(R (R Z7698 u94 94) u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z737 15),Z5122,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,Z6112,Z1765,Z1765⟩,⟨(R u63 Z2826 63),Z6995,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4478 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5569 u106 106),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2102,(R Z6423 u104 104),Z2102,Z2102⟩,⟨(R Z3198 u58 58),(R Z7234 u82 82),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z349,Z4767,Z349,Z349⟩,⟨Z1345,(R Z5748 u124 124),Z1345,Z1345⟩,⟨Z2367,(R (R Z6635 u44 44) u104 104),Z2367,Z2367⟩,⟨Z3359,(R Z7577 u58 58),Z3359,Z3359⟩⟩,⟨⟨(R Z591 u44 44),(R Z4986 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1504,(R Z5864 u124 124),Z1504,Z1504⟩,⟨(R u49 Z2610 49),(R Z6824 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,(R Z7743 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,(R Z6170 u82 82),Z1817,Z1817⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z7057 u94 94),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4024 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z5431,Z811,Z811⟩,⟨(R Z1892 u38 38),(R (R Z6230 u58 58) u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2961,(R Z7118 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4598 u38 38) u102 102),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5621 u38 38) u102 102),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2212 u44 44),Z6470,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3239 63),(R (R Z7278 u44 44) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1395,Z5783,Z1395,Z1395⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6684 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,(R (R Z7642 u58 58) u94 94),Z3452,Z3452⟩⟩,⟨⟨Z690,(R (R (R Z5025 u38 38) u76 76) u102 102),Z690,Z690⟩,⟨(R Z1627 u24 24),Z6016,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6873 u58 58),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3696,(R (R Z7798 u44 44) u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z35,Z4132,Z35,Z35⟩,⟨(R Z965 u84 84),(R Z5504 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1989,Z6278,Z1989,Z1989⟩,⟨(R u127 Z3062 127),(R (R Z7153 u44 44) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4654 u106 106),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1282,(R (R Z5674 u38 38) u102 102),Z1282,Z1282⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z6532 u58 58) u94 94),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3259 127),(R (R Z7348 u44 44) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z483,Z4882,Z483,Z483⟩,⟨(R u20 Z1411 20),(R (R Z5803 u38 38) u102 102),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2512 49),Z6736,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3512,(R Z7673 u44 44),Z3512,Z3512⟩⟩,⟨⟨(R Z720 u94 94),Z5090,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6082 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6912 u44 44) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3739,(R Z7844 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4344 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1046 u22 22),(R Z5544 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2040,Z6334,Z2040,Z2040⟩,⟨(R u127 Z3154 127),(R (R Z7187 u58 58) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4743 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1314 u58 58),(R (R (R Z5718 u38 38) u102 102) u106 106),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2345,(R Z6599 u58 58),Z2345,Z2345⟩,⟨(R u127 Z3293 127),Z7424,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4966 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1473,(R Z5826 u124 124),Z1473,Z1473⟩,⟨(R u113 Z2538 113),(R Z6772 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3575,(R (R (R Z7713 u44 44) u94 94) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z743 79),Z5134,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1791,Z6130,Z1791,Z1791⟩,⟨(R u127 Z2841 127),(R (R Z7021 u58 58) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3816⟩⟩,⟨⟨⟨Z141,(R (R Z4517 u38 38) u102 102),Z141,Z141⟩,⟨(R Z1153 u24 24),Z5580,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,(R Z6430 u44 44),Z2108,Z2108⟩,⟨Z3209,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z376 u24 24),(R Z4819 u106 106),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1366,(R (R Z5753 u38 38) u102 102),Z1366,Z1366⟩,⟨Z2384,(R Z6647 u104 104),Z2384,Z2384⟩,⟨Z3378,(R Z7590 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z634 15),(R Z4991 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1512,(R Z5911 u94 94),Z1512,Z1512⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6830 u94 94),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3635,(R Z7750 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5162 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1825,(R Z6186 u82 82),Z1825,Z1825⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z7067 u58 58),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4072 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5455 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z6242,Z1897,Z1897⟩,⟨(R Z3013 u124 124),(R (R Z7123 u44 44) u94 94),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4606 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1241,Z5643,Z1241,Z1241⟩,⟨Z2219,(R Z6490 u58 58),Z2219,Z2219⟩,⟨(R u63 Z3247 63),(R (R (R Z7286 u44 44) u58 58) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4865,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1399 20),(R (R Z5791 u38 38) u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2477 u44 44),Z6696,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3460,Z7650,Z3460,Z3460⟩⟩,⟨⟨Z695,(R Z5030 u76 76),Z695,Z695⟩,⟨(R Z1631 u24 24),Z6030,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2732 113),(R Z6880 u58 58),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3703,(R Z7810 u44 44),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4146,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z972 20),(R Z5514 u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2019,(R Z6291 u58 58),Z2019,Z2019⟩,⟨(R (R Z3093 u52 52) u58 58),(R Z7158 u44 44),(R (R Z3093 u52 52) u58 58),(R (R Z3093 u52 52) u58 58)⟩⟩,⟨⟨Z275,Z4680,Z275,Z275⟩,⟨Z1287,(R (R Z5679 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2318,(R Z6550 u44 44),Z2318,Z2318⟩,⟨Z3264,(R Z7355 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z506 u76 76),(R Z4899 u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1421,(R (R Z5807 u38 38) u102 102),Z1421,Z1421⟩,⟨(R u113 Z2525 113),(R Z6741 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3522,(R (R Z7681 u44 44) u58 58),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z726 15),Z5102,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1735 u38 38),Z6094,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2781,Z6961,Z2781,Z2781⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4426,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1053 86),(R (R Z5554 u38 38) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2050,(R Z6348 u58 58),Z2050,Z2050⟩,⟨(R u127 Z3165 127),(R (R Z7222 u44 44) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4749 u76 76) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1330,(R (R Z5722 u38 38) u102 102),Z1330,Z1330⟩,⟨Z2351,(R Z6610 u44 44),Z2351,Z2351⟩,⟨(R u127 Z3300 127),(R Z7448 u44 44),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4972 u76 76) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,(R Z5833 u124 124),Z1493,Z1493⟩,⟨(R u49 Z2548 49),Z6781,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3598,(R (R Z7718 u44 44) u94 94),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5139 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1799,(R Z6150 u44 44),Z1799,Z1799⟩,⟨(R u127 Z2850 127),(R Z7041 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3828⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4527 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 Z1159 88),(R (R Z5589 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2131 u106 106),Z6436,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3217,(R (R (R Z7247 u58 58) u82 82) u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u88 Z382 88),(R Z4831 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1375,(R (R Z5757 u38 38) u102 102),Z1375,Z1375⟩,⟨(R Z2397 u106 106),(R Z6655 u44 44),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3397,(R Z7611 u58 58),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z648 79),(R Z5004 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1525 u22 22),Z5966,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2635 113),(R (R Z6838 u58 58) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3642,(R Z7758 u58 58),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z764 15),(R Z5170 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u116 Z1847 116),(R Z6194 u82 82),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z7095,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z889 u22 22),(R (R Z5473 u38 38) u102 102),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1918 u102 102),Z6258,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7132 u44 44),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1260,(R (R Z5654 u38 38) u102 102),Z1260,Z1260⟩,⟨Z2236,(R Z6510 u94 94),Z2236,Z2236⟩,⟨(R u127 Z3251 127),(R Z7331 u58 58),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z455,(R (R Z4871 u38 38) u102 102),Z455,Z455⟩,⟨(R u20 Z1403 20),(R (R Z5795 u38 38) u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2493,(R Z6711 u58 58),Z2493,Z2493⟩,⟨Z3467,(R Z7660 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z704,(R (R Z5034 u76 76) u124 124),Z704,Z704⟩,⟨Z1659,Z6050,Z1659,Z1659⟩,⟨(R u113 Z2743 113),(R Z6890 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3716,(R (R Z7822 u58 58) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4162 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u52 52),Z5528,(R (R (R u20 Z992 20) u24 24) u52 52),(R (R (R u20 Z992 20) u24 24) u52 52)⟩,⟨(R Z2027 u104 104),(R Z6306 u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z3097 u44 44) u52 52) u58 58),(R (R Z7166 u44 44) u58 58),(R (R (R Z3097 u44 44) u52 52) u58 58),(R (R (R Z3097 u44 44) u52 52) u58 58)⟩⟩,⟨⟨(R u86 Z285 86),Z4708,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1293,Z5704,Z1293,Z1293⟩,⟨Z2328,Z6562,Z2328,Z2328⟩,⟨(R u63 Z3268 63),(R (R Z7378 u44 44) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4910 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5811 u38 38) u102 102),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2529 113),(R Z6747 u58 58),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3543,(R (R Z7690 u94 94) u104 104),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z731 15),Z5112,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6104 u82 82),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2800 u102 102),(R Z6981 u58 58),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4444 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5558 u38 38) u102 102),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2056 u38 38),(R Z6408 u94 94),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z3185,(R Z7229 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z341 79),Z4757,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5730 u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2358,(R Z6626 u58 58),Z2358,Z2358⟩,⟨Z3321,(R (R Z7473 u58 58) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z587 u44 44),(R Z4979 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1497 u94 94),(R (R Z5845 u106 106) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6819,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3615,(R (R (R Z7726 u44 44) u58 58) u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z751 79),Z5149,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1812,Z6162,Z1812,Z1812⟩,⟨(R Z2880 u52 52),(R (R Z7048 u44 44) u82 82),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3832⟩⟩,⟨⟨⟨Z163,Z4542,Z163,Z163⟩,⟨Z1167,(R Z5601 u106 106),Z1167,Z1167⟩,⟨Z2141,(R Z6448 u58 58),Z2141,Z2141⟩,⟨(R Z3226 u94 94),(R (R Z7260 u44 44) u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4842 u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1382,Z5763,Z1382,Z1382⟩,⟨Z2401,Z6668,Z2401,Z2401⟩,⟨Z3418,(R Z7632 u58 58),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5010 u76 76) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5990,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R u116 Z2694 116) u124 124),Z6844,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,⟨Z3661,(R Z7765 u58 58),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z768 15),Z5187,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u116 Z1854 116),(R (R Z6207 u82 82) u104 104),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2943 113),(R Z7107 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3980,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),(R (R Z5422 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1866 u104 104),(R Z6218 u82 82),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7113 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4592 u38 38) u102 102),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1217 88),(R (R Z5617 u38 38) u102 102),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2189,Z6462,Z2189,Z2189⟩,⟨(R u63 Z3234 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4857 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1392,(R Z5770 u106 106),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6674 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3436,(R (R Z7638 u44 44) u94 94),Z3436,Z3436⟩⟩,⟨⟨Z683,(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),Z683,Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6003 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R Z6864 u44 44) u104 104),(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩,⟨Z3686,(R Z7786 u58 58),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4108 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z960,(R (R (R Z5479 u38 38) u102 102) u124 124),Z960,Z960⟩,⟨Z1977,Z6272,Z1977,Z1977⟩,⟨(R u127 Z3056 127),Z7146,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4632,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1267,Z5671,Z1267,Z1267⟩,⟨Z2273,(R Z6526 u94 94),Z2273,Z2273⟩,⟨(R u127 Z3256 127),Z7341,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z475,Z4879,Z475,Z475⟩,⟨(R u20 Z1408 20),(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2505 u104 104),Z6721,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3496,(R Z7669 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z715,(R (R Z5052 u76 76) u124 124),Z715,Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6075 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2755,(R (R Z6906 u82 82) u94 94),Z2755,Z2755⟩,⟨Z3733,(R (R Z7832 u58 58) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4176,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,Z5539,Z1038,Z1038⟩,⟨Z2037,Z6328,Z2037,Z2037⟩,⟨(R u127 Z3151 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4733 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1302,Z5712,Z1302,Z1302⟩,⟨Z2342,Z6580,Z2342,Z2342⟩,⟨(R u63 Z3273 63),(R (R Z7391 u44 44) u58 58),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4952 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1468,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1468,Z1468⟩,⟨(R u113 Z2534 113),(R Z6762 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3561,(R (R Z7705 u94 94) u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z739 15),(R Z5125 u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1787,Z6118,Z1787,Z1787⟩,⟨(R u127 Z2834 127),(R Z6996 u44 44),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4480 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,(R Z5571 u106 106),Z1129,Z1129⟩,⟨Z2104,(R Z6424 u104 104),Z2104,Z2104⟩,⟨(R Z3200 u58 58),(R Z7236 u82 82),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z353,Z4799,Z353,Z353⟩,⟨Z1356,Z5749,Z1356,Z1356⟩,⟨(R Z2370 u38 38),(R (R Z6636 u44 44) u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3372,(R (R Z7581 u94 94) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z618,(R Z4987 u76 76),Z618,Z618⟩,⟨Z1506,(R Z5869 u124 124),Z1506,Z1506⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6827,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3620,(R Z7747 u58 58),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5159 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1818,(R Z6174 u82 82),Z1818,Z1818⟩,⟨(R (R Z2885 u24 24) u52 52),Z7058,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5443,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),(R (R Z6231 u58 58) u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2998,(R Z7119 u94 94),Z2998,Z2998⟩⟩,⟨⟨Z194,(R (R Z4600 u38 38) u102 102),Z194,Z194⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5622 u38 38) u102 102),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2214 u44 44),(R Z6474 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3241 63),(R (R Z7282 u58 58) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4861 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1396 20),(R Z5788 u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2454,(R (R Z6686 u44 44) u58 58),Z2454,Z2454⟩,⟨Z3454,(R Z7645 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z691,(R (R (R Z5026 u38 38) u76 76) u102 102),Z691,Z691⟩,⟨(R Z1628 u24 24),(R Z6026 u58 58),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6874 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3697,(R Z7799 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4136,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z5509,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2001,Z6280,Z2001,Z2001⟩,⟨(R u127 Z3063 127),(R Z7154 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4656 u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1283,(R (R Z5676 u38 38) u102 102),Z1283,Z1283⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6535,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3260 127),(R Z7349 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z484,(R (R Z4887 u106 106) u124 124),Z484,Z484⟩,⟨(R u20 Z1412 20),(R (R Z5804 u38 38) u102 102),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2515 49),(R Z6737 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3514,(R Z7677 u58 58),Z3514,Z3514⟩⟩,⟨⟨(R Z721 u94 94),Z5091,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1712,(R Z6084 u44 44),Z1712,Z1712⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6916 u58 58) u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3741,(R (R Z7845 u44 44) u58 58),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4356,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1048 u22 22),(R (R Z5551 u38 38) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2047,Z6336,Z2047,Z2047⟩,⟨(R u127 Z3162 127),(R Z7190 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4744 u76 76) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1317,(R (R Z5719 u38 38) u102 102),Z1317,Z1317⟩,⟨Z2347,(R Z6600 u58 58),Z2347,Z2347⟩,⟨(R u127 Z3294 127),(R Z7427 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4968 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,Z5827,Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R Z6774 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3578,(R (R Z7714 u94 94) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z744 79),Z5135,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,Z6136,Z1796,Z1796⟩,⟨(R u127 Z2846 127),(R Z7027 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3817⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4518 u38 38) u102 102),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z1154 u24 24),Z5581,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2109,(R Z6431 u44 44),Z2109,Z2109⟩,⟨Z3211,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z377 u24 24),Z4822,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1369,(R (R (R Z5754 u38 38) u102 102) u106 106),Z1369,Z1369⟩,⟨Z2390,(R (R Z6649 u58 58) u104 104),Z2390,Z2390⟩,⟨Z3380,(R Z7592 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1513,(R Z5951 u58 58),Z1513,Z1513⟩,⟨(R u113 Z2632 113),(R (R Z6832 u94 94) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3637,(R Z7752 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1831,(R Z6188 u82 82),Z1831,Z1831⟩,⟨(R u116 Z2896 116),Z7070,(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4078 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z6246,Z1911,Z1911⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z7126 u94 94),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4608 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1248,(R Z5648 u124 124),Z1248,Z1248⟩,⟨Z2223,(R Z6494 u94 94),Z2223,Z2223⟩,⟨(R u127 Z3248 127),(R (R Z7289 u58 58) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4868 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,(R (R Z5792 u38 38) u102 102),Z1400,Z1400⟩,⟨Z2478,(R Z6699 u58 58),Z2478,Z2478⟩,⟨Z3462,(R Z7651 u58 58),Z3462,Z3462⟩⟩,⟨⟨Z696,(R Z5031 u76 76),Z696,Z696⟩,⟨(R u88 Z1649 88),(R Z6034 u82 82),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2733 113),(R Z6883 u58 58),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3706,(R (R Z7811 u44 44) u58 58),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4152,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z973 20),(R Z5519 u124 124),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2022,(R Z6292 u58 58),Z2022,Z2022⟩,⟨(R (R Z3094 u44 44) u58 58),(R Z7162 u58 58),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u86 Z276 86),Z4692,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1288,(R Z5692 u106 106),Z1288,Z1288⟩,⟨Z2319,(R Z6551 u44 44),Z2319,Z2319⟩,⟨(R u63 Z3265 63),(R Z7357 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4900,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5808 u38 38) u102 102),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2526 113),Z6742,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3524,(R Z7684 u58 58),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z727 15),Z5105,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1736,(R Z6098 u58 58),Z1736,Z1736⟩,⟨(R u86 Z2788 86),(R Z6970 u58 58),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4428,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1057 86),(R (R Z5555 u38 38) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2051 u38 38),Z6402,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u127 Z3166 127),(R (R Z7226 u58 58) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4754,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z5723 u38 38) u102 102) u124 124),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2352,(R Z6611 u44 44),Z2352,Z2352⟩,⟨Z3317,(R Z7463 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R Z562 u76 76),(R Z4975 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1494 u94 94),Z5834,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2551 49),Z6808,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3602,(R (R Z7722 u58 58) u94 94),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z748 79),Z5144,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1800,(R Z6151 u44 44),Z1800,Z1800⟩,⟨(R u127 Z2852 127),(R (R Z7042 u82 82) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3829⟩⟩,⟨⟨⟨Z159,Z4530,Z159,Z159⟩,⟨(R u88 Z1161 88),(R Z5596 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2133 u106 106),Z6442,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3220,(R (R Z7250 u82 82) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u88 Z385 88),(R Z4836 u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1376,(R (R Z5758 u38 38) u102 102),Z1376,Z1376⟩,⟨(R Z2398 u102 102),(R Z6656 u44 44),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3399,(R (R Z7617 u58 58) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z656 79),(R Z5007 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1526 u22 22),Z5979,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2636 113),(R Z6841 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3644,(R Z7759 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z765 15),(R Z5174 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1848,(R Z6198 u82 82),Z1848,Z1848⟩,⟨Z2912,(R Z7096 u94 94),Z2912,Z2912⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R (R (R Z5474 u38 38) u102 102) u106 106),Z917,Z917⟩,⟨(R Z1919 u102 102),Z6262,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3018,(R Z7136 u58 58),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1261,(R Z5656 u106 106),Z1261,Z1261⟩,⟨Z2237,(R Z6512 u94 94),Z2237,Z2237⟩,⟨(R u127 Z3252 127),(R Z7332 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z459,(R (R Z4872 u38 38) u102 102),Z459,Z459⟩,⟨Z1404,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1404,Z1404⟩,⟨(R Z2501 u104 104),(R Z6712 u58 58),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3488,(R Z7662 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z706,(R (R Z5037 u76 76) u106 106),Z706,Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6054,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),Z6891,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3718,(R (R Z7823 u44 44) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4164 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),Z5529,(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R Z2028 u104 104),Z6310,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3124,(R Z7169 u58 58),Z3124,Z3124⟩⟩,⟨⟨(R u86 Z287 86),Z4710,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1294,Z5706,Z1294,Z1294⟩,⟨Z2329,(R Z6566 u58 58),Z2329,Z2329⟩,⟨(R u63 Z3269 63),(R (R Z7382 u58 58) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4911 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5812 u38 38) u102 102) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2530 113),(R Z6752 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3553,(R (R Z7692 u44 44) u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z732 15),Z5115,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1761 u102 102),Z6106,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2806,(R (R Z6985 u94 94) u104 104),Z2806,Z2806⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4450,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5566 u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2083,Z6410,Z2083,Z2083⟩,⟨Z3186,(R Z7230 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4759 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5736 u106 106) u124 124),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2360,(R Z6628 u58 58),Z2360,Z2360⟩,⟨Z3324,(R Z7481 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R Z588 u44 44),(R Z4980 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1499,(R Z5855 u124 124),Z1499,Z1499⟩,⟨(R u113 Z2572 113),Z6820,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3616,(R Z7736 u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z752 79),(R Z5150 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,(R Z6166 u58 58),Z1813,Z1813⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z7049 u82 82),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3854⟩⟩,⟨⟨⟨Z174,(R (R Z4554 u38 38) u102 102),Z174,Z174⟩,⟨Z1181,Z5603,Z1181,Z1181⟩,⟨Z2143,(R Z6450 u94 94),Z2143,Z2143⟩,⟨(R Z3227 u94 94),(R (R Z7264 u58 58) u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R Z401 u104 104),Z4843,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1387,Z5764,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6669 u58 58),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,(R Z7633 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5012 u38 38) u76 76) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5991,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),(R Z6847 u58 58),(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩,⟨Z3663,(R Z7768 u58 58),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z786 79),Z5189,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u116 Z1858 116),(R Z6210 u82 82),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2946 113),Z7108,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4014 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z794 79),(R Z5424 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1871,(R Z6220 u82 82),Z1871,Z1871⟩,⟨(R u113 Z2956 113),Z7116,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4594 u38 38) u102 102) u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2204,(R Z6466 u104 104),Z2204,Z2204⟩,⟨(R u63 Z3235 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4858,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1393,(R (R Z5772 u106 106) u124 124),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6676 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3437,(R Z7639 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z688,(R (R (R Z5023 u38 38) u76 76) u102 102),Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6011 u44 44),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,(R (R Z6868 u58 58) u104 104),Z2700,Z2700⟩,⟨Z3690,(R Z7789 u44 44),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4110 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R (R Z5480 u38 38) u102 102),Z961,Z961⟩,⟨Z1978,(R Z6274 u44 44),Z1978,Z1978⟩,⟨(R u127 Z3057 127),(R Z7147 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z244,Z4638,Z244,Z244⟩,⟨Z1268,(R (R Z5672 u38 38) u102 102),Z1268,Z1268⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6530 u58 58) u94 94),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3257 127),(R Z7342 u58 58),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z478,Z4880,Z478,Z478⟩,⟨(R u20 Z1409 20),(R (R (R Z5801 u38 38) u102 102) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2510 49),(R Z6730 u58 58),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3508,(R Z7671 u104 104),Z3508,Z3508⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5054 u76 76) u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6078,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2774 u38 38),(R Z6907 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3735,(R (R Z7836 u44 44) u58 58),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4334 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u22 22),(R Z5540 u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2038,(R Z6330 u44 44),Z2038,Z2038⟩,⟨(R u127 Z3152 127),(R (R Z7183 u44 44) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4740 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1305,Z5716,Z1305,Z1305⟩,⟨Z2343,(R Z6584 u44 44),Z2343,Z2343⟩,⟨(R u63 Z3274 63),(R Z7397 u58 58),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1470,(R Z5817 u106 106),Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R (R Z6763 u58 58) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3564,(R (R Z7707 u44 44) u94 94),Z3564,Z3564⟩⟩,⟨⟨(R u15 Z741 15),Z5128,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1788,Z6122,Z1788,Z1788⟩,⟨(R u127 Z2837 127),(R (R Z7017 u44 44) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4500,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1150 u24 24),Z5574,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2105,Z6426,Z2105,Z2105⟩,⟨Z3201,(R (R Z7237 u58 58) u82 82),Z3201,Z3201⟩⟩,⟨⟨Z366,(R (R Z4804 u38 38) u102 102),Z366,Z366⟩,⟨Z1363,(R Z5750 u124 124),Z1363,Z1363⟩,⟨Z2377,(R Z6639 u104 104),Z2377,Z2377⟩,⟨Z3373,(R (R Z7583 u44 44) u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z621 15),(R Z4988 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1507,Z5870,Z1507,Z1507⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6828 u58 58),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3632,(R Z7748 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z758,(R (R Z5160 u38 38) u102 102),Z758,Z758⟩,⟨Z1819,(R Z6182 u82 82),Z1819,Z1819⟩,⟨(R u116 Z2886 116),(R Z7063 u44 44),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4038,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5445 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z6232 u58 58) u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z3009,(R Z7120 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4602 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R (R (R Z5623 u38 38) u102 102) u124 124),Z1235,Z1235⟩,⟨Z2217,(R Z6476 u44 44),Z2217,Z2217⟩,⟨(R u63 Z3242 63),(R (R Z7283 u44 44) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4863,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1397,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1397,Z1397⟩,⟨(R Z2475 u44 44),(R (R Z6687 u44 44) u58 58),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3456,(R Z7647 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z693,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z693,Z693⟩,⟨Z1629,(R Z6027 u58 58),Z1629,Z1629⟩,⟨(R u113 Z2727 113),(R Z6876 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3699,(R (R Z7802 u58 58) u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4138,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),Z5510,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2015,Z6286,Z2015,Z2015⟩,⟨(R Z3068 u124 124),(R Z7156 u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4660 u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1285,(R (R Z5677 u38 38) u102 102),Z1285,Z1285⟩,⟨Z2295,(R Z6543 u104 104),Z2295,Z2295⟩,⟨(R u127 Z3261 127),(R Z7351 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z491,(R Z4888 u106 106),Z491,Z491⟩,⟨Z1413,(R (R (R Z5805 u38 38) u102 102) u124 124),Z1413,Z1413⟩,⟨(R u49 Z2518 49),Z6738,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3517,(R Z7678 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5093 u38 38) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1733 u38 38),Z6086,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6920,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3746,(R (R Z7848 u44 44) u58 58),Z3746,Z3746⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4386 u38 38) u102 102),Z88,Z88⟩,⟨(R u86 Z1051 86),(R (R (R Z5552 u38 38) u102 102) u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2048,Z6342,Z2048,Z2048⟩,⟨(R u127 Z3163 127),(R (R Z7197 u44 44) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4747 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1318,(R (R Z5720 u38 38) u102 102),Z1318,Z1318⟩,⟨Z2348,(R Z6603 u104 104),Z2348,Z2348⟩,⟨(R u127 Z3298 127),(R Z7429 u44 44),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4969 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,(R Z5830 u124 124),Z1491,Z1491⟩,⟨Z2541,Z6777,Z2541,Z2541⟩,⟨Z3579,(R (R Z7716 u94 94) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z745 79),(R Z5136 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1797,Z6140,Z1797,Z1797⟩,⟨(R u127 Z2847 127),(R Z7029 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z4519 u38 38) u102 102),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u88 Z1156 88),Z5583,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2121,(R Z6432 u44 44),Z2121,Z2121⟩,⟨Z3214,(R (R Z7244 u82 82) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R Z378 u24 24),Z4823,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1370,(R (R Z5755 u38 38) u102 102),Z1370,Z1370⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6651 u58 58) u104 104),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3392,(R Z7596 u58 58),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z646 79),(R Z5001 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,Z5959,Z1516,Z1516⟩,⟨(R u113 Z2633 113),(R (R Z6834 u44 44) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3639,(R (R Z7753 u58 58) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5164 u38 38) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z6190 u82 82) u94 94),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z7071 u94 94),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4080 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5463,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,(R Z6250 u94 94),Z1912,Z1912⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z7127 u58 58) u94 94),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4610 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1256,(R Z5650 u124 124),Z1256,Z1256⟩,⟨Z2224,(R Z6495 u94 94),Z2224,Z2224⟩,⟨(R u127 Z3249 127),(R (R Z7292 u58 58) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R (R Z5793 u38 38) u102 102),Z1401,Z1401⟩,⟨(R Z2479 u44 44),(R Z6700 u58 58),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3463,(R Z7655 u44 44),Z3463,Z3463⟩⟩,⟨⟨Z697,(R Z5032 u76 76),Z697,Z697⟩,⟨(R u88 Z1650 88),Z6038,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2738 113),(R Z6884 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3708,(R Z7814 u58 58),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4154 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z978 20),(R (R Z5523 u38 38) u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2024 u104 104),Z6300,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z3095 u44 44) u52 52) u58 58),(R Z7163 u44 44),(R (R (R Z3095 u44 44) u52 52) u58 58),(R (R (R Z3095 u44 44) u52 52) u58 58)⟩⟩,⟨⟨(R u86 Z281 86),Z4694,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1289,Z5693,Z1289,Z1289⟩,⟨Z2326,(R Z6552 u44 44),Z2326,Z2326⟩,⟨(R u63 Z3266 63),(R Z7361 u58 58),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4901 u124 124),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R (R Z5809 u38 38) u102 102) u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2527 113),Z6744,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3536,(R Z7687 u58 58),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5106 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1737 u38 38),(R Z6100 u58 58),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u86 Z2794 86),(R Z6975 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4434 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1058 86),(R (R Z5556 u38 38) u102 102),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2052 u38 38),Z6404,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3175,(R (R Z7227 u82 82) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z335 79),Z4755,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5724 u38 38) u102 102),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2354,(R Z6612 u44 44),Z2354,Z2354⟩,⟨Z3318,(R Z7467 u58 58),Z3318,Z3318⟩⟩,⟨⟨Z579,(R Z4976 u76 76),Z579,Z579⟩,⟨(R Z1495 u94 94),(R Z5835 u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6817 u58 58),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3613,(R (R Z7723 u44 44) u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z749 79),Z5145,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R Z6152 u44 44),Z1808,Z1808⟩,⟨Z2855,(R Z7043 u82 82),Z2855,Z2855⟩,Z3830⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4532,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1162 88),Z5597,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2134 u106 106),Z6444,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3224,(R (R Z7252 u44 44) u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u88 Z391 88),Z4838,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1377,(R (R (R Z5759 u38 38) u102 102) u124 124),Z1377,Z1377⟩,⟨(R (R Z2399 u102 102) u106 106),Z6660,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3412,(R Z7622 u58 58),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z657 79),(R Z5008 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1553,Z5982,Z1553,Z1553⟩,⟨(R u116 Z2679 116),Z6842,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3645,(R Z7761 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z766 15),(R Z5175 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u116 Z1852 116),(R Z6202 u82 82),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u49 Z2932 49),(R Z7102 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z922 20),(R (R Z5475 u38 38) u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1920 u102 102),(R Z6266 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3024 63),Z7139,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4618 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1262,Z5659,Z1262,Z1262⟩,⟨Z2238,(R (R Z6514 u44 44) u94 94),Z2238,Z2238⟩,⟨(R u127 Z3253 127),Z7333,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z463,(R (R Z4873 u38 38) u102 102),Z463,Z463⟩,⟨(R u20 Z1405 20),(R (R (R Z5797 u38 38) u102 102) u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2502 u104 104),Z6713,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3491,(R Z7666 u58 58),Z3491,Z3491⟩⟩,⟨⟨Z708,(R Z5042 u76 76),Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6058 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6894 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3719,(R (R Z7825 u44 44) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4168,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),(R (R Z5533 u38 38) u102 102),(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨Z2029,Z6318,Z2029,Z2029⟩,⟨(R u63 Z3127 63),(R Z7172 u58 58),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u86 Z290 86),Z4712,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1296,(R Z5707 u124 124),Z1296,Z1296⟩,⟨Z2330,(R Z6567 u58 58),Z2330,Z2330⟩,⟨(R u63 Z3270 63),(R Z7387 u58 58),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z512,(R (R (R Z4912 u38 38) u76 76) u102 102),Z512,Z512⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5813 u38 38) u102 102),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2531 113),(R Z6754 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3557,(R Z7693 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z734 15),Z5116,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1762 u106 106),Z6107,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2814 63),(R (R Z6987 u44 44) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4456,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1112 86),(R Z5567 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2084,Z6416,Z2084,Z2084⟩,⟨Z3192,(R (R Z7231 u82 82) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z344 79),(R Z4761 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z5738,Z1341,Z1341⟩,⟨Z2361,(R Z6631 u104 104),Z2361,Z2361⟩,⟨Z3325,(R Z7571 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4982 u38 38) u76 76) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1501,Z5856,Z1501,Z1501⟩,⟨(R u113 Z2573 113),Z6821,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3617,(R Z7740 u58 58),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z753 79),Z5156,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1814,(R Z6167 u58 58),Z1814,Z1814⟩,⟨(R (R Z2882 u24 24) u52 52),(R (R Z7052 u58 58) u82 82),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3858⟩⟩,⟨⟨⟨Z180,(R (R Z4556 u38 38) u102 102),Z180,Z180⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5606 u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2145,(R Z6452 u94 94),Z2145,Z2145⟩,⟨(R Z3228 u94 94),(R (R Z7267 u44 44) u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z406,(R Z4847 u124 124),Z406,Z406⟩,⟨Z1388,Z5765,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6670 u58 58),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3432,(R Z7635 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z669,(R (R Z5014 u76 76) u106 106),Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5994,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z6851 u44 44),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3665,(R Z7775 u58 58),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z787 79),Z5191,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1859,(R Z6212 u82 82),Z1859,Z1859⟩,⟨(R u113 Z2947 113),Z7109,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4016 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z810 u76 76),Z5427,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1885,(R Z6226 u82 82),Z1885,Z1885⟩,⟨(R u113 Z2958 113),(R Z7117 u58 58),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4596 u38 38) u102 102) u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5619 u38 38) u102 102),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2211 u44 44),(R Z6467 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3237 63),(R (R (R Z7277 u58 58) u82 82) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4859 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1394,(R Z5773 u106 106),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6682 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3439,(R Z7641 u94 94),Z3439,Z3439⟩⟩,⟨⟨Z689,(R (R (R Z5024 u38 38) u76 76) u102 102),Z689,Z689⟩,⟨Z1606,(R Z6012 u44 44),Z1606,Z1606⟩,⟨(R u49 Z2706 49),Z6870,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3691,(R Z7797 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4114 u76 76) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),Z5499,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1980,(R Z6276 u44 44),Z1980,Z1980⟩,⟨(R u127 Z3061 127),(R Z7152 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z247,(R Z4652 u106 106),Z247,Z247⟩,⟨Z1280,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1280,Z1280⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z6531 u58 58) u94 94),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3258 127),(R Z7343 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z480,(R Z4881 u124 124),Z480,Z480⟩,⟨Z1410,(R (R Z5802 u38 38) u102 102),Z1410,Z1410⟩,⟨(R u49 Z2511 49),(R Z6731 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3510,(R (R Z7672 u58 58) u104 104),Z3510,Z3510⟩⟩,⟨⟨Z719,Z5088,Z719,Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6080,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2775 u22 22),(R (R Z6910 u82 82) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3737,(R Z7839 u58 58),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4336 u38 38) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1045 u22 22),(R (R Z5542 u38 38) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2039,(R Z6331 u44 44),Z2039,Z2039⟩,⟨(R u127 Z3153 127),(R Z7186 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1312 u58 58),(R (R Z5717 u38 38) u102 102),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2344,Z6588,Z2344,Z2344⟩,⟨(R u127 Z3292 127),(R Z7422 u58 58),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4962 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z5823,Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z6767,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3572,(R (R Z7712 u94 94) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5129 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,(R Z6126 u94 94),Z1789,Z1789⟩,⟨(R u127 Z2840 127),(R Z7018 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3813⟩⟩,⟨⟨⟨Z139,Z4512,Z139,Z139⟩,⟨(R Z1151 u24 24),Z5577,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2107,Z6428,Z2107,Z2107⟩,⟨Z3208,(R (R Z7238 u82 82) u94 94),Z3208,Z3208⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4817 u38 38) u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1364,Z5751,Z1364,Z1364⟩,⟨Z2378,(R Z6640 u104 104),Z2378,Z2378⟩,⟨Z3375,(R (R Z7587 u58 58) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4989 u76 76) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,Z5891,Z1510,Z1510⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6829 u94 94),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3633,(R (R Z7749 u44 44) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5161 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1822,(R Z6184 u82 82),Z1822,Z1822⟩,⟨(R u88 Z2889 88),Z7064,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4052 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5452 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),Z6234,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7121 u94 94) u104 104),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4604 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,(R (R Z5636 u106 106) u124 124),Z1236,Z1236⟩,⟨Z2218,Z6486,Z2218,Z2218⟩,⟨(R u63 Z3244 63),(R (R Z7285 u44 44) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4864,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1398,(R (R Z5790 u38 38) u102 102),Z1398,Z1398⟩,⟨(R Z2476 u44 44),(R (R Z6688 u44 44) u58 58),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3458,Z7648,Z3458,Z3458⟩⟩,⟨⟨Z694,(R (R (R Z5028 u38 38) u76 76) u102 102),Z694,Z694⟩,⟨(R Z1630 u24 24),(R Z6028 u58 58),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2731 113),(R (R Z6877 u44 44) u58 58),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3701,(R Z7807 u58 58),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4140,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R (R Z5512 u38 38) u102 102),Z969,Z969⟩,⟨Z2016,(R Z6290 u58 58),Z2016,Z2016⟩,⟨(R (R (R Z3092 u44 44) u52 52) u58 58),(R (R Z7157 u58 58) u104 104),(R (R (R Z3092 u44 44) u52 52) u58 58),(R (R (R Z3092 u44 44) u52 52) u58 58)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4676,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1286,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1286,Z1286⟩,⟨Z2300,Z6546,Z2300,Z2300⟩,⟨(R u127 Z3263 127),(R (R Z7352 u58 58) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z502,Z4898,Z502,Z502⟩,⟨(R u20 Z1414 20),(R (R Z5806 u38 38) u102 102),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2524 49),Z6740,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3521,(R Z7680 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R Z723 u94 94),Z5094,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1734 u38 38),Z6088,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6931 u58 58),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4388 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1052 86),(R (R Z5553 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2049,(R Z6346 u58 58),Z2049,Z2049⟩,⟨(R u127 Z3164 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4748 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1324,(R (R Z5721 u38 38) u102 102),Z1324,Z1324⟩,⟨Z2349,Z6608,Z2349,Z2349⟩,⟨(R u127 Z3299 127),(R Z7446 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4970 u38 38) u76 76) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,Z5832,Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R Z6778 u58 58),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3589,(R (R (R Z7717 u58 58) u94 94) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z746 79),Z5138,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1798,(R Z6143 u104 104),Z1798,Z1798⟩,⟨(R u127 Z2849 127),(R (R Z7030 u44 44) u58 58),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u20 Z155 20),(R (R Z4520 u38 38) u102 102),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u88 Z1158 88),Z5587,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2130 u106 106),Z6434,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3215,(R (R Z7246 u82 82) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4829 u38 38) u102 102),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1371,(R (R Z5756 u38 38) u102 102),Z1371,Z1371⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6654 u44 44),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3395,(R Z7604 u58 58),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5003 u38 38) u76 76) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1519,(R Z5962 u82 82),Z1519,Z1519⟩,⟨(R u113 Z2634 113),(R Z6835 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3641,(R Z7754 u44 44),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z763 15),Z5166,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1846,(R (R Z6192 u82 82) u94 94),Z1846,Z1846⟩,⟨(R u88 Z2900 88),(R Z7081 u58 58),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5464 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,Z6254,Z1913,Z1913⟩,⟨(R Z3016 u106 106),(R Z7130 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4612 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1259,Z5653,Z1259,Z1259⟩,⟨Z2229,(R (R Z6507 u94 94) u104 104),Z2229,Z2229⟩,⟨(R u127 Z3250 127),(R Z7296 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4870 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1402 20),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2492,(R Z6710 u58 58),Z2492,Z2492⟩,⟨Z3465,(R Z7659 u58 58),Z3465,Z3465⟩⟩,⟨⟨Z702,(R Z5033 u76 76),Z702,Z702⟩,⟨(R Z1655 u94 94),Z6042,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2739 113),Z6889,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3715,(R (R Z7818 u44 44) u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4156 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z984 20),(R Z5525 u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2025 u104 104),Z6302,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3096 u44 44) u52 52),(R Z7165 u44 44),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z284,Z4696,Z284,Z284⟩,⟨Z1290,(R Z5700 u124 124),Z1290,Z1290⟩,⟨Z2327,Z6556,Z2327,Z2327⟩,⟨(R u63 Z3267 63),(R Z7376 u58 58),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4902,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z5810 u38 38) u102 102),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2528 113),Z6746,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3542,(R Z7688 u94 94),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z730 15),Z5111,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6102 u82 82),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u86 Z2797 86),(R Z6977 u44 44),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4436 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1075,(R (R (R Z5557 u38 38) u102 102) u124 124),Z1075,Z1075⟩,⟨(R Z2053 u38 38),(R Z6406 u94 94),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3177,(R Z7228 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z340 79),Z4756,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1338 u82 82),Z5726,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2355,Z6616,Z2355,Z2355⟩,⟨Z3320,(R (R Z7469 u44 44) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z586,(R (R Z4977 u76 76) u124 124),Z586,Z586⟩,⟨(R Z1496 u94 94),Z5836,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z6818 u94 94),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3614,(R (R Z7725 u44 44) u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5148 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,Z6156,Z1809,Z1809⟩,⟨Z2859,(R (R Z7046 u82 82) u104 104),Z2859,Z2859⟩,Z3831⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4538,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 Z1165 88),(R (R Z5599 u38 38) u102 102),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2135,(R Z6446 u58 58),Z2135,Z2135⟩,⟨(R Z3225 u94 94),(R (R Z7256 u58 58) u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4840 u38 38) u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1381,(R (R Z5760 u38 38) u102 102),Z1381,Z1381⟩,⟨(R (R Z2400 u102 102) u106 106),Z6666,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3417,(R (R Z7626 u44 44) u58 58),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z658 79),(R Z5009 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5986 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 Z2685 116),(R Z6843 u44 44),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3654,(R (R Z7762 u44 44) u58 58),Z3654,Z3654⟩⟩,⟨⟨(R u15 Z767 15),Z5178,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1853,(R (R Z6206 u82 82) u104 104),Z1853,Z1853⟩,⟨(R u113 Z2940 113),(R Z7106 u58 58),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4096 u76 76) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z934,(R (R Z5477 u38 38) u102 102),Z934,Z934⟩,⟨(R Z1922 u102 102),(R Z6267 u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3025 63),(R Z7140 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4620 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1264,Z5660,Z1264,Z1264⟩,⟨Z2240,(R (R Z6516 u44 44) u94 94),Z2240,Z2240⟩,⟨(R u127 Z3254 127),(R Z7336 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z471,(R (R (R Z4874 u38 38) u102 102) u124 124),Z471,Z471⟩,⟨Z1406,(R (R (R Z5798 u38 38) u102 102) u106 106),Z1406,Z1406⟩,⟨Z2503,(R Z6714 u82 82),Z2503,Z2503⟩,⟨Z3493,(R Z7667 u104 104),Z3493,Z3493⟩⟩,⟨⟨Z710,(R Z5047 u76 76),Z710,Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6062,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2750,(R Z6896 u44 44),Z2750,Z2750⟩,⟨Z3722,(R (R (R Z7826 u44 44) u58 58) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4170,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5535 u106 106),Z1023,Z1023⟩,⟨Z2035,(R Z6323 u104 104),Z2035,Z2035⟩,⟨(R u63 Z3128 63),(R Z7176 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4716 u124 124),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1299,(R (R Z5708 u38 38) u102 102),Z1299,Z1299⟩,⟨Z2338,(R Z6574 u104 104),Z2338,Z2338⟩,⟨(R u63 Z3271 63),(R Z7388 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4913 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1447,(R (R (R Z5814 u38 38) u102 102) u124 124),Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3559,(R (R Z7696 u58 58) u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5118 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6110,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u63 Z2815 63),(R Z6994 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4468,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5568 u106 106),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2095,Z6420,Z2095,Z2095⟩,⟨Z3197,(R (R Z7233 u44 44) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z346 79),Z4763,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z5747,Z1343,Z1343⟩,⟨Z2364,(R (R Z6634 u44 44) u104 104),Z2364,Z2364⟩,⟨Z3326,(R Z7573 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4984 u76 76) u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1503,Z5863,Z1503,Z1503⟩,⟨(R u113 Z2575 113),(R Z6822 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3618,(R Z7741 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5157 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1815,(R Z6168 u58 58),Z1815,Z1815⟩,⟨(R Z2883 u24 24),Z7056,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4570,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5607,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2154,Z6454,Z2154,Z2154⟩,⟨(R Z3229 u94 94),(R (R Z7271 u58 58) u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u1 Z414 1),Z4848,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R Z5768 u106 106),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6671 u58 58),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3433,(R (R Z7636 u94 94) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z671,(R Z5016 u76 76),Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5995,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),(R Z6855 u58 58),(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩,⟨Z3668,(R (R Z7777 u44 44) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z788 79),(R Z5192 u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u116 Z1860 116),(R (R Z6214 u44 44) u82 82),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2952 113),Z7110,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29383 ok29383)
