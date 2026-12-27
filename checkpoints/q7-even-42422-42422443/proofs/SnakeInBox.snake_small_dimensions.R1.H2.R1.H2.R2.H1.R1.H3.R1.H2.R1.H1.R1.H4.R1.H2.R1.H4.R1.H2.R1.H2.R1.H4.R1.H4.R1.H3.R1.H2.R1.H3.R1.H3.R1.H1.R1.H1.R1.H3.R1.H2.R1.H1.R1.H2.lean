import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s20735 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116991675312308270) (lf 57349) (lf 57349)) (node (lf 1974447) (lf 91270471270436) (lf 1974447) (lf 1974447)) (lf 53332555817037) (lf 3342661)) (node (node (lf 13490004103) (lf 131953878499412) (lf 13490004103) (lf 13490004103)) (node (lf 109964384813188) (lf 127556637229126) (lf 109964384813188) (lf 109964384813188)) (lf 9076870068535266164902) (lf 900827137522073616)) (node (node (lf 12013756563) (lf 7231790284410349322248) (lf 12013756563) (lf 12013756563)) (node (lf 51132458688525) (lf 129757942218856) (lf 51132458688525) (lf 51132458688525)) (lf 7986896979) (lf 1008916280780783688)) (node (node (lf 123158188531856) (lf 1146892) (lf 123158188531856) (lf 123158188531856)) (lf 64327135043605) (lf 16779215068) (lf 7896125277042280857616))) (node (node (node (lf 1335435) (lf 981880382318870574) (lf 1335435) (lf 1335435)) (node (lf 6863008549520194945170) (lf 8117450188125295378468) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1585337444088905816) (lf 3162451)) (node (node (lf 7453250302387237781643) (lf 136352327729236) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8486466157489772093634) (lf 134154915053656) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7315742795) (lf 113262784528408)) (node (node (lf 3691192343) (lf 8560054936911655288840) (lf 3691192343) (lf 3691192343)) (lf 130305886822541) (lf 16443662517) (lf 136352529055828)) (node (node (lf 12282355879) (lf 8117477196528920117260) (lf 12282355879) (lf 12282355879)) (lf 1108004270018969750) (lf 3162371) (lf 109963242962968))) (node (node (node (lf 9463472261) (lf 136352328220792) (lf 9463472261) (lf 9463472261)) (node (lf 135801968418983) (lf 9003074047650059616292) (lf 135801968418983) (lf 135801968418983)) (lf 1990887) (lf 3514795)) (node (node (lf 1140973575) (lf 9150548940839411433544) (lf 1140973575) (lf 1140973575)) (node (lf 12101532535098123534344) (lf 7969939303522319876164) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 7584194667) (lf 12483723427)) (node (node (lf 14698111123) (lf 8707773004689676255240) (lf 14698111123) (lf 14698111123)) (lf 1071970524325265550) (lf 9150697582724241866934) (lf 79170474541072)) (node (node (lf 102816082649227) (lf 8117306064141126238228) (lf 102816082649227) (lf 102816082649227)) (lf 66526426865737) (lf 3440913) (lf 12885590040))) (node (node (node (lf 11208302727) (lf 1117024661063794800) (lf 11208302727) (lf 11208302727)) (node (lf 565315) (lf 111062083518506) (lf 565315) (lf 565315)) (lf 7852564549) (lf 3342709)) (node (node (lf 1224996691971768328) (lf 1008926169741606996) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 99740291179273090748661770) (lf 134153707094086) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16040911055) (lf 112163072270412)) (node (node (lf 1319063) (lf 90169349013516) (lf 1319063) (lf 1319063)) (lf 48933972369429) (lf 136905574121688) (lf 963869285968166928)) (node (node (lf 892965) (lf 111060607123476) (lf 892965) (lf 892965)) (lf 136354476007624) (lf 3162407) (lf 119852807913496)))) (node (node (node (node (lf 548869) (lf 105565599940654) (lf 548869) (lf 548869)) (node (lf 16174817425) (lf 8117333094534983532580) (lf 16174817425) (lf 16174817425)) (lf 6241869901) (lf 3293511)) (node (node (lf 900799099506311300) (lf 1008916280579457096) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 56630687948871) (lf 120959835799626) (lf 56630687948871) (lf 56630687948871)) (lf 13282160193960349040712) (lf 1008913528579162128)) (node (node (lf 1220629) (lf 8707529810309797806088) (lf 1220629) (lf 1220629)) (node (lf 59928551661581) (lf 8560280157574954451026) (lf 59928551661581) (lf 59928551661581)) (lf 16846332147) (lf 963882483530252364)) (node (node (lf 417827) (lf 127552744914956) (lf 417827) (lf 417827)) (lf 12618104419557713788950) (lf 1056887) (lf 1080943082922999824))) (node (node (node (lf 7158066364012550996100) (lf 8855446057362144362542) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929061901273685835922) (lf 8707755005684329529380) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1585337444088872992) (lf 3359063)) (node (node (lf 5167521805) (lf 1117015865776078944) (lf 5167521805) (lf 5167521805)) (node (lf 8486466157489704943750) (lf 7748524331441874059332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7181262891) (lf 119859854393368)) (node (node (lf 14429642899) (lf 107761266884616) (lf 14429642899) (lf 14429642899)) (lf 1062962225558880396) (lf 8121147479) (lf 1117012567442522202)) (node (node (lf 15503646887) (lf 120955675049996) (lf 15503646887) (lf 15503646887)) (lf 48934106603593) (lf 3227907) (lf 117659824472088))) (node (node (node (lf 10000375941) (lf 981894682009878600) (lf 10000375941) (lf 10000375941)) (node (lf 135252212596886) (lf 7969885243834116915238) (lf 135252212596886) (lf 135252212596886)) (lf 1925315) (lf 3211625)) (node (node (lf 9731956875) (lf 963882476215369804) (lf 9731956875) (lf 9731956875)) (node (lf 128107668906183) (lf 8117540277710028996676) (lf 128107668906183) (lf 128107668906183)) (lf 15906726093) (lf 927848737836482614)) (node (node (lf 981886983751221386) (lf 127552476479496) (lf 981886983751221386) (lf 981886983751221386)) (lf 102158438020455122562727954) (lf 66528306077785) (lf 1116971880478343184)) (node (node (lf 837765199679471754) (lf 1212436) (lf 837765199679471754) (lf 837765199679471754)) (lf 53332287234073) (lf 3375385) (lf 918844280247222296))) (node (node (node (lf 11208417415) (lf 1008911881861857334) (lf 11208417415) (lf 11208417415)) (node (lf 1614019) (lf 129753781469226) (lf 1614019) (lf 1614019)) (lf 7047274567) (lf 3506553)) (node (node (lf 9731940489) (lf 1117024657037197396) (lf 9731940489) (lf 9731940489)) (node (lf 129207314784459) (lf 120959835799626) (lf 129207314784459) (lf 129207314784459)) (lf 1974385) (lf 13087801428)) (node (node (lf 1237135) (lf 7969732107153134878732) (lf 1237135) (lf 1237135)) (lf 64327135158341) (lf 2056379) (lf 837769595913158672)) (node (node (lf 1360147563759878182) (lf 127553281785876) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 12765696388194831515674) (lf 3195179) (lf 1008923970718318616)))) (node (node (node (node (lf 1204357) (lf 105564793897006) (lf 1204357) (lf 1204357)) (node (lf 102816619602099) (lf 115459727441956) (lf 102816619602099) (lf 102816619602099)) (lf 6241820749) (lf 3195211)) (node (node (lf 10403029131) (lf 963882483328925772) (lf 10403029131) (lf 10403029131)) (node (lf 118211393167559) (lf 1900648) (lf 118211393167559) (lf 118211393167559)) (lf 136904835915977) (lf 95662008287256)) (node (node (lf 5704458261) (lf 90169080578056) (lf 5704458261) (lf 5704458261)) (lf 121509793849541) (lf 16577880243) (lf 113262784577614)) (node (node (lf 1466531) (lf 107761535320076) (lf 1466531) (lf 1466531)) (lf 119311441748119) (lf 1720445434587955310) (lf 102266258702360))) (node (node (node (lf 2483101701) (lf 109963646500936) (lf 2483101701) (lf 2483101701)) (node (lf 134702322458773) (lf 118758262374436) (lf 134702322458773) (lf 134702322458773)) (lf 15101296800) (lf 3391835)) (node (node (lf 79174300680324) (lf 8265060189303468556360) (lf 79174300680324) (lf 79174300680324)) (node (lf 40136939708425) (lf 8560199085085080240196) (lf 40136939708425) (lf 40136939708425)) (lf 15906726059) (lf 98967724777518)) (node (node (lf 963870385950048390) (lf 7305793433487435923464) (lf 963870385950048390) (lf 963870385950048390)) (lf 1695823) (lf 16712130791) (lf 783705503086870544)) (node (node (lf 1368201) (lf 8707836057283482812428) (lf 1368201) (lf 1368201)) (lf 66526963769431) (lf 3416479) (lf 12886425624))) (node (node (node (lf 13221666949) (lf 1008918478797406284) (lf 13221666949) (lf 13221666949)) (node (lf 138001260109995) (lf 107763548586026) (lf 138001260109995) (lf 138001260109995)) (lf 1089999768120737954) (lf 3441009)) (node (node (lf 13892706443) (lf 8265105227498765598796) (lf 13892706443) (lf 13892706443)) (node (lf 128106595131529) (lf 8560280149878373056580) (lf 128106595131529) (lf 128106595131529)) (lf 7584211023) (lf 109964250529864)) (node (node (lf 761869) (lf 8707836055084459556872) (lf 761869) (lf 761869)) (lf 1089990970954113218) (lf 136905775554793) (lf 9150368766067990708240)) (node (node (lf 8633913991695749628042) (lf 134150351650836) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 136904298930391) (lf 3391773) (lf 1080973869248479256))) (node (node (node (lf 1122313) (lf 112163072458828) (lf 1122313) (lf 1122313)) (node (lf 46734412161093) (lf 115461874925636) (lf 46734412161093) (lf 46734412161093)) (lf 16577798375) (lf 3359103)) (node (node (lf 1204243) (lf 6051162634893771505672) (lf 1204243) (lf 1204243)) (node (lf 8634004080183119200394) (lf 118761349382226) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1657395039200723048) (lf 123158390112352)) (node (node (lf 270353) (lf 7231889365801174908940) (lf 270353) (lf 270353)) (lf 64327672078421) (lf 16846250171) (lf 918839886764146704)) (node (node (lf 11745452175) (lf 8117513229723985657876) (lf 11745452175) (lf 11745452175)) (lf 121510733373595) (lf 3359031) (lf 1117024657037197336)))) (node (node (node (node (lf 1204359) (lf 900815588623450158) (lf 1204359) (lf 1204359)) (node (lf 133603213615283) (lf 7453367401470543560740) (lf 133603213615283) (lf 133603213615283)) (lf 14832853197) (lf 3359055)) (node (node (lf 13624270987) (lf 1008919579114340430) (lf 13624270987) (lf 13624270987)) (node (lf 118210990497927) (lf 120960372670546) (lf 118210990497927) (lf 118210990497927)) (lf 16175145161) (lf 13087801368)) (node (node (lf 12080816274) (lf 8707610875103090622472) (lf 12080816274) (lf 12080816274)) (lf 121509793849485) (lf 2007157) (lf 117660831105108)) (node (node (lf 98967120789636) (lf 108861046964236) (lf 98967120789636) (lf 98967120789636)) (lf 135804116066455) (lf 16779231470) (lf 1080959575597105176))) (node (node (node (lf 4630618117) (lf 109964049154120) (lf 4630618117) (lf 4630618117)) (node (lf 1098977826827436180) (lf 134151425392676) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 876647) (lf 3408225)) (node (node (lf 112159649513604) (lf 1008916274136907848) (lf 112159649513604) (lf 112159649513604)) (node (lf 57730333745221) (lf 120959433146436) (lf 57730333745221) (lf 57730333745221)) (lf 16846250155) (lf 107214061338670)) (node (node (lf 10330573015638421454856) (lf 7969885227341442498568) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 130855776895174) (lf 16577880247) (lf 105562780139536)) (node (node (lf 1908873) (lf 7305649324896429572116) (lf 1908873) (lf 1908873)) (lf 66526426882073) (lf 3211529) (lf 136351925075992))) (node (node (node (lf 4764803079) (lf 131953475846228) (lf 4764803079) (lf 4764803079)) (node (lf 137451504222362) (lf 107763548586026) (lf 137451504222362) (lf 137451504222362)) (lf 7047258149) (lf 3539313)) (node (node (lf 1187857) (lf 1117005965339295822) (lf 1187857) (lf 1187857)) (node (lf 8560262138234951729288) (lf 118760544075846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175194343) (lf 123158390063200)) (node (node (lf 221199) (lf 7969660049559096819724) (lf 221199) (lf 221199)) (lf 8929206034056095482002) (lf 1121531563521933528) (lf 900818891184865296)) (node (node (lf 352269) (lf 8117450179329202356244) (lf 352269) (lf 352269)) (lf 123159866687688) (lf 3473695) (lf 1008918473160097816))) (node (node (node (lf 40133852274697) (lf 131954281758832) (lf 40133852274697) (lf 40133852274697)) (node (lf 112713432342661) (lf 129755526299716) (lf 112713432342661) (lf 112713432342661)) (lf 16040911015) (lf 98965710462992)) (node (node (lf 12013707411) (lf 76974940848136) (lf 12013707411) (lf 12013707411)) (node (lf 51132458688581) (lf 129756868477016) (lf 51132458688581) (lf 51132458688581)) (lf 16175177961) (lf 918844288233209928)) (node (node (lf 6509830161) (lf 8117333081340843999244) (lf 6509830161) (lf 6509830161)) (lf 64327403610133) (lf 16846266589) (lf 1080969473349779472)) (node (node (lf 131403384971407) (lf 9002983966861419020308) (lf 131403384971407) (lf 131403384971407)) (lf 1126020867820175514) (lf 3547567) (lf 98967724130350))))) (node (node (node (node (node (lf 90117) (lf 7379517380278345973806) (lf 90117) (lf 90117)) (node (lf 1581201) (lf 7231889378995314442276) (lf 1581201) (lf 1581201)) (lf 6510321755) (lf 3162439)) (node (node (lf 9731907717) (lf 1117024661466447984) (lf 9731907717) (lf 9731907717)) (node (lf 112163408068740) (lf 129755660517446) (lf 112163408068740) (lf 112163408068740)) (lf 1908841) (lf 918841536031588368)) (node (node (lf 14161240211) (lf 81372987424776) (lf 14161240211) (lf 14161240211)) (node (lf 59928551710733) (lf 134156257230956) (lf 59928551710733) (lf 59928551710733)) (lf 8255332435) (lf 1117002671837872200)) (node (node (lf 303139) (lf 115458116829196) (lf 303139) (lf 303139)) (lf 102762089264516544363790356) (lf 16779149532) (lf 8265060158517142978576))) (node (node (node (lf 1597579) (lf 1008901980485746734) (lf 1597579) (lf 1597579)) (node (lf 8929061901273753084066) (lf 8707745998485074772004) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1585320401323098144) (lf 3195219)) (node (node (lf 1155085) (lf 1008923977160851542) (lf 1155085) (lf 1155085)) (node (lf 7896134315035445444742) (lf 134155183489116) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7315742763) (lf 13086916632)) (node (node (lf 5838675991) (lf 8707628889501600137224) (lf 5838675991) (lf 5838675991)) (lf 130306960629901) (lf 16712114357) (lf 1008923977362178134)) (node (node (lf 11745419399) (lf 8707773006888699510796) (lf 11745419399) (lf 11745419399)) (lf 1108003719927611542) (lf 3187075) (lf 112162266251288))) (node (node (node (lf 10000343173) (lf 918844287226576968) (lf 10000343173) (lf 10000343173)) (node (lf 135801968418967) (lf 7969759143044550311974) (lf 135801968418967) (lf 135801968418967)) (lf 1892547) (lf 3228003)) (node (node (lf 3154255887) (lf 8855446071655795523656) (lf 3154255887) (lf 3154255887)) (node (lf 119310502125765) (lf 8117513256112264724548) (lf 119310502125765) (lf 119310502125765)) (lf 7584194661) (lf 107214867447862)) (node (node (lf 12550627467) (lf 115457848393736) (lf 12550627467) (lf 12550627467)) (lf 50033618231379) (lf 2039929) (lf 981863889643962384)) (node (node (lf 129205167055019) (lf 8560027921910960783380) (lf 129205167055019) (lf 129205167055019)) (lf 48933972287513) (lf 3457297) (lf 123158187999256))) (node (node (node (lf 13355786375) (lf 900825490804768822) (lf 13355786375) (lf 13355786375)) (node (lf 581699) (lf 115460130095146) (lf 581699) (lf 581699)) (lf 7852564517) (lf 3252619)) (node (node (lf 9731956877) (lf 1080983764853276756) (lf 9731956877) (lf 9731956877)) (node (lf 99740291233316286277107722) (lf 8560262136579375169606) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16040911023) (lf 112163273834572)) (node (node (lf 1319055) (lf 7231862344203410636812) (lf 1319055) (lf 1319055)) (lf 51132995625029) (lf 2056435) (lf 1008905282241953808)) (node (node (lf 7315169293) (lf 7748542319452104507412) (lf 7315169293) (lf 7315169293)) (lf 1794139) (lf 3211559) (lf 123151745450008)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102266259013678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131954281660560) (lf 107763145932836) (lf 131954281660560) (lf 131954281660560)) (lf 53332555767885) (lf 3342663)) (node (node (lf 5033271307) (lf 1080973874617516104) (lf 5033271307) (lf 5033271307)) (node (lf 98530627489893313900199942) (lf 1720402) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13282196222757368004680) (lf 1080971122617221136)) (node (node (lf 1677893651) (lf 6272631650169745866760) (lf 1677893651) (lf 1677893651)) (node (lf 59929625468941) (lf 9003002015344788996178) (lf 59929625468941) (lf 59929625468941)) (lf 16443662547) (lf 981896882039767116)) (node (node (lf 1351843) (lf 129751768203276) (lf 1351843) (lf 1351843)) (lf 12618104419557713690646) (lf 1056879) (lf 1116971880478834704))) (node (node (node (lf 1089541) (lf 9150593962542034059310) (lf 1089541) (lf 1089541)) (node (lf 99517816152213) (lf 111061680865316) (lf 99517816152213) (lf 99517816152213)) (lf 123709890961569) (lf 3408215)) (node (node (lf 630797) (lf 1117024661869101168) (lf 630797) (lf 630797)) (node (lf 1646665) (lf 7969885260326791331908) (lf 1646665) (lf 1646665)) (lf 16040960235) (lf 123158389325848)) (node (node (lf 12282159239) (lf 1114120) (lf 12282159239) (lf 12282159239)) (lf 1062970472097464460) (lf 8121147447) (lf 1080987068958376032)) (node (node (lf 8486322024707295297670) (lf 127552744914956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 66526426882133) (lf 3285391) (lf 119858847760408))) (node (node (node (lf 11074117765) (lf 1008916279774150728) (lf 11074117765) (lf 11074117765)) (node (lf 135252212498582) (lf 127554489745446) (lf 135252212498582) (lf 135252212498582)) (lf 1925283) (lf 3309929)) (node (node (lf 9731956871) (lf 981896874993287244) (lf 9731956871) (lf 9731956871)) (node (lf 119310502125705) (lf 8560262135479863541828) (lf 119310502125705) (lf 119310502125705)) (lf 16175177933) (lf 981891933365026870)) (node (node (lf 172045) (lf 129751499767816) (lf 172045) (lf 172045)) (lf 102158438020456222074355730) (lf 113643749955258445950943320) (lf 810743600102359056)) (node (node (lf 1053944579064422562) (lf 115458653700116) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 66526963769369) (lf 3424537) (lf 109956800512024))) (node (node (node (lf 13355901063) (lf 1080969475899916342) (lf 13355901063) (lf 13355901063)) (node (lf 1630403) (lf 8707836073776157229098) (lf 1630403) (lf 1630403)) (lf 7047274535) (lf 3187075)) (node (node (lf 10805715085) (lf 9150593984532266614870) (lf 10805715085) (lf 10805715085)) (node (lf 120410282221707) (lf 129755928952906) (lf 120410282221707) (lf 120410282221707)) (lf 13577380161132323242088) (lf 117660831973462)) (node (node (lf 87971266216078) (lf 8117306059743079727116) (lf 87971266216078) (lf 87971266216078)) (lf 46734814781461) (lf 16846315739) (lf 864791193677381648)) (node (node (lf 1360147563759878158) (lf 129752305074196) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 121510733439179) (lf 3309867) (lf 1117010363385823256)))) (node (node (node (node (lf 1335429) (lf 1008911881324986414) (lf 1335429) (lf 1335429)) (node (lf 100617462112403) (lf 118758262374436) (lf 100617462112403) (lf 100617462112403)) (lf 12839366271999406669900) (lf 3244363)) (node (node (lf 11476770955) (lf 1080976073640771660) (lf 11476770955) (lf 11476770955)) (node (lf 127007486189767) (lf 1933420) (lf 127007486189767) (lf 127007486189767)) (lf 16712016103) (lf 107214061027352)) (node (node (lf 5704425477) (lf 7969732104954111623176) (lf 5704425477) (lf 5704425477)) (lf 130305886871749) (lf 16846315731) (lf 963883583041880142)) (node (node (lf 1351717) (lf 7969876222341210996748) (lf 1351717) (lf 1351717)) (lf 135804250415303) (lf 2056439) (lf 918829986595848216))) (node (node (node (lf 4630585349) (lf 123157786034272) (lf 4630585349) (lf 4630585349)) (node (lf 99517749035156) (lf 120957285662756) (lf 99517749035156) (lf 99517749035156)) (lf 15101264032) (lf 3178845)) (node (node (lf 918813498284261508) (lf 8855355999663247949896) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 57730333745223) (lf 8707773037675025088580) (lf 57730333745223) (lf 57730333745223)) (lf 16040943819) (lf 107215270035502)) (node (node (lf 48929945329673) (lf 107761266884616) (lf 48929945329673) (lf 48929945329673)) (lf 1504262753983479822) (lf 16712130775) (lf 98965710372880)) (node (node (lf 1908903) (lf 8707854071681992327180) (lf 1908903) (lf 1908903)) (lf 53332287348761) (lf 3482023) (lf 112162668904472))) (node (node (node (lf 13221798021) (lf 1080976072835465292) (lf 13221798021) (lf 13221798021)) (node (lf 102816283967642) (lf 1392682) (lf 102816283967642) (lf 102816283967642)) (lf 7315726437) (lf 3457393)) (node (node (lf 11745222791) (lf 9150548943038434689100) (lf 11745222791) (lf 11745222791)) (node (lf 1044953874296258756) (lf 8707854102468317904964) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 7584210991) (lf 112163273785420)) (node (node (lf 10478164982626674442252) (lf 81373255860236) (lf 10478164982626674442252) (lf 10478164982626674442252)) (lf 981902380672499858) (lf 136905775554777) (lf 819754097892048912)) (node (node (lf 352293) (lf 107762072190996) (lf 352293) (lf 352293)) (lf 136903762043081) (lf 3359007) (lf 1117002666804314136))) (node (node (node (lf 13745036271623) (lf 113262584086606) (lf 13745036271623) (lf 13745036271623)) (node (lf 97926681079912863791333380) (lf 118760409858116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257863) (lf 3383707)) (node (node (lf 3422724115) (lf 6272523563778688778248) (lf 3422724115) (lf 3422724115)) (node (lf 8634058123378647646346) (lf 129756465823826) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132507192107241) (lf 131954281570416)) (node (node (lf 794657) (lf 7453250294686092181516) (lf 794657) (lf 794657)) (lf 51133264076821) (lf 16846119099) (lf 105562780631056)) (node (node (lf 16040452267) (lf 8560235087493820203028) (lf 16040452267) (lf 16040452267)) (lf 120410684874907) (lf 3424567) (lf 900818893198131246)))) (node (node (node (node (lf 1335431) (lf 918829987132964910) (lf 1335431) (lf 1335431)) (node (lf 102816619585683) (lf 107763145932836) (lf 102816619585683) (lf 102816619585683)) (lf 15101305037) (lf 3408207)) (node (node (lf 11476885643) (lf 1080977173152399438) (lf 11476885643) (lf 11476885643)) (node (lf 127008023109831) (lf 134154512400466) (lf 127008023109831) (lf 127008023109831)) (lf 16712016073) (lf 109964249595928)) (node (node (lf 98966046916740) (lf 93467615510536) (lf 98966046916740) (lf 98966046916740)) (lf 130305886871693) (lf 13724918087124272316500) (lf 119859854393428)) (node (node (lf 1368103) (lf 7969885229540465754124) (lf 1368103) (lf 1368103)) (lf 1108004270019068102) (lf 8658034801) (lf 1116988373152940056))) (node (node (node (lf 2483200005) (lf 113262584037454) (lf 2483200005) (lf 2483200005)) (node (lf 134152566636692) (lf 8117513238520078680100) (lf 134152566636692) (lf 134152566636692)) (lf 942187) (lf 3440993)) (node (node (lf 112159850864772) (lf 1080973869248577608) (lf 112159850864772) (lf 112159850864772)) (node (lf 48933166948361) (lf 127556503011396) (lf 48933166948361) (lf 48933166948361)) (lf 15772246187) (lf 963877534318641198)) (node (node (lf 1269787) (lf 8560181037701221892104) (lf 1269787) (lf 1269787)) (lf 113813011087502) (lf 16577781975) (lf 900799095143333904)) (node (node (lf 127554490237064) (lf 7453223277486374420500) (lf 127554490237064) (lf 127554490237064)) (lf 53332287332425) (lf 3293449) (lf 109964048269336))) (node (node (node (lf 4765048839) (lf 1008923976355545174) (lf 4765048839) (lf 4765048839)) (node (lf 1126002723126591642) (lf 7969876238833885413418) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 7852630117) (lf 3178869)) (node (node (lf 1224988445433233416) (lf 1008923970718318676) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1044953874296258696) (lf 120959567364166) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 16175194319) (lf 136352529596536)) (node (node (lf 188431) (lf 8117234002149041668108) (lf 188431) (lf 188431)) (lf 51133264076883) (lf 136905708437736) (lf 918833289694380048)) (node (node (lf 892971) (lf 8560172037099036901396) (lf 892971) (lf 892971)) (lf 136354476007638) (lf 3195173) (lf 1080976068271767576))) (node (node (node (lf 9740205138888510980100) (lf 136352328269944) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 112163609419970) (lf 134153572876356) (lf 112163609419970) (lf 112163609419970)) (lf 16577781959) (lf 98965710725136)) (node (node (lf 14161191059) (lf 7969624018563054534664) (lf 14161191059) (lf 14161191059)) (node (lf 59928551710789) (lf 134154915053656) (lf 59928551710789) (lf 59928551710789)) (lf 132507124990184) (lf 109964249694280)) (node (node (lf 12953329809) (lf 97865930522636) (lf 12953329809) (lf 12953329809)) (lf 64327672045637) (lf 16443613405) (lf 7527172381168909221904)) (node (node (lf 1071952929991475342) (lf 8560280123490093989908) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1126020317460381850) (lf 3195205) (lf 963869287981432878))))) (node (node (node (node (node (lf 155653) (lf 819750795330633774) (lf 155653) (lf 155653)) (node (lf 1974465) (lf 93469494558756) (lf 1974465) (lf 1974465)) (lf 51133398294605) (lf 3211591)) (node (node (lf 13490004101) (lf 918844288031883336) (lf 13490004101) (lf 13490004101)) (node (lf 1630279) (lf 1654858) (lf 1630279) (lf 1630279)) (lf 66528037642343) (lf 107212048072720)) (node (node (lf 14161436819) (lf 8117233999950018412552) (lf 14161436819) (lf 14161436819)) (node (lf 59929625468997) (lf 8117540285406610391122) (lf 59929625468997) (lf 59929625468997)) (lf 7718199347) (lf 927853686511222860)) (node (node (lf 319523) (lf 118756651761676) (lf 319523) (lf 319523)) (lf 102762974708232082422267924) (lf 16376496348) (lf 8855355968876922372112))) (node (node (node (lf 1335443) (lf 1080959575597416494) (lf 1335443) (lf 1335443)) (node (lf 8929043885775664726162) (lf 9002893903664964468772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 12987084341976316444704) (lf 3391829)) (node (node (lf 139277) (lf 1080981571198910550) (lf 139277) (lf 139277)) (node (lf 8486430125394151096454) (lf 129757942218856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449960491) (lf 117658683621400)) (node (node (lf 5838921751) (lf 8560090965708674318344) (lf 5838921751) (lf 5838921751)) (lf 1062970472097464516) (lf 136355885498548) (lf 1117010368419266646)) (node (node (lf 15503581351) (lf 115458116829196) (lf 15503581351) (lf 15503581351)) (lf 1777753) (lf 3195139) (lf 113261777895448))) (node (node (node (lf 11074084997) (lf 927851486481334344) (lf 11074084997) (lf 11074084997)) (node (lf 100617260679318) (lf 1359910) (lf 100617260679318) (lf 100617260679318)) (lf 1892515) (lf 3309923)) (node (node (lf 5301739535) (lf 9150593976835685220424) (lf 5301739535) (lf 5301739535)) (node (lf 128106595147973) (lf 8560235113882099269700) (lf 128106595147973) (lf 128106595147973)) (lf 7584194637) (lf 107215270101046)) (node (node (lf 14698111115) (lf 118756383326216) (lf 14698111115) (lf 14698111115)) (lf 47834460741651) (lf 66528440393833) (lf 1008885487810838544)) (node (node (lf 129204361715851) (lf 8707601874500905631764) (lf 129204361715851) (lf 129204361715851)) (lf 66526426865689) (lf 3490065) (lf 131954281152536))) (node (node (node (lf 11208351879) (lf 918839889314283574) (lf 11208351879) (lf 11208351879)) (node (lf 614467) (lf 118758665027626) (lf 614467) (lf 614467)) (lf 6778560549) (lf 3424633)) (node (node (lf 9731956873) (lf 1080987063388209236) (lf 9731956873) (lf 9731956873)) (node (lf 129206509478091) (lf 8707836089169320017990) (lf 129206509478091) (lf 129206509478091)) (lf 16040714415) (lf 113262583898190)) (node (node (lf 1269911) (lf 7453223273088327909388) (lf 1269911) (lf 1269911)) (lf 64327672045651) (lf 2056427) (lf 1080962876280012816)) (node (node (lf 892941) (lf 115458653700116) (lf 892941) (lf 892941)) (lf 12765696388745191374874) (lf 3309863) (lf 131948912214040)))) (node (node (node (node (lf 1106053) (lf 1008908582790103086) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 108862657576996) (lf 1466419) (lf 1466419)) (lf 6510321749) (lf 3457353)) (node (node (lf 5033517067) (lf 1117002671636545608) (lf 5033517067) (lf 5033517067)) (node (lf 98531217785703672605851654) (lf 1769560) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136905372803303) (lf 1116999919636250640)) (node (node (lf 46730922074131) (lf 90169080578056) (lf 46730922074131) (lf 46730922074131)) (node (lf 12249124496039062568972) (lf 9003002018643323879512) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16443662515) (lf 1008918479804039244)) (node (node (lf 1368227) (lf 134149814779916) (lf 1368227) (lf 1368227)) (lf 119311441748167) (lf 1007727) (lf 9150593946049359642640))) (node (node (node (lf 872488965) (lf 102266796671030) (lf 872488965) (lf 872488965)) (node (lf 134702322573477) (lf 8117477209723059650596) (lf 134702322573477) (lf 134702322573477)) (lf 15101296856) (lf 3424599)) (node (node (lf 112709673787531) (lf 7600977402648716738632) (lf 112709673787531) (lf 112709673787531)) (node (lf 48933166964805) (lf 111063828348996) (lf 48933166964805) (lf 48933166964805)) (lf 16846266603) (lf 131954482479128)) (node (node (lf 14429642887) (lf 118756383326216) (lf 14429642887) (lf 14429642887)) (lf 8707854107422429315212) (lf 7986667575) (lf 1117015865977405536)) (node (node (lf 1368229) (lf 129751768203276) (lf 1368229) (lf 1368229)) (lf 48934106603545) (lf 3318163) (lf 123157382692888))) (node (node (node (lf 13221601413) (lf 1080973873812209736) (lf 13221601413) (lf 13221601413)) (node (lf 1107986125593821334) (lf 129753513033766) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1990851) (lf 3375473)) (node (node (lf 13892722831) (lf 1008918473160163404) (lf 13892722831) (lf 13892722831)) (node (lf 128107668906181) (lf 8707836088069808390212) (lf 128107668906181) (lf 128107668906181)) (lf 131957302051020) (lf 1008913531129298998)) (node (node (lf 6241296397) (lf 134149546344456) (lf 6241296397) (lf 6241296397)) (lf 120410953375891) (lf 13872528070710259515480) (lf 6715398548333900709904)) (node (node (lf 1053937981793255562) (lf 118757188632596) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 66526426767385) (lf 3490073) (lf 963880277192015896))) (node (node (node (lf 13356032135) (lf 1080963973643927606) (lf 13356032135) (lf 13356032135)) (node (lf 1663171) (lf 111063828348996) (lf 1663171) (lf 1663171)) (lf 6912794663) (lf 3219847)) (node (node (lf 10805715081) (lf 9150666047623862812768) (lf 10805715081) (lf 10805715081)) (node (lf 8634058124478226456770) (lf 134153975529546) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 13577380161132323242088) (lf 119859855229018)) (node (node (lf 1318945) (lf 8707601870102859120652) (lf 1318945) (lf 1318945)) (lf 64327135158293) (lf 16846315707) (lf 102264245747728)) (node (node (lf 1360147563759845390) (lf 134150351650836) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 138003542139091) (lf 3359023) (lf 1080987063388209176)))) (node (node (node (node (lf 1597573) (lf 1080969475363045422) (lf 1597573) (lf 1597573)) (node (lf 133602945179827) (lf 120957285662756) (lf 133602945179827) (lf 133602945179827)) (lf 123709890977997) (lf 3293515)) (node (node (lf 13624254603) (lf 1117004870659801164) (lf 13624254603) (lf 13624254603)) (node (lf 113812943986823) (lf 1998964) (lf 113812943986823) (lf 113812943986823)) (lf 15638257865) (lf 107214597963800)) (node (node (lf 98966046916740) (lf 8560027915313891016712) (lf 98966046916740) (lf 98966046916740)) (lf 112713566560397) (lf 16846315699) (lf 1008919579315667022)) (node (node (lf 1315106069256880132) (lf 8117450174931155845132) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 119311441649815) (lf 2056431) (lf 95663149137944))) (node (node (node (lf 1409392645) (lf 131953879056496) (lf 1409392645) (lf 1409392645)) (node (lf 134152566751396) (lf 127554355527716) (lf 134152566751396) (lf 134152566751396)) (lf 843877) (lf 3318163)) (node (node (lf 918813498284261508) (lf 9150503904843137646664) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 48933166964745) (lf 115461874925636) (lf 48933166964745) (lf 48933166964745)) (lf 16040943787) (lf 900827139535339566)) (node (node (lf 84628054144109948558278664) (lf 7969876220142187741192) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1504262753983447054) (lf 16712130743) (lf 819734300642705424)) (node (node (lf 1351817) (lf 9003074034455920082956) (lf 1351817) (lf 1351817)) (lf 66526426882121) (lf 3383707) (lf 12482936856))) (node (node (node (lf 1105927) (lf 117659824472148) (lf 1105927) (lf 1105927)) (node (lf 137451504287914) (lf 129753781469226) (lf 137451504287914) (lf 137451504287914)) (lf 7852597349) (lf 3482023)) (node (node (lf 13892706439) (lf 8265123241897275113548) (lf 13892706439) (lf 13892706439)) (node (lf 972888033719779464) (lf 9003002007648207601732) (lf 972888033719779464) (lf 972888033719779464)) (lf 7449731119) (lf 13087752276)) (node (node (lf 270351) (lf 7231790286609372577804) (lf 270351) (lf 270351)) (lf 1089988771729391762) (lf 136905775456473) (lf 102266662158352)) (node (node (lf 2885984269) (lf 7748515297854340235284) (lf 2885984269) (lf 2885984269)) (lf 136904298930377) (lf 3408159) (lf 112155823800344))) (node (node (node (lf 13745036271621) (lf 12886425684) (lf 13745036271621) (lf 13745036271621)) (node (lf 97926681115941660810297348) (lf 120959433146436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257831) (lf 13087801379)) (node (node (lf 10134659219) (lf 76974940848136) (lf 10134659219) (lf 10134659219)) (node (lf 8634058124478159274122) (lf 120960775323736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194349) (lf 131954483134576)) (node (node (lf 2214797329) (lf 93467883945996) (lf 2214797329) (lf 2214797329)) (lf 64327403610181) (lf 16846332141) (lf 963875883037933584)) (node (node (lf 11745419407) (lf 9002956945263654748180) (lf 11745419407) (lf 11745419407)) (lf 1126020867820241098) (lf 3506487) (lf 918833291707645998)))) (node (node (node (node (lf 1597575) (lf 927837186387722286) (lf 1597575) (lf 1597575)) (node (lf 133603213631667) (lf 7748515306650433257508) (lf 133603213631667) (lf 133603213631667)) (lf 123160135155916) (lf 3457359)) (node (node (lf 13624369291) (lf 123158187999316) (lf 13624369291) (lf 13624369291)) (node (lf 118211393151111) (lf 120960775323736) (lf 118211393151111) (lf 118211393151111)) (lf 1117024664621465800) (lf 112161125400600)) (node (node (lf 98966046916740) (lf 93467615510536) (lf 98966046916740) (lf 98966046916740)) (lf 130306960629957) (lf 1675403390463279188) (lf 123158389325908)) (node (node (lf 10847144907794593103878) (lf 8707754992490189996044) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 972895731106496662) (lf 8658034785) (lf 12483723288))) (node (node (node (lf 4630683653) (lf 12886376532) (lf 4630683653) (lf 4630683653)) (node (lf 1396180759362289686) (lf 8560262117887677497380) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 106994141370981130044981282) (lf 3473761)) (node (node (lf 1171471) (lf 1117002666804412488) (lf 1171471) (lf 1171471)) (node (lf 57729259970569) (lf 129755526299716) (lf 57729259970569) (lf 57729259970569)) (lf 9224444023324234301610) (lf 1008913530592428078)) (node (node (lf 745499) (lf 8707754990291166740488) (lf 745499) (lf 745499)) (lf 130855776895118) (lf 16577781943) (lf 918813493921251344)) (node (node (lf 1400875) (lf 90169885884436) (lf 1400875) (lf 1400875)) (lf 66526963769429) (lf 3326217) (lf 112163071557656))) (node (node (node (lf 9597689991) (lf 1080983769416859738) (lf 9597689991) (lf 9597689991)) (node (lf 1581216) (lf 108863060230186) (lf 1581216) (lf 1581216)) (lf 7315693637) (lf 3277173)) (node (node (lf 1224996691971784716) (lf 1080981565829988436) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1044953874296242312) (lf 127556637229126) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16040943823) (lf 109964049014856)) (node (node (lf 1288047087359016974) (lf 8559955859918876213260) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 48933972369477) (lf 136905708437720) (lf 927840488949137424)) (node (node (lf 7315218445) (lf 9002893894868871446548) (lf 7315218445) (lf 7315218445)) (lf 136354006221000) (lf 3260709) (lf 1117004865827602456))) (node (node (node (lf 9740205143286557491204) (lf 117660227125332) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 918844288368394372) (lf 1622086) (lf 918844288368394372) (lf 918844288368394372)) (lf 16577781927) (lf 105564056190992)) (node (node (lf 12013723795) (lf 8117197971152999383048) (lf 12013723795) (lf 12013723795)) (node (lf 42336231399437) (lf 127558113624156) (lf 42336231399437) (lf 42336231399437)) (lf 7852679251) (lf 963880284506996808)) (node (node (lf 15100813457) (lf 8560090967907697573900) (lf 15100813457) (lf 15100813457)) (lf 51132995510293) (lf 137455329968348) (lf 9150485859658302554128)) (node (node (lf 1581231) (lf 9003001981259928535060) (lf 1581231) (lf 1581231)) (lf 1810525) (lf 3260741) (lf 1008905284255219758))))) (node (node (node (node (node (lf 286725) (lf 8264961095818015064110) (lf 286725) (lf 286725)) (node (lf 1974417) (lf 7969759141945038684196) (lf 1974417) (lf 1974417)) (lf 6241869909) (lf 3227975)) (node (node (lf 13490069641) (lf 109964048367688) (lf 13490069641) (lf 13490069641)) (node (lf 47834058006599) (lf 118760812511306) (lf 47834058006599) (lf 47834058006599)) (lf 66528037642313) (lf 963877532305375248)) (node (node (lf 7748434236364146507923) (lf 8559955857719852957704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 51132458639373) (lf 9002984000946279481426) (lf 51132458639373) (lf 51132458639373)) (lf 16577896691) (lf 112163272949836)) (node (node (lf 352291) (lf 120955675049996) (lf 352291) (lf 352291)) (lf 1761367) (lf 1056891) (lf 1008885487811330064))) (node (node (node (lf 1597587) (lf 1116988373153251374) (lf 1597587) (lf 1597587)) (node (lf 8929061900174174208146) (lf 108862657576996) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1585337444088905760) (lf 3424597)) (node (node (lf 5167521805) (lf 1080987068757049440) (lf 5167521805) (lf 5167521805)) (node (lf 8486466154191170060422) (lf 108864805060676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8255266859) (lf 117660831105048)) (node (node (lf 12282159251) (lf 8707664918298619166728) (lf 12282159251) (lf 12282159251)) (lf 990904631520952460) (lf 2023543) (lf 1008926176385433690)) (node (node (lf 12282290311) (lf 118756651761676) (lf 12282290311) (lf 12282290311)) (lf 53332287348821) (lf 3219847) (lf 12080283672))) (node (node (node (lf 13221568645) (lf 109963243061320) (lf 13221568645) (lf 13221568645)) (node (lf 135252212596902) (lf 129753513033766) (lf 135252212596902) (lf 135252212596902)) (lf 1990891) (lf 3178857)) (node (node (lf 5301985295) (lf 9150666034429723279432) (lf 5301985295) (lf 5301985295)) (node (lf 110514274869385) (lf 9002956971651933814852) (lf 110514274869385) (lf 110514274869385)) (lf 16175177963) (lf 918841538581725238)) (node (node (lf 14698373275) (lf 120955406614536) (lf 14698373275) (lf 14698373275)) (lf 102158438002440724053245970) (lf 66528440295513) (lf 1080943082922508304)) (node (node (lf 129205167022219) (lf 107762072190996) (lf 129205167022219) (lf 129205167022219)) (lf 66526963769417) (lf 3522833) (lf 136352327729176))) (node (node (node (lf 13355835527) (lf 105565330767926) (lf 13355835527) (lf 13355835527)) (node (lf 680003) (lf 127554758180906) (lf 680003) (lf 680003)) (lf 1892455) (lf 3449251)) (node (node (lf 88520417976457) (lf 1117015860944044116) (lf 88520417976457) (lf 88520417976457)) (node (lf 113813212455051) (lf 115462277578826) (lf 113813212455051) (lf 113813212455051)) (lf 8855513644349823500462) (lf 113262785462350)) (node (node (lf 1269903) (lf 90169349013516) (lf 1269903) (lf 1269903)) (lf 51132995624981) (lf 2056411) (lf 1116991673299042320)) (node (node (lf 1433647) (lf 118757188632596) (lf 1433647) (lf 1433647)) (lf 12765696388745191309338) (lf 3326247) (lf 136347495596056)))) (node (node (node (node (lf 1138821) (lf 1116994973847191598) (lf 1138821) (lf 1138821)) (node (lf 1378164161560985618) (lf 1343524) (lf 1378164161560985618) (lf 1378164161560985618)) (lf 6510321741) (lf 3490121)) (node (node (lf 9597722763) (lf 112163071623244) (lf 9597722763) (lf 9597722763)) (node (lf 98531217821732469624815622) (lf 1802332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16175145191) (lf 95660598911000)) (node (node (lf 5704425491) (lf 7231862342004387381256) (lf 5704425491) (lf 5704425491)) (node (lf 12249124504285601103884) (lf 8707908156658962727000) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16577880275) (lf 1117004870861127756)) (node (node (lf 1400995) (lf 7453367388276404027404) (lf 1400995) (lf 1400995)) (lf 135804250415315) (lf 974959) (lf 98967723819032))) (node (node (node (lf 1409359877) (lf 12886425780) (lf 1409359877) (lf 1409359877)) (node (lf 134702322573461) (lf 115459727441956) (lf 134702322573461) (lf 134702322573461)) (lf 123709823844512) (lf 3359067)) (node (node (lf 112709673787525) (lf 918844280784126024) (lf 112709673787525) (lf 112709673787525)) (node (lf 57729259987013) (lf 8117477227315245695044) (lf 57729259987013) (lf 57729259987013)) (lf 15906726091) (lf 136352529055768)) (node (node (lf 14429905047) (lf 127552476479496) (lf 14429905047) (lf 14429905047)) (lf 1062970472097415308) (lf 16712130803) (lf 1117024662070427760)) (node (node (lf 11208532105) (lf 134149814779916) (lf 11208532105) (lf 11208532105)) (lf 53332287348809) (lf 3350935) (lf 131953475846168))) (node (node (node (lf 11074183301) (lf 112162266316876) (lf 11074183301) (lf 11074183301)) (node (lf 102816351084699) (lf 8707836071577133973542) (lf 102816351084699) (lf 102816351084699)) (lf 1990819) (lf 3408241)) (node (node (lf 11745222795) (lf 1117004865827668044) (lf 11745222795) (lf 11745222795)) (node (lf 119310502109321) (lf 9002983993249698086980) (lf 119310502109321) (lf 119310502109321)) (lf 1957999) (lf 13087801530)) (node (node (lf 761877) (lf 8560262102494514708488) (lf 761877) (lf 761877)) (lf 133605092909203) (lf 13872528070710259417176) (lf 783705505637187600)) (node (node (lf 1053944578863022218) (lf 120956211920916) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 123709622509769) (lf 3375389) (lf 1008916274136809496))) (node (node (node (lf 7305658333200028598407) (lf 109964049203272) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1728707) (lf 1605700) (lf 1728707) (lf 1728707)) (lf 16040927463) (lf 3416479)) (node (node (lf 720655664502898824) (lf 5460866824533992112136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8043708269824413548682) (lf 8707854105766852788298) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1657395039200723052) (lf 123158188548192)) (node (node (lf 270361) (lf 7969741114352389636108) (lf 270361) (lf 270361)) (lf 51133264076869) (lf 16846250203) (lf 1116994971833925648)) (node (node (lf 11745452199) (lf 7969939277134040809492) (lf 11745452199) (lf 11745452199)) (lf 138003542139083) (lf 3195187) (lf 1117015860944044056)))) (node (node (node (node (lf 1138823) (lf 7527172397661583638574) (lf 1138823) (lf 1138823)) (node (lf 102816485367955) (lf 129753378816036) (lf 102816485367955) (lf 102816485367955)) (lf 15101305051) (lf 3391821)) (node (node (lf 11476787339) (lf 113262583251022) (lf 11476787339) (lf 11476787339)) (node (lf 127008023060679) (lf 118761349382226) (lf 127008023060679) (lf 127008023060679)) (lf 16712081641) (lf 13087752216)) (node (node (lf 10000416900) (lf 8707601867903835865096) (lf 10000416900) (lf 10000416900)) (lf 130306960629963) (lf 16309182643) (lf 1117005970372755534)) (node (node (lf 12148056197) (lf 8707745985290935238668) (lf 12148056197) (lf 12148056197)) (lf 135804116164807) (lf 2023663) (lf 1008901980485435416))) (node (node (node (lf 2483134469) (lf 136351925567608) (lf 2483134469) (lf 2483134469)) (node (lf 134152566751380) (lf 129753378816036) (lf 134152566751380) (lf 134152566751380)) (lf 876645) (lf 3375457)) (node (node (lf 112159850864778) (lf 963880277192114248) (lf 112159850864778) (lf 112159850864778)) (node (lf 57729259986953) (lf 118760409858116) (lf 57729259986953) (lf 57729259986953)) (lf 16846250187) (lf 918841538044854318)) (node (node (lf 10330573015638421454868) (lf 108860778528776) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 131405532717255) (lf 16577880279) (lf 102264245256208)) (node (node (lf 1908901) (lf 7231862348601457147924) (lf 1908901) (lf 1908901)) (lf 48934106505241) (lf 3178761) (lf 123157785346072))) (node (node (node (lf 2617319431) (lf 123157382692948) (lf 2617319431) (lf 2617319431)) (node (lf 137451504287898) (lf 134151828045866) (lf 137451504287898) (lf 137451504287898)) (lf 7047258181) (lf 3506545)) (node (node (lf 13892968591) (lf 9150593979034708475980) (lf 13892968591) (lf 13892968591)) (node (lf 1044945627757707400) (lf 9003074065242245660740) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16175194347) (lf 117660831924310)) (node (node (lf 221207) (lf 81373255860236) (lf 221207) (lf 221207)) (lf 1089990970752647314) (lf 136905641238745) (lf 105565197041680)) (node (node (lf 7315218469) (lf 7969876226739257507860) (lf 7315218469) (lf 7315218469)) (lf 1117015867454570696) (lf 3440927) (lf 963882476215304216))) (node (node (node (lf 40133315338245) (lf 123158188736608) (lf 40133315338245) (lf 40133315338245)) (node (lf 97926681115943859833552900) (lf 127556503011396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040911047) (lf 107212047581200)) (node (node (lf 10403094675) (lf 7231754255613330292744) (lf 10403094675) (lf 10403094675)) (node (lf 1679437) (lf 127557845188696) (lf 1679437) (lf 1679437)) (lf 16175194345) (lf 136352529645688)) (node (node (lf 6509830169) (lf 7969759128750899150860) (lf 6509830169) (lf 6509830169)) (lf 48933972254741) (lf 16846332125) (lf 1008911879311720464)) (node (node (lf 16040452263) (lf 8117540251321749930004) (lf 16040452263) (lf 16040452263)) (lf 1126020867820241050) (lf 3350935) (lf 927840490962403374)))) (node (node (node (node (lf 1204363) (lf 963865983540953134) (lf 1204363) (lf 1204363)) (node (lf 133603213598867) (lf 7969876235535350530084) (lf 133603213598867) (lf 133603213598867)) (lf 1843297) (lf 3490127)) (node (node (lf 13624500363) (lf 131954281152596) (lf 13624500363) (lf 13624500363)) (node (lf 127007486173319) (lf 129756868477016) (lf 127007486173319) (lf 127007486173319)) (lf 1925227) (lf 112163272884248)) (node (node (lf 12080816260) (lf 7969759126551875895304) (lf 12080816260) (lf 12080816260)) (lf 121509793800333) (lf 16712114419) (lf 131954482479188)) (node (node (lf 10847144912192639614982) (lf 111060070252556) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1108004270019068054) (lf 8657969249) (lf 12886376472))) (node (node (node (lf 4630814725) (lf 119859653804122) (lf 4630814725) (lf 4630814725)) (node (lf 1396180759362191382) (lf 8707836070477622345764) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 1925351) (lf 3490145)) (node (node (lf 1140973579) (lf 8265105225299742343240) (lf 1140973579) (lf 1140973579)) (node (lf 57730333745161) (lf 134153572876356) (lf 57730333745161) (lf 57730333745161)) (lf 1941613) (lf 1116999921649516590)) (node (node (lf 12550627475) (lf 8560199052099731406856) (lf 12550627475) (lf 12550627475)) (lf 130855776862350) (lf 16577650871) (lf 927820693310210064)) (node (node (lf 10994736874783047434250) (lf 7748371182666264117268) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 53332287332377) (lf 3375377) (lf 113262583201816))) (node (node (node (lf 10134560903) (lf 1080987067951743072) (lf 10134560903) (lf 10134560903)) (node (lf 1597507) (lf 8707755008982864412714) (lf 1597507) (lf 1597507)) (lf 7315693605) (lf 3309941)) (node (node (lf 1224996691971784712) (lf 1117010363385823316) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 50033081294923) (lf 129755660517446) (lf 50033081294923) (lf 50033081294923)) (lf 16040943791) (lf 109964250579016)) (node (node (lf 1319067) (lf 8707529812508821061644) (lf 1319067) (lf 1319067)) (lf 64327403610195) (lf 136905708339416) (lf 98965710864400)) (node (node (lf 303117) (lf 108861583835156) (lf 303117) (lf 303117)) (lf 1117015867454570696) (lf 3326245) (lf 117653516222488))) (node (node (node (lf 9731907719) (lf 123157785346132) (lf 9731907719) (lf 9731907719)) (node (lf 918844288368394372) (lf 118760544075846) (lf 918844288368394372) (lf 918844288368394372)) (lf 15503777959) (lf 107215269789712)) (node (node (lf 14161207443) (lf 8707493781512778776584) (lf 14161207443) (lf 14161207443)) (node (lf 59929625469003) (lf 129757136912476) (lf 59929625469003) (lf 59929625469003)) (lf 7852679219) (lf 981894683016511560)) (node (node (lf 15101075617) (lf 107761535320076) (lf 15101075617) (lf 15101075617)) (lf 64327672045589) (lf 16779215084) (lf 918813494458548240)) (node (node (lf 1433745) (lf 7305658340891777351716) (lf 1433745) (lf 1433745)) (lf 53332555817045) (lf 3293509) (lf 1080962878293278766))))))
set_option maxRecDepth 524288 in
private def p20735 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16be0c885ae8c7f09b431f45e784c6179a13fc26904fd151e13485468393063c0e441cd831e07320e5c18f039509ee134827a85eb09b417a42ef84da0bba176c26d05d90d461378350835706340d541cf831e073a110c191044108960c8822486a709bc1a942a784d60a9a114c1910451088e0c88222844f064411341d1831e0742154c26b05510a9613582a4854309ac15042a384d60a8a178c26d05e10bce13682f286af09bc1ab4b6384d62d8a59bc18f166d180e0c8860296df01441a34b6d826e2dae31d85cb8cce172a2eac5d502b917ce33385f28cbf17fc32f4b6983e2025c0e6447d88fa11d42ad4b67898e11425b2c145023d0186030806d05b12d8e036847f05512d860c885690ac608a25afc0d3019e00a213ac26104e927be4f7835f06f20dd44ea49ef93de0db41b489d693df27bc1c08ac086ab09bc1aa4b5d86da2b0a50ec56904a926fe0e18254936f26fc50e89b706ce2882140c04705012d6e1e283bd07561fa25acc4d909ae11422a5c59d1642152c5abc63b0ccb199c33248fd82e6103421248ef91fa053c0a888ee91fb24140a588fc96ab07bc0e54b5393ba2b3c1b08ac696a327f456a836b16152d3e2c9857c86ab145c1aa4b4d8a760a5c1d04355820a0d525a5c26d097611425a4c049094916ce02685b285070c441414b4780a60a0a5a2c0fb06ad2d0e11480290382050c12c4b4188fa11e42cc4a3b84de03ec1aa49c18ad2095a4dfca3b137e0d8c4e04a3b86fa0dac51d4b3f84de0d52325c46900b2122c31ac07d0b77192c31a85ba967b19245308451095615fa59dc0c303d92ce62b48258966f12ec04f81ce8333062c1168198966b115c2454ae389c6137c2284acb814a1dea555cae315960adc5554ae3857a0ac45714b33879a22fa598c3b907660edc46249a1930a04cc4a9498f931e26844ca82fb136526864c789a105f2265a4d1c2bd08ae09d24d0c2ff131f268c4d08305131d2cbe2c9855e95a70c0417e8ad2965b142428682549653062c59445ff8c6a17fa594c04b03312c9e084823696430ef42124aff819a0cf256bc17f04b92ac626980c303d529a62cf842694c319242cc4a2582fe10ca511c0cd01dd116e22d846308be2b5a22dca2308b628921acc10506b125f62dc85fa92bb0e9c1d987d48cdb00cc139466984d6019c06b82a88cbb2adc18489a68c9f025417745ed8ce617b2326c42702a618e42e8c66f0ba119262b2856308a102ee25984e6816f02dc00780ba8c7f025417846338c7e2af43198aac8c7f18fc17e82fb135918fe5758309133d0f9e09e83e68c670c0c17d8990886f035c21b4625812a0bca311c623157a0c1c4d64623860a0c2c4c8461593522bfc1848ab88c2312bc26646098c8218fa302c4d70b3109fe028827e8c07145c08282248bd7141c22885310a4917a622c81948bcf11b402d828e8bc701ec2ed85b98cda16e22f0c04101d202d2073c0e7016116ae2d5865d0a39173629f812f049116d6011800f050116ce18f82828b6313cc2cc45af8a2a15cc11345ad8a7e04bc1cf45a782e6057421285d30ce618da2d1c5510b31151e026827e8a8b153c253c5cd0c8219a208fc56707ed046608f80110231129604980b0894715542cc44a184da12ec04f82f08877024c0f781cc887303dc07a816a886f139419e427d84d209f2209c5af0bcd0fa631a860885c3168c30141bf805a00bc4ab400181b200c4015800105c206fc1f480bb064228da1f4c03100020b8406c802b03b60fa21a3c269050506fe00081be85c317ac000c001035a291203bc31d050500262d38648800f169c30240018186031406c8077068e11ac0008007033a178c2d386110066104c0158009000602ec05882f70126025452c832114d20b845304413805a2602170c4a105c10d1e018802b068e17ac1f4c0b1012628121a3c02b068e02c404981b714cd0e161348280868f00b4590430d8bc619b42f741bf806600c450d4077818601dc0ac8155006600b40178007000210e4235819d0bc2178c2d185a70c66191c2f48623037e10dc21d84a3094a129c25484890916166c277864d0c9e194c2da85b10b6618bc33885d10c2e189431e859102a60c3429485470a8a0d1c214838507d2104a0dfc0c3000e000c0df4439964e030c06280d9006200ac00480070006000421c819d0bc6169c2f486110b5a17ac05d80b105ee025451584a905c117ae018802d12cd16b606180d9006600b4017802b000e000c0ed81bf095216b405d80b1012a2ac22d6c18b12ba066221ccb270186031406c8031005a00ac0048007000610e40ed81bf0bd616b430a897d12ce02ec05882f7012a0b84515497d806600b4017802b163e2ca44aec1b712fa08ac4ae4b298056002400180bb01620bdc04a82e115632ac41908aea964f030c0038001164e11ac0ce85e30b4e2ca2595c59b0a992ca62f785e9000e0014001820f087606fa593c031141e2c960db8a90964719ac2f04b21836e26aa558c1b715610d2e294838a868f0564004800506960d1c20383e6963f062c0cc4b1d81c22c6e31e85c38caa170a58cc129025a00a2093c12b024e00a258bc07f010600a2544c3bf077a0e9c3f54a6d94da29d417e8a8894db0c041838a6c962b0dec1b18a9a92730abc15e82b912712c4e0c68441043a06aa384c3430e112c461ae836f13e1) (ReplayFast.packedGroup 6 0x67602d819c98cb11cc15245dd808e01442ee890298b7165c27d45dd98b6011c02985dd1221318e2b383f48bbb00ac2ee4c2f896213322eecc2f08c61772630c4af05e1317e3ea83cb1199317625d82f298b7011c4a64c5987c214cc1ec4c5788d6015c0ce4c5583c6252a5f7c5690afd23de29f8bee806f00dc01888f698a7119401f819498a30124627c0fb022d104e2098600989b004458f4c278082309a612c011003e02e22eec4fd06da1772330cc250cc1312e27e851c98570c6c6154c4980f616ec2444c4788d21222622c195170a09ca0e8c44703a1310e2ab849c988300cc13a897d00f5174e1f485d2987f08c458f4c3d8a46156a61dc43f099930e607c8228894f129c09b4c37895e18fa61ac3eb06a12ede5db81948443088c1108441003206aa619c00d04f92e5e00883468beb2e5c2fa4c31835600341a34c2f88c606525ccc45917320a3a2eec5ab0bb9001e00385a0985b11fc03681aa985712bc3124c29858e0a02613c089002e02ca612c5df0329308e03182a68953023425482e298430c841a34c1f859a09ea60ec1050a2e08a260dc04d068d3066190827c982f024c0e44c15863a09ea609c2b708d201640cf4c1188e60a9a607c2cf050130362858b449817134c2774bf987722fe2604c34f07452e7e28a8b9e9793120c5e482d89747031c5d14bcf82f203145e78428980f051c2b983f6980b03240658028980705fc2184c0188020b7c5744bff82fa10ca5fec17917712fee0bc8428847f14b4092823e97f3048c294838897ef03fc0144bf5824e00a4109824897db0484295823e96670ee41e288da96632cc43f787cf076a1fa2598cb31166623aa5f4cbe90fce0eec3e94b6b96d62fb25f9c14f02a225625f8cb37031e0fec04d8141039e11240144b6b87922daa5f7c12f07452fb65f688c107961f325f6c3b107661f4a5b5c3c7075e1faa577c5290a992abe0908b6a8207263c30f8aaf06122bba07fc10301fe05aa5f5c3c9077e22f25f4c3c7077a1f2a5f3c043022d2dae2ce817707962daa5d7c079175d2f960d081fa9767073426e8bb297c7139406b833e97c3197c28d4bcb824a2f2a115c22b17352f7e0498bdc978f2f1c1394bdd896207325edc50d0a492f661758147108209625ebcb1b01b905760ae80dc97ab01040584bd397a605041104bd38c062f4c11145af844e16bc28b83f697a714541fb4bd1808602225e7c3330c3b187431e4bcd825e0e825e5c52d04790bae175814507f1171e05285c6979301c406f45a98b9616a2005c5d900152f1e24585fb801217ea5e2c09f03992f0e023827c976712ec19e4295852a0cea3b3cbb30ecd21862238524908307340e484bb16f101160228b1e906f15940e74767908221843b388409003106c218476783fa1d9c05281711002030c06e88370b7e17b455881bd17832ce45dfc15f04b92ef6088815290c308144304bbb96362e3a5dcc0c501b92ede5c282748c33186431b8428976b14442a04bb3840621025d8c4c509dd2ebe090813882bb170c0ae4b9d89a6030c31b863d0bda170c3178ab1173a03725d6c5930b052eae2b48582975316fc26882df0c260cca5d3c5370b312e9616f8ba389aa0cca5d0c56d04ae2e7e288859883d713540f54b9d83ba13ba5cdc04f163d2e6624580090bb52e5e3048428972b15c412c4b938ace105c2c14b918186134c2e34b8f818603725c6c4b103952e2e1388aac8c1b183431e4b8980f2037a339c67309dd2dae2148b6b02712e1e20d8b548b83172c2e04b858bbe18025c1c079079203845c0cb1b08512dfe093824a96fb031c19a4b7b8ae60fea58ec4d116392de60a383f88bab17442ea4b7783c625d25bac12302712dce23f82a696e3059c0774b5582fa10c2307c179018a134427786570c121714307842901be0cd41d28071050a0b525a9c1470ae60fe25a1c29106752c862cb83a0963b03141994ad38ace0fe24d1c4d1050e0cd2339c66d085119c614382c08cdf109c336c6090cad19ae30985be83db13540f6466794d22c6c06f4663824604da02fc097013e0cf202ec05d00be05aa32ccb1d14d1171e06e84ef0b8e196232ac4db067d194e26d84fa8c9b041428b8226823b003400c811c8c9706445a14645809202c22a5c3bd0a95190e15b864a8c8305cc326463193de2d4a311c59d1641185631186148c3f0c0c56946058066268a2fcc5650c0917a60c68b54850709b4141443b84c219b2147c1830bd1039e02080e6841f063c21d419f84c60a3a0c2c185033d06760c2819c832b060c0ca41898312083a139c26104e509de13082768517098c145428d84c60a322e3c5f90b8d183e320861e8b8b19042e245f78c82183a2efc5f70bbd16f62fb85bc8c5f1954329461d8caa1872306c6550c19189e33386268c5b199c31646298cde18c230bc66f0c2d164633985908b4b19cc2d246218ce618ba30cc6730c51184e33986188be319cc2f845d98cc6184a1a4c66b0691175e33586208b2319c42c8443d8c8610f22e9c645087905762ec815c8b53175c0ae45a58ba60572005c5a9001516862d2800a8693168400542e384ca0b8a133c26706912c461bb8b1096d3063c5b4407784d201da140c269050116ce13485b2968f09a45a34b4b831e2d2a5a2c26f168929a60bc8a688c9f09b432743598a2e0d62312c26d0c49)) (q (ReplayFast.packedGroup 6 0x35ae082835695c3105c2be494d957e2b84158894c9ad301040444d6782be10c214ec29d00dd23165f488c5079a0f1445c424d824e165c1268d6702d533c607e8cf099b7050c66d460d87c22a32160c60d0581359e0c88101162d3596222844b09cd2a1e1358a869ac70e3416b4d2b88ee0aa2663c50d04492a1e1368d2b14ff033419d492d950e2a7c5398a7f125a117417d8cc69493016402b8a4895b3251456c82b715ed04ae0958bf499b30f141dc88b68fa71f2c3e683ab0fa51fae3f583b7079a0f0c46f47eb99b21f9c1d487ea9ac3251455b82b115b1357e4a28ab7057a2bda6aecbcd1661327e23b82a08293052464f4b6b80da32aa598cb6b1661345e68d8d169ab705bc3e14d5988ae25f26abc92b152629bc53e8a8500b20ac417d8d5588ba25f25fbc59700de0e8c1378bf69a57110c6954d538b2a35226a8c4b305e10246048808f02d5353e02680b09a9b12d40e64d4b813605aa6a4cb410355351e1d887de9a8b08444e0816504912fae0068017017123165f588e7078623126a1c0490172007c08b489d87960f1444e4d339a6617226a0c3bf081a299a2d3c403027a169a69fc4b503952f1625a8bc49a7b2abc4354d3b8096129269cc5950afe0c8c2c04d379a320e8a143c287085218745be4d3580360a92699c13d0b4934c6220844709cd129e090852b094d34be0a181cc9a5b04845b64d2b8892139a694c18d0322091a693c4b50c153496237849c9a4712ac2664c9d89c23272690c015004602e221cc439022d347e0248116861b0c340c44d1d873e0e6c09682a49a3709bc135839a9a330644137851708a1085610a824896db0efc0bb811116da23f268bcb190741345628585249a2710641fc4d01874234041cd4d11812e0732157caf7156e0abc56c4d0f82ee04845334d0d952229f41578a6e894f129c2a64d0b8b3a10a2533cb6d0845296653382bd14b134260bf88009a0f04941c44d058222216265ec059182616f62de807a8ce3121c65e45f78b2e156a275c3e903390ed62cd8487076a13ac2fb86709a0705dc65d4d0182520d5a659c121196516862dc85a099ff0fe41fa8141167d33f62ce81770be933ee2cf842899f3048409b4cf7890e33da5f6c41707f12aae5b182d68beb2fb41e585f4926b2aac49a4a1b9222286c15e8a3499ef0f1c65d4277807e09da67ac0590b76311a672cce5129522361e483cb111932ee2cf8cbb085133ce14884e68b5316a409b4cf1820205aa677c0cd0122025464f8ccf067533b60a3813f06ad33ae097824a99d3006404445f78bee195a531c36914c5339e1e48bfa99cb2af41588ade833b11b40ce4ce382c210ca670ca6f12560ac453e4cdf94b22974158891c99bb0ad456e40ff81fe0d5a66dc13f162d33661da83c10fbd335e04880b099871674661493986861862476c9390fe223a41df88ec99ab1f1c4548cd3877e22825d7c14704b515162958545175d253e02b897c927324e43f683bd0fc924e61e583c511c924d64a789391269334659f83f6999f01ac1ca82a697d32fac5f44ccd8b2a106c2be4ccb8b3a05dc1e5842898f7003463d4a0d9416283448643e98bca0fa42f34b7587722dd265cc00f197128361588a0c8c1b18342144cbd8b3632f2664cb6d085116ee2dd807a998f01644be4cc5803e02c2661c3c7190b32142144cc18342092a65fc52b0a9d25f6019807b12fa10ea5abcb57085118fe18c863e997b14ac275854f0cca194265dc63d0c5e13aa65cc017011132b602080b4994f018c1524c6798ce09ca5c1c1751705329629b8cb8975f05d45d74bd98ae62f62651c46f19592d6e6528ca28d4f05cc35348eb96b623aa64dc179193531fe0748bd48c330ec430c4c09807231fa5f5c3cb17d52e960638ba4825704ac6534037807e00da4dfc537181118162b889be84c309843024655819a1952645c457191532e6227844d163200a414c83a0996f0b9c068833a979b14fc5e64cb588de11c42cc4cb38a5608f219ac4270c3a0cd2658c06b054532be25982f4995b12ac2284cab88ee0a92654c06702d5329e0d3824a926324c46538ca5056e2aea653cca3126524c66538ca31261329e5538ca5857a0ac456e4ca392920abc49b4ca1973e089a64fc0cd02d52bbe0c6826b08fe1922353c40308491a9635286a708a12a261d88aee8f3f20f4088879e91d72a243f78a89075a23aa64ec4dd08a1326e0618bd714d1326606284d10669325e0bf842e87e302741f882f2992b024c0e74bf98b2a15f25cbc5690422095c0b2824495df16745774353972e0d4a30cc59d02ee18645fc4c93812607bc0e44c8d80a63232648cb230b6d2ede01f8bb68c17024c0e6420f8962083a2dec5bd0c1531be6488c6f0f5932461d883cb0f5130660268c18991f01341c24c8d85860e1232cc1790cb12cd600f800f022d17ee2fd8b348c8700b43214c8b857a10ea644c46b0911321e25881ce984301346104c8596ae153a599c3cb1665320e1908b6e99030c745b74c7f85fa09da63ec09f09760bd263dc017016131e600b82f498ef003c17a4c758492092c10a8c73835211420f5c0c703d530fe0278c3e98e3167c534866d8cda13c2637c3b910b517f627f85ab84ea16ac2fe435984de0d62636c4af05d931ae03182a298d315cc0a3825896e701b45b94c678bf612225b8c15f16e1) (q (ReplayFast.packedGroup 6 0x81c0a4824d170e0f8454383db0406036405680e301d602bc4498d651632000c0d982c917ed000e1ed8d65163205ac69884391a4e028c1c383e105560bdc2ca85970f7e2fdc1d182d708f206b407f834d07e60c7c09584e707c62de41148029093e0154046800b10ce03cc65e8c13000600c401786071376176417140f381e600c401789b881e701ec2dc85db051e289a005c0f3127624844928907127e2454131800a81e72a040798031005e270a079c07b0b6e16e417085db033e10d40ca8a34811b2a9444a8941122e248c493890904ca002e04682e3030603cc01d800a912b2a0c65e8031005e27123dfc3db1aca2c640b5813b07c20e94142847705320b0c05d8029064a2d5c1fe87be9013117422d47bf914a133c43d887910ee166c21286370c72184c2e887bf16fa20223dfc897177a1efa449c14901c609342ca829106760c642c148679236075c486460194a2075c50545df88ba00cc21d8d550c02016402b85df032a27fa3f5c8af0f920f1445a47d38fd61f4a431c59510c615fa432c5950b05218e2908c9c829309340a48595102b148c2bf47c399be33940eb8a0c8cbb100c4654149840e07fc54385950292059c0ff80c91a9a096410380e30406093443888a310f105261038203049a05240388083010e03a40dc8865099e1f0c1f0827d102a0f8426787c30b2a165c6a2857f1a7a146432e886290cb052407681b5010e020c0d8824d0b2e2ffc21c83dd19d621942ca857f0466148455948658b2e05240d8824d010e2ffc1ee8ceb01da0e94041843904fa03a40da8207040616542bf82330a3206446788cdb162e096404f863310c7225444787bd112621942cd811102de129a2d9c86311ad05262ca824d0afe160c0a4820703fe080c20e85b310ce0ed666a889d0769219e45284cf114222a445588671b35228643c859b10e2133c45088a582e6356a450c4c50ce621da431c7d9078a2332327c9a7142629922d9c5210b2a165c6348d45028e27040c78d4d096a08b464e801709ce354c65a81ba8293052412680d902fa2ffc1e780ef0862105c4318beb0b2a15fc29085b3193a193c6958d5690c7004c01080b88293052444c84ed11411f0e3e18862914702ac26289ac8cdb33ec243866c9143052444c860c9137121c278489982fa03ba3e9c7d319b222f41d688c09113165c23b8d1d193d05260a4886b87c221a62768a8c902b218c6968879102a131444247c39b321f0c3dd486390ce218a3e1cd99078e1f0a433c895098a22aa40ac879090e2bda0a4c1ff1a4e03ac1038203049a165c5ff843107ba105c5f586250a42151c69280ff029232ac49883a302ca137659c886e8293137465d81488c4b16542bf414989ba13843128cef067602e4667801102911ec64f8836913b119c602c8d588c1311944a744ed97d223143e787e307821fba1dacd970f850b9e07c8116850f06340c581ba849b35f45c381ff040e2a1c10184ab097e133c2cb84ed1a8a31cc63a8d291b16072c0b081691b0201c40d88083010e06e41268d9311be0b9c4318b31076a05cc2ce8673102a222c452828711350ed6453888911460ed444c44ed9afa2e1c0ff8207150e080c3388b3d093621a427686091b2e1f1a304c3cb19a513b6255846f09ce32ec24184bf0f62133c435859f09da194432b86650c1223f44508cbf10cd21ae43588aa997734bc4468191193921a624184bf099e229c45487c310d2166c27686510cca227465f4b3d88de120c54384ab097e133c2cb8d250a4615741d28cf702e62cf46c28cbb0f89361626783a5090612fc6818878967b148c2cb8d2f111a064459e4cf789562e1c54386ef194621dc446c2191a5d19c66be8b8703fe081c54382030956237c33880871b0a364425581ff040e35f4338808711be2e1c6c28a871b1e080c4468cf7113a365e1de87c099ef1ec42ce8173097e133c339886a911b07fc2558207150e35f4338808711be2e1c6c28d8f040621da338c8df1afa2e1c1038203097e133c33888638f8e22ac4548177111a366a338cd7d170e081c10184bf099e367433881730b3a365c4358cf710c604845b6888690d716744354d2d9a5a21ec43b81730b3a19cc43c4d3d9a7a34b66968d9d9b321f0c0b98d969a7b34f43e388ab115205dc6cdc59f0ce534f633881731b2e16743398d3c9a5b1f1c44688a88ce3229c4348671111121ae4358d2d113d36661e583cd1111365e3e28cf70f7536560b78bbc9b2731d409581650141363e2ca8d8e9b23237c2ca887b1b1f16046978219045a06442288b410375237e2cb8c3c8fcf237c1d987e69b1b148c2ae4d8b98ea34a46c08d7e942707545094d89930a077c5094d8785ae0b7430f83da9b0b15ec18e8d8505b9351e6a387e29b0b12ac2ca8581063a0f6c30f82d69b070f7c5464d81815a02bc0934c759a5231d2639cd29025e33ac10a8c729a5f287469789c09aff05840b480ee9afb12ac6bdc207099935c6124824702c206c407742d984d609a416c4cf384d609a416a4b578b2a04fc678825a956733c4114424d81060932544c3a51ae1263e17e8a848c3f11dc67943b18b3a0ec45ab8a888207263c081861f06160c1c5594d798fd624d26bbc2df133d061602d81849aeb2d342284d7385220e8a6b8cd17166135be5488549152935b66788028990b167429483b11909) (ReplayFast.packedGroup 6 0xc8405b490784d235d247fc053163d017e26d805f17b923e629a85988a8b0f342a248f3813e317246fc06d11bd23ae299855a91c3004c01080b491bf11fc15243a18a760e8246bc31d183d143e289850f0b31232e29b85990a260e8a284c16f02e21cf2283c5090a0e16622e3c1710b8d07b606381ec918314c42978450917f31642ad48bd89623252453cb670a5e147c2ad48a3952e2a841b48a728a9f14a41dc854e8697048c1dc834a9143082c431c0d709ca218a44ec59f17f5226e1488be2912f00841794895895e0bd2449c47b0b31223665a849c91130e141934867831a07ea431c437166e07ea404c59b11351f9e568836715891f3e03383388f7f142c1a84671888a34d2033c2a700ce0cf2337c4b705d919b62cd866c891b1234324448f891e1922237c46f1885181e53782b91521180625f88088bcf159c5f645e389e6349226ac4d516f9177e29f8cea8bb704a44df45bd8af608ea2dcca9313020c2453745b79302294c0ea8a0e893f0c1c4c0445f91d6117c3f388e688bf2ccc6a3400781e2001a21ac435154e0acc55d443585720ab456e43f3956e0c1c4d3434d80c632aa198c63113de0ddc1ae89f485c72cdc19342e1808e01da147c2f9133d0a2e204840f11c10a0e232803f188905260a481d303be25c2132c03d007e26f205cc095063602e2126c11105be0d0c4f142158b3e19bc27740f181e2075c5bb40f181e2259a0c3c459056e01640c34007942e001c4c541bf82e604446a0419f82ee299a0cac52307c1052650181d912c504ae5b28c6081ff271c4e883691395032e11d82e7046902be057838101770dac54d40af94f60db4538408d917e0eb43e740838b2a15fc03fc52116b101ee537892b057a2a42005ca591239000e0ff820700162a1c07680e5036a021c1268149000603fc5c384ed010601fc03d84390466032c327809f00b70a04194400b849a1654005858280ab02ec057400b840e07fc03d824d0292000c2cb800b19e62dc402a8279062202340c681b308f20b6c02d806d1aa62fd406480a081e7268447c40f183ba2812046c08d0292000c10180ff170e0ed2046c24d000601ec0ff800b19e602340c581b705b611dc54f805b0177269c0ee8a64811b0524126800300f607fc103800b00aa0c4406c808d08de0b1453f84e7096a193a057c9b1147e0754535408d99e60aac16d819f08ee06fc0c7805b896a072c446845080ab0b5404683288017052400180ff170e13b405d81ad08f206cc0a48419040e07fc03d824d000603640058269062235fc095805500b629fc27384b5050609940ca81e300b2266a02dc59700da2dcc6a9839f042a016a02ac1ad0366165c58789b1147e254422c818703aa01545358d53096a35142f4400b817606cc03d824d0292000c17b80d9001624d407881ad036602bc10381ff05ee03642cb8a87065212cc5e28d8b0506354c02a819512fa287a005c00b16d502ee0a4820703fe01ec126800301fe2e1c05d81b7032e0e1427682f701b20ca40468bc5126203c414180f31326077452d40bb8292000c07f8b8709da081c0ff807b049a052400180ff01b22a1c05d8d250256067c0df85b51a9906fe14181bf04cb25a40ee8a06837f09940df428391f6077448f426580ae06520dfca4303aa25ba0cfcb0f149e28fc4a8805708b2061a095cad9134e11dc57c81dd0256063c25a886309cd04ae0f18a0681770ca45e2864e815f117c2298a3c811b11dc00580ba80f7052405780ad049a000c5c382f701b2165c0ff820701d2349c54380ff00f606340d981ad0256354c02a806d05b6345c54483851af2023407840ff8b2e363203dc0d9049a05245c38003015a02bc10181ff040e03a407180eb150e165403d81b701fe160a0cac45f030f00c42f1819483070cdc05d40ff80f6349c17b831f1a4a0aac21c82330196015407f88671aaa1802046c08d1aaa29ca07fc2ab076a28fc56689510c12293a065c1911ad901ee0dd886508320c7c18c82dd09da032c698807b15b224b2079ca491aa903c65668ae5161e19c44a840cb8316218a046c91f03ae244a03dccab111200641ab405b968a35ac1194003849a165440a8002806b145c6b5400b866e0ca2003c1d514a9000e0a48b870006021c1f04003840e07fc1268149170e0bdc06c859707c20f6c1558387150e000c6bf8007036611bc0db82c9059a0e8c1978329083212cc05d8d19066232ec69f8233189e3034015800b006a016c0ee81e31215016e47981d711e100d62ef803503ba078c501403592e2075c4b1400b8016245c49181d511fd002e005803500b216f4145403594be0754514400b933a25b44da899700b2118c4be4007829209345c383e1000635fc0ff8207150e0f6c1c382ab01b2165c005827905860e8c01a80c9019603346a68d65180a03c41a680fb195e04ac6a9800700f500d65b881ff040e09340a480d90b2e313c079833b0656023469884191ad60d5c6b889c101e2006469f8d53000f001c01a88f903ba247201ac035037e32f201ac99903ba2972003c0ff1282248c48488ff123224f4132808b030e00d402d80070bcd03fe5418cbd005a00bc4af40f385062192046c20703fe03642cb833b065634c420c83571ad600646b88d5300f724bc5408059135600b403d85b705c2179c525400b9b0e12cc194400383fe)))) (q (q (ReplayFast.packedGroup 6 0x1acc37380c70b0e169230ec61b027a1bb230dc41906911006135826d14fd037e12686f100e61acc37380c708021bb41a4867f07fa04ec0b980df084618dc2d286730dd6161e091869881bf19fc0b286e9049a1bc4135826f074a0e9c06f4401849a1b9c37880730d66100416f8ba50c36184c314863707ce161c502424d80ea009c00a826b04da09bc5c3860f0dc61bb430e86df17fe0f3c3748a7f0d32045c375824d0dcd187630786ed00ea2e1c371826b04da0aac53f86e70dd20b7c30e407580e6082c013801d004609a400a826d00ea1a7c2658329002a008c058407580ea1aa233fc26d04de250203ac0750cfe1bc2198c3a5066119fe33f817900e61acc136826f01522e3c2df86130d9e2e94566407585ee195c03a86e68d8b05e406e46a98cae1b9a33ac17917ae109a339c26b04de23dc36281210d3119b669086328caf09ac1368aa48c4f12fc26586f509a2085230ec6e304d209b45c586de8c1f105c1a4407383fe01ca2fac1790429175626686328b8b1aa42f386968a9f09b413786d10bce1bfa214c5d517790fd6135826f0242048c36688f70e450e0e1c1872d0b3e1cba1c1c59b0b3a1caa039c1fd00e50d26136826f18c50d162688d9a865b0f4c16cc5331a350a260f28bfc80e70804039425f804609a400a826d01620c9a06fc39d0dd501d6371867f00460054136856f01661bb40538d7680e701cc37180750dbe097c13886e880eb01d403986e3158a1b9c37a84d10cfe037c57282890cae2ec2144c0c50b8a029c06e40df818a166c37b83d509360b64038817107ea037c5d486ec84bf1b8c37a844904d213342628abc80eb01cc371867f158a1b9c37a82690de2167c03a84c50c1d01d633f817909a21b7c03a86f701170f1c33640758cfe1b7c30e86eb0b3e134400e8269002a14cc68d80890d320e9403c8b83179e0bf449940738dea2b14373867f03ce2a842a78ad90de2167c0bc807105ee134433a825f04d209b415585f50a86126c16c83a507a610a43398bcf0dd61a64374863b0c6e18f425f807300ea189c30985c30c5e32645fe84f10512028c0458453091617ec196864707fa0d240868345070517d637b82ab0de2167c0bc84d1018a09a4135826f0d32332c31b863d0c26170c3178c9909e22f241ed838711ee13ac2fa86c48a9f01c456286e70dea1344134826b15b233cc16b83d5079e120c34c86f70dd6166c27886510cca153a56cc6df00f21a62550c6f5003a0054550859f0b361bc437b8add01120f5450f4aa18cfe1bd456286e709a20314134826d15b21bc4572841b01be171432b8aa109dd2b661fa86ed018a2b6256ec41b15b92bde29983d11a352b960ba869895bb09a413789331286251c1b186e895b305e406f85c30c7a29a4568c3ff0dd10fd6136826f0ace0fd41fe8419082e1b8c37880a70cb12b162728ac4959b179c3764ac584d609b406b8340957f058c0fd4abb96120dac4fd4ab3960a2b241b48b0c92030d9c1b18900954b136c19c4aa1897e0c92231c46108c52a7e2898350952f159c1ab4a898af21662543ca87079a0f1c3d64a8790960f2c3d042c18b3e121c1e382c093db2adc57d838113cd02ee05d89ec95030f642af4a7388f614cc6114a67895612b42cc4a5f9a0a1eba082c1050b590bee17d8a8494bb04a45214a5b8a160d5a52cc5970abd295628f8450949f29c41af8a7a949727741b889d8949307340e484b904ad290e299839e947b0c6c61b40c9819a0324178434f84d60a5c094834e89ff023c19e418989fe06221a7c39f069e114251ac0391453115c2358c66943f106c2164a178a16247a3e0c7b50f81284e2328bb6941719342e649a389b634aa30ec0c5075e268c30e889c940b05cc2018426940713142078214927f05e468545fb857a17ec64547e1852224fa337c09f097607322ebc44109390fbe1f7866e84cf175c133439982e2029c5c84155973e08a2070c3990551036e06d815501c11ed650182030e8202940fe879515ae1f8c64d83fd0806103c3da87e117b21f52501c2050fc927fe04b8d4a93e3148c2b049e38a6a157a07fc59f173a2272057c0af01fd27164e289ae8dc300d447b469f8dc61b84014469d8d3e1a7401449c5957e0c2458149c3895e0bca4dfc49308a126ee4c0898f931e29ba4dcc327112a0cba469ca73152e0dac4e6486790ce26e446983ad0fb926e61d583c50fad219e3ea88c90772233a330c43f093918ae0c7886684fb014c13e40ef836a03ba2c4c0530709118e1b48c090cbe312a1f2c4630cc2312a0aec0c302b90e262c4858706860e241f286290c5526d66998136935b138c2cc49a1899613ea4cec4730541051620b811e828305140a0499b845a095a4ccc56b123e0fe24a8c3e107b60a444a8833e9327051c2f383551325265e0a389938ae6095a490c2d312420b6a4c5c25d041525f6270829b067d247e136891e828305040144897912e11424b6c29309c20cfa4afc0871afd25460b483a29283159c1fd45e7828e2dea2b7c4171ace179a2b5c56b0ade114249fc0cd067d24f60288384927711cc19f49358b2e0cdc1d1492d85560f82493c013004a045a492c4710a6e1142491c04b016124860238346923f12bc228491d89ea166248dc5330ab124661658bd0922f0c6c48ac0950169244e0748c269217023c04a833c9213) (q (ReplayFast.packedGroup 6 0x1cc104807500120b6400a826f003a1a0435a80ff01621c040528af7130602cc37d426980e6082403a82d90cee03fc349401d8412007400a808904d109ae230827484d324ac134826b056229ba06fc179172101d606f80750d5a1c7c0138023002a080c345832d8162045c08880a512a509ae1358a7c861f347c057426d8492097e0b0825c847b0cb4004410d8b2a1602066c535049500261c180090b3a043406686d516da043409081230ca9033603a80730ad2008c224825d02be073412c4009819a08243448587021a05d4004870d0c361c9c1fa871d05b209b2104c075026f05ec12e410d821a186c0668383026e082435582d90b3a23f2104c0cd07060b6438d85290e3904de31d8665019a0e0c16c8027002a1aac2ce8443022e1534351851904d209bc057410d80120f1a066c009004e00740118015019a1aa434e40cd84d609bc10480cd04be0f3c31440cd84d609bc10488f700120e0c16c8b870da61c1c08686c70ad214ac090816f022204f409b85a90b9217c411e820d04ae05941d18597019a1c1406380730d6d097e135826f041223dc00482d904be106c383810d0d8e1a0c0b78121077209b608889b484bf002412f86a90df1097e00e8015011209b4004802704d2097c383868300f2045c4808111120909b6354826c84131aa4104826d80121c1c013801d0046005434e811702221a7a104c0090e0e1c24086c00904da09bc36985e70e1502ce37e83430a9d00260048209089a09a4136826f155a2b9c059836b06c62bb44f08ae90a4a08c42bd8a2b03c22baa059c26904da09bc556836915cd002600480b30d4a0824086857b015611b2086c26904da18ca059c02305ee00545aa80b30d190026104800907fa0d24202400984120e0c16c826d04de00242f386d90b3a108431c85d10cfe04ec0b9810d05fa2ef434b410d8ace0e0c2ce82d9084218e430b826f04da179c17b801d04d200545f88d21015625c40ed830e8013175432b80090d420b7c2e240098706175432b810d041200242f782df12721a6a2f7c2d904d609bc36588f703130f6c546410d8e4e0b7c38a4009870614ac2ea84e904120b64134826b04de16742108d0f0c7604342f98665151a062465f854d07c217bc22a836d07020aac0048c471551175635282f7089209a413685d488db09a4137846c8d4b0bdc690468d84121044134826d0cdb29b44c3465584d609bc36b88f70d85183e2c98580880b102c20287268413082436a856905ee112430784cd0b05183e10486d50ad20bdc224860f099a15fa307c2f704d209b42bd866c84131b54137826d0bce1c6c17b807504121a1430780a70cae35dc388460f8046005405a45a18b4201f22a2c59b090e1512236c9910d4e2692200c41b06490ffe0bc893f01522eea1c1c40107fe1c3c307872d04d609b4346841d0e520e0c32a8c010e2d0e0e3468729027a11b4307872d0e420ffc387840b07061a94320468d84da09bc2f386da88db0ffc055870e88031a34307872d07fe1c3c390840b05b205e4211863d0b8602a45c786bf158a2ff438b43ff8c1e1cb4390826904da1acc39783830c361ca41ff86bd0c7a18bc03986bf08021a3464d86af1815100603986bf0d7a18f431786370bda1acc397846d0c1e0e0c200871709de076c0f546bd8c1e1cb4390861b0e520ffc359838305b21082359c61b0d651abe25f86ae8d671ca4307872d02e61c841ff82d9084604f4307872d02e61c841ff86390ba21a94265826904da054c357c0a306511aa620d825f96aa097a352c1110d5d1a7e13789e48c1f1c840118269002a09b4137869f0d4a1c3c307868d0166029c31989a5132215ec353c369135d183e30787290d4a1c3c390826904d609b41378a7f17fe1c5c16f8aad15ce09c41a18703079e1c92352c41b0d3f09a4136869f064e008c00a8b8701611a7e3908023002a1c3c3078b550e5202cc3468405014e26a234ac17719910336135826d019914a62ce86a681ff05e407f4443889a1124221826b04de14a429586a511ee1a522c3c0c50186161a2e2c26d04de171234dc26b04de1b2447b8712831314ac65981890a990eae54682d9874a0b641d5469986c22b0a1d5c3ab0d3d189e1ad89d4878f009c00e8023002a1a7216cc26b04de0e740b0826908660b6416981b905a90b661e383a505b21aa434d4341949e0dd41ae8a9a819b03341a045878e2a2b1435e43b9818a030c2c343ab87560ee434d83a90d450ee61d683b70df50eae1d58699074a189a1d5c3ab07721a8a354c70107961c0a1e3c3a505b20f1c1e483cd0e590f1e1d282d90d560f1c357469f8e320e94226844908861a941e283c30e4a189c37e46998d5e0eb43904673814e326a313c26904d6189a314cce30739189e24d82d28c3b14d42ae45878d6e2b14382446d89a6134438b8ac50d7d10a62c9855c830b11b40c2442593f20dac58343898ab609362c9857e81bf081403ac24d0de201d403986b3004e00740118269002a09b420086e701be031c34f861d084a05cc313838906521bac05186730dd210a434c4389884a161c31b8388884b007400a8027004601d420080df0d3e186c376824d15a21bc21c4c24d0de21a641d98123003a0054013802300ea100406f869f0c3a186c376842507121ba22c3c01d002a009c01180750802037c34f861d00e6) (ReplayFast.packedGroup 6 0x116622c803119e91ac63588968902b02740a082f48faf074c53547cd8972072a0eeca531302077454947cb89721662357c6af147d1ec647a8c5512191ea63b387a307962142397ca0f0e5b26040f18a928be317c420e472b83521ca228ac51504691ca626383830e151c9e16683268e4b14e412447238796215a1a7cca5069e176a300c1110f1d119623084650c022902390c6f313f91c7e04a84bc8ae3165c2ae456d8ada15c42e44105820a173238ec47307411c6e29485588e271c4c2cc4719939226040a68a8e88fb11f42ad8535035515ce2b98bae8e2f132429c46e5802e1b9238ac61b05511c4e2f582a70a6e1012388ca0b0b591c3e1c983da8e1b33fc1a846198c321d8a385c5390b311c2632b88cc8e0f0e946ae41298c0604a2382c37d0d3d1c0e34f838116a11c06256856d06bd1bfe5d3853b06bd1bf645f83e08df70a5c240407d992201f237cc0090bed15264c2854913111bde5f18c7c8deb1e2c1e587868de70ddc1bc837315a91bc62f582a48a7314f429c835e87f305041fc46ef87262d8a376c1cf088e08a225bc4b70b311bae0b58ba702611ba62a085988dcf12c41af46e5803e04c2371c56306bd1b7e294855a8dbb16042c9848107051b6e16b839505b91b6625086328daf20542c98c3c8dab2e7c1208a6706bd1b4e4a0841c8da3164c2ad45ef812612ec59b85ef05e91b3e15b8cf488df165423785808d930e04509446988d21b22366c52907711b2e283835e8d93115c63346c780ae11ac62446c39a62110a2d8c5690a5216642d884d90a9d1b06294855e8d7f03ac071816a8d7b1d7c0888732843715ac35a41c78436071c01446bb950e1d9a35cc0cd049611c424e46b7973e089235ac4b705e91ace3268b5306b11ac60f086af83be26c20a1c143027f04fc0144435813a0bca157c435055d1ab63378c688d5731a401a426d842209b2354c41b085d1a9e20886a5861607ea351c0ed02d51a862ef83548d3f1a7c35089f506f62752350c36306ca277234fc7b113f91a762b485808d3714d42ad469785e20bbc25b83f68d2714cc1e9855e894f04441e284a68d1b14a42ae468b831a15d42648b4106bd1a261e8891a8d0f0efc42d45ab89fa16aa046c08d074f0e9c1df87cc8a8f0c7c2a34685917222dc1d987ca8d0712541af46818f5a0e9c3d4467f80a601da33ec4410a4919de62682248ce700c41f2411588e60aa2021c043022909de6298465170a09da338c63d0b861b12333c2c30cbb06b4240465792ba1f5c1df88c88cab103432e452d888e1332282c3bd11f90e2e1ab850b0ac61602186c5690bd50ad62968bcb056a0e2c282830d03390ad62968d0684db0ad4136464b8b3219262648528845f08bc3ca83cb104d08be1de83bf0f35046e07c822f023516ae232803f06d216aa18acc69045104a618a8129073918fe299855c8c6327dc58889d88737030c1cd462b823e0bd2314c40f0ce5061609081230309186e0358ca8828f051c2b98c0706aa095a30bc0d50051174e2858ced13810e6e0bc8666862b0e6c5e68537044902d604a804d062a02d42578d7a851b174c14645f18ace15fa2f7cc070c7e179a1f4c173140506161f481848bd711dc44945d5836607ea004c00914a9172600489be8b8b00244cc45a98012225a2b5c0090ad5161e0048924828300240a0448f8012123a246c0090919153e00488a68a530024460446d80122dfa03fc00900fd020e004808288a300246c0444d801231d2224c00918e511160048c9c88870024651442580123012208c00915c510160048b6687eb00245ac43c78012192a1dcc00914c10eae00485ea8707002432441278012049a1b8c009163100a6004802886bf0024228435b98de1d9a1a4c3f713710cc61ed82da804f0dc401340e188f60382196c5671a250c2e00481e700262d7a17fc3c91a050a2e208828a81bf167c06f40b18322063c50e832d0d81006e12f824480270cc400981ff03fa19f2009c0d900360cc41ad818b0042063c009820103fa1bcc37280b104b70314268859f0b8d02c605880f08037006c19881fd0ddd009617f830b133d006e19881ff06620d2400d825b00260084058835b089e00940c5818d0836200450f815f079e2cfc0a289b9059e06ea12dc3490662006c12d82cd143d096e00d835b089e009401080130162106c4dc8431085a057c1e78b3f0289006e10084450026006c24e81b903fa0e144008013004202c41ad86710322063c0af81630c56165412d886f02be113c012802100e610ac1e88cd11371006e1ad8671100205fc00d835f12621b721afc01307090d2619881ff06622384100834886b7035c272862a8693112c266818b031e001a1a1c5670b010cb60c8818b06590cc60c8818b0d620cb6493823285b3137c0fd42b58b262efc12b401b8026006c044427589ca3542137c25704a609a625c860a847b154c2cc420986fa0dac54c40b38a62120203ac9ef0c620cc421240739ac201d403982ad126d01d64998073856a0aec553402786ea0d7c561401d86e20dbc1ad8ac6802b05c43bb40098756002400e83d5002a09a435540158756002400e83d5047a082403a80150d121a1c34280238b3e008a00ac01d047a01cc03a82d9002a167c07f86bb0d72008e0918b6c802b0eac004801d07aa08240138023002a0cb438e401d8046))) (q (ReplayFast.packedGroup 6 0x3444e1435986b21932095c12b18d9285614d8896941727d41cf426b84d611845f04a098af22a242f584e6940f2d0427349e188e22a224b2caf515f60dec55b466d87061602289c38d13a1101e2b38a9e8517165433640278a1e28ea00ec027003a0a2c1bd89e0851700744b28ace84ab0a2c203425398d200d412940279566009c56a835d1615094e12a82530a2633b2501c36915711a9e10b86a693fb0d9455a46298c52213a4fcc327066e26e24fbc3511a6227424fac5930b2e1bfa21ac4af086927be678822493c30d9456046ab8d563072314c7f910b2215c314875e934717ac1af45b1898e16c22b5c56b07f5122602b846b0911233653783691515224e052878290b70e0c2bf47c3973e08d238ac01119891bae05887148c6b02ac56545a987261f8a200c7c300f6216c17b8401112626ec24f84af07e216a410282010cde13722d4c40110b626ec257849f05ee0fc43e1863501620b741e782d70856186c4d18a89082e15e423d8539138616a400f80990dd5216e44987c309d2216a449c207016e132c200c7c303761004466820709d2224c42d48cd93c210063e182f709d206ec42d8635040e248c04a84008fbb106c46647c389f2125c3e1436b95e60dac4f543c187860f043ee47c3836e1cbc3e189e1840e02da3e1c1b70f860ca410088a38cde001a3e1c63501621f0c26d849908360c9421682e507ba123c37f47c3836e080431a820718f61264632820508360c94218866f02be1f0c26e46358c6a02c438a88a30c6a13ec05884d709b21be24eec29305360f624ecc66f064d0a76096829c9147125c31a45158a2a1a1214ec0d505391f2e3e58c9490b701ec45146db9522291442d8a0e8c6b1b6c31a860c8db71b6c24c82d705ba13d41ed80b1052e10124ebc09902d5254e28385750bd6254a45bca13141d1b6e45b86db0b7122de24c86db055613a4451ca9114de291451a8980813b2ce4634809c8db7126445b84990376081410386db0302228a4eac1710e8924ce549892f83ca2602494ca6f0506283a48aca7505062852449c5b905f6012c48a4635912618d415c83a51252157c299808c9253224c27648a38122248a449c3a50c6a0b722d9c8930b660efc1de87dc8c6b125c24c84ec891318d424442b9857229dc15f892885730ae415d892e86830d0445145878e3a0d7c2c3893293a3143c1a84685846a30e411d408d811a1a12033c0671339272e3b383bd078a1eb217dc2fb14dd0c0e1818a84938f24ac4dfc133139126d65a58ba1166d1dfe05580a50efd1f5e46f87d693630c8c05b4379853201ba0e2c1c503f50dd61ba89c706f229ea4d7ccb506bd25de29c824a8faf177c1508cb108f6092a123cc2f1a4607ea070c24701c20912379c6f303ca076453546f392ee076c4d846b58d6a07843eb46b58de628fa185c0950d69070e0e1830a8fc716642f585408d7f14e4123437586ea0ddc4e840f59a3e2cd407b80f50d7e19121d4c3a90fc515262a4898c93530ef43e049a58a5a14924cfc093132b07cc6a641d794a62a4c0eb8a0e8de7076c5034699888a2bfa318c4d31b35127e24f8a6e84af111419c413f84aa095c0e0813e8c4f2c4431883730c4d18c658886990c610dbe1b786f28d632f8c4dc46af8d5e07943584987882207ea185c30b05b11c2624886cc8caf195c38448d1896616a414989988caf195c46883ad0fb125564c38995029e25524c3c15102962762382c5750e151c0e14982e506bd0fde2b583f68d3f1b841ed466d8df60e0a1bfc7030d3e0dfc382428f94da19b41478986933312cc176499189660bca25bcd310a0d12ce25984b6877302c41dc4687875a1a1a453cb21114d25ae4b5866e930f29b44bf49859a02117a4bcc003151101d659f807492e3166c1cc41d1849e0744114496b97c612824b4c5930ab125961b18b068d87111419f430194ce133217ec6c305fa2884180896285fb0be417e896a8d87259450c83071459071e0c781c6894f05bc25344598ac62a5a15bc2b708b1175627986c2862b143418a453f89ca1752224c53f089114162ce850481c301ac070495d810a0204058802892a7131c390c0b106bd020e058808284370c5c10d83488db30bdc36c42fb85f62a4a1b7c36f0e411bce4a986f31495254e5648acf06fe275a1b0c953138e0d84538435998d20d62390c3750e41254e1ae83771395250653789c907022a52486c277156d0e9e286890c84930eec1d34127849234a409347258e4a0634122470586ce1c145634939848a092c0c8853888db34a42364305952629bc1828a8e9267143c1cf492780121572156ca6f055a29f21f9c3f315e917c62f8858486e30dc41cf470396a21c0c5ae869e924b251c55c82bd15f9246e299855e880b10141c18ba68e57063439546ff8dfe1662486c50b020d2416294871b120315d42cc409d813a0bba470c5070a4908461088d2e91ab159c2cc48cd9342132c4324573980e0d542b9465389f6194c65748cb8b2a13ea464c4570d8d23064b581d9141122fe0ef81d312f1002e50d81d300151c5626384f90a521b7c2ba891c81670b2c059465596e2288c38a44078caa235420388cc8cab103c32a445188a235fa45cc05f17ba005c15448b787b60b72453c8cb07420d7a44bc53b09011bee29d86fa893f127c547489398be233a42dc03f1451) (q (ReplayFast.packedGroup 6 0x277a473c441093a290246ccb730375074661d866c82d705ac67881d0918305a40838616917f05bc4ea485188f60aa236cc6d9000d04a65e681288a8330ec2a083008ffb299c4d145a9895a16a4533453d8a7a26b21b3c36714e11b9e5338a0680c330c403046d5801214a44d646c182ca2702313ca4b0ecd045608a82d48a7f13e4360429385261b0a04cc0990d85128624d8560886b06cc0d882dc86932cd41a4437180a2032a04ec4a101390dbe07b8116852b0e9431341d18136074206ac0d5052907162708a14819f033c0e242b581ae14fa0fcc4b503f10a660c786e6824b049415a428d86de27b2131c2630519086e0c886d482ab05540b68299012202c40d681b706e2289442882990ffa05b410d82790626313c1b88155012228940db810d097e09740b184348ffb0a641b88155012205b451281b7035a02c43fe885192e6117a21ac33d08690dc60b68091143e05b410d8313041610dc0aa81b704f20a6404884bf01622144627843508be183c1b84851876a1ff610d816d05320c84048878b97e62a7221aca4b06ca1e2a10dc155012210d20aac16d02aa09e4065821a8ccf117c5464631985a0b6a27fc69d1719086e0b68091143e1c8c5464155853205b427f823b046a03e40aa84ff047603d40b68091053213fc19384af041608ec11a80b101962cd404282dd092a06cc341810d1a32086464388a103f6059c10d44ff81220a640b68a1f05ee1c8c4b2890c82ab13240aa439196a6159c1758c86853302440b6831d086a05b4191809101620a6451281fd072208ec11a84c90832097459a803502c22f74505844d88be193a1c8c299012205b4512832306ff1c8c6c4429985320dfc04280ca86ff02440b6831d053208d4105832301620b7424a84c906be2e7c0f985b6853305b418e811914ed0246058816d0122106c2c08383021a20041a181630c1e300c24a88510cce082c53681ad052607ec63e8d3b064d0a2e2b186308123214404880b10b0206b40db828a812305b418e829910a2024405884c907b627d40fe8a0914d90a660b6885105320c8c18d8923021a13fa14cc85102da02c414c810d06fe0c4c2c08383052629b21bfc32705860ce214cc09102da0c5c3fe83da82ab09740b0869d021a183c2268154835f22fc4604091830206bc1bf829912460f6c1ca809086ff05b40d7832114da0a660d7837f0e2a347c11d41af85560f6c42881af05860e1c0d6820b03ce13aa0d7c37f10a2065c1ed816d11ce0c9c2578449021a183c14c8391071a313c0d78a7b046d06be16b81af046e1bec46c429991ce21441bf816d064e12bc307810d032e0f6c0c080b112a229b414c8297072a20544eb821a94db06d453648e782da214418b83db036e06d416b840b871a102a353c2190d4d21460b6837f019609e442848d98d5612c468c478b91ce1e2c4748a1911b1295e4c681d914ad13ae53e84eb148929ee24a82c91a6d0e2e086869d19410dfe1c58ad702da0dfc16682cf11fe0c7405881bb04160694336437f87160f3c0b6841b021a0d0c4e8811906fe20f251dc1a503f50e2e08c838a938733040b48be490a30bdc155892885170a2c1ed438b82da0e2c18e83210e310e2e058816d14ee21441ed87190e2a34e4307825d11aa16041c5816107060e8c24a847f0df525ce264810d10bd21460b683230f511ff65a1816304b91ea64e4814b130119c658a8a7a8c6315a43424213816e16da0b6c21302da29ac26684af032e2dbc05b8c4f0815077e64385b68293077c0a481d305f225ca314c4b11a5e2e32231c5790b522a22109c16d04762d1c1094435836e1082109c16d047606dc109816d047610860da82dc842705b411d81b702da08ec5a3816d047606d4266821315ae299c38782d688172a2c54a8a8514de118c4c0421382da08ec0cb84cd095e30ec0588383185e348c11b852d08160f3c16b84211476084c3f1440b816e065c26684af185e348c61d852d0162060420582d708420a641c68141083a1c62205c40b19e2035c10544218cd2082a205c0b114750e6621a86e5138505b608c8a8715ae2a1c25f876703fa097431487fd073205b42ce867108162a5c318874b0c020294320815908410406112822302022ce21ccc7670ffa16743d4885107961ebc1cc878e952f1d941ff87fe950f29ac47f8a77928220f2536c1b705ad29ae05b8a61985e16da4e5c1a104150d0e20b834283f307e46884435886a275c4e1472393961c8c3d3497583a625d252ac1b103662aaa466c8cd1529293e44d83da949735bc54647018e020962030c061035529060d581ba92870b5c61681ba8bbb17744a1497192e20cea334c66916c607ea51fc29309c20ce251dc6171473111419e4a2f937a28bc1b68a3886cb2bd457d836515e115ae0088ce8828305042b5490d921a28c21b8cb35189e0dc251ac47b1769259e0a88966945b274c4f482bd12051ac616486b092e3058c21848518ece1d8c1e587329067110c385482d8aea223230cc7610c321cca391c7230ecd1e76416879d19fa20ca338c8510ff91086338842090bf0a2c37f485190a618c43fa44ef8b3613ba3fec7670ffa217c42889710ec515362ce854c9457058c2194a2993ea25e215cc2b91abd288e19b82d6940f281c2cc461781a2185a510c065067d286e10e8a1c943305e41a2464d867e) (ReplayFast.packedGroup 6 0x846035821f0a4a02420a3cbdf0126353c63d843708ee0b5a097c41b143e0bdc035821105560b3409787271a7624a2097c41b059a04bc1e7866f013e0c6c0a386b08423287c20d84b1031e11bc51b8cb502fb15a464385b5025d05ee4468cb5124d01d600f8a151382321a035c07500d62ffa03ac06b048a05ec03a41158ac2189a03ac17d000601ac258818f03fe2f7c5c6866f0c52086457f835f1afe01d44ea81b70e3a1a0c5988d8880eb063c258806b03fe18a40be8b8d04320d7c0018c2f0cde2bfc10881cd003e005c0078bdf026e09142ac8243063a28a4231811505ce01d444342438ab235fc007824308be2d3444442439b122a74115814f139905f60ff84b1039a007c0078bdf02fa30bc035818f0c5208942208b1f124e0dfa0becc2f031e1144258818f03fe07345c68629002e007c072897682f706e42b0808710d501ae0ff806a825f22f417140e596260d7c0d4822480d72e342b4806b048a160204dc8e7044901de58f81ba80d712c40c7857900d62e34314821d106612c4122806b039a18a404d80e5171a0874007812f00ee0b5c2bc84b1031e268a097cbdf09623444122806b039a18a404d80e511321bf2072c1b9010e039409782430ab60f72076c9f50a520f7a035c4b1031e07345c6866f0c52003c03586e502fa01dc1ec83db06aa021c2f3841d0c9225e458f849b128501ae2bc84b1039a005c6a4801f001e18a43378245031e12fc59a807707f62a244bc84cf044a180c2208d310a5a233c58f8a7f0c2e01ac4ff817b01da06ec2418839015e21643d382ff10ad0fee258818f13e909161228087096230bc074857b03fe0734337800f11110e1e283850d05ab07cc31442458962063c1228575196a0d7c28681ff0c5109161228c2f0a0e1a2c0c784b10e0a07fc0dd8629039a08b400f8224848b30bc4ca81f30006003c3148b1f0a1a1a2c0dd41d5836613e461d849b037206dc6918c2f070e177c12283fb056a19a443382d51462299461081d5134d0fee12284f909ce126c2d98a8d048b06cc1c385df09f2126c26684ad0896184429682cd0592095c12283fb04160f6c2b78b5513ee15ec2758b9710e113ae08c8ab887f7177c56b83da848b177c6918c2f03fe2f940b3816302d209141aa83fb0d3e10c421dc57b02a90e1e0d984f9093606e40db8c2f08760b3416485e103ce15041c384ea8a8314b42a04609879e1ba22f0c5e10406084a2f0c20b01b2283c5228a6f0c1224aa21dc4f9093610ec52084e7944a2ffc105443b836613e424d8d23185e07ec0b1843314810e7636a86de86db080c10288b30ef62b5c45881fd0c6a0db464d881686db2b5c458840d115d0b1e25584e6854b228c194403b873e0e7423d82a4806300c401d8902853f0db4163401582f22e0400a405b89c20ce419e816308e6016c23d829f147e138419c829b08e611ec540429f8b32156c2bb843080b710dc21d86a109c20cf4068833905360a7c57f8a3f0bc22a646b4805a9533138421b8aff067a058c4c584e1086e0ce451f829b067a0344350843b099617862f083d714432cc43274917951210c2350c4e1067a058c21984e106720a6c51f83dc8877138421f866f0d41104e02080e9122d0676158819d082610ea231c2b908c624c24f0c5e313c212720e2c0b10389280e5a08a2093fb173410d85de8cdb124c336467193fa19c455149fd93fa280c54c49fd962a27f2561c0ff10ad26be2c98597155120b64d7882c83f30ce40fc833a958307bc0dd4abd810e0b723e1c0030f851a661038698920b29644824aab895e2aaa55cc0af10792ade0a18b3886072a4c1818980816716540598b2e8dcb1b944ff4ab58b921b42024c23b046a01241734ab38dc608f2556c4f901622ab42bd84c70e352ab63e980b1098e15e427a86fe8c9b193463646e3895a1b8a1f2c01f001e070435242c7805e0f92023c04700c60b1c0444aab86261332355c1b50d551a8e0d68b470801039607286a29553166411e88610755185e30b8b4290b702c4249885a802b037436280148313117c0c44aa78cfa1b2a54dc52307b9068e0d1820a83eb082c0fa81ba952f15f454b8a9a930f062c10581ad130d2a86058841104152a7e6068b450ac615f254dc6d10af92a5e2b285630b9123de3eb88f6848309040d54a8b967e00724d7c575098e13cc28389ae950f180c6038bd294f70b7c2df8613163929de0d9840094eb058c4004a718336177a08ac11505b929360f18a0e948316cc54649278c92132449348d99822236206dcb1b01b528de366849c8d5706b420046a19a220cf21cac6a10d5501ae1ca806a944330b451081aa9183059c46041c5838a1012467c41b0cd9054e0b880a702a512e625c81cc8fab060c16b43cd919e0f343ea458f8b1e330a2acc0b10ab225a4324857e8d331334257869888ef0c340c142a981262eca0c1c2a5079e0aa2098c477030501ae0358130942b007c10b8c868b770f6c6b183e0891716ec24548d383c629321b0c36111a528262f582a68dc31b842e6418795fa251c56d8187146527b603682c903751196103866103fe182a22dc46508b5277e29186ec93af2874417494b95be252c51b818716011c06058870093ab07fc24985d50d99273e53a8209139d25ce2b38cfe8ddb02c4336424f813633c412786ec92cb27d41d1490d8562))))) (q (q (q (ReplayFast.packedGroup 6 0x15b42b9c57b085915b65ff8aab086e02c42a781550e361a244b485eb096219a22a7ca1f09f22ffc61784cd0a9e325c21781630ab3082c0d982d88a9f2ffc27c849b0a8d0e5e5b1839708a1151e2bd816c893b00ec24e44f786aa08da056c03b0415023e0568093011e138a24cc56d0945125e38a84a50d490c264ab89d3061227aa01cc039006600fc47844158b6e0fb6035872e879b177c0d489fc878330bc4c342c18162132c38b89cb08d9072e47f86aa810713d404141398aee1662073c54f098e110416086de81b7132417e406982221e8202ac0db127d00ee073849900d2125c058805509da1f4c09c8433085a05840b18415039613dc1c283110b0e0034008833d088e0d5c01d41398fd60f041e6405580aa072c24c8547036e01a427c86ae80ab072c0db8201093201a427c827b191e0cac337805481cf0bdc1f640698396125c24c8139008e0f8202eccb9008235a466b80e700b9019603280688aaf024c5ea4551806a174a2a6c7d3151915060d6800683e307c40e443ed87da072a293cb1b1139139e3f9884b0eb203fc42643f581620fd2208c6870d01004e0f380130821135e2908444891f168c47043ed893209ea1d8c4f90cc213321d7c4c9099611cc51b434f9876127437184a285d70e942b084ec858315d41a74293842202c42214211828a15d42d141df8992268a013c50f004e2d141c783ed0b31067e1e8863e81432dc4050413580f2123c2e0813482d70f241d787de80d301a40d3816a82eb077c397415b97c6082a09ccc1f039504960dc82ae817b135c4118811028e1d3c3ca80bd10320f24085889d0a81042e03c81750c7618f42e585c30272056c24740bd89ae208c05e8811028e1d3c3ca817505260e941e9881f02460844211819f0c7618b42f9810b0ff2202c092826d100908461fe840f0806206c410856705d608442b9880a852702f43fc8523094102f627380bc81bb02dc3bf8980817b02f40a3820a817b1fe441287950aa2208c0a3874f045e227431e85c30c7619940ba88270b360b0400980a517fa037440e80bd02b61a5408482930a3214841d8854d088a207c293852b0522235437088048527055411b857f0c4a2e7c14983828aa3051c3a78d09103602dc2a2c0a91301150610288248583135c2738825104e206441181470e9e05e43ca83e100f20b0414285410a8a207c5e688048a83051c3a7848702f23212273c20510211366023827a89af2b5c40842fd8df21b320a3c20303fe20420a2c0b1105901fe5d684810485011e20d8551008e139c3ee404788361544218815f008e10b426585410162323c1c2832b001e05142ab83dd028e01fc17e86ff0976001a0a3c1471a2a21843154145808e106c1c2800f0996323c195843102be02c44d088cb0ca6136426b807f028a041c68a4551883615442ac85830aca15a464a8b370655156620d806f181e10b22a8c5510a8234245c3820b0ab2165453a81fa8ab3011c058841b0b06132436a842d181e06ec273882c8aa3011c5c380b10836342410581f7034a141c1c1868b0b05150602380b1083623fc29085891002139c21681630fba303c1618541175a219432e82428a8334245c3806f130d14fe38586b68a3b02c4277c649187913ae052898089cf0b3421644e389c6082a023c4e7008d138e2718a3a808f2e1c058841b1a12161446787dd021a082c21881a502c61b7451d804700dd139e5c380b1083634242c288cf021a13e4097847504162afc21844df9386082a1dbc05b18462a921d4c08d07520f0c1db88da87530ea43f440c5857e337200ac0c5002912e64e38a8c841b083428c8b26891f05d45c4448b8202287223bc16f19f1022e04584870b1d11be0fe87f488d714841af44638f46044442744618e0628e2004c5510926299c0044451985a16b45b141f997c619bc0fc444f81561f221fdc38518ee0caa17ec48f1195052617e8149035d0f9e22185f6872314ac2a6438d88ae2f1a1bfc0570066115c23582bd09150dae1c6899c86b315dc5a0434f8a7e0fd411e433382520d6217fc38108c217f2176c90d12050b8e59b866f132e1bda130c51d0cbe09820abc1570c7217446ca4031806226f40178910827704ec59c4245827a3652121c35f0706299c2c1423f94ba16b41124153888e054a10fc0b1156d084625c8840839706e453b41c182e622fa067c4df019d01ae103806a824b049411f4149832605220d1c3a5130906460c886a682fb0c241b54153889e0d3a033c47300cd04fe058813e828f136c4704107801215f204cc56715c10246062813d05be054c2e786130c420ccc2c683e680eb0bcc04c82ec80df01ac258818f00ea15d403786d515ae082a03ac12f0962063c36f806f943e01bc258818f00ea27d41ee407580d6106c601806f00ea082c0f9859880eb106c0be406f943e01ac1ea806f0aea0242037c41b143e0f5403785810a322cdc25881cb086e300c1d2818f097e21ec43c887309a220bc27785210ca20d7c33289ad0a4e2caa037c12f00de0c4c33782d70bd60a6403a81f30a1d01d6097806f06260b5c2f5831b013e20040af841b028a27e44da406f8836300c035820b143e106c035812f028e0c9c16182791002058c0b08c03031e070403a8029034601ba03ac41b143e0e44400816102be0f3c1ea80750232084408381f313a1) (q (ReplayFast.packedGroup 6 0xdd4546402d807200dc487802d12c50846298855e833f142c386418385920daa0b6c2bd006611742f28b230bfe191c13984c51911042e1e4810b19cd056e61e8c5913e1052e24c85550f95051e291885b0dad050617282568197032c08c411b80a2046a07cc473093902e665b8be30af61324058815b0146342412e816102c60cfc19d86c309c21be426b8aab0636285c08c80b9126a0f6c3e9878a8173262c08c815f02c20e9c10580a312ba0b5a051c0f9017202c40fe81b7093612542ea815501461b2a07cc0b904ba058c0b08ad70162126c24a815501f2165c221850b1ae6062207cc33d01df12bc36540b9817209740b180b1000a03bc004882c81df02c40e8810d075e0cfa05cc1b304ba058435c81b9016207f40db80050baa084427f81d10d3a16041d78515106216dc1908cdf03a62832057c44b099901a610181fd00d211e4163406983fa01a40d981ad0336063412e800502be02e407785750a0e03245a08d49053202dc05740ef95ae1a742c085150f3a1d9a064c5070d1502e653584c90c92240436f40af8e02005c0ba4069835a06a403480a3896213241094069858e06341c1818d0e15019e00f83e5044d00f608c89c9004701a4423400581f2067c058857b000a132436f802302aa008c2bd819f000a132405886df063a106c07c8579010e2af416b83db052e0a4451486ff058e04640f3838f028d008e2bd819f000a132405886df083621aa002c0670046001431a89b113010016011857b033e00145468bff05d5008e2bd819f000a158407c852d016215e40b6808705ba0b6c34c8b4708661ff2002c023015e03e40028b47185e25d44b040058af6008c057898d033e262422a80a301f2019c4bf803d130613f41b480b902da150c1ea851b04d6107432d800507c6099a05cc455010e098447a403d815e008c4bf80a301f2067c033857b007a05b41a883cf017100f64c685f711d6009c1aa89c912f600f417f40b9883a0fac057806b026e094c4dd8870815f028c07c852d033e15ec05b8c21184a021c0578b3f11d60f3c2dd40af8af602dc0518c251a3e021c09b8beb184203e461d819f015e02e41a18c2b107a0b5c0018aff030502e65f580b1083a20f4024804b01720502051cc15033e15ec37e80f90a5a019c2bd834315ae028c443858f184a0d5c18740a395ae15ec1a18067095e0fc447984dc804703e40cf80670af6028c01188eb073201ac09b814b182a0f841a1842b110a263c25780c907e20bcc0778b39166a08ec418438f8b7602ba0a5c57b00ce03e40cf802311d60e641e780870146348c544838f07262dc43698aab05ad008e2bd819f081617dc0a5802701f2019c27986350efe0f5405280ab0f021e1439e80230f0513ce64080a30af601ac09b80ab14ae07644478a6314a1102e05180f900ce15ec1a8839982da18d21a8c0f91876067c035813707ba0f6c043842b16e2195459c82d719022d1c2de882e81f30e641a884c7016215e448e89f50a7215ec0cf80e7081610ec11d8235190228d407c8be705ad10ee0da84cb0d45102e08c814b829627221ccc4c7016215e448e89f509ea15ec103819f00ce0e644d88989081610ec4c1802709ed10ee4c6845509fa10ec4b0867f036a25fc47a836904c110ee4c681930b5608ec640897e881715e41cc84c7016224744fa819f01ce0f6c56b83e687330d440308a8d098e02c42bc891d13ea067c073845e86a3131c0588579123a27d40cf80e70a9a131c0588579123a27d427a857b033e039c265820700ce30541a889b10c6a26344bf898306d20f5c56b888686a3143c4e88c350ade0f5a0cfc4f9033e15ec1a881550af232d40cf81370732235c03380b10af60f9c205843b036e1f0c1af84c9095e26ec0ea443b8646350a205c13707ce06dc2de43e782321e7c4e44399833e01845468351073204dc1da4399833e10ec1a8c49b033f067c17b8c1500ce0ab60db8928833f15e465a849d033e128c2798d22833f15e465a849d00ce15ec546863f033e0232033c5790556019c2c382ab055a305420d85791a1a01ec1a085eb1846329c2158393122e299c26d84cc855b0aac1568c150683181c54642ad925a019e15583410372019c27982ab0af630540cf8d23062e0c8c2b882ab07b2102c6704067855630542bc8cb501622a2425186cd0a662a34257806705590d062bd855b182a0d020cfc57b182a0e640cf855b06833434539807a833f0e6460a857b0686067c20d857907ce13e405b852d1a460d442518a8d06821dfc4bf82bb037223d21cccad7083602c41cc83e710de16c42668c2f172a059c2ac4399982a2b5c2bd8343033e106c2b085f70d3610ac4e88399110e02bc6a1858f937622121f3c57b0af202c4103852d07ce128c5ff458d8926277a1b3c11913910a4e149851f0bad02e602580b88413273c10483668b0f32d424e456d9556348c19c42df9086212442282df08122ba22a7c2c304f510d62ba850703bd10ce0dd81ff072d01862b684350b0e153c2b682d300c210cc0bf842d02c213d40da80b10b1a021426385730af2039c544885f12ee032c2f588b9146a275a2c6c2010b0f2ffc2a7842d143e15cc2b085468adb0184170c2e108590186058854f05b60b742b6842d09ea0c74544847b04021ca45a38061037515b62b680471a4515b65ff8a250416) (ReplayFast.packedGroup 6 0x27621ecc0b109ae10d405c43cd807604f442d80a3826e028a1e4c4bb05b10dce1b987c0855b0bdc15643b389da1aba13ac27502610ebe07d8a92872f075c305872e871f2a4c50781d703c6024c4c043898776041a124c24907510de608887ac85db1ad460b86ae812b0254491428d8d3e08a2104c20913910a1e46086c282b707f4417414789a6166c278413d80122a4c0db80fb83c2283a00eca8b003a03ec1464135816212342d140dd87020bb206ac38f03ce037409e80d50162148c0a382fd0146160409a815b0d2610741f1887e827b04f408380d5050e0e3c06184d30b3e1f042e380ff097e0ecc43e852317dd0a1e083813d01aa14cc0fe80bd01fe0e946c640d581ba1f0409e80d510ae04644e4885507660de206ac0dd10ae07f405e80dd0f820e5406a83c9108d0576002869c827b0e3c06e8787050e148c0588107027a051c17e8145072e192a06ecd0901b904f626983e8820f227c56b889f03fa041a09ac52309de0a3a083c3d90fca0f341c488e5075e1e240528171017a04f40618b8f072a16fc2e188bb0bda18f41e48135020e048459d8a7110d904f63f288dd02460ebc3c480a502e202f40ae813d1102238c1f1c6ad13250f661e683af0f12029405b895701620ebc3c480a507120f3405b88e5028a103c1ec81190a46001414743d992b6046429182fd0b010f363f283890162341429182fd039d0e261c48ad7113d0e263f283ab11d223b444f88e50b3a0ebc3c4838903fa21b405e812101860ffc2d3814511c610645ec888085d30f645464107875e1e240bc80b10b16133c2138a0507fa238c2b385990c9614c42978533020e0ba44b943af8406227a1d5c11914be27221ccc5670b050e5624d869287132204136889e869f0eac480425982860962196c06107aa055218ac06314110bfe2b4882e85fb15942b18ab4851f216c1c4428782321af44e4414581ba080c4474009828a00240018495050e02c423584c9016d0a1e0048145092a15ec14380b108d612bc08f4287801202c424a814508d612c4264825798362d1c2db414584ae00260a280b10011095e24d88e10076000c051820b0162110c0f9828e84a7348c1a742238a8e27820a9c5df02a6092c1ec81610861054e29a83dc810710ec041412b888e12bc12b407795ae0652021c56b008501263428222804307dc61640038256012404384c900060a1c32486df05fa13bc2ba89010bd611e416b827900ed000e101812b099200145aa8049010e01ac0018abd050e0c4c190895f0042199c13c8153120d000e1298003016200145aa83db0256132403585cd062a0bfc16182970ce20d7c50d8874862b04ac02480870b760c5401a4253800600145aa812b0092021c035832d0b76094c60e8279189e08dc417432d800a2d541ed800301620bfc14b86ec85ff04ac2648049010e0b5c4b2832112bd000e0028b5502561324058806b0aea000c1478524825704ac10382ff0092021c16e857b05ae15d41808d23047a2d5438742ff810e01ac1038c3b0a5a02bc0028b5518422dc42e28b47035f09540d7412b840e02bc002852d0092021c09582db099a1a6416e84af03fe30841a38b4716e200440dd8ad306ae1142095c207015e00145aa852d009204ac47586d1065a12bc67f82fe865b081c02480af025630ec17e412b840e14b40028b550d320cb40958c6305fd0cb60028b550092021c03585bb168e30842db4315840e30845558b710659000e00186ff07b501260248005062a04dc34e882e862b04dc058804900d615d42478443051f2cb44174049893600145aa808700d60e640248471051e1484058868309920e546128d43036e08cc18a82fe872b2dc454785c504a90a3e02480050c1d047e155828f064e0752024c1b3092a000c4808399000a2d54043806b040e01245b881b70e0208ec11a8685072a0b9c2968b35023e09e44dc87e112a21132024c003120206dc0244399892a0e641d3c0050dd90e660028b55000615d42908901079a02c465a891f07b633fc22f871704aa2bd219dc00d00ed0ce6238849c863b118436141cf86a215fa0c4c0ab039d035642c8ac30ebd034617b80b7051d00a60588aab06760ce42b6825701a2165c13c831d0162035401485db12e206242ae82cd0ab50e5e002810c871f07f405e4379840a07f452f80ff0c0202f21b2c443094509ae518894515f60d943398af0839723fc0dd4083839600ec04184fa825b04b41bc41538a6e054a127c00f04d507c63778396812f025c0f8416f82de1ef20b3c167049d063625b835e81cb0634072437d87aa18220e8c0b103a10dde0c58aa686eb111c2d44091881202421b5c0b1119d0d8e03189ec849f057c127435586aa27ec4ed836313e50d563f3837d15750c3e6118b730801073e052875a837f07cc0e785650b31055e20681bf02ae108a06fc0df0f790b1e08c82c681bf0c3c3ed82030e7a142405281fd0f26134c5c785bf0bda2b5c06f8ab10fb20ff40ed85f486a300142c040df861e1f6c10181fd0e7a2b5c3c980a50fb2037c25f8bab0f650d0e5f788370afd0c3e10287bc85ff095454742c788c6272215ec1e3130109ce1e7806081432dbc60d80050e310086010801f001e109404380a084d7007c04986a484cf2a341bb89c884c300145aa41e989a607a2109c49b05b900e62d1868c806f))) (q (ReplayFast.packedGroup 6 0x81c0eb81ff082a038c154800b040603ac0dd88df018a222a075c033027a216a073c2bb1255019617388c280a31f441c487ec801701440eb806500a2080c20a80bb0016081c001888a80cb0144019813d0162075c002866c80a307fc019806b07da267c1348051047a28c40f08af880a32a340ff83ed133e03ac035818f040600cc0a581bb00a2019411a82fe80a307fc23e803381b62a4c073803301aa03ea019c0db152603ec01982ab01b6039c4958a9301b206b40db8a451522114c363802f139230fc028403381b6039c0198589075d039e074840a806729bc06d81ff125600cc06a8081071e075c4c089950cde119457f82fb152201ec0dd88df08d229f206ac1ad036e035452240db80d6036c52981d3141d036e0db81ad036a000c522858901ab2a4449580d914de01ec01988c880bb03a402e40bb80063062047c0b10082129412c408d803a13ea041c3a9049205ac046407781760da41c089e4807700ec5488201011e020c03b408f8906007462d808f0bf2182a047c0d5057a023a06ac083141d02d615f81330911023e00e8a928113234c5004081949a2a4a03bc01d03ad017e0b68c56807f21841bb402b814e2ee2013c1431335008e1de80bc801315ec013803f00be002426c83850b1224f421280110a1a1a2c0a981950449002602f803f004e132400480b10aea15ec00e8d0d011202e4040802b011e0634233820b180601dc1f08119004629bc2a1838d13d1023e1ce83dd07c21bfc218801302c2142c4b240818af613240048d0d0112020463d801d016215d4047846b0a422a6c03b8b411542225a047c57b001202c41a78b1f1072300c1f083eb0b6d02265aa8137032a20e2040c4c9001202c42ba801d01720224040839d0c92062c50381ba8103132400e80b10aea15ec1ee86ff07c2300c218816112ca142c550405f804e1324004803f00be0b5c0408085003a000c05c80b10aea02d4047835f08d60634286813f02b5023e00e80b9099202c42ba857b0cfa023c193881501aa313c1a440d5888206d42db82330cde285429e83c6811f19f42ba80b10af60c6c38a80f50aae335c5ea83f91672110400e81b5011e08cc601828c816b29bc00182ab0992002405885750af600742a18523073a036c0c583d302320f8c23382650b6e082c1c6831b01aa067c1aa405f8af60c8407b8718807f009c01f857b085a13240588575027a0b4c48282db06420c4c08d8279036a020416a85b707f23624286829908be14ec0d1403f816213242ba801d02f624142bd842d10d1009e058857b003a0514013842d00be00fc09584cc80bf0aac0ea8920807f028400e84bf05263434456836d116622c4268816f081a0852013c0a1016215d42bd801d027a34346918aa9004e00b61b68884804f02846868003016e1c6453782310506259c48a401d899600b4013801d154a136c326801d17c602c409584db0ace1c2c501402d8876009c00e8be300be132c01385b7003a136c5528207016a0a8c20040278dd600b401380b1098e15cc2ba84f50dfe07a401384f909960074490402d804e13e400e84cb124200b401f82070996309a01fc02709f2158452580e7003a081c21382d30efa132c2a288b4804f00b40da802d181e081c01f81c504b613d4265857b004e2604466877e84b700fc2bd802d181e29bc07388b7005a303c4a041c5807e081c4d8403f805a00ec6078a6f01ce007427481c5147a283c5488a7d151e2a1401f82f908d1071601680e7181e29bc01d84e90362127c36d40e7805a0074073803b181e3432073c4f9003a0abc155825a805b00b400e803b0556096c49840c5818a24dc1598948805b132c05084f90996081c05b86ab14de00b45488981003a13a4507892b14fa0adc0548468803b0074265854f052e136c07384010e560df2073c29709b600740588063059600ec38980e715de07141ee4297803a132c2a78207052e100403182cb184e246437885790e310a5e00e86ef15de247200ec0b109f20074030829701ce199a151c90b19590a5e00e80b1052e13d4202401d899610cc5b984f9003a2f0c13e81ba803b10cc5b982a309ea13e43558401061e0edc18a844108f6104c5978a8912a600743e983f3028910ce27c891b10d210b45568a8c854731ac1518c3308010df61008c2c85d70f841758a8c843707dc3734029808e136403082cd1a4614b42668c3b059e2dbc5a384ad06fa00a410d81ba8857237c07c81ba85a324f40aa42c5814a1d9212dc4cb04f505560148c1518321c62014c2d5047212fc001842702aa0b1416682d10052018425c87af0e661e9412d87ac82ab109c00180b105aa028426486df02a9109e26580a085ab109400180b1046624242db84b105aa0d3a0f8c2db03e206ea212c23304f602c460c84c9069e0b542db442380d616da0c5c18b0a5230f458f40dd81ba2532205c1b50e5d0bfe17f857e881304644e4837910ad07a65988d828337066c0f442e7877e041a0bac4930ac1021e4f18535027a1572028c08700a207fc1a3858500a20c7c59a82e703ba2dc4524411b8162320400180f7021a2dbc26584c902361c240aa411b9902183c08bc0030ab6055207bcc3f0236320c0288117166a03dc4e0817487ff080c06a43f19582075a1f5c597132a13d44cf85f70602027c2bd832687cb000c0aa43e397be) (q (ReplayFast.packedGroup 6 0x12843334051813604140bf8050820b047c04d405180a2041208fc005085d041604d85df010e278c2a641018b5a1532043c087093a11d419c824b02c200743548c3a813700b4070810501360c8c18d81010962083c45e81bb0bbe0874359826b04ca1aea04dc09b020b0384082802c820303840168101020b01ac286868a8203038401683230c3a04040dd81a7020a236434e8710820b04a40f441018c3a0384016832301f20ccc383826a813700b404d817505fd026e0708101020a026c0fe811e813712c400e81cd002e007c04d411f89622da4070801d04162b042eb818113dd041608080e1003a04141058ac101f21c1c6c44105803a028c08a4101803a04042eb82ea82030014080838b020a2882070c02d01c206d417b811f127a0c8403181251251047e08f80050e320104109411f84a606d463f85b681db00740b180d704ba082a070c1b90dfa00b426480ed04a606d44808c7f132a16da016c02d003a06d405b8a60805b028400e802d0a5a30ec05b80e1059a184418783650446047a070c01d185e095c016801d035e03840b1825d04160a840fa40e1805a073c00e84cd0142054461d830b0c2206bc16b833d06ea0e4c0198a5501c200340cc8362831302dc0c48980839f06bc2c981ce85430074617852d01420c2406980d7006629b2106c0b7130106be00e830082a30074691414d855629bc4e48a0f0d922a52016c0b7005904fe4c08005057e28b40a6892480a300741a4402d930209ec537802d060e0014547402d803a0284028827b00f600b2050c0b7003a29840508151036a06dc2b082dd0572260452588b5015204fa0a8c149016e09ec0a4857b02a226040d788c5089e08341af83bb057505464c0815115e906be09e814914b2007461d8611016e246c4c0827b0f9e0a8468682be82930074617813d0c2215ec2968575016e052448d8cff035e30fc38c4149803a02dc2bd8611185e095c1c8864f029216ca1c8c01d185e095c09e8420841b02dc24f41598c82056433a41c9803a147c2ba81df0171037606e8a6e837f06fc0e44121999618ec33285f3079616740908cb30722083434a41d5936e2e641aa41c7838e2abc0ea42878756080205dc41b016d01fe432807e816302c4143408f816202ea001c003011d0ef600184e2804f02c401342c580060b121dbc00307b100560018014875f02c41fb43ab80061bd204ac00301290ea60018918865b000c196439d8006139a111c00304450bf605882fc86cb02c41b240ef816203ba1c6c0b10e090e26058846a81a3000c06840438006010a1c1c0b10c9500e60588038828302c40a04189800606221c0c003092d0dfe05884348173000c05c40ad800602b2160c00305810df600183c080ff02c403f4377816214fa0efc0b103bd0dc600184de86db02c426b436981622a5a1afc0030efd0c76058831c82f702c40bd42438162090a03ac0b100e903b605880ec869f02c44d743498006272a190c00317a10c560588904862702c455441f5800607d2187c0b10dc50c2e0588ab28613000c4c342ff8162249a0e0c00303810bee05886be85f3000c30c42e9800615aa173c0b114150b6e05889f485a702c442f42bf800618d215ec0030e290aee0018892856f000c63d42b381621b0a157c0b1114d0aa605886fe854702c438b42998006248a14bc0031a750a4e05886de851b02c4366426980061af2132c0b10b910986058852884b7000c450425981621112129c003197109260018644846b000c5a4421581620e0a109c003094902de00180b68417000c1054207800619ea101c0030cf1060600181808403000c3a041ff80061d1a0f8c0030ea90786001875683b3000c3ac41d580061d4a0e9c0030ec1071e0018762838b000c39941a380061da20cfc0030edd06560018736831f000c3a6418d80061d2a0c5c0030e7d05be001878c82db000c39d416b80061dca0a9c0030ed9053e00187788297000c3ae414380061d9209fc0030ef904de00187308257000c3a8412780061d6a08dc0030e8903ee001873481d7000c3a440e980061daa073c0030e71038e001877481b7000c3bb40d980061dc206ac0030e85033664a84b50f95020e04182e8818b177c06683de817715d41c381de816b0c94185832e815f0eb4331409391162b5c4618093020e1f441df8a8d18b2222c1d583cd1879024e44588c7020e2b5c46183bd0c1901ae09e81ba80cb0dc411d403387262142017c5010a061642005c30907022712001c00b1526000c497400b80d6294c00181d91301000e019800300162a4c2298b248017000c01980bb14de115c592400380662c94019802f125603642418203035a291402b806514de01ec4a7837f1882000c54682dd078a1eea001c5430006002a032c065063e2a3c07a814f13910196019804b068d000e2628a93000609841f04051815e094a019ca0f03c2074c549806b14a500be0748981036a108c040400b8066036c00581b7036a06b406c8a9312562a444e48a4501aa00bc22980b5151a1b3c6468a7c8067002c0198c3f01b60a3a005c00b01d21052005c09300d616dc00583a5040e024c0018bff00a2002c04980bb14de039c103800b074a024c0018bff00c9024e00583a503fe00cc20a81d7072e038c0498c1705520314109849b05b607c402681bb185a01b40e38126818b) (ReplayFast.packedGroup 6 0x3e41df83c3072a212a07cc51f022a148c1fa809100260ff40e287af0f5a1e3c0e08a690b3e2e72048c51f022a0fd412c85230836105c04881c50f5e1e9406f80f90f55024656b80f7075a105c20d83a50a3e045412c85230f3e20fc08b883b0122078208bc1150b2e147c2918871112215441cf823f0d8104562bb80f70a46166411e8533022e2b5c08a411f814a167c0ac41178aee1664299810104c2148c47c851f091612ec4c987bf01fa08f42bd80f7022e106c05b8361023b2d1c39741178a4615dc2cc8533047a03dc08ac41115190406291882e81fb148c08c40f781ee148c41e40f994f600aa046c51f07ea04d404640f7840a0ffa049c3bf0125007600e8246805705c401540ed86d60022072c15d17dd038600e84cc805300a400440dd865a0022064c01d0c2102e600e8c2e8167018c1d440a3803a30ea050c009181e0b8204dc2730011024e0b98156811f04bc004402d805a17c2043c01d03a101ce24880b280df00744d2406989560dd2030c447028100e60308009801200e4016801d09920b6c034820b089201bc0398595042a15a417e8515034a06dc37d82ea80e7002401684c900720b6c00e806904160d44037c575135a0e22034c009005a007c004825d02c600b400e80a30a3a001401c85810dda0f942b3897d00d203d449e8b35137101a60168005003a002412e816300721bb44be84c902c201a449c8581046e2d8415e8718801300b401c84c9001a01bc14d872100120064039851f07c101ce01c800d00de0a6c1d3406f805a00e4002800d003a02e437680ed12f90026006801905ee00741e9829100120f92028c5270d8901260dd81fd0c6100e601c802d003a01241ed8019076e0142024c02d01da132400281c905261bb4086893a807300b400284c9001a012400e803903d101461f281e88093148c2c6829280730f9400fc57505ee14840ef8008801b00340288039000a183c0378563042a15a4024801f044d01be2c08051807214342ba806f00a20bdc004406f83be0142006c039003a2c7c0078011035a00342578c61112a0c5c543893902ca05840b485af04ba0874105806f061100365cd8045163e06dc00688ff1652006400e808700e630ec3ea813e80e723fc5948072810f2ca447f802d00e70014193406f896207cc128837680cf115c0ce403d803a01ba01cc067036e00e4033858900ce06d403d80390079019e0338005180620f408c815500e6250203bc1b901b901ce033857b15ae10c40af89c1105d019e01c806700ee0b44537813d01c201cc5ad88df00d501de033813d005a00e4070858914de01cc0478b5a80cf00e40708067036e23fc03d807280cf021c01c82d114de019c00e80e1003206ec2158c650306047403b83ff1079019e01c802d05a20384537807305ee2534506827706f6001403340878072237c0d682d100e606cc686407380320e9400e84bf012607644258a191089019e4a38adb05ee0b445198a6f05620a0a01cc03900ce01cc00e832c80cf00e4033802d00e606cc2fb86d10705019e01c806700e7014400e857500320d3c10d80c8807300e40288087027a01cc02282d7011f00742ba81df011e2cb40ad84b680e700e4035801900a20bdc165800880a3006400e834f060100e6155803900a2011449482f703110146028801d09360f92028c03900320b5c0dd8b1f001a00cc00e81168073006416682cf0395006600e8019004212841f2401980a2028407c8019013600e401682d101c20bdc0398928814300e40108429005a15c41c1403980a2008400e8061036628941058039143e0ec201cc4290ae200e42588a2b05b1026e0db8051822a00860288a25027a00b400c801d01360384264825d02c207f439280a10882141c28584b705ce02e41538021067502860288a25005a132412e8161013604f418a85750e42077c1d081e881370144512801d0aea04f401684c904ba0c540b081fd01360d6c546409b855e187c154405180a220ba043c0f711fe0b52028c05100c204f40a484c9062a006450e83870a49014608c801900a215d400e808702f60d0441c40878af602dc38c4051927a23fc2124019803a0064028802d163e0044043850d198e026c105801309920e3204dc01900a22c7c0088087198e143408f802c810f014400c81b70ac223fc0da82dd05d501460308051010e278c04d85170201026e00c8051144a007458f8005001a0044217822702c2058c04d82a306f9026e5338cc101ca092a00fc011003e06a42364051803219dc00e8447143e133200cc09b00a2006466381b30229026e0288019044a111c2208cc7013615c4146409b8136014400c82250882331c00e83e501c212740dd409b80a200641128cc70a22157404d8061088e180c354816105ce153204dc01d0a59006607e801903ee2e7c07e8019034a028426487208033014407e80a1003206ac1108441013502860508105800a10b2056c2b5015903f60828011070a03f408282e90032014430181bb024a01cc01e412581f2290c608410580c200b408284a1027a15d452c8382820b2f6c033c01d07c901460288061005a019c082811f89921c840d4825f127104160288061005a110428b82ff0b5a199a04dc0050d161a72033c05100c200b404d801d04160d24286806b0026021403382c08137007403083490bbe)))) (q (q (ReplayFast.packedGroup 6 0x1484009813d0032160c2cc8007003e01a40198329059e09e401380d300d9009e09e83a5130222940dd802710ee04d443981e5068900ce02682b7070200cc02082d680d30074025803d00a6160c0038029816e00a2029c521002604f400c82150aca069416983da807b012c2908013003a00f42c98577042a15a421881a502c607ec02281bf166a1c6201ec01d0b06106c05b80530053008408e8632803f004c1ac81ef012100760048ad7007a037401c809b0af615d402580290862058c033801f0192007421b8a5480cf00342728312807b00f40828008807b00a40048ad700d2012c0f3809f14de023c0da81b7035a00f42578a9114fa24ac0028a4501a2019a047c06900122b5c0258be3013e006404e8d0d027a0ec42f183390b0e023c09f828a813b002456b8929000a21bc17b809d01a1027e034800915ae00345f1804a80d3002456b804b00d210dc19b84af010603bc07680e0810711fc186812e80d3006400687d700d200f42158ca7069a02cc051837f047500f60048ad7036a038401e88010836007c0b1814f0dd900f6004803d017101366108a93009a076c1098a5280db04b41ed40638096018c036813d07e101b607a806c80ff291c53c819d150501b60258063029a0b341f840638556308405b82ad05ad01165d68bab019900ee0f3804a800f15dc2bd801100a6033c18c80170076011400382e506da0aa403f40078af6033c18c8045083231f40034045819e0c6420c857b008a31f40ee4045802e08c41168521019e15dc172836d07120aa42f58c35032e02c201dc57b0aee014c0678319002e04f41888419007617ac16b8083036a001a01dc52107122d2c2598007002206d416b870f05b9005e09e80cf0022218433e83190832014c2bd81430076011409c803f002e0a9c1c983b2802f15dc0678419002221840a1803b002e011401f831900a615ec031806d053a01fe1eb8b310d5d005e17a80170de1011619b8c79195500ee067831100760b740a1801100a60114098870f02710116067841902860c4401d831900a615ec0088861008a01fc58f833718ed011616e8011000e293c63e403b8286033c18c83110af6018c022803b03fa20bc042821e8077033c18c81430af600442bb84190622011404f8c7d132a226c28387e303fa00ea022c0450549050e0a181b5019e0c6420c857b0106001a0a1c0cf06220c64029857b05ae0044292850d07c20b8c27686f2819f02dc09e8011019e21842bd815105e21cbc5a3807f008a050c5118d0d057e26020a8c09f03b9033e05b85210aee15ec0ee896b0bd62d2a05dc41d00a715ec0088417083623cc05d805310c20bcc0078b1f000d014e20d84170aee148402983890bd601d2029c0bb0836105c479857b00a608b4003405381762b5c20d841711e615ec50e8007035a012c09780cf05dd00ee01d8052829f00ec1de4029807600a20a4c03b0589050e01d827481bb00ec06e41078076041a0a0c03b073904fe01d8370811f00ec0474131807604c209ac03b10f104be01d825a825300ec0ff4125807620d208bc03b1105045601d87fe820700ec3cc410180761fc207ec03b0fd903e601d814e81ef00ec0a140d980761eba06bc03b1155030e01d8828816b00ec3e240a78076214a050c03b10b9024610a84bd0e41023600c808d045a2872046cb2d0a49020e0fc8c7c80ff006401f407384ce0176537892b036a24ac02e80a1141e078c1c78c7f1301017649580a11525016e05381d88043008406c405381ae068421b896d04b60f24390821d05f5012e01d820a809302a417b820c806302dc2dc402b80220da2010c0b709d50066008828f05fa0d42008c13d00320044025802113c60124010804b0056325c48d80828043012c28f855300420ee412e8ad702c600c44ee82b28063006400880fd01ee00842a983b9005624045d58031047a014c1e9840708ce159428f854300b601fc2f481d680b70aac16181d480a7008411e856500962b5c01585531202235400c852300a602d464783fa80a709ec4cc8255124a0b7a010c04b15ae023428f80130a4603f41d280f700422722025c02b00a610b4025802b00a603f407b83d507a2136420382088097023428f805b009608f202dc02b085a014e01580090b0615a4080404b8026082a008c52300222c7a010ca5f06f209a407f86008023012c02780530022147c29180210aa6016c48082590019016e015851f001e0044029804f009600842a9824308ce006407b85430b06159c1ab835500b623bc4c881030bf6255202dc02b00a6012c1974021805603dc29180210b06116414a878a803300642a98091077208f402d81b100e5016e00c8091047a159c2a98901181e00ac291804300b602d4489871880b700640da8091047a159c2a983b91202303c015805b04a6264402e832e8123148c015851f04b200344324019812204f429180190abe098459780c3008231fc109871e818700ac29180190a3e08440da80c3050230a4490832b1696006400340c38a4600ac48d8019065e1854216811908c6195c4f34091827a2962015c0910a3e04541fa801304b2133c1fe85230a8603e40e287af0f1e1e940b880c300561eb42cf8c710736326c6cd833508a6190a015c1c50836105c06f87ab005619ac5d240f98a4603dc0888366812303dc29180910822) (q (ReplayFast.packedGroup 6 0x43c15581fd0d1e1a442d0403d807a0f3c0e083d3004e007c1d281fd0bbe010c0068041803a009c0204043808a0444021880f022e03fc0cf4045820e02f407f81528087167420686230c76172c23b81a3014a056201ec3cf007a010a020c56917de0974020806a8087102400e887f000615a4072825d0e5e01060af899a807b04444e48b3501ea00740ee872f187e0d0a01bc037001d00e60138862806f03e406d859f074a009c0b5811111fa18ec2e5803708ee177c0744037914a02bc0714035803e00a2019c1f3006200740ee40318056079c0db804d001600740138a6f1526291402f8a90802706dc0da802b05ba03d4546802b001627240998013063e0dcc547402f803a1ec2015c019000a21aa014c1bb004f001401381ad00121cba013c0270006324c01381ad15ae00240eb4027803a012c0f781ad03ad009611b800c8027004c06f402184760032001c0050ad200242c1856901ca0adc09e800303fa09740af826f1672349c14b860b027206ec21f8240802f041c00280fd081a003c00280fd02f2041c00c81010c4618f42e1800f000a03f40bc80a5171e02d40fe810280270124007c00f0026001420e80168027039c1008195000a046c094859f001e035450284030382003400c80eb0c6e17b40048bef04da146429080fb0a56152c12e8bc1090e07f40b181bd02da04dc18e8012801f0014094811b0042037c1f484d3001e039a010c00908320e6200bc11b001204a406f80b70156131420789b2802707ac0c5400f83fa04da006c00507ce003407b840903fa045400c87670026029c054800f01b1004e00680d9081200643b3800d0012052400986390ba204945d583fd08320284122810680271414083400f82f22eec665400d802e0f9c006801300321d9c2048017038a332c31e862f0c6e184c2f683e7079605dc00784c5024e134c4048027029613540f581ed018e06f40c285a5027607c2009c0190ece102400b81c5199618f431786370c2617b431d862d07ce0f2c00784c5040e080c00984c10986167c0e982f902460d2c02c81fd031a134c0a38809005e121421e82630bb207ac0638ba30b4e12a200bc0190812005c1ad80ff00421e3c0fe83e68043102400c801706b6227431d862d01fe004c3b3800f098a01e41f3846f004200a4012834b050a07f400c835b002601c40048141066201840db8396804b07f43fd40218032102400b835b0042003a00bc0130032003c2628409002e227407f863d0b86009403c83e708de009c144802983fa1fda013c1fd00120504148806103f20e5c65b829903b9009607f81790ece1e3c01087a51136022c3d04021913a18f42e18288802f0064391401380321c8c00c8767001e102400981c51996071c1f386370bda00840ed80168043004c00c876708120714665863b0b9605dc5ba81d2802f07f40c6819b0bbd004e00c8767001e10240f28054801f0024549400d83fa0632005c02d1255001e62b805700f90016002880102c6106c684800700161614086800d01da020c19f400b800e001420d8a1f1a12006433e82150b06019c0254005801600145a38a0f016e1cb2005c0050062003c0058007023200dc0a2400f800e002c2168005002e02dc31982c68017001c08c8021004e00140078a6f001605f4106400b801e009c002800b002618cc06786148027009c0028c2514b6105c182400b801e001c08c8021004e001405b800b14dd003e01280070032009c002804d130200a40078353079e016a007c04d1302001c08c8013168e00840028347001e28bc2ee81e313d62c0c14f8af2801f0d1c0078005003200a40268007004e21841798005060500a60038417013210c433e8d1502be0eba012c021004e0aac13884d914dd008605b835f1301004e01680070086244c3d440058032001c002806f010d001e00e8007002600cc01080bb15ae00a2010c57f004a158c2b28593000e02dc0198ad7004200ac5a38064805718cc4688074804b004c00380b70066009413d8ad7004218cc1f788f3015900962c98007016e00cc0128b3504fe2644319802795ae0082012c025036a08ea012c027047609f403d80b70b722212009c43102c210b46018007006602dc01283cf04f61854442804b0056148409e80131a1a0e4c2cc856910e100ae0a2827b17f200ac289867080572d3c1d18d0d153e01da012c42d00560f74601843102c6009400380b702be10b4019803517f2012c2a081fa806b02dc29087bf004218541a382c30096053c00782b300261a5c0484025800e02dc2168c03006623cc01a801f0b0a04f44c08021015218cc5a382c3030e00944a5403580560f742164007808e106c192832f1002058c50f8d0901ea0af404a8045006a00e42908a9b063a001a01ac033143e011c20d832f01ea0af41928095006a0f3c400816302be2ce401e8521046608a45d6824312fa23da01ecd09008e106c19780f5057a0c9404a8039999a2d3c2be8239027e2d8201ac03514b608e2019c01d172500b60da8a0f005a01c402e82ab142500b6038805d003e2a341ae8073036a00e4155807100ba1cbc016828318a22842016c2f71a85007e0da8a0f003e0bdc16782ab050629ba013cad70059007e05b898105960b3c00e8a6d0101001e0268325000e14842858b290bde075a003c0110a4a0074025803d00a6) (ReplayFast.packedGroup 4 0x77400580f5137d0096008802b00021282011c019101e0014011880c8037006c011879b017a029404940238096007e00d800d003e0294117805500e201043c8401f801a09740b0859d0036042c1e58a8d083e009c00080c50242200a00dc00d0256107c00480230096003c12e8161004e02f428281110c76172c23b818f04da177c125801b07b6093411682ec802b0054000804b03ce007400f802505920b3409e8be300c6116c0198035005e00740138a6f1302078c044819d144d00be00f8001002a00941648063005d00d600e845b0096079c013807f0f6100ce00e86d8804b00d400ac039008a00040028181009600cc0db801d004e00941268015001a15a40cb8b970432085c0c883c70386059c30d84810e41005601b804b074a005201cc001009600cc0db8027074a0014008803707b61bec01f822d0712181400ac877026a010c2cf81e500720054439403f800200440258033007d01160278001009600c41158001003a00140c0836f0872270404b81dc8087229402583a5007221cc43b834502690006002801900020f6a01ec01902dd00061e783d3074a00f43da800103fa000e3cb80170fde166c00780a503822e3c5c887b70b7e039400185ed156206f404680f08003003c052801701fe167c206805102b2196406080bf0002))) (q (ReplayFast.packedGroup 3 0x424008872f036e152406b811f11510046013824f0491002e0da808501960082003c00300122fbc00387b703fa005a003c003001215fc5f7802b002a07f43e6800a800700ac00a80a50012006c0da8c3f000e07f400180f3052e002a003c02b002a006c61f81b5027a0aac05280270096079c00980f3135600443e0896f12b223ec0898006803704f40158027005a06ea008c0110769000e0028009002e00640014017802e003c00681730b3e03fc5ce8a6907fa2eac00c89a90f710036002804b0032003400f801a801b00240618813004602f4012801b17de166c3cb8519094e201c136800c8037006c415400b951a) (q (ReplayFast.packedGroup 2 0x6401e800f151a0f141434001800e00040154007800a0024003803b126600c40064007941e002c09e801d0326001c397400b8016064c014400b805a00aa003c021046a075a001c007000600ac00a80a50032002c0088021036e004c2a480f30f8d004600480a50056000c00386250b0a0ff400c804b002a) (ReplayFast.packedGroup 0 0x50002000c0038019001e2a341df8286800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20735 : (runProg 6 (evenMask 217) (s20735,get4 s20735 0) p20735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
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
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h14 h22 h28 h40 h76 h78 h84 h86 h88 h92 h94 h104 h106 h114 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u95 := (R (R (R (R Z6466 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have u111 := (R (R (R (R Z6468 u28 28) u40 40) u92 92) u104 104)
  have u30 := (R (R (R (R (R Z7636 u28 28) u40 40) u92 92) u94 94) u104 104)
  have u29 := (R u30 (R u22 (R u14 Z1508 14) 22) 30)
  have u32 := (R u30 (R u22 (R u14 Z1514 14) 22) 30)
  have u26 := (R u30 (R u22 (R u14 Z1517 14) 22) 30)
  have good : Claims4 f s20735 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5429 u26 26),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z7181 u40 40) u104 104),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,Z2350,Z3641⟩,⟨⟨(R u84 Z177 84),(R (R Z5690 u29 29) u106 106),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z7657 u28 28) u92 92),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,Z2645,Z4012⟩,⟨⟨(R u65 Z449 65),Z6738,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1933,(R (R Z7830 u40 40) u104 104),Z1933,Z1933⟩,(R u49 Z2926 49),Z4576⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,Z2156,(R (R u126 (R Z3226 u94 94) 126) u128 128),Z4870⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5489 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1282,Z7253,Z1282,Z1282⟩,(R (R Z2475 u40 40) u47 47),Z3697⟩,⟨⟨Z244,(R (R Z5736 u32 32) u106 106),Z244,Z244⟩,⟨Z1812,(R (R Z7681 u28 28) u92 92),Z1812,Z1812⟩,(R u49 Z2706 49),(R Z4092 u76 76)⟩,⟨⟨(R u15 Z518 15),Z6790,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1969,(R u126 Z2998 126),(R Z4668 u106 106)⟩,⟨⟨(R u84 Z948 84),Z7012,(R u84 Z948 84),(R u84 Z948 84)⟩,(R Z2240 u111 111),Z3317,(R (R Z4969 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5540 u26 26) u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1382,Z7292,Z1382,Z1382⟩,(R u113 Z2531 113),Z3763⟩,⟨⟨(R u15 Z305 15),Z5777,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1843 u40 40),Z7754,(R Z1843 u40 40),(R Z1843 u40 40)⟩,(R u22 Z2757 22),(R (R Z4374 u26 26) u29 29)⟩,⟨⟨(R u79 Z657 79),Z6861,(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z2029 u111 111),Z3068,(R (R Z4744 u76 76) u106 106)⟩,⟨⟨Z1063,Z7049,Z1063,Z1063⟩,Z2256,Z3394,(R (R (R Z5005 u32 32) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5584 u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7461 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2549 49),Z3849⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5843 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1894,(R (R Z7781 u40 40) u104 104),Z1894,Z1894⟩,(R u127 Z2849 127),(R Z4518 u32 32)⟩,⟨⟨(R u79 Z743 79),(R (R Z6905 u28 28) u92 92),(R u79 Z743 79),(R u79 Z743 79)⟩,Z2140,(R (R Z3123 u92 92) u128 128),(R Z4820 u26 26)⟩,⟨⟨(R u30 (R u22 Z1094 22) 30),(R (R Z7145 u40 40) u104 104),(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,(R (R Z2294 u76 76) u106 106),Z3498,(R (R Z5037 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5443 u29 29) u32 32),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1228 88),Z7198,(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u14 Z2357 14),Z3649⟩,⟨⟨(R Z189 u76 76),(R Z5713 u32 32),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1782,(R (R Z7663 u28 28) u92 92),Z1782,Z1782⟩,(R Z2670 u20 20),Z4036⟩,⟨⟨Z459,Z6746,Z459,Z459⟩,⟨Z1943,Z7837,Z1943,Z1943⟩,(R u113 Z2943 113),Z4600⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6979 u28 28) u92 92),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2212 u47 47),(R u63 Z3233 63),(R Z4886 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5503,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1287,Z7263,Z1287,Z1287⟩,(R (R Z2479 u40 40) u47 47),Z3716⟩,⟨⟨(R u22 Z263 22),(R Z5748 u32 32),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1817,Z7735,Z1817,Z1817⟩,(R u49 Z2719 49),(R Z4104 u76 76)⟩,⟨⟨(R u79 Z551 79),(R (R Z6819 u28 28) u92 92),(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1973 u104 104),(R u63 Z3024 63),Z4704⟩,⟨⟨(R u84 Z952 84),(R (R Z7018 u40 40) u104 104),(R u84 Z952 84),(R u84 Z952 84)⟩,Z2244,Z3321,(R (R Z4973 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5546 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1390 u92 92) u95 95),Z7365,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R u113 Z2535 113),Z3794⟩,⟨⟨(R u79 Z328 79),(R Z5796 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1852,Z7759,Z1852,Z1852⟩,(R u126 Z2787 126),Z4440⟩,⟨⟨(R Z669 u78 78),(R (R Z6866 u40 40) u104 104),(R Z669 u78 78),(R Z669 u78 78)⟩,Z2108,Z3085,(R Z4749 u76 76)⟩,⟨⟨(R Z1070 u86 86),(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2260,Z3432,(R Z5012 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5604 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7472 u40 40) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2597 49),Z3863⟩,⟨⟨(R u88 Z391 88),(R Z5850 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1905,(R (R Z7799 u40 40) u104 104),Z1905,Z1905⟩,Z2859,(R (R Z4528 u32 32) u106 106)⟩,⟨⟨(R u79 Z751 79),Z6912,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2144,(R u127 (R u126 Z3154 126) 127),(R Z4826 u29 29)⟩,⟨⟨(R (R Z1151 u24 24) u31 31),(R (R Z7155 u40 40) u104 104),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,(R Z2321 u47 47),Z3519,(R Z5043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5457 u32 32) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1262,(R (R Z7232 u28 28) u92 92),Z1262,Z1262⟩,(R u14 Z2366 14),Z3663⟩,⟨⟨(R u65 Z225 65),(R Z5719 u32 32),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1796,(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),Z1796,Z1796⟩,Z2681,(R Z4063 u76 76)⟩,⟨⟨(R u14 Z472 14),(R (R Z6757 u40 40) u104 104),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1955,(R u113 Z2953 113),(R Z4624 u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6994 u40 40) u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2219,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z4954 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5522 u26 26) u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1334,(R (R Z7273 u40 40) u104 104),Z1334,Z1334⟩,(R (R (R Z2504 u104 104) u111 111) u128 128),Z3735⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z5757,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1822,Z7745,Z1822,Z1822⟩,(R u113 Z2733 113),(R Z4314 u26 26)⟩,⟨⟨(R Z562 u76 76),Z6839,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1977,(R u127 Z3049 127),(R Z4736 u76 76)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z7029,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,Z2248,Z3331,(R (R (R Z4991 u29 29) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5555 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1491,(R (R Z7424 u28 28) u92 92),Z1491,Z1491⟩,(R (R u113 Z2540 113) u114 114),Z3828⟩,⟨⟨(R u79 Z341 79),Z5803,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1860,Z7763,Z1860,Z1860⟩,(R u63 Z2814 63),(R Z4476 u29 29)⟩,⟨⟨(R u30 (R u14 Z691 14) 30),Z6876,(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,(R Z2130 u106 106),Z3099,Z4811⟩,⟨⟨Z1075,(R (R Z7117 u28 28) u92 92),Z1075,Z1075⟩,Z2274,Z3452,(R Z5018 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5654 u29 29) u32 32),Z141,Z141⟩,⟨Z1723,(R (R Z7646 u28 28) u92 92),Z1723,Z1723⟩,(R u113 Z2622 113),Z3880⟩,⟨⟨Z406,Z6714,Z406,Z406⟩,⟨Z1920,(R (R Z7818 u40 40) u104 104),Z1920,Z1920⟩,(R (R Z2884 u24 24) u40 40),(R Z4540 u32 32)⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z6936,(R u15 (R u14 Z760 14) 15),(R u15 (R u14 Z760 14) 15)⟩,Z2148,(R u127 Z3165 127),(R Z4850 u32 32)⟩,⟨⟨(R u88 Z1158 88),Z7159,(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2330,Z3572,(R Z5054 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5466 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1268,Z7249,Z1268,Z1268⟩,(R u126 Z2382 126),Z3680⟩,⟨⟨(R u65 Z233 65),(R Z5728 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1800,(R (R Z7674 u28 28) u92 92),Z1800,Z1800⟩,(R u84 Z2692 84),(R (R Z4080 u32 32) u76 76)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z6777,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,Z1959,Z2965,(R Z4652 u106 106)⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R (R Z7002 u40 40) u104 104),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,Z2235,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),(R Z4963 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5532 u26 26) u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1338 u92 92),(R (R Z7277 u40 40) u104 104),(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R u49 Z2514 49),Z3759⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z5770 u106 106),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1832,(R (R Z7750 u40 40) u104 104),Z1832,Z1832⟩,(R u113 Z2744 113),(R Z4344 u106 106)⟩,⟨⟨(R Z590 u28 28),Z6851,(R Z590 u28 28),(R Z590 u28 28)⟩,(R (R Z2024 u104 104) u111 111),(R u127 Z3057 127),(R (R Z4740 u32 32) u76 76)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z7044,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,Z2252,Z3352,(R (R Z5000 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5569 u26 26) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z7446 u40 40) u104 104),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R u49 Z2545 49),Z3832⟩,⟨⟨Z353,(R Z5821 u106 106),Z353,Z353⟩,⟨Z1868,(R (R Z7777 u40 40) u104 104),Z1868,Z1868⟩,(R u127 Z2837 127),(R Z4500 u29 29)⟩,⟨⟨(R u15 Z732 15),Z6896,(R u15 Z732 15),(R u15 Z732 15)⟩,Z2135,(R Z3118 u128 128),(R Z4816 u26 26)⟩,⟨⟨(R u30 (R u22 Z1084 22) 30),Z7133,(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,(R (R Z2290 u76 76) u106 106),Z3464,(R Z5025 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R Z5660 u29 29) u32 32),Z159,Z159⟩,⟨Z1751,(R (R Z7650 u28 28) u92 92),Z1751,Z1751⟩,(R u113 Z2633 113),(R Z3993 u26 26)⟩,⟨⟨(R u65 Z440 65),(R (R Z6724 u40 40) u104 104),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1929,(R (R Z7825 u40 40) u104 104),Z1929,Z1929⟩,(R u88 Z2898 88),Z4556⟩,⟨⟨(R u15 Z767 15),Z6942,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2152,(R u126 Z3211 126),(R Z4856 u32 32)⟩,⟨⟨Z1171,Z7166,Z1171,Z1171⟩,(R Z2345 u111 111),Z3620,(R (R Z5424 u26 26) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5433,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z7192,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,(R u14 Z2352 14),Z3642⟩,⟨⟨(R u84 Z179 84),(R Z5705 u29 29),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1763 u106 106) u114 114),(R (R Z7658 u28 28) u92 92),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,Z2647,Z4016⟩,⟨⟨(R u65 Z450 65),(R (R Z6741 u40 40) u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1934,(R (R Z7832 u40 40) u104 104),Z1934,Z1934⟩,(R u49 Z2929 49),Z4584⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z6976 u28 28) u92 92),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2158,(R (R u126 (R Z3227 u94 94) 126) u128 128),Z4872⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5490 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1283,Z7255,Z1283,Z1283⟩,(R (R Z2476 u40 40) u47 47),Z3699⟩,⟨⟨Z247,(R Z5739 u32 32),Z247,Z247⟩,⟨Z1813,(R (R Z7684 u28 28) u92 92),Z1813,Z1813⟩,(R u49 Z2707 49),(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u15 Z519 15),Z6791,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1970,(R u126 Z3004 126),Z4680⟩,⟨⟨(R u84 Z949 84),Z7014,(R u84 Z949 84),(R u84 Z949 84)⟩,(R Z2241 u111 111),Z3318,(R (R Z4970 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5542 u26 26),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1383,Z7302,Z1383,Z1383⟩,(R u113 Z2532 113),Z3769⟩,⟨⟨(R u15 Z308 15),Z5783,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1846,Z7755,Z1846,Z1846⟩,(R u22 Z2766 22),(R Z4424 u29 29)⟩,⟨⟨(R u79 Z658 79),(R (R Z6863 u40 40) u104 104),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2084,Z3071,(R Z4746 u76 76)⟩,⟨⟨Z1064,Z7050,Z1064,Z1064⟩,Z2257,Z3395,(R (R Z5008 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5598 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7468 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2550 49),Z3854⟩,⟨⟨(R u88 Z382 88),(R Z5844 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1896,Z7788,Z1896,Z1896⟩,(R u127 Z2850 127),(R Z4520 u32 32)⟩,⟨⟨(R u79 Z744 79),Z6907,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2141,(R u127 (R u126 Z3151 126) 127),(R Z4822 u26 26)⟩,⟨⟨(R u22 Z1095 22),Z7146,(R u22 Z1095 22),(R u22 Z1095 22)⟩,Z2295,Z3500,(R (R Z5038 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5447 u29 29) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z7228 u28 28) u92 92),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,Z2359,Z3651⟩,⟨⟨(R u1 Z201 1),(R Z5714 u32 32),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1787,(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),Z1787,Z1787⟩,(R Z2671 u20 20),Z4040⟩,⟨⟨(R u14 Z460 14),Z6749,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1944,Z7839,Z1944,Z1944⟩,(R u113 Z2946 113),Z4604⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z6980 u28 28) u92 92),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,(R Z2214 u47 47),(R u63 Z3234 63),(R Z4887 u106 106)⟩⟩,⟨⟨⟨Z35,Z5504,Z35,Z35⟩,⟨Z1322,(R (R Z7265 u40 40) u104 104),Z1322,Z1322⟩,Z2493,Z3718⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R Z5750 u32 32),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1818,Z7736,Z1818,Z1818⟩,(R u113 Z2727 113),(R Z4108 u76 76)⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1974 u104 104),(R u63 Z3025 63),Z4712⟩,⟨⟨Z969,(R (R Z7019 u40 40) u104 104),Z969,Z969⟩,Z2245,Z3324,(R (R Z4974 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5547 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z7380 u40 40) u104 104),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R u113 Z2536 113),Z3799⟩,⟨⟨(R u79 Z331 79),(R Z5797 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1853,Z7760,Z1853,Z1853⟩,(R u126 Z2793 126),Z4452⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R (R Z6867 u40 40) u104 104),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,Z2109,Z3092,(R Z4799 u26 26)⟩,⟨⟨(R Z1071 u86 86),(R (R Z7112 u28 28) u92 92),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2261,Z3434,(R (R Z5014 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5605 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7481,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2598 49),Z3866⟩,⟨⟨(R u88 Z393 88),Z5858,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1906,(R (R Z7801 u40 40) u104 104),Z1906,Z1906⟩,(R Z2880 u40 40),(R Z4532 u32 32)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z6913,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,Z2145,(R u127 Z3162 127),(R Z4827 u32 32)⟩,⟨⟨(R (R Z1153 u24 24) u31 31),(R (R Z7156 u40 40) u104 104),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,Z2326,Z3524,(R Z5045 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5460 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1264,(R (R Z7233 u28 28) u92 92),Z1264,Z1264⟩,(R Z2369 u62 62),Z3665⟩,⟨⟨(R u65 Z226 65),(R Z5722 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1797,(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),Z1797,Z1797⟩,(R u84 Z2682 84),(R Z4064 u76 76)⟩,⟨⟨(R u14 Z477 14),Z6759,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1956,(R u113 Z2955 113),Z4628⟩,⟨⟨Z864,Z6996,Z864,Z864⟩,Z2223,(R u127 Z3253 127),(R Z4957 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5528 u26 26) u29 29),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1335 u92 92) u94 94),(R (R Z7274 u40 40) u104 104),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,(R (R (R Z2505 u104 104) u111 111) u128 128),Z3742⟩,⟨⟨(R Z295 u78 78),Z5758,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1826,Z7746,Z1826,Z1826⟩,(R u113 Z2738 113),(R Z4328 u32 32)⟩,⟨⟨Z580,(R (R Z6841 u40 40) u104 104),Z580,Z580⟩,(R (R Z2001 u40 40) u47 47),(R u127 Z3050 127),(R (R Z4737 u26 26) u76 76)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z7032,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,Z2249,Z3335,(R (R Z4993 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5556 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,(R u49 Z2542 49),Z3829⟩,⟨⟨(R u79 Z343 79),Z5805,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1865 u104 104),Z7764,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u63 Z2815 63),(R Z4480 u29 29)⟩,⟨⟨(R u14 Z693 14),(R (R Z6889 u28 28) u92 92),(R u14 Z693 14),(R u14 Z693 14)⟩,(R Z2131 u106 106),Z3100,(R Z4813 u26 26)⟩,⟨⟨(R u30 (R u22 Z1081 22) 30),(R (R Z7130 u40 40) u104 104),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,Z2276,Z3460,(R Z5019 u76 76)⟩⟩,⟨⟨⟨Z146,(R (R Z5655 u29 29) u32 32),Z146,Z146⟩,⟨Z1735,(R (R Z7647 u28 28) u92 92),Z1735,Z1735⟩,(R u113 Z2623 113),Z3881⟩,⟨⟨(R u1 Z414 1),Z6716,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1922,(R (R Z7821 u40 40) u104 104),Z1922,Z1922⟩,Z2886,(R Z4542 u32 32)⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z6938,(R u15 (R u14 Z762 14) 15),(R u15 (R u14 Z762 14) 15)⟩,Z2149,(R u127 Z3166 127),(R (R Z4852 u32 32) u106 106)⟩,⟨⟨(R u88 Z1159 88),Z7160,(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2339,Z3575,(R Z5421 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5474 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1273,(R (R Z7250 u40 40) u104 104),Z1273,Z1273⟩,(R u126 Z2388 126),Z3682⟩,⟨⟨(R u65 Z237 65),(R Z5729 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1808,(R (R Z7677 u28 28) u92 92),Z1808,Z1808⟩,(R u84 Z2693 84),(R Z4084 u76 76)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z6781 u28 28) u92 92),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1960,(R Z2986 u62 62),(R Z4656 u106 106)⟩,⟨⟨Z917,Z7004,Z917,Z917⟩,(R Z2236 u111 111),(R u63 Z3269 63),(R Z4964 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5534 u26 26) u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1340 u92 92) u94 94),Z7279,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u49 Z2518 49),Z3760⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z5771 u106 106),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1833,(R (R Z7751 u40 40) u104 104),Z1833,Z1833⟩,(R u113 Z2745 113),Z4348⟩,⟨⟨Z618,Z6853,Z618,Z618⟩,(R (R Z2025 u104 104) u111 111),(R u127 Z3061 127),(R Z4741 u76 76)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z7045,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,Z2253,Z3357,(R (R Z5002 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5573 u26 26),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1499 u95 95),Z7448,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u49 Z2546 49),Z3842⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5839 u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1869 u104 104),(R (R Z7778 u40 40) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u127 Z2840 127),(R Z4508 u29 29)⟩,⟨⟨(R u15 Z735 15),Z6897,(R u15 Z735 15),(R u15 Z735 15)⟩,Z2137,(R (R Z3119 u92 92) u128 128),(R Z4817 u26 26)⟩,⟨⟨(R u30 (R u22 Z1085 22) 30),Z7134,(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,(R (R Z2291 u76 76) u106 106),Z3489,(R Z5026 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5661 u29 29) u32 32),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R Z7651 u28 28) u92 92),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,(R u113 Z2634 113),(R Z3995 u26 26)⟩,⟨⟨(R u65 Z441 65),Z6726,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1930,(R (R Z7826 u40 40) u104 104),Z1930,Z1930⟩,(R (R Z2906 u104 104) u128 128),(R Z4564 u106 106)⟩,⟨⟨(R u79 Z792 79),(R (R Z6959 u28 28) u92 92),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2153,(R u126 Z3220 126),Z4859⟩,⟨⟨(R Z1181 u95 95),Z7167,(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R Z2347 u111 111),Z3633,(R Z5425 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5436 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z7195 u40 40) u104 104),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,Z2353,Z3644⟩,⟨⟨(R u84 Z183 84),(R Z5708 u32 32),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1765,(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),Z1765,Z1765⟩,Z2652,(R Z4024 u106 106)⟩,⟨⟨(R u65 Z452 65),Z6744,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1941,Z7833,Z1941,Z1941⟩,(R u49 Z2932 49),Z4592⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6977 u28 28) u92 92),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2160,(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4873⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5491 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1285,Z7256,Z1285,Z1285⟩,(R Z2477 u47 47),Z3708⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R Z5740 u32 32),(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨Z1814,(R (R Z7685 u28 28) u92 92),Z1814,Z1814⟩,(R u49 Z2713 49),(R Z4098 u76 76)⟩,⟨⟨(R u15 Z531 15),Z6815,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1971 u104 104),(R (R Z3015 u106 106) u114 114),Z4688⟩,⟨⟨(R u84 Z950 84),(R (R Z7016 u40 40) u104 104),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2242,Z3319,(R (R Z4971 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5543 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,(R u113 Z2533 113),Z3773⟩,⟨⟨(R u15 Z309 15),Z5784,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1847,Z7756,Z1847,Z1847⟩,(R u22 Z2769 22),(R Z4428 u32 32)⟩,⟨⟨(R u79 Z659 79),(R (R Z6864 u40 40) u104 104),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2087,Z3073,(R Z4747 u76 76)⟩,⟨⟨Z1065,Z7051,Z1065,Z1065⟩,Z2258,Z3397,(R (R Z5009 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5599 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7469 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2551 49),Z3860⟩,⟨⟨(R u88 Z385 88),(R Z5847 u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1900,Z7789,Z1900,Z1900⟩,(R u127 Z2852 127),(R Z4522 u32 32)⟩,⟨⟨(R u79 Z747 79),Z6909,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2142,(R u127 (R u126 Z3152 126) 127),(R Z4823 u26 26)⟩,⟨⟨(R u30 (R u22 Z1096 22) 30),(R (R Z7152 u40 40) u104 104),(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,(R Z2318 u47 47),Z3505,(R (R Z5039 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5450 u29 29),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,(R (R Z7229 u28 28) u92 92),Z1235,Z1235⟩,(R u14 Z2361 14),Z3656⟩,⟨⟨(R u1 Z213 1),(R Z5715 u32 32),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1788,(R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104),Z1788,Z1788⟩,Z2678,Z4044⟩,⟨⟨Z463,(R (R Z6752 u28 28) u92 92),Z463,Z463⟩,⟨(R Z1947 u40 40),Z7845,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R u113 Z2947 113),Z4608⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6981 u28 28) u92 92),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2217,(R u63 Z3238 63),Z4899⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5509 u26 26) u29 29),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1323,Z7268,Z1323,Z1323⟩,(R (R (R Z2501 u104 104) u111 111) u128 128),Z3719⟩,⟨⟨Z277,Z5753,Z277,Z277⟩,⟨Z1820,(R (R Z7741 u40 40) u104 104),Z1820,Z1820⟩,(R u113 Z2731 113),(R Z4112 u76 76)⟩,⟨⟨(R u79 Z556 79),(R (R Z6824 u28 28) u92 92),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1975,(R u63 Z3037 63),Z4716⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R (R Z7020 u40 40) u104 104),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,Z2246,Z3326,(R (R Z4975 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5548 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1393 u95 95),(R (R Z7381 u40 40) u104 104),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u113 Z2537 113),Z3826⟩,⟨⟨(R u79 Z335 79),(R Z5798 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1858,Z7761,Z1858,Z1858⟩,(R (R Z2802 u86 86) u114 114),Z4456⟩,⟨⟨(R u14 Z689 14),(R (R Z6868 u40 40) u104 104),(R u14 Z689 14),(R u14 Z689 14)⟩,Z2122,(R Z3094 u28 28),Z4800⟩,⟨⟨(R Z1072 u86 86),(R (R Z7113 u28 28) u92 92),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2262,Z3437,(R Z5015 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5635 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7644 u28 28) u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2610 49),Z3868⟩,⟨⟨(R u88 Z396 88),Z5869,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1918,(R (R Z7802 u40 40) u104 104),Z1918,Z1918⟩,(R Z2881 u24 24),(R Z4536 u32 32)⟩,⟨⟨Z758,Z6915,Z758,Z758⟩,Z2146,(R u127 Z3163 127),(R (R Z4842 u29 29) u106 106)⟩,⟨⟨(R (R Z1154 u24 24) u31 31),(R (R Z7157 u40 40) u104 104),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,Z2327,Z3536,(R Z5051 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5461 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1265,(R (R Z7234 u28 28) u92 92),Z1265,Z1265⟩,Z2376,Z3668⟩,⟨⟨(R u65 Z227 65),(R Z5723 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1798,(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),Z1798,Z1798⟩,(R u84 Z2683 84),(R Z4072 u76 76)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z6761,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1957,(R u113 Z2956 113),Z4636⟩,⟨⟨(R (R Z888 u20 20) u26 26),Z6997,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,Z2224,(R u127 Z3254 127),(R (R Z4959 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5529 u26 26) u29 29),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z7275 u40 40) u104 104),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u49 Z2509 49),Z3756⟩,⟨⟨(R Z296 u86 86),Z5759,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1827,(R (R Z7748 u40 40) u104 104),Z1827,Z1827⟩,(R u113 Z2739 113),Z4332⟩,⟨⟨Z587,Z6843,Z587,Z587⟩,(R (R Z2002 u40 40) u47 47),(R u127 Z3051 127),(R Z4738 u76 76)⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),Z7036,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,Z2250,Z3341,(R (R (R Z4995 u29 29) u76 76) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z5566 u26 26) u106 106),Z88,Z88⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z7432 u28 28) u92 92),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,(R u49 Z2543 49),Z3830⟩,⟨⟨(R u79 Z344 79),Z5807,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1866 u104 104),Z7765,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u63 Z2826 63),(R (R Z4488 u29 29) u106 106)⟩,⟨⟨(R u15 Z728 15),Z6891,(R u15 Z728 15),(R u15 Z728 15)⟩,(R Z2133 u106 106),Z3105,(R (R Z4814 u26 26) u29 29)⟩,⟨⟨(R u22 Z1082 22),Z7131,(R u22 Z1082 22),(R u22 Z1082 22)⟩,Z2285,Z3462,(R (R Z5022 u76 76) u106 106)⟩⟩,⟨⟨⟨Z152,(R (R (R Z5656 u29 29) u32 32) u106 106),Z152,Z152⟩,⟨Z1736,(R (R Z7648 u28 28) u92 92),Z1736,Z1736⟩,(R u113 Z2624 113),(R Z3930 u32 32)⟩,⟨⟨(R u65 Z434 65),(R (R Z6719 u28 28) u92 92),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1923,(R (R Z7823 u40 40) u104 104),Z1923,Z1923⟩,(R u88 Z2889 88),(R Z4544 u32 32)⟩,⟨⟨(R u15 Z763 15),(R (R Z6939 u40 40) u104 104),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2150,(R u126 Z3208 126),(R Z4853 u32 32)⟩,⟨⟨(R u88 Z1161 88),Z7162,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R Z2342 u111 111),Z3578,(R Z5422 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5481 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1274,Z7251,Z1274,Z1274⟩,(R (R Z2396 u78 78) u106 106),Z3684⟩,⟨⟨(R u65 Z238 65),(R (R Z5734 u32 32) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1809,(R (R Z7678 u28 28) u92 92),Z1809,Z1809⟩,(R Z2694 u114 114),(R Z4086 u76 76)⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z6786 u40 40) u104 104),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,Z1967,(R (R Z2990 u26 26) u62 62),(R Z4660 u106 106)⟩,⟨⟨(R Z940 u20 20),Z7007,(R Z940 u20 20),(R Z940 u20 20)⟩,(R Z2237 u111 111),(R u63 Z3270 63),(R (R (R Z4967 u26 26) u29 29) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5535 u26 26) u32 32) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1364 u28 28) u31 31),Z7284,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R u49 Z2524 49),Z3761⟩,⟨⟨Z300,(R Z5772 u106 106),Z300,Z300⟩,⟨Z1834,(R (R Z7752 u40 40) u104 104),Z1834,Z1834⟩,Z2750,Z4356⟩,⟨⟨(R u15 (R u14 Z622 14) 15),Z6854,(R u15 (R u14 Z622 14) 15),(R u15 (R u14 Z622 14) 15)⟩,(R (R Z2027 u104 104) u111 111),(R u127 Z3062 127),(R Z4742 u76 76)⟩,⟨⟨Z1023,(R (R Z7046 u40 40) u104 104),Z1023,Z1023⟩,Z2254,Z3359,(R (R Z5003 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5578 u26 26),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z7454 u40 40) u104 104),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,(R u49 Z2547 49),Z3847⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5840 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1870 u104 104),(R (R Z7779 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u127 Z2846 127),(R Z4514 u32 32)⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z6898,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,Z2138,(R (R Z3120 u92 92) u128 128),(R Z4818 u26 26)⟩,⟨⟨(R u22 Z1086 22),Z7136,(R u22 Z1086 22),(R u22 Z1086 22)⟩,(R (R Z2292 u76 76) u106 106),Z3493,(R Z5027 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5687 u29 29) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1760 u106 106),(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2635 113),(R Z4006 u32 32)⟩,⟨⟨(R u65 Z446 65),Z6727,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1931,(R (R Z7827 u40 40) u104 104),Z1931,Z1931⟩,(R u49 Z2920 49),Z4568⟩,⟨⟨(R u79 Z793 79),Z6968,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2154,(R (R u126 Z3224 126) u128 128),Z4866⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),Z7169,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,Z2348,Z3637,(R Z5427 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5439,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z7197,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,(R u14 Z2355 14),Z3645⟩,⟨⟨(R u84 Z186 84),(R (R Z5710 u32 32) u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1770,(R (R Z7662 u28 28) u92 92),Z1770,Z1770⟩,Z2664,Z4028⟩,⟨⟨Z455,Z6745,Z455,Z455⟩,⟨Z1942,Z7836,Z1942,Z1942⟩,(R u113 Z2940 113),(R Z4596 u106 106)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6978 u28 28) u92 92),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2189,(R u63 Z3232 63),(R Z4885 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5492 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1286,(R (R Z7258 u40 40) u104 104),Z1286,Z1286⟩,(R (R Z2478 u40 40) u47 47),Z3710⟩,⟨⟨(R u14 Z262 14),(R Z5747 u32 32),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1815,(R (R Z7734 u40 40) u104 104),Z1815,Z1815⟩,(R u49 Z2718 49),(R Z4100 u76 76)⟩,⟨⟨(R u79 Z550 79),Z6816,(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1972 u104 104),Z3018,Z4696⟩,⟨⟨(R u84 Z951 84),(R (R Z7017 u40 40) u104 104),(R u84 Z951 84),(R u84 Z951 84)⟩,Z2243,Z3320,(R (R (R Z4972 u26 26) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5544 u26 26) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z7341 u28 28) u92 92),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R u113 Z2534 113),Z3793⟩,⟨⟨(R u15 Z320 15),Z5786,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1848,Z7758,Z1848,Z1848⟩,(R u126 Z2781 126),Z4436⟩,⟨⟨(R u79 Z660 79),(R (R Z6865 u40 40) u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2107,Z3079,(R Z4748 u76 76)⟩,⟨⟨Z1069,(R (R Z7108 u28 28) u92 92),Z1069,Z1069⟩,Z2259,Z3399,(R (R Z5010 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5601 u32 32) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7471 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2594,Z3861⟩,⟨⟨Z390,(R Z5848 u106 106),Z390,Z390⟩,⟨Z1901,(R (R Z7797 u40 40) u104 104),Z1901,Z1901⟩,Z2855,(R Z4524 u32 32)⟩,⟨⟨(R u79 Z748 79),(R (R Z6910 u40 40) u104 104),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2143,(R u127 (R u126 Z3153 126) 127),(R Z4824 u26 26)⟩,⟨⟨Z1129,(R (R Z7153 u40 40) u104 104),Z1129,Z1129⟩,(R Z2319 u47 47),Z3506,(R (R Z5040 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5452 u29 29),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1260 u26 26) u29 29),(R (R (R (R Z7231 u28 28) u40 40) u92 92) u104 104),(R (R Z1260 u26 26) u29 29),(R (R Z1260 u26 26) u29 29)⟩,(R u14 Z2363 14),Z3658⟩,⟨⟨(R u65 Z221 65),(R (R Z5718 u32 32) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1789,(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),Z1789,Z1789⟩,(R u84 Z2680 84),(R Z4061 u76 76)⟩,⟨⟨(R u14 Z466 14),Z6754,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1950 u40 40),Z7846,(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u113 Z2952 113),Z4616⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6993,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2218,(R u63 Z3241 63),(R (R Z4952 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5521 u26 26) u29 29) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1324,(R (R Z7272 u40 40) u104 104),Z1324,Z1324⟩,(R (R Z2503 u111 111) u128 128),Z3733⟩,⟨⟨Z286,(R Z5754 u106 106),Z286,Z286⟩,⟨Z1821,Z7744,Z1821,Z1821⟩,(R u113 Z2732 113),(R Z4116 u76 76)⟩,⟨⟨(R u79 Z557 79),(R (R Z6826 u28 28) u92 92),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1976 u104 104),(R u127 Z3045 127),Z4724⟩,⟨⟨(R u84 Z999 84),(R (R Z7021 u40 40) u104 104),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2247,Z3328,(R (R Z4976 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5552 u26 26) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1490,Z7390,Z1490,Z1490⟩,(R u113 Z2538 113),Z3827⟩,⟨⟨(R u79 Z340 79),(R Z5800 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1859,Z7762,Z1859,Z1859⟩,Z2806,(R (R Z4472 u29 29) u32 32)⟩,⟨⟨(R u30 (R u14 Z690 14) 30),Z6875,(R u30 (R u14 Z690 14) 30),(R u30 (R u14 Z690 14) 30)⟩,Z2125,(R Z3096 u28 28),(R Z4806 u106 106)⟩,⟨⟨(R Z1074 u86 86),(R (R Z7114 u28 28) u92 92),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2273,Z3451,(R Z5017 u76 76)⟩⟩,⟨⟨⟨Z139,(R (R Z5653 u29 29) u32 32),Z139,Z139⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2621 113),Z3875⟩,⟨⟨(R Z401 u104 104),Z6713,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1919,Z7813,Z1919,Z1919⟩,(R (R Z2883 u24 24) u40 40),(R Z4538 u32 32)⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z6927,(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,Z2147,(R u127 Z3164 127),(R Z4847 u29 29)⟩,⟨⟨(R u88 Z1156 88),Z7158,(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2329,Z3555,(R Z5052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5464,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1267,(R (R Z7236 u28 28) u92 92),Z1267,Z1267⟩,(R u126 Z2377 126),Z3672⟩,⟨⟨(R u65 Z232 65),(R (R Z5725 u32 32) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1799,(R (R Z7673 u28 28) u92 92),Z1799,Z1799⟩,(R u84 Z2691 84),(R (R Z4076 u29 29) u76 76)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z6762,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,Z1958,(R u113 Z2958 113),Z4644⟩,⟨⟨(R u84 Z904 84),Z6999,(R u84 Z904 84),(R u84 Z904 84)⟩,Z2229,(R u127 Z3257 127),(R Z4962 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5530 u26 26) u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z7276 u40 40) u104 104),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R u49 Z2510 49),Z3758⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z5768 u106 106),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1828,(R (R Z7749 u40 40) u104 104),Z1828,Z1828⟩,(R u113 Z2743 113),Z4336⟩,⟨⟨(R Z588 u28 28),(R (R Z6849 u40 40) u104 104),(R Z588 u28 28),(R Z588 u28 28)⟩,Z2015,(R u127 Z3056 127),(R (R Z4739 u29 29) u76 76)⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),Z7043,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,Z2251,Z3351,(R (R Z4998 u29 29) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5568 u26 26) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z7433 u28 28) u92 92),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,(R u49 Z2544 49),Z3831⟩,⟨⟨(R u79 Z346 79),Z5812,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1867 u104 104),Z7768,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u127 Z2834 127),(R Z4492 u29 29)⟩,⟨⟨(R u15 Z731 15),(R (R Z6894 u40 40) u104 104),(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z2134 u106 106),Z3111,(R (R Z4815 u26 26) u32 32)⟩,⟨⟨(R u22 Z1083 22),Z7132,(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R Z2289 u106 106),Z3463,(R Z5023 u76 76)⟩⟩,⟨⟨⟨Z154,(R (R Z5659 u29 29) u32 32),Z154,Z154⟩,⟨Z1737,(R (R Z7649 u28 28) u92 92),Z1737,Z1737⟩,(R u113 Z2632 113),(R Z3976 u76 76)⟩,⟨⟨(R u65 Z437 65),Z6721,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1924,(R (R Z7824 u40 40) u104 104),Z1924,Z1924⟩,(R u88 Z2892 88),(R Z4548 u32 32)⟩,⟨⟨(R u15 Z765 15),Z6941,(R u15 Z765 15),(R u15 Z765 15)⟩,Z2151,(R u126 Z3209 126),(R Z4855 u32 32)⟩,⟨⟨(R u88 Z1162 88),Z7163,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R Z2344 u111 111),Z3613,(R Z5423 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5488 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1280,Z7252,Z1280,Z1280⟩,Z2454,Z3686⟩,⟨⟨(R u65 Z239 65),(R (R Z5735 u32 32) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1810,(R (R Z7680 u28 28) u92 92),Z1810,Z1810⟩,Z2700,(R Z4088 u76 76)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z6788,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,Z1968,(R u126 Z2992 126),(R Z4664 u106 106)⟩,⟨⟨(R Z941 u20 20),(R (R Z7009 u40 40) u104 104),(R Z941 u20 20),(R Z941 u20 20)⟩,(R Z2238 u111 111),(R u63 Z3272 63),(R (R (R Z4968 u26 26) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5537 u26 26) u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1366 u28 28) u31 31),Z7285,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,(R u113 Z2530 113),Z3762⟩,⟨⟨(R u15 Z302 15),Z5775,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1838,(R (R Z7753 u40 40) u104 104),Z1838,Z1838⟩,Z2753,Z4364⟩,⟨⟨(R u79 Z656 79),Z6860,(R u79 Z656 79),(R u79 Z656 79)⟩,(R (R Z2028 u104 104) u111 111),(R u127 Z3063 127),(R Z4743 u76 76)⟩,⟨⟨(R Z1049 u29 29),Z7047,(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2255,Z3392,(R (R Z5004 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5581 u26 26),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1659,Z7459,Z1659,Z1659⟩,(R u49 Z2548 49),Z3848⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5841 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1873,(R (R Z7780 u40 40) u104 104),Z1873,Z1873⟩,(R u127 Z2847 127),(R Z4516 u32 32)⟩,⟨⟨(R u79 Z742 79),Z6899,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2139,(R (R Z3122 u92 92) u128 128),(R (R Z4819 u26 26) u106 106)⟩,⟨⟨(R u30 (R u22 Z1093 22) 30),(R (R Z7138 u40 40) u104 104),(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,(R Z2293 u76 76),Z3496,(R (R Z5036 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5689 u29 29) u106 106),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1761 u114 114),(R (R Z7655 u28 28) u92 92),(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u113 Z2636 113),(R Z4008 u32 32)⟩,⟨⟨(R u65 Z447 65),Z6729,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1932,(R (R Z7828 u40 40) u104 104),Z1932,Z1932⟩,(R u49 Z2921 49),Z4572⟩,⟨⟨(R u79 Z794 79),(R (R Z6972 u28 28) u92 92),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2155,(R (R u126 (R Z3225 u94 94) 126) u128 128),(R Z4869 u106 106)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),Z7179,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,Z2349,Z3639,(R Z5428 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20735 ok20735)
