import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s36636 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391835) (lf 846753703007846412) (lf 57349)) (node (lf 12684976269) (lf 963856087936237596) (lf 7674737350748855124028) (lf 12684976269)) (node (lf 100949364644900102929432590) (lf 8265069192104676802624) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211047) (lf 105014501408806) (lf 7584211047) (lf 7584211047))) (node (node (lf 5167620109) (lf 1008913529384468508) (lf 846758099712180244) (lf 5167620109)) (node (lf 93696104730989123407855654) (lf 900812289551695912) (lf 8117513262709334491216) (lf 93696104730989123407855654)) (node (lf 51132995625029) (lf 1135020364117164108) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056315) (lf 990900776048754758) (lf 2056315) (lf 2056315))) (node (node (lf 12349341844) (lf 105564055633984) (lf 103359999082532) (lf 12349341844)) (node (lf 8389107741) (lf 9298023799943902789678) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029609626) (lf 9298167939321234718810) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 828743699054886920) (lf 8658067569) (lf 8658067569))) (node (node (lf 1237135) (lf 1080983768276009050) (lf 9002839868166017318962) (lf 1237135)) (node (lf 7896134315035445444742) (lf 1135007169977614390) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990885) (lf 122604942622732) (lf 1990885) (lf 1990885)) (node (lf 3506487) (lf 1098986069003108360) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597575) (lf 3309923) (lf 8117477196528920117260) (lf 1597575)) (node (lf 1071961176664260750) (lf 8043744272225569259548) (lf 7674737355146901635140) (lf 1071961176664260750)) (node (lf 53331750412365) (lf 981890279936835648) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211053) (lf 909832140035276850) (lf 7584211053) (lf 7584211053))) (node (node (lf 106505) (lf 1080956280485314600) (lf 909808494495481876) (lf 106505)) (node (lf 1515577) (lf 8265069178910537269288) (lf 1515577) (lf 1515577)) (node (lf 102762089264516544363790356) (lf 1080987063388209228) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329366109) (lf 1098989367538212938) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537050976269) (lf 1135014321366990912) (lf 936859778536783908) (lf 33537050976269)) (node (lf 516143) (lf 1135002771931103278) (lf 516143) (lf 516143)) (node (lf 68725987057741) (lf 97862910623752) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162371) (lf 120952453365768) (lf 3162371) (lf 3162371))) (node (node (lf 1581217) (lf 756690504405811228) (lf 936846584934170674) (lf 1581217)) (node (lf 12101460473106039078920) (lf 8855301948771138011194) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315693605) (lf 105013293285396) (lf 7315693605) (lf 7315693605)) (node (lf 3227973) (lf 7248478216) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 1098955282677858316) (lf 13221601413)) (node (lf 133602945163411) (lf 7895990182247599030312) (lf 8117513256112264724548) (lf 133602945163411)) (node (lf 6510223433) (lf 927851480038883400) (lf 6510223433) (lf 6510223433)) (node (lf 16846315699) (lf 1004410481660166204) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 1008913530592428078) (lf 828753594659684388) (lf 14161191059)) (node (lf 1531963) (lf 9298167911833444024360) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 9298122896727891165262) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609606975676) (lf 1099000918718709842) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 121506840682645) (lf 13086916684) (lf 1098999263142838308) (lf 121506840682645)) (node (lf 565315) (lf 981880384332185646) (lf 565315) (lf 565315)) (node (lf 138553499295900) (lf 12818677768) (lf 138553499295900) (lf 138553499295900)) (node (lf 3457297) (lf 891810587452260360) (lf 3457297) (lf 3457297))) (node (node (lf 96218610196615) (lf 9297942725255005323292) (lf 7748515317645549535288) (lf 96218610196615)) (node (lf 981897982089117834) (lf 1135009369000869946) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15503777959) (lf 122608700391460) (lf 15503777959) (lf 15503777959)) (node (lf 3260747) (lf 846753699786424332) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2885787659) (lf 3473791) (lf 7231925398996240449556) (lf 2885787659)) (node (lf 7852154901) (lf 7379535391378320605224) (lf 9002956972751445442630) (lf 7852154901)) (node (lf 102157552558725185994768402) (lf 9298122893429356281928) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147447) (lf 936856481008582724) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237139) (lf 107214598504502) (lf 97862440861732) (lf 1237139)) (node (lf 138001260044443) (lf 7600896323561772761134) (lf 138001260044443) (lf 138001260044443)) (node (lf 67626072694859) (lf 1080987063388209236) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105591) (lf 76968229961736) (lf 2105591) (lf 2105591))) (node (node (lf 778273) (lf 1135020368882270286) (lf 7674647268860702900266) (lf 778273)) (node (lf 109964384813188) (lf 8855301946572114755638) (lf 109964384813188) (lf 109964384813188)) (node (lf 141302345474257) (lf 1004406080392364044) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326245) (lf 882808885621522440) (lf 3326245) (lf 3326245))) (node (node (lf 2751766537) (lf 7896071240443822080028) (lf 9002947957855609290808) (lf 2751766537)) (node (lf 44535388872717) (lf 8043681241621995257920) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 122610311200804) (lf 7315742795) (lf 7315742795)) (node (lf 3277139) (lf 7674647252368028483596) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 90119) (lf 3539291) (lf 7674728317161321299980) (lf 90119)) (node (lf 12617859212) (lf 85769960652828) (lf 8117477222917199183932) (lf 12617859212)) (node (lf 131405666967751) (lf 963875879145603136) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 882798991828877354) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771370446980) (lf 783718705078321192) (lf 7305793440084505690132) (lf 85771370446980)) (node (lf 101717107957911) (lf 8265042157312772997160) (lf 990906274479308880) (lf 101717107957911)) (node (lf 64327135158293) (lf 131948912214092) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255135803) (lf 936859779543466058) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107389979) (lf 105564055699520) (lf 891820483057057828) (lf 6107389979)) (node (lf 12685107357) (lf 7896107279136445759534) (lf 12685107357) (lf 12685107357)) (node (lf 53332555817037) (lf 14965792804) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658034785) (lf 936830091722391560) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826959) (lf 1080987068958376032) (lf 846774592386596914) (lf 1826959)) (node (lf 1646665) (lf 8265105215404137693238) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 122605478903828) (lf 1990887) (lf 1990887)) (node (lf 3440955) (lf 1098987168514752520) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3260781) (lf 936825694213242892) (lf 1597587)) (node (lf 385065) (lf 8855446047466539712540) (lf 9002902928456405270596) (lf 385065)) (node (lf 62127843434569) (lf 9298167925027583557696) (lf 62127843434569) (lf 62127843434569)) (node (lf 17248952529) (lf 97862910935090) (lf 17248952529) (lf 17248952529))) (node (node (lf 663561) (lf 1135014319756378152) (lf 936830092259754004) (lf 663561)) (node (lf 35737953558569) (lf 1008898681950863400) (lf 35737953558569) (lf 35737953558569)) (node (lf 48934106587207) (lf 1135039055815114828) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419772) (lf 990906280049344592) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 927851487487967304) (lf 1098989367538040868) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 8855364992568851546158) (lf 1564847) (lf 1564847)) (node (lf 51132995575837) (lf 107764957872136) (lf 51132995575837) (lf 51132995575837)) (node (lf 3285391) (lf 882796790993436680) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 756690507358601244) (lf 990889780731117618) (lf 319523)) (node (lf 14027399365) (lf 900822185693216826) (lf 14027399365) (lf 14027399365)) (node (lf 2007269) (lf 1098983322371915796) (lf 2007269) (lf 2007269)) (node (lf 3162439) (lf 134148204101640) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 846758097832935444) (lf 2617319431)) (node (lf 1089971177395601554) (lf 783718702192640040) (lf 107759388000324) (lf 1089971177395601554)) (node (lf 123709085573321) (lf 8855365006862502707272) (lf 123709085573321) (lf 123709085573321)) (node (lf 68727597867093) (lf 1004418178241675324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161240211) (lf 107214061633582) (lf 936839987327189028) (lf 14161240211)) (node (lf 94902964506261946789871642) (lf 7084369475098456277038) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 66526963769431) (lf 9298140911126400680014) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609204125884) (lf 7248535640) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 103914386137229) (lf 123156241842252) (lf 9002812839971183280166) (lf 103914386137229)) (node (lf 1614019) (lf 1080959576134516782) (lf 1614019) (lf 1614019)) (node (lf 778327) (lf 134155384815624) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 97863783038984) (lf 3440925) (lf 3440925))) (node (node (lf 127005875364007) (lf 7084387479601361141788) (lf 9002893914660080746552) (lf 127005875364007)) (node (lf 44535388921925) (lf 8043744288718243676218) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175112393) (lf 111057050353700) (lf 16175112393) (lf 16175112393)) (node (lf 3391821) (lf 76971719819276) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10403029131) (lf 878294296783290396) (lf 801722103438393364) (lf 10403029131)) (node (lf 3825508373) (lf 8264979106917989695528) (lf 7748569370736682729546) (lf 3825508373)) (node (lf 133605361377491) (lf 8855446071655795523656) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 990899676537126980) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 900827140340645946) (lf 846777889042399268) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 8855274920576303972398) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439179) (lf 1135039055815114836) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 882782497342062600) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 123158389325908) (lf 891806190613872682) (lf 188431)) (node (lf 47834058006599) (lf 900819986669961270) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564941984) (lf 891789698409218060) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326247) (lf 945859281344233480) (lf 3326247) (lf 3326247))) (node (node (lf 12349415590) (lf 864776898415689756) (lf 101162318233656) (lf 12349415590)) (node (lf 59929625468997) (lf 9298059838636526469184) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 134153237332004) (lf 16040943787) (lf 16040943787)) (node (lf 3490133) (lf 9002812825677532119052) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 882782500026875916) (lf 1106053)) (node (lf 3154468903) (lf 8265069172313467502620) (lf 9002947960054632546364) (lf 3154468903)) (node (lf 113813078204559) (lf 105561170018368) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 990896932791222314) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 864783498371137576) (lf 882786896731209748) (lf 5301985295)) (node (lf 100617327796375) (lf 927833887450169384) (lf 115455969394770) (lf 100617327796375)) (node (lf 64327403610181) (lf 1008923970718318668) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980598971) (lf 111057050468426) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698127515) (lf 981891934036115520) (lf 107758045659172) (lf 14698127515)) (node (lf 16980123837) (lf 900815591039369262) (lf 16980123837) (lf 16980123837)) (node (lf 68725718605909) (lf 81370235961352) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657838145) (lf 91262015537160) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346525) (lf 1135039058432458864) (lf 7674728338052042227762) (lf 4362346525)) (node (lf 48933703852103) (lf 1080963974181027894) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925315) (lf 882810540257738772) (lf 1925315) (lf 1925315)) (node (lf 3375425) (lf 1098989367538040840) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 945832893468000268) (lf 4630585349)) (node (lf 532521) (lf 1134992876326813724) (lf 8117477227315245695044) (lf 532521)) (node (lf 7583965263) (lf 927851479636213832) (lf 7583965263) (lf 7583965263)) (node (lf 7718199347) (lf 882810542673657912) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 878307492130979886) (lf 945837291514511380) (lf 3422724115)) (node (lf 8120705081) (lf 8265105207707556298792) (lf 8120705081) (lf 8120705081)) (node (lf 103367511432038939215052822) (lf 1008919572671791182) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067245789) (lf 122609506025552) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86322065875085) (lf 981894683016511560) (lf 114356457701412) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 981880382318870574) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139103322218715) (lf 114355585286152) (lf 139103322218715) (lf 139103322218715)) (node (lf 3211529) (lf 1098969576328445960) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 7084333436405832597532) (lf 7231970454783723536440) (lf 1466531)) (node (lf 99740291233317385855918146) (lf 900822188109135930) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1958119) (lf 105014769303588) (lf 1958119) (lf 1958119)) (node (lf 3293511) (lf 7231790286609372577804) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 945837291111481364) (lf 13355835527)) (node (lf 3825623077) (lf 7379517376979811090472) (lf 1098986069003436100) (lf 3825623077)) (node (lf 123159329751240) (lf 981894675970031688) (lf 123159329751240) (lf 123159329751240)) (node (lf 138554908754148) (lf 990895278490615868) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5704491029) (lf 878307492667850806) (lf 936842186350477348) (lf 5704491029)) (node (lf 103916399648939) (lf 7896026214343152943150) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426865737) (lf 9298239990318203011150) (lf 66526426865737) (lf 66526426865737)) (node (lf 1056863) (lf 120959097733212) (lf 1056863) (lf 1056863))) (node (node (lf 6936696433977169445004) (lf 13087211596) (lf 9002857875967457067046) (lf 6936696433977169445004)) (node (lf 1613893) (lf 7379535399074901999670) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 76972189581324) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 891813885987192840) (lf 3359007) (lf 3359007))) (node (node (lf 8486322021408760414342) (lf 8264979100320919928860) (lf 9002902921859335503928) (lf 8486322021408760414342)) (node (lf 51132458688581) (lf 981886981401952314) (lf 51132458688581) (lf 51132458688581)) (node (lf 131956832239816) (lf 115461539381284) (lf 131956832239816) (lf 131956832239816)) (node (lf 3440975) (lf 7231871351402665394188) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13624270987) (lf 864780749122306076) (lf 7674674278363839266836) (lf 13624270987)) (node (lf 7852236837) (lf 864783492532666408) (lf 9002947967751213940810) (lf 7852236837)) (node (lf 981902380672499858) (lf 9298239987019668127816) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926621122649) (lf 122608700719172) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14429905047) (lf 963877535123947578) (lf 936849882931986468) (lf 14429905047)) (node (lf 35738222026781) (lf 864786791067549742) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733373595) (lf 981902374564741206) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 945832893064773640) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 1008923975214694486) (lf 936842188229836842) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 900819989085880374) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 945832893937762316) (lf 876645) (lf 876645)) (node (lf 3359023) (lf 1098981670956531720) (lf 3359023) (lf 3359023))) (node (node (lf 10994736881380117200906) (lf 900805693018800156) (lf 7305793462074738245692) (lf 10994736881380117200906)) (node (lf 100344827939109294114947140) (lf 981890277923455040) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1126030764498567338) (lf 860288695038050342) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473751) (lf 7748461250260765179916) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 891789699281633292) (lf 1597573)) (node (lf 131403384971407) (lf 1008892084881096732) (lf 1098981670956761148) (lf 131403384971407)) (node (lf 8781650092566125297806) (lf 8855401031261475225664) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 860288695843356722) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 927833893154439208) (lf 7674737328758622568468) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 1008898681950797864) (lf 120953527566424) (lf 9076653869361651925158)) (node (lf 51132995510293) (lf 1008926169741606988) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 111063493083210) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111115) (lf 1080971125838446656) (lf 909835981346619428) (lf 14698111115)) (node (lf 1564735) (lf 963865983540887598) (lf 1564735) (lf 1564735)) (node (lf 68725718605853) (lf 105014500835336) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248952545) (lf 107756703219720) (lf 17248952545) (lf 17248952545))) (node (node (lf 6510092321) (lf 6715371533333206204444) (lf 9002893911361545863218) (lf 6510092321)) (node (lf 44535120437257) (lf 7600923351756606799930) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 909808494965243924) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522881) (lf 1098992666072973320) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 76973062422540) (lf 2483200005)) (node (lf 1466419) (lf 7379481348182792060968) (lf 8117504248913009967172) (lf 1466419)) (node (lf 62128917192781) (lf 1008916274136842312) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443662515) (lf 122607895248952) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 107214061338670) (lf 1098959680724205588) (lf 5570453523)) (node (lf 12953526455) (lf 8855419032465845207080) (lf 12953526455) (lf 12953526455)) (node (lf 999917328870719638) (lf 8043744299713359953998) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224719037) (lf 990907373118521426) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121506572230797) (lf 109964249989192) (lf 120952453791780) (lf 121506572230797)) (node (lf 1153027620231151800) (lf 1135002771931168814) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 138553499295962) (lf 6376062984) (lf 138553499295962) (lf 138553499295962)) (node (lf 3293453) (lf 1098971775351734280) (lf 3293453) (lf 3293453))) (node (node (lf 88858040197222780681601030) (lf 7895990175650529263644) (lf 9002857885863061717048) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 963872580610654266) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911047) (lf 105015977410596) (lf 16040911047) (lf 16040911047)) (node (lf 3457353) (lf 666609717912698892) (lf 3457353) (lf 3457353)))) (node (node (node (lf 891803995751956615) (lf 3539325) (lf 7231871355800711905300) (lf 891803995751956615)) (node (lf 4094058517) (lf 8264961092519480180776) (lf 936857580050448454) (lf 4094058517)) (node (lf 131956429430984) (lf 8043744296414825070664) (lf 131956429430984) (lf 131956429430984)) (node (lf 138554908754148) (lf 1099000917242314812) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771907383428) (lf 1008913531129298998) (lf 846774590507466788) (lf 85771907383428)) (node (lf 138001394393259) (lf 9297978763947629002798) (lf 138001394393259) (lf 138001394393259)) (node (lf 1794139) (lf 1135024762163740756) (lf 1794139) (lf 1794139)) (node (lf 974959) (lf 1098999263142862940) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615890572) (lf 1008919577168183374) (lf 936839987864404006) (lf 8117414157133615890572)) (node (lf 97926681115941660810297348) (lf 864791189650931766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106389051217826615441096736) (lf 860288693293219852) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3178789) (lf 101160975794184) (lf 3178789) (lf 3178789))) (node (node (lf 22542605918217) (lf 7379562406379015110684) (lf 909828287046959160) (lf 22542605918217)) (node (lf 51132458688525) (lf 900825483691229248) (lf 51132458688525) (lf 51132458688525)) (node (lf 131956697792680) (lf 6376063012) (lf 131956697792680) (lf 131956697792680)) (node (lf 3211601) (lf 6789203536828359393292) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7453250302387237781643) (lf 927848736091652124) (lf 7305757411287486660628) (lf 7453250302387237781643)) (node (lf 11363716799950563344404) (lf 8265006128515753967656) (lf 111057922883658) (lf 11363716799950563344404)) (node (lf 51133264076883) (lf 981897974504865868) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950812216) (lf 909835982755938374) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10738647188) (lf 107214866939962) (lf 1098979471933243428) (lf 10738647188)) (node (lf 68723570860061) (lf 8043645202929371578414) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003407855771) (lf 9298167937122211463254) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958079) (lf 1098955282677071880) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 117660831383638) (lf 7305739413381651562546) (lf 1269911)) (node (lf 127008023060679) (lf 963870381587398710) (lf 127008023060679) (lf 127008023060679)) (node (lf 942115) (lf 990868890211549196) (lf 942115) (lf 942115)) (node (lf 3424565) (lf 945863679390810120) (lf 3424565) (lf 3424565))) (node (node (lf 12550758539) (lf 900805695434719260) (lf 882808886963765308) (lf 12550758539)) (node (lf 44535523139655) (lf 1135012667535753280) (lf 44535523139655) (lf 44535523139655)) (node (lf 13429788193594314408012) (lf 909832139229970470) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3211609) (lf 9002839847275296391180) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 90117) (lf 3440987) (lf 9002857861673805905932) (lf 90117)) (node (lf 12617859212) (lf 981870486714155036) (lf 891816086218522684) (lf 12617859212)) (node (lf 114912858300615) (lf 8855365002464456196160) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 1098983323579875366) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797112474035109892) (lf 1080971123422527516) (lf 8117414150532183326740) (lf 9887797112474035109892)) (node (lf 93696104730989123407855638) (lf 7600959370658021179432) (lf 990906273405534288) (lf 93696104730989123407855638)) (node (lf 64327672045651) (lf 117653516222540) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615723) (lf 1004423676470984774) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269787) (lf 107215269232704) (lf 990895278289027108) (lf 1269787)) (node (lf 12953559227) (lf 900815588086579246) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956382669815962) (lf 1080987063925211232) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 846758097832804360) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564823) (lf 119859854639194) (lf 7231970451485188653106) (lf 1564823)) (node (lf 8486430125394151096454) (lf 1080963973643927606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 1098983321835044876) (lf 1876163) (lf 1876163)) (node (lf 3522871) (lf 936857579513495560) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3178861) (lf 909804097791148044) (lf 1204363)) (node (lf 1071961176664227982) (lf 8265105201110486532124) (lf 891820484265033796) (lf 1071961176664227982)) (node (lf 62127843434573) (lf 9298140903429819285568) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584194641) (lf 936846585403932722) (lf 7584194641) (lf 7584194641))) (node (node (lf 5435924489) (lf 92369916461096) (lf 8117477200926966628372) (lf 5435924489)) (node (lf 4362543159) (lf 8855364989270316662824) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632852) (lf 123153356161100) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329366077) (lf 945870277333106768) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237020685) (lf 109962102145096) (lf 111056580591652) (lf 51129237020685)) (node (lf 1581247) (lf 927837186387722286) (lf 1581247) (lf 1581247)) (node (lf 53332555702301) (lf 122607492284424) (lf 53332555702301) (lf 53332555702301)) (node (lf 3187075) (lf 7248052232) (lf 3187075) (lf 3187075))) (node (node (lf 1843361) (lf 756690504942682140) (lf 8117504239017405317170) (lf 1843361)) (node (lf 114912455614661) (lf 864793391090106426) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564549) (lf 81370236518420) (lf 7852564549) (lf 7852564549)) (node (lf 3260741) (lf 134148203937800) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 747678904554389524) (lf 13221666949)) (node (lf 133603213598867) (lf 8043564134837543878696) (lf 945863681135755332) (lf 133603213598867)) (node (lf 7583965257) (lf 7896134315027861192776) (lf 7583965257) (lf 7583965257)) (node (lf 16309182643) (lf 1004411581171810364) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 1080959579020197934) (lf 846767993437601828) (lf 12013723795)) (node (lf 33539064487979) (lf 1080956277599633448) (lf 33539064487979) (lf 33539064487979)) (node (lf 48934106603593) (lf 8265123242996786741326) (lf 48934106603593) (lf 48934106603593)) (node (lf 9445872513900345000124) (lf 120959097602136) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638221) (lf 117660831105100) (lf 134148204101668) (lf 103914654638221)) (node (lf 581699) (lf 8855446057362144362542) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 7248535560) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 936846584397053960) (lf 3326229) (lf 3326229))) (node (node (lf 127005338443943) (lf 7084369465202851627036) (lf 882806687940509752) (lf 127005338443943)) (node (lf 1053955576127045770) (lf 1080966172667183162) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175128777) (lf 108864469516324) (lf 16175128777) (lf 16175128777)) (node (lf 3293515) (lf 882782497342259212) (lf 3293515) (lf 3293515)))) (node (node (node (lf 5033271307) (lf 3506559) (lf 7305712375291212873748) (lf 5033271307)) (node (lf 4094107685) (lf 837761894768394280) (lf 990900775847395398) (lf 4094107685)) (node (lf 102158438002440724053245970) (lf 8265123239698251857992) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 945863680263340100) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237127) (lf 1135014320695902262) (lf 990889780730806308) (lf 1237127)) (node (lf 7010609527555859234970) (lf 837765193840148526) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608357357961290) (lf 123153356161108) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105583) (lf 801717702841434120) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 117660831105108) (lf 9002812842170206535722) (lf 221207)) (node (lf 1026930679425286276) (lf 864791192066850870) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890896033) (lf 882810539720867852) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162407) (lf 891816085010481160) (lf 3162407) (lf 3162407))) (node (node (lf 31338833158153) (lf 8043645193033766928412) (lf 945857082723811384) (lf 31338833158153)) (node (lf 59929625501773) (lf 8265042170506912530496) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315742763) (lf 12818677796) (lf 7315742763) (lf 7315742763)) (node (lf 3293523) (lf 801717705391882252) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 155655) (lf 3178845) (lf 7748515293456293724172) (lf 155655)) (node (lf 12617859212) (lf 1134992876326453276) (lf 909830486070214716) (lf 12617859212)) (node (lf 114912858267791) (lf 981890277923520576) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194347) (lf 909832139498405930) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 878301994170105896) (lf 7453367392674450538516) (lf 1171471)) (node (lf 135802102669491) (lf 8855337967672552390696) (lf 9003002014245277368400) (lf 135802102669491)) (node (lf 51133264076869) (lf 8053751884) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980599027) (lf 1004417079669555274) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361555) (lf 107215269298240) (lf 909834881834975268) (lf 10537361555)) (node (lf 16980091067) (lf 8043681231726390607918) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057755) (lf 107764958093380) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034753) (lf 81369766199304) (lf 8658034753) (lf 8658034753))) (node (node (lf 8191210140627507527822) (lf 123158389522528) (lf 8117414167024857743410) (lf 8191210140627507527822)) (node (lf 44535120453701) (lf 8855401025763917086774) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892547) (lf 860278798225293332) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 936859778536783880) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 8117504218126684389388) (lf 7158066364012550996100)) (node (lf 532527) (lf 9298167905236374257692) (lf 7674755369545411149892) (lf 532527)) (node (lf 5436465225) (lf 1080969471739166784) (lf 5436465225) (lf 5436465225)) (node (lf 140753663541456) (lf 122607492595762) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 663585) (lf 819750800632234030) (lf 8117504222524730900500) (lf 663585)) (node (lf 66524816023607) (lf 1080956277062533160) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426781003799) (lf 138546787582028) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672658288700) (lf 990906273606893648) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 109962102210632) (lf 945870276460675108) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 927837188803641390) (lf 1581121) (lf 1581121)) (node (lf 68725718556701) (lf 107758515421192) (lf 68725718556701) (lf 68725718556701)) (node (lf 3318163) (lf 936839987327189000) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 9297915703657241051164) (lf 1098976173398622258) (lf 352291)) (node (lf 114362699792580) (lf 8043681238323460374586) (lf 114362699792580) (lf 114362699792580)) (node (lf 1876165) (lf 1099000914557960212) (lf 1876165) (lf 1876165)) (node (lf 3211591) (lf 6567707499954620760076) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 882786895388770324) (lf 4764803079)) (node (lf 1089973376418857106) (lf 9297942731852075089960) (lf 1098986069003272260) (lf 1089973376418857106)) (node (lf 132505178595529) (lf 927851482454802504) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389599349) (lf 105015977639996) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 91265370996772) (lf 14161436819)) (node (lf 94905178124558541550665770) (lf 819750794793762862) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882121) (lf 8855446074954330406990) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056891) (lf 134153237332056) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 123158389325900) (lf 7231970444888118886438) (lf 121506572181645)) (node (lf 1630403) (lf 9298239972726016966702) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 860268902083624972) (lf 778319) (lf 778319)) (node (lf 3473693) (lf 1098976173398310920) (lf 3473693) (lf 3473693))) (node (node (lf 6715398561535624495238) (lf 7379535384781250838556) (lf 7674737348549831868472) (lf 6715398561535624495238)) (node (lf 51132727140427) (lf 8265105217603160948794) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175112361) (lf 122609103093796) (lf 16175112361) (lf 16175112361)) (node (lf 3457357) (lf 990868890009763852) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11476770955) (lf 783715955829489692) (lf 801722104780570644) (lf 11476770955)) (node (lf 7852204069) (lf 8855274917277769089064) (lf 936859779073704010) (lf 7852204069)) (node (lf 133605092909203) (lf 1008916275747618888) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 1004423676336767044) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 107214866579514) (lf 882806686598234148) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 837765196256067630) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139091) (lf 138546787582036) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 891789696731021320) (lf 2056431) (lf 2056431))) (node (node (lf 778263) (lf 131954482479188) (lf 7674755355251759988778) (lf 778263)) (node (lf 98531217821735768226848834) (lf 7896107283534492270646) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9445746397716005126304) (lf 909832137485139980) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162411) (lf 103359999082504) (lf 3162411) (lf 3162411))) (node (node (lf 1400875) (lf 9298023790048298139676) (lf 1098979471933505592) (lf 1400875)) (node (lf 51132458639373) (lf 927847081589702720) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846250187) (lf 134148203995172) (lf 16846250187) (lf 16846250187)) (node (lf 3359063) (lf 7231952416195958210572) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 9002893890470824935436) (lf 1138821)) (node (lf 91277957943849737030778894) (lf 8855364982673246896156) (lf 945859281747066940) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 1135012667535818816) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 105014769844266) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 878307491728326696) (lf 8117450179329202356244) (lf 11745222795)) (node (lf 135801968418983) (lf 92364614500392) (lf 1098993765584666706) (lf 135801968418983)) (node (lf 48933972254741) (lf 1080981565829988428) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315739) (lf 990902981514461258) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627475) (lf 1008911880586788928) (lf 990899676335603748) (lf 12550627475)) (node (lf 139101174472861) (lf 9298059828740921819182) (lf 139101174472861) (lf 139101174472861)) (node (lf 51133398294557) (lf 12818087944) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050865) (lf 97859890610184) (lf 17249050865) (lf 17249050865))) (node (node (lf 6509830173) (lf 1135039060579942512) (lf 882803389405626418) (lf 6509830173)) (node (lf 44535120453641) (lf 1135007169977974838) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 882786897200971796) (lf 1925283) (lf 1925283)) (node (lf 3408193) (lf 114355115524104) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 945832894810177548) (lf 1409392645)) (node (lf 925737) (lf 6715398561528040243240) (lf 909834884116725828) (lf 925737)) (node (lf 53331750395977) (lf 109956800544840) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 882806688410271800) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570207763) (lf 900827139535339566) (lf 9002956945263654748180) (lf 5570207763)) (node (lf 8120639529) (lf 8855401018067335692328) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164807) (lf 1080977167783460942) (lf 135804116164807) (lf 135804116164807)) (node (lf 139105067245757) (lf 1098992666073096272) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186389) (lf 1008916278633300040) (lf 1098992666072973348) (lf 103914386186389)) (node (lf 106115557171361) (lf 1008901980485746734) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890977949) (lf 115461539381256) (lf 123709890977949) (lf 123709890977949)) (node (lf 3293449) (lf 828755793682972680) (lf 3293449) (lf 3293449))) (node (node (lf 10773348921001831055364) (lf 7379481341585722294300) (lf 7674692312553558081592) (lf 10773348921001831055364)) (node (lf 99739700883462732043010058) (lf 9298059835337991585850) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023655) (lf 105015306240036) (lf 2023655) (lf 2023655)) (node (lf 3342663) (lf 7453151215494289850380) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 81369766330388) (lf 11208417415)) (node (lf 3825623061) (lf 819747496258879528) (lf 909835982286176326) (lf 3825623061)) (node (lf 131955422773448) (lf 1008916274136907848) (lf 131955422773448) (lf 131955422773448)) (node (lf 138554908754148) (lf 103361341546556) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10182981046450943836164) (lf 900819991971561526) (lf 93464394285092) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 8264961095818015064110) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769417) (lf 1008923970718318676) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007735) (lf 120953527591004) (lf 1007735) (lf 1007735))) (node (node (lf 8117288054694580748428) (lf 138551552344140) (lf 7674728331454972461094) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 7379562420672666271798) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 860278797688422412) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 909828284765110280) (lf 3440927) (lf 3440927))) (node (node (lf 8486322024707295297670) (lf 8855274910680699322396) (lf 7674755362948341383224) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 9298140900131284402234) (lf 59928551710789) (lf 59928551710789)) (node (lf 131956832239784) (lf 115455096930340) (lf 131956832239784) (lf 131956832239784)) (node (lf 3457359) (lf 7305658327697637818380) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11476885643) (lf 878307490923020316) (lf 828743701202665492) (lf 11476885643)) (node (lf 7852236821) (lf 864783493069537320) (lf 945866978328461386) (lf 7852236821)) (node (lf 1089988771729391762) (lf 1135017065582624840) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 1098986074036666436) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12416376981) (lf 981891933633462330) (lf 101160975794212) (lf 12416376981)) (node (lf 68723839311931) (lf 7600923345159537033262) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003542139035) (lf 9298140915524447191126) (lf 138003542139035) (lf 138003542139035)) (node (lf 2023647) (lf 76971719622664) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 1008923977362178134) (lf 9002947950159027896362) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 9298059833138968330294) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942181) (lf 105012756414476) (lf 942181) (lf 942181)) (node (lf 3211569) (lf 891820483057057800) (lf 3211569) (lf 3211569))) (node (node (lf 12550791339) (lf 8043681221830785957916) (lf 7453367414664683094076) (lf 12550791339)) (node (lf 100344237589254090412032012) (lf 1008911876090331200) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 1004406082137194534) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490135) (lf 828739303156154380) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 7674755338759085572108) (lf 1138823)) (node (lf 131403384938639) (lf 1080949679992766492) (lf 990895279363031100) (lf 131403384938639)) (node (lf 8781650092566125265038) (lf 963875881427320896) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 882810542271004722) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 963877533915988008) (lf 891794095985967124) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 1080956277062467624) (lf 1098999263142838360) (lf 9076653869361651925142)) (node (lf 64327672045589) (lf 1080983764853276748) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 111057922941002) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 105564055994432) (lf 936857579513495588) (lf 14698373275)) (node (lf 532543) (lf 1008901980485681198) (lf 532543) (lf 532543)) (node (lf 53332555767885) (lf 122606686879752) (lf 53332555767885) (lf 53332555767885)) (node (lf 17248952513) (lf 108856349065224) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319069) (lf 6862945485923151052828) (lf 891810588660383794) (lf 1319069)) (node (lf 48933166948361) (lf 864793388674187322) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876069) (lf 936830092729516052) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 115454627168264) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 1098955282677694476) (lf 4630683653)) (node (lf 3959873587) (lf 783718699239850024) (lf 936856481880997956) (lf 3959873587)) (node (lf 6510223437) (lf 1080973869248512072) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 990896933730746424) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 963877534318641198) (lf 990873289130475540) (lf 10134659219)) (node (lf 12416639145) (lf 981877085797302312) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951382) (lf 8265105228598277226574) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224522429) (lf 115455969452114) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121508719730843) (lf 1135017070347386952) (lf 7248478244) (lf 121508719730843)) (node (lf 9445602264933595545760) (lf 8855401021365870575662) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123160135155868) (lf 120959097602056) (lf 123160135155868) (lf 123160135155868)) (node (lf 3326221) (lf 828760191729549320) (lf 3326221) (lf 3326221))) (node (node (lf 88859811084653856798556166) (lf 8264925057125391384604) (lf 7305793459875714990136) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 1008908577555447866) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911015) (lf 122608163455012) (lf 16040911015) (lf 16040911015)) (node (lf 3490121) (lf 9002677717688710758412) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4899282953) (lf 3359103) (lf 7674593213570546450452) (lf 4899282953)) (node (lf 7852236851) (lf 8855256902879259574312) (lf 8117504250012521594950) (lf 7852236851)) (node (lf 1728595) (lf 8265105225299742343240) (lf 1728595) (lf 1728595)) (node (lf 16913440996) (lf 891820484734795844) (lf 16913440996) (lf 16913440996))) (node (node (lf 1237015) (lf 1080963977066709046) (lf 882803388063301668) (lf 1237015)) (node (lf 138001394393243) (lf 7084387489496965791790) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398278219) (lf 1008926169741606996) (lf 51133398278219) (lf 51133398278219)) (node (lf 909407) (lf 134153237332076) (lf 909407) (lf 909407))) (node (node (lf 270363) (lf 1080977171206242382) (lf 8117504232420335550502) (lf 270363)) (node (lf 97926681115943859833552900) (lf 7896071254737473241142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106390194929471084095537184) (lf 828739303625916428) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195173) (lf 990893079265738760) (lf 3195173) (lf 3195173))) (node (node (lf 3825541159) (lf 864776895462899740) (lf 936849883469054008) (lf 3825541159)) (node (lf 59928551710733) (lf 7600959383852160712768) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 14965997604) (lf 1925227) (lf 1925227)) (node (lf 3162451) (lf 7231925394598193938444) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1155085) (lf 107212853379100) (lf 7453331363877431509012) (lf 1155085)) (node (lf 11363716799950965997588) (lf 8855301938875533361192) (lf 990902975944425546) (lf 11363716799950965997588)) (node (lf 48933972369477) (lf 1008919572671742028) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543863466033208) (lf 936857580520210502) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 101165808402580) (lf 1135014320964337722) (lf 882808885621522468) (lf 101165808402580)) (node (lf 4362575901) (lf 8265006131814288850990) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956933029675210) (lf 1080981566367072342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 81366276538376) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269903) (lf 1135024766928781398) (lf 7674674294856513683506) (lf 1269903)) (node (lf 118210990497927) (lf 1008906378532192310) (lf 118210990497927) (lf 118210990497927)) (node (lf 106994141370981130044981282) (lf 1004423672578670604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359031) (lf 107758045659144) (lf 3359031) (lf 3359031))) (node (node (lf 15772115115) (lf 9298059818845317169180) (lf 8117450201319434911804) (lf 15772115115)) (node (lf 61028197556295) (lf 927847081992372288) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944845590604) (lf 945860936248999974) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3277145) (lf 7231970430594467725324) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 7305793435686459179020) (lf 155653)) (node (lf 1540266) (lf 1008892084881031196) (lf 7674755365147364638780) (lf 1540266)) (node (lf 131405666967755) (lf 927847084408291392) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 1098969576328912934) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246859) (lf 107212853674012) (lf 846758101054357524) (lf 10537246859)) (node (lf 93696104730989123407757334) (lf 900812290088566824) (lf 114356457766992) (lf 93696104730989123407757334)) (node (lf 64327135158341) (lf 119852807913548) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 108858899685446) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 927847087293972544) (lf 103361341259812) (lf 3959660571)) (node (lf 106115557187741) (lf 7600959373956556062766) (lf 106115557187741) (lf 106115557187741)) (node (lf 1810525) (lf 1135039055815180400) (lf 1810525) (lf 1810525)) (node (lf 8658067521) (lf 882786895388639240) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826967) (lf 1135026965952036954) (lf 7305757427780161077298) (lf 1826967)) (node (lf 8486466154191170060422) (lf 100063611879478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876131) (lf 1098955282677751820) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 108857557303304) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3195245) (lf 9002920912068589207564) (lf 1335435)) (node (lf 8781505959233624260750) (lf 8265123215508996046876) (lf 8117459212916736180292) (lf 8781505959233624260750)) (node (lf 5436465229) (lf 8855446067257749012544) (lf 5436465229) (lf 5436465229)) (node (lf 13577380161132323242064) (lf 1004418177570586674) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 663565) (lf 107213658980392) (lf 909808495837659156) (lf 663565)) (node (lf 3825655849) (lf 927833890268758056) (lf 3825655849) (lf 3825655849)) (node (lf 102762974726248130400518164) (lf 1135030259721961548) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727329235005) (lf 114362027802704) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85835946946058649289785356) (lf 109964249628744) (lf 990902974870536228) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 7896134300734210031662) (lf 1564859) (lf 1564859)) (node (lf 68725987057693) (lf 105015708942344) (lf 68725987057693) (lf 68725987057693)) (node (lf 3219847) (lf 134148203511816) (lf 3219847) (lf 3219847))) (node (node (lf 15101075617) (lf 8264898035527627112476) (lf 9002947954557074407474) (lf 15101075617)) (node (lf 13490512069) (lf 9298023806540972556346) (lf 13490512069) (lf 13490512069)) (node (lf 7852564517) (lf 990873288258060308) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 120953527566344) (lf 3293509) (lf 3293509)))) (node (node (node (lf 107762072780933) (lf 3473785) (lf 801722100888141844) (lf 107762072780933)) (node (lf 837769598262853778) (lf 8264925063722461151272) (lf 9002956971651933814852) (lf 837769598262853778)) (node (lf 7584096337) (lf 8043708267617806041160) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056519836713138) (lf 936852082962071612) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 1080971124630487086) (lf 882796790993436708) (lf 14161207443)) (node (lf 33539064487963) (lf 9298239969427482083368) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526426882133) (lf 8855419053356566134862) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153060609606779068) (lf 120952655151192) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121506840682637) (lf 119857706909772) (lf 6936777503711955402790) (lf 121506840682637)) (node (lf 614467) (lf 1008901982096457774) (lf 614467) (lf 614467)) (node (lf 794719) (lf 134153237331976) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 97862440861704) (lf 3375389) (lf 3375389))) (node (node (lf 100616656707719) (lf 7379517370382741323804) (lf 8117450199120411656248) (lf 100616656707719)) (node (lf 1053962173196812426) (lf 102262635135034) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175128745) (lf 122608834625572) (lf 16175128745) (lf 16175128745)) (node (lf 3342667) (lf 909804095509135372) (lf 3342667) (lf 3342667)))) (node (node (node (lf 5033517067) (lf 3539327) (lf 7453286327881157722132) (lf 5033517067)) (node (lf 4094107669) (lf 837761895305265192) (lf 108858899628102) (lf 4094107669)) (node (lf 102158438020455122562727954) (lf 8855419050058031251528) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 107758045659199) (lf 16577880279) (lf 16577880279))) (node (node (lf 1499287) (lf 864793393975787578) (lf 97863783039012) (lf 1499287)) (node (lf 9224227824150620029098) (lf 7896044228741662457902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961242) (lf 1135030259721961556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105567) (lf 828739301008310280) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 119859854393428) (lf 828755795830571050) (lf 221199)) (node (lf 125357547602052) (lf 9298023804341949300790) (lf 125357547602052) (lf 125357547602052)) (node (lf 1153045214564942032) (lf 882782499154460684) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227943) (lf 909830483788398600) (lf 3227943) (lf 3227943))) (node (node (lf 3825541129) (lf 8265006121918684200988) (lf 9002956965054864048184) (lf 3825541129)) (node (lf 51132727140365) (lf 8855337980866691924032) (lf 51132727140365) (lf 51132727140365)) (node (lf 7181262891) (lf 7248535588) (lf 7181262891) (lf 7181262891)) (node (lf 3342675) (lf 8117369110137863028748) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 155659) (lf 3244381) (lf 882782498684698636) (lf 155659)) (node (lf 1540236) (lf 7896134290838605381660) (lf 9002920938456868274236) (lf 1540236)) (node (lf 131405666967695) (lf 1008911876090396736) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 936842187357421610) (lf 16175194343) (lf 16175194343))) (node (node (lf 385039) (lf 837761900606865448) (lf 7674728321559367811092) (lf 385039)) (node (lf 101717107859607) (lf 900812292504485928) (lf 1098992666073202768) (lf 101717107859607)) (node (lf 64327672078421) (lf 138546787287116) (lf 64327672078421) (lf 64327672078421)) (node (lf 16980599019) (lf 945866978798223434) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537361547) (lf 963875884313002048) (lf 936856480001851428) (lf 10537361547)) (node (lf 139100906021021) (lf 8265042160611307880494) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555816989) (lf 76972189384712) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 81371108376584) (lf 8657969249) (lf 8657969249))) (node (node (lf 1318945) (lf 131952335061104) (lf 9002857882564526833714) (lf 1318945)) (node (lf 48933166964805) (lf 963870383869182006) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892515) (lf 860280997248581652) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 111056580591624) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3342701) (lf 936825695555420172) (lf 1409359877)) (node (lf 7583834159) (lf 1080949680529866780) (lf 7748542345840383574084) (lf 7583834159)) (node (lf 62128917192783) (lf 9298239982621621616704) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 105015306715186) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661311385608) (lf 837765199141748782) (lf 936830093601931284) (lf 10035389081661311385608)) (node (lf 66524279136297) (lf 92367030485032) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215151174) (lf 963883575726997582) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852675792889672121417788) (lf 1004423677142073424) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 109964249694280) (lf 114355115524132) (lf 85837127663780156267462668)) (node (lf 4362575929) (lf 9298086850338686091310) (lf 4362575929) (lf 4362575929)) (node (lf 68725718491165) (lf 108858027065352) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326211) (lf 91265370996744) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 6715398554930970476572) (lf 9003001997752602951730) (lf 1368227)) (node (lf 1663051) (lf 8265042167208377647162) (lf 1663051) (lf 1663051)) (node (lf 16443547845) (lf 105014500835364) (lf 16443547845) (lf 16443547845)) (node (lf 3227975) (lf 6789068428839538032652) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 891794094777729044) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 6863008542915004121128) (lf 990899677409542212) (lf 8929061901273685835922)) (node (lf 132506252353743) (lf 9298086864632337252424) (lf 132506252353743) (lf 132506252353743)) (node (lf 8121131093) (lf 103360469073980) (lf 8121131093) (lf 8121131093))) (node (node (lf 7748434236364146507923) (lf 878304194132918326) (lf 990883183660941348) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 7600878309163263246382) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287332425) (lf 1008919574282502222) (lf 53332287332425) (lf 53332287332425)) (node (lf 1056887) (lf 134148203995224) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730837) (lf 131952334995532) (lf 8117414160427787976742) (lf 121508719730837)) (node (lf 1663171) (lf 1135002771931463726) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 666609717040283660) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 846777889042399240) (lf 3490077) (lf 3490077))) (node (node (lf 8486322024707362447522) (lf 837755297698627612) (lf 891813887195267128) (lf 8486322024707362447522)) (node (lf 59928820162635) (lf 8265123232001670463546) (lf 59928820162635) (lf 59928820162635)) (node (lf 15369576617) (lf 114362027737124) (lf 15369576617) (lf 15369576617)) (node (lf 3359055) (lf 76973061996556) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13624254603) (lf 878297595318222876) (lf 9002812830075578630164) (lf 13624254603)) (node (lf 7852204053) (lf 837761897721184296) (lf 8117504252211544850506) (lf 7852204053)) (node (lf 133605361344659) (lf 9298167929425630068808) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 107764958199876) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 927848738104918074) (lf 891813885987192868) (lf 12282159239)) (node (lf 1548349) (lf 9297996778346138517550) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 8265123247394833252438) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056415) (lf 909804095508938760) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 13087211604) (lf 936842186887659562) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 8265042165009354391606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564843680) (lf 1004413776973873164) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309867) (lf 990895278289027080) (lf 3309867) (lf 3309867))) (node (node (lf 10994736881380318601250) (lf 900805692481929244) (lf 990893080339775544) (lf 10994736881380318601250)) (node (lf 59928551661581) (lf 105558754033728) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 134155384815652) (lf 16846250155) (lf 16846250155)) (node (lf 3408215) (lf 7453313345080875483148) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 7453376395475658784780) (lf 1204357)) (node (lf 96218744414351) (lf 9298086840443081441308) (lf 9002956967253887303740) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 8043744292016778559552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943791) (lf 93465736896554) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 900827139132686376) (lf 882786898073387028) (lf 13892706443)) (node (lf 135801968320663) (lf 963862685006004264) (lf 9003002015344788996178) (lf 135801968320663)) (node (lf 64327403610133) (lf 117655797940300) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315707) (lf 990902975072010314) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111123) (lf 1008913531800387648) (lf 107759387836452) (lf 14698111123)) (node (lf 16980091037) (lf 927837185985052718) (lf 16980091037) (lf 16980091037)) (node (lf 68725718605901) (lf 6375637000) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050849) (lf 101158828146696) (lf 17249050849) (lf 17249050849))) (node (node (lf 532513) (lf 138551552344184) (lf 8117450195821876772914) (lf 532513)) (node (lf 48933166964745) (lf 7379562422871689527354) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990851) (lf 891794096455729172) (lf 1990851) (lf 1990851)) (node (lf 3440961) (lf 990906273405468680) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 9002956940865608237068) (lf 2483134469)) (node (lf 925761) (lf 6862972514117985091624) (lf 9002920942854914785348) (lf 925761)) (node (lf 62127843418185) (lf 963880277192048712) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846332147) (lf 891817741928415288) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570224147) (lf 95668450983982) (lf 990873288056700948) (lf 5570224147)) (node (lf 66524816023593) (lf 963862687287787560) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116066455) (lf 113257751412814) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105067049149) (lf 115461539430482) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121506572230805) (lf 1008916280780783688) (lf 115454627168292) (lf 121506572230805)) (node (lf 141300197728441) (lf 1080959575597416494) (lf 141300197728441) (lf 141300197728441)) (node (lf 139103053766813) (lf 115455096930312) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326217) (lf 936842186350477320) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 783712102170083356) (lf 846777890921480248) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 927843783054819386) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1892551) (lf 122607492284452) (lf 1892551) (lf 1892551)) (node (lf 3375433) (lf 7674512144379207122956) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 81371108507668) (lf 13355901063)) (node (lf 7852204083) (lf 819747496795750440) (lf 909835983628353606) (lf 7852204083)) (node (lf 131956429430990) (lf 109959216529480) (lf 131956429430990) (lf 131956429430990)) (node (lf 16913441010) (lf 122608163848252) (lf 16913441010) (lf 16913441010))) (node (node (lf 10537312403) (lf 107214598144054) (lf 1098971775351734308) (lf 10537312403)) (node (lf 138001394393267) (lf 8855256906177794457646) (lf 138001394393267) (lf 138001394393267)) (node (lf 12691792317210438565960) (lf 1080981565829988436) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007727) (lf 122610311331932) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939732) (lf 113262784577614) (lf 9002893904764476096550) (lf 8117414157133615939732)) (node (lf 97926090784102505085681668) (lf 864791189114060854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1843297) (lf 747674510333100044) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 936849882931986440) (lf 3490079) (lf 3490079))) (node (node (lf 1384489) (lf 837755300651417628) (lf 909828285704781880) (lf 1384489)) (node (lf 42336231399437) (lf 9298167921729048674362) (lf 42336231399437) (lf 42336231399437)) (node (lf 126459139653800) (lf 122609640030244) (lf 126459139653800) (lf 126459139653800)) (node (lf 3490127) (lf 7453232280287582666764) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13624369291) (lf 900827138327379996) (lf 9002839851673342902292) (lf 13624369291)) (node (lf 7852040213) (lf 7896071247040891846696) (lf 945866979670638666) (lf 7852040213)) (node (lf 1089990970752647314) (lf 113255335444556) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515480) (lf 1098986069003329604) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12416458901) (lf 1080966176089964602) (lf 990893079265738788) (lf 12416458901)) (node (lf 4094124061) (lf 864786791604420654) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855819) (lf 8855446079352376918102) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023615) (lf 990868890009567240) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 1080981569252753494) (lf 6936804531906789441586) (lf 1564833)) (node (lf 118211393167559) (lf 927841584031563830) (lf 118211393167559) (lf 118211393167559)) (node (lf 876647) (lf 76972190007308) (lf 876647) (lf 876647)) (node (lf 3244337) (lf 909834881834975240) (lf 3244337) (lf 3244337))) (node (node (lf 11745452171) (lf 8265042150715703230492) (lf 7674728343549600366652) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1080969471202000960) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788193594314408036) (lf 882810541465698342) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3539287) (lf 8117396131735627300876) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 7748542315054057996300) (lf 1204359)) (node (lf 855780147877691534) (lf 85769960718364) (lf 9003002003250161090620) (lf 855780147877691534)) (node (lf 8781650092016033906830) (lf 9298122889031309770816) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 882803389875388466) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 927837190347636870) (lf 1008898686447255592) (lf 9002902902068126203924) (lf 927837190347636870)) (node (lf 9076653869361651826838) (lf 92367030419496) (lf 134148204101720) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 119854821228620) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 122609103372362) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 107215269593152) (lf 108857557303332) (lf 8043618171440365453450)) (node (lf 516155) (lf 1080959575597350958) (lf 516155) (lf 516155)) (node (lf 68725987057749) (lf 93464864047112) (lf 68725987057749) (lf 68725987057749)) (node (lf 17248821441) (lf 114354578292744) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329821) (lf 7084306414808068325404) (lf 9002902918560800620594) (lf 12953329821)) (node (lf 48933703852041) (lf 7896071256936496496698) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852630117) (lf 945860935041040404) (lf 7852630117) (lf 7852630117)) (node (lf 3178821) (lf 1098993765584617480) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 990868891083964428) (lf 4630814725)) (node (lf 102816619585683) (lf 7600842277067709333544) (lf 9002947964452679057476) (lf 102816619585683)) (node (lf 7583965261) (lf 109959216463944) (lf 7583965261) (lf 7583965261)) (node (lf 16577880243) (lf 882810542942093372) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 981880387217866798) (lf 9003001981259928535060) (lf 10403094675)) (node (lf 12953526441) (lf 8855446054063609479208) (lf 12953526441) (lf 12953526441)) (node (lf 1108007568553853078) (lf 8855401038958056620110) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664395965) (lf 1098993770618060882) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88521223348365) (lf 113260637044812) (lf 134148203937828) (lf 88521223348365)) (node (lf 1153027620231151776) (lf 963865985822670894) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1135030266232520860) (lf 120952655151112) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3375377) (lf 846774590507466760) (lf 3375377) (lf 3375377))) (node (node (lf 88859811120682653817520134) (lf 8855220867485170778140) (lf 7453367412465659838520) (lf 88859811120682653817520134)) (node (lf 120410416439435) (lf 1080966172667117626) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577781959) (lf 107764957872164) (lf 16577781959) (lf 16577781959)) (node (lf 3162443) (lf 801717702841630732) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205152082650513412) (lf 3383707) (lf 6789203541226405904404) (lf 9740205152082650513412)) (node (lf 3422855189) (lf 819747499211669544) (lf 936857581392625734) (lf 3422855189)) (node (lf 50033618231379) (lf 8855401035659521736776) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 909834883244310596) (lf 2023543) (lf 2023543))) (node (node (lf 3691175943) (lf 1080971125167358006) (lf 891810587452260388) (lf 3691175943)) (node (lf 138001260109995) (lf 7379535394676855488558) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626206978123) (lf 1080983764853276756) (lf 67626206978123) (lf 67626206978123)) (node (lf 115457138689183988937637950) (lf 134148204101727) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 1080977173353726030) (lf 936839989206581286) (lf 270359)) (node (lf 125907571875973) (lf 8043645207327418089526) (lf 125907571875973) (lf 125907571875973)) (node (lf 106390194929471084095471648) (lf 860290892316508172) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227941) (lf 101162317971464) (lf 3227941) (lf 3227941))) (node (node (lf 2751782921) (lf 7600923335263932383260) (lf 8117504242315940200504) (lf 2751782921)) (node (lf 51132727140421) (lf 900825484228100160) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449976939) (lf 120959097602084) (lf 7449976939) (lf 7449976939)) (node (lf 3195219) (lf 7305712370893166362636) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1946263563) (lf 963877533110681628) (lf 7674692292762348781588) (lf 1946263563)) (node (lf 1499191) (lf 864783495485456424) (lf 9003002010946742485066) (lf 1499191)) (node (lf 64327403610195) (lf 1080977167783411788) (lf 64327403610195) (lf 64327403610195)) (node (lf 13872528070710259286072) (lf 945864779774967878) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12349259924) (lf 900825489529700416) (lf 909830483788398628) (lf 12349259924)) (node (lf 8389140541) (lf 8855301942174068244526) (lf 8389140541) (lf 8389140541)) (node (lf 8191345281055680184474) (lf 9298239994716249522262) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105473) (lf 747678904554258440) (lf 2105473) (lf 2105473))) (node (node (lf 1564827) (lf 1008926174237950042) (lf 828760193877082162) (lf 1564827)) (node (lf 127008023109831) (lf 1080963973643862070) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892581) (lf 105012756578316) (lf 1892581) (lf 1892581)) (node (lf 3408183) (lf 990899676335603720) (lf 3408183) (lf 3408183))) (node (node (lf 102816082649227) (lf 927827290380402716) (lf 882808888305942588) (lf 102816082649227)) (node (lf 100948774286038799349235726) (lf 7896134310629814681664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788193594314358860) (lf 105014501244966) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3342681) (lf 7453331359479384997900) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 7453367388276404027404) (lf 286725)) (node (lf 1392780) (lf 1080949679992700956) (lf 909830484728037436) (lf 1392780)) (node (lf 114912858300559) (lf 9298086860234290741312) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 882810541734133802) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537246853) (lf 1135014318951071772) (lf 9002857866071852417044) (lf 10537246853)) (node (lf 101717107957927) (lf 7896107275837910876200) (lf 1098992666073038928) (lf 101717107957927)) (node (lf 46734814781461) (lf 123151745450060) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 1098987168514957382) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 927848738507571264) (lf 1098981670956531748) (lf 6107144219)) (node (lf 139101174472891) (lf 900815588623450158) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555817045) (lf 105013293342740) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034801) (lf 891794094777597960) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564815) (lf 1080987066810892384) (lf 7674692309255023198258) (lf 1564815)) (node (lf 8486466157489704943750) (lf 8043744286519220420662) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925351) (lf 105013292859412) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 108858899480584) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3244397) (lf 7748569336651822268428) (lf 1597579)) (node (lf 4362461225) (lf 9298140883638609985564) (lf 891820485607211076) (lf 4362461225)) (node (lf 53331750412361) (lf 1008911877701107776) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194321) (lf 105015306551346) (lf 16175194321) (lf 16175194321))) (node (node (lf 270345) (lf 1134999476013858856) (lf 9002920916466635718676) (lf 270345)) (node (lf 8120639543) (lf 963862685006069800) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 131949449314380) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 114355585351760) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127537679366701088780) (lf 927851485340483656) (lf 111057922768932) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 8265069182209072152622) (lf 1564855) (lf 1564855)) (node (lf 68725718556749) (lf 122608163454984) (lf 68725718556749) (lf 68725718556749)) (node (lf 3260675) (lf 828753594659684360) (lf 3260675) (lf 3260675))) (node (node (lf 303139) (lf 8855193845887406506012) (lf 9002956961756329164850) (lf 303139)) (node (lf 14027399367) (lf 900822185156345914) (lf 14027399367) (lf 14027399367)) (node (lf 6778560549) (lf 81371108990996) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 1098999263142838280) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 3506553) (lf 828743699055018004) (lf 1105927)) (node (lf 1089973376620322978) (lf 8855220874082240544808) (lf 990899676335767620) (lf 1089973376620322978)) (node (lf 101553901350691461298487368) (lf 8265069196502723313736) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2007157) (lf 1004417078730031164) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 95668451344430) (lf 891803990382395428) (lf 12013756563)) (node (lf 67623924883483) (lf 1134999473396580392) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332287348809) (lf 981897976518230094) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139548161054572732) (lf 12818677848) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 121508719763613) (lf 119859854393420) (lf 7674647266661679644710) (lf 121508719763613)) (node (lf 680003) (lf 9298167915131978907694) (lf 680003) (lf 680003)) (node (lf 778331) (lf 134148203995144) (lf 778331) (lf 778331)) (node (lf 3391773) (lf 990889780730806280) (lf 3391773) (lf 3391773))) (node (node (lf 100617059360903) (lf 819740899189112860) (lf 882806689282687032) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 1135009369000935482) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503794345) (lf 111063492804644) (lf 15503794345) (lf 15503794345)) (node (lf 3375437) (lf 936825693676011532) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9597722763) (lf 756694358065217564) (lf 7674647256766074994708) (lf 9597722763)) (node (lf 7852236857) (lf 7896044225443127574568) (lf 1098987168514900038) (lf 7852236857)) (node (lf 102158438020456222074355730) (lf 981894677983346760) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 107758515585092) (lf 16577880247) (lf 16577880247))) (node (node (lf 1761431) (lf 878307492936286266) (lf 1098976173398310948) (lf 1761431)) (node (lf 9224227824150620029082) (lf 8264979110216524578862) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357895706) (lf 131949449314388) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 846753699786227720) (lf 2105535) (lf 2105535))) (node (node (lf 778267) (lf 123156241842260) (lf 7674728333653995716650) (lf 778267)) (node (lf 1630279) (lf 900819986133090358) (lf 1630279) (lf 1630279)) (node (lf 1013431976714698912) (lf 1004410478438940684) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309863) (lf 936852081955274760) (lf 3309863) (lf 3309863))) (node (node (lf 12416524455) (lf 8855301932278463594524) (lf 990893079266000952) (lf 12416524455)) (node (lf 59928820162573) (lf 900825486644019264) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 14966161444) (lf 16040943819) (lf 16040943819)) (node (lf 3424597) (lf 801717706734059532) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 8117450174931155845132) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 8043708243428550230044) (lf 936852082492309564) (lf 1433647)) (node (lf 131405532717255) (lf 1080969471202066496) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 105014769680426) (lf 16175194319) (lf 16175194319))) (node (node (lf 647183) (lf 878304193193394216) (lf 7748515297854340235284) (lf 647183)) (node (lf 135802102669479) (lf 9298059825442386935848) (lf 990907372917162066) (lf 135802102669479)) (node (lf 51133264076821) (lf 981902372551442508) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980599003) (lf 111063492919370) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550643867) (lf 963877535526600768) (lf 945863679390810148) (lf 12550643867)) (node (lf 12953559197) (lf 8855337970971087274030) (lf 12953559197) (lf 12953559197)) (node (lf 51133398294605) (lf 105013292728328) (lf 51133398294605) (lf 51133398294605)) (node (lf 8657969217) (lf 1098959680723648520) (lf 8657969217) (lf 8657969217))) (node (node (lf 270365) (lf 131954482544752) (lf 7305793456577180106802) (lf 270365)) (node (lf 40136939708425) (lf 1008906380142968886) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 860288693830090772) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 111057922768904) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 9002947933666353479692) (lf 2483101701)) (node (lf 925743) (lf 9298239962830412316700) (lf 909834882774548548) (lf 925743)) (node (lf 6510223439) (lf 1135012667536113728) (lf 6510223439) (lf 6510223439)) (node (lf 7852679251) (lf 1004406083345154104) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 864786796906020910) (lf 9002947938064399990804) (lf 1204243)) (node (lf 4362543145) (lf 1134999473396285480) (lf 4362543145) (lf 4362543145)) (node (lf 103367511432038939215151126) (lf 981897974504915022) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792886373586534460) (lf 114356457824336) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736230924) (lf 963880284506996808) (lf 990906273405468708) (lf 85837127663781805736230924)) (node (lf 8657575993) (lf 963865983540953134) (lf 8657575993) (lf 8657575993)) (node (lf 105181121531399715726983244) (lf 111057050353672) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3350935) (lf 990883183660941320) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 6862972507520915324956) (lf 1098976173398786098) (lf 1400995)) (node (lf 50033081294923) (lf 8855337977568157040698) (lf 50033081294923) (lf 50033081294923)) (node (lf 6912794663) (lf 122606686879780) (lf 6912794663) (lf 6912794663)) (node (lf 3260743) (lf 6936642381429482881036) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 936830091722522644) (lf 11208351879)) (node (lf 4094107699) (lf 7084369471799921393704) (lf 9003002007648207601732) (lf 4094107699)) (node (lf 132506252353737) (lf 963880277192114248) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566549) (lf 122608163684412) (lf 8389566549) (lf 8389566549))) (node (node (lf 1220629) (lf 864791194952532022) (lf 1098969576328445988) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 819750795330633774) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769429) (lf 1080977168320561230) (lf 66526963769429) (lf 66526963769429)) (node (lf 1056879) (lf 134155384815704) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730829) (lf 131954482479180) (lf 846767996659007526) (lf 121508719730829)) (node (lf 1728707) (lf 7084387493895012302902) (lf 1728707) (lf 1728707)) (node (lf 1827035) (lf 105012755988492) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 882806686598234120) (lf 3522845) (lf 3522845))) (node (node (lf 8486285992611741450374) (lf 837755298235498524) (lf 891813888537444408) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 8855419042361449857082) (lf 44535388921869) (lf 44535388921869)) (node (lf 16174882985) (lf 114355585286180) (lf 16174882985) (lf 16174882985)) (node (lf 3408207) (lf 1098955282677268492) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11476787339) (lf 878301993364799516) (lf 6936804515414115024916) (lf 11476787339)) (node (lf 4093943829) (lf 7379562412976084877352) (lf 936859780415881290) (lf 4093943829)) (node (lf 1089990970954113218) (lf 1080973869785677896) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1112522164304265398) (lf 107759388057668) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14429642887) (lf 107214866645050) (lf 909828284765110308) (lf 14429642887)) (node (lf 4362575931) (lf 7379562416274619760686) (lf 4362575931) (lf 4362575931)) (node (lf 138003542139083) (lf 8855419057754612645974) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056383) (lf 936825693675814920) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 138551552344148) (lf 8117504234619358806058) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 8855337975369133785142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 936825694683004940) (lf 843877) (lf 843877)) (node (lf 3326251) (lf 103361341259784) (lf 3326251) (lf 3326251))) (node (node (lf 10994736874783047434250) (lf 7600959364060951412764) (lf 1098979471933669432) (lf 10994736874783047434250)) (node (lf 59929625468941) (lf 963875879145537600) (lf 59929625468941) (lf 59929625468941)) (node (lf 15772246187) (lf 860285396503117862) (lf 15772246187) (lf 15772246187)) (node (lf 3424599) (lf 7674674273965792755724) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 891789697939456012) (lf 1335429)) (node (lf 131403384971431) (lf 981870486714220572) (lf 990895278289256508) (lf 131403384971431)) (node (lf 8191291231262545068174) (lf 8265105220901695832128) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 1098983323848310826) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 107213658619944) (lf 9002893894868871446548) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 981877083783921704) (lf 1098993765584830546) (lf 7010591510958326464662)) (node (lf 64327672045637) (lf 1135024762163740748) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 1004423676739420234) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627467) (lf 1080969474624847936) (lf 1098986069003108388) (lf 12550627467)) (node (lf 1135012671898730652) (lf 95663149383726) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 51133398229021) (lf 14965571592) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050817) (lf 103358119837704) (lf 17249050817) (lf 17249050817))) (node (node (lf 794657) (lf 6420223628153316507676) (lf 882803390747803698) (lf 794657)) (node (lf 48933703852101) (lf 864793388137316410) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990819) (lf 909832138022010900) (lf 1990819) (lf 1990819)) (node (lf 3506497) (lf 114356457701384) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 990868890010189836) (lf 4630618117)) (node (lf 1369155863667130408) (lf 7084333443002902364200) (lf 936856480538820676) (lf 1369155863667130408)) (node (lf 5436448841) (lf 981894675969966152) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 105015709204536) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570256915) (lf 107214061273134) (lf 81371108933652) (lf 5570256915)) (node (lf 106115288719529) (lf 9298122875837170237480) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553951430) (lf 1135020364117213262) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224719069) (lf 115455096979538) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914386186381) (lf 1080973874818842696) (lf 1098993765584617508) (lf 103914386186381)) (node (lf 869299194305118368) (lf 95665565368366) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139103322218653) (lf 5906096136) (lf 139103322218653) (lf 139103322218653)) (node (lf 3178765) (lf 93464394285064) (lf 3178765) (lf 3178765))) (node (node (lf 30239724199943) (lf 783712102706954268) (lf 846777892263657528) (lf 30239724199943)) (node (lf 99740291233316286277107722) (lf 102260219150394) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1892519) (lf 105015708942372) (lf 1892519) (lf 1892519)) (node (lf 3424585) (lf 666609716570521612) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 1098959680723779604) (lf 13356032135)) (node (lf 4094058533) (lf 7896026211044618059816) (lf 7748569368537659473990) (lf 4094058533)) (node (lf 1080987069898670280) (lf 1135017065582329928) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443654372) (lf 1098983325056270396) (lf 16443654372) (lf 16443654372))) (node (node (lf 10537312389) (lf 1008906383028650038) (lf 828760191729549348) (lf 10537312389)) (node (lf 103916399583387) (lf 819750797746552878) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691900403601495457864) (lf 117655797940308) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1007711) (lf 1098999268176199772) (lf 1007711) (lf 1007711))) (node (node (lf 8117414155484147122316) (lf 963883583041880142) (lf 891803991590617126) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 7600923349557583544374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106390194929471084095537232) (lf 860285394758287372) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3522847) (lf 945857082320945160) (lf 3522847) (lf 3522847))) (node (node (lf 2751782949) (lf 9297996768450533867548) (lf 8117477220718175928376) (lf 2751782949)) (node (lf 59929625469003) (lf 1135009369001230394) (lf 59929625469003) (lf 59929625469003)) (node (lf 131956832010408) (lf 12818513956) (lf 131956832010408) (lf 131956832010408)) (node (lf 3178833) (lf 747674511205515276) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13624500363) (lf 107212853313564) (lf 7231970434992514236436) (lf 13624500363)) (node (lf 11363716799950966112276) (lf 8043645199630836695080) (lf 990902974870650954) (lf 11363716799950966112276)) (node (lf 8929206034056095482002) (lf 963883575726948428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 1099000917779185732) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101165808402580) (lf 1080971125435793466) (lf 101162317971492) (lf 101165808402580)) (node (lf 8389107771) (lf 7896071250339426730030) (lf 8389107771) (lf 8389107771)) (node (lf 120410684874907) (lf 1008923972329013334) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958111) (lf 76973061799944) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 1080981571400237142) (lf 7231952437086679138354) (lf 1826977)) (node (lf 113812943986823) (lf 100061195894838) (lf 113812943986823) (lf 113812943986823)) (node (lf 942183) (lf 990896930777956364) (lf 942183) (lf 942183)) (node (lf 3326257) (lf 936856480001851400) (lf 3326257) (lf 3326257))) (node (node (lf 15772016811) (lf 8855337961075482624028) (lf 7748515319844572790844) (lf 15772016811)) (node (lf 1695823) (lf 105561169952832) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 882796792805621798) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3178841) (lf 828739304498331660) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 909804096448970764) (lf 1335431)) (node (lf 1071961176664260774) (lf 1134992876326518812) (lf 7453376426261984362564) (lf 1071961176664260774)) (node (lf 1712209) (lf 8855419045659984740416) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 1004410480989077554) (lf 1974385) (lf 1974385))) (node (node (lf 122889) (lf 1008913530189774888) (lf 7748542319452104507412) (lf 122889)) (node (lf 9076653868811560468630) (lf 1134999473396219944) (lf 1098999263142969436) (lf 9076653868811560468630)) (node (lf 102762974726248130400632900) (lf 1135026961187029068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2072701) (lf 1098989372571549770) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 1135012670153392192) (lf 1098987168514752548) (lf 1286173)) (node (lf 516151) (lf 95665565302830) (lf 516151) (lf 516151)) (node (lf 53332555767837) (lf 105015306240008) (lf 53332555767837) (lf 53332555767837)) (node (lf 1157563658807279808) (lf 5905874952) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 15100813469) (lf 7379454319987958022172) (lf 9002920932959310135346) (lf 15100813469)) (node (lf 12101460473106039095304) (lf 8265006138411358617658) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7315693637) (lf 945837291984273428) (lf 7315693637) (lf 7315693637)) (node (lf 3195205) (lf 120952453791752) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 9003001976861882023948) (lf 10000375941)) (node (lf 133603213631667) (lf 783718699776720936) (lf 945863679793578052) (lf 133603213631667)) (node (lf 62128917192777) (lf 1135017065582264392) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315731) (lf 882808887433527356) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 1008901984982138926) (lf 1098959680724369428) (lf 12013707411)) (node (lf 105565532897448) (lf 1008898683561574440) (lf 105565532897448) (lf 105565532897448)) (node (lf 9076798001593970114710) (lf 963883578008715342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975708) (lf 1098993765584724050) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 103914654638229) (lf 113262784528460) (lf 120953527566372) (lf 103914654638229)) (node (lf 1153027620231119008) (lf 9298122879135705120814) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 138553297944732) (lf 122610311200776) (lf 138553297944732) (lf 138553297944732)) (node (lf 3440913) (lf 882803388063301640) (lf 3440913) (lf 3440913))) (node (node (lf 100617059377319) (lf 783712105122873372) (lf 7674728341350577111096) (lf 100617059377319)) (node (lf 1053962173398212802) (lf 102262635069498) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577781927) (lf 107758515421220) (lf 16577781927) (lf 16577781927)) (node (lf 3244363) (lf 828739301008506892) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1138699) (lf 3408255) (lf 6936777493816350752788) (lf 1138699)) (node (lf 7852154917) (lf 7084387486198430908456) (lf 9002947965552190685254) (lf 7852154917)) (node (lf 102158438020456222141603906) (lf 963880279473832008) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147479) (lf 1004413780731969604) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 100066497855542) (lf 936846584397053988) (lf 5838921751)) (node (lf 138001260109979) (lf 837765193303277614) (lf 138001260109979) (lf 138001260109979)) (node (lf 51133398212635) (lf 1135026961187029076) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105595) (lf 666609712007053320) (lf 2105595) (lf 2105595))) (node (node (lf 270351) (lf 113262784872526) (lf 1098969576328855590) (lf 270351)) (node (lf 125357748953282) (lf 8265006136212335362102) (lf 125357748953282) (lf 125357748953282)) (node (lf 106390194929471083827036192) (lf 846753702135431180) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3309861) (lf 1098979471933243400) (lf 3309861) (lf 3309861))) (node (node (lf 3825541157) (lf 864776895999770652) (lf 936849884811231288) (lf 3825541157)) (node (lf 59928820162629) (lf 7896107289032050409536) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255283307) (lf 120952655151140) (lf 8255283307) (lf 8255283307)) (node (lf 3227987) (lf 7453286323483111211020) (lf 3227987) (lf 3227987)))) (node (node (node (lf 5167489035) (lf 1008892084880695324) (lf 7748479269057321205780) (lf 5167489035)) (node (lf 93694038668630720082395158) (lf 9298023796645367906344) (lf 1098989367538319434) (lf 93694038668630720082395158)) (node (lf 48933972369429) (lf 113257751363660) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070710125068344) (lf 108858027212870) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 12349341846) (lf 900827140743299136) (lf 936852081955274788) (lf 12349341846)) (node (lf 68723839311901) (lf 864786794020339758) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956933029675162) (lf 1008926171352268890) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067577) (lf 801722100888010760) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826971) (lf 1008926176385433690) (lf 828760195219259442) (lf 1826971)) (node (lf 8486466157489772093634) (lf 100063611813942) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925349) (lf 76973062479884) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 107759387836424) (lf 3424567) (lf 3424567))) (node (node (lf 8633913991695749628042) (lf 85767544733724) (lf 9002893916859104002108) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 8043708263219759530048) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 990896932522786854) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 846753701665669132) (lf 3359067) (lf 3359067)))))))
set_option maxRecDepth 524288 in
private def p36636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15140c9851f0ab54f462db85d2a04b0f4c1f69024a79f425c925847f24894f3637086e90d7d11ce3218472a79704340428150a7931c4c36053c78aa219a41bc84bca78b068c07d4473819611ca9e1c71326524ebc2cc53c1869a17bc2cc53bf8a9a068c38a856885cf0c9417353bd82de4eee0bc80f6a773068c2b4476f8f1e1dba9dbd165033605e40aa53b5818211d29d9d3b3090211e488853b3a26a122c88753b18a9e154423753af8b7e16ec37d53ad83e60b929d5cc2b275308bc57f53a7869e030423953a58d220b9a994c71326514e8e1a784728e67204439953a181ca0a729cfd229246a0fe491e539d835a16dc0e642e9864a0ba29cdc3250d220ba29ccc6ff0c961aaa111c32904454e5e191819d066d4e5610f93938c3218542cc44d78952135a1aac34106a915b622787190ad90cfe38e833ea7234e449c9900f07a640f29c9d39127260f44808539387ae4e46811902107d2401a9c7cb1104562f9a9c6c0a501523b929c5c0e709754e2619286350c720baa9c3c3d907aa49329c2c16f02f203e20f8c1ab00ca07c29c1c59f06b51e9640887a4a70305bc0bc80fea6ff06c407180c303a2162412447438f1e1d0a9bec3e907d63bda9bdc5870b121a72968c5c125a14de60688128a6ef133c2ad53758e3a069419e483190a2214c418431386261c5c19e53738e0a0cc29b8c5450e1a11142ae46c9810a1b24027802aa6df0d041ef859f06ad4db62ce86a30bf54dae96d8758a6cb1c749b2536980ca07ba9b3c1f503ee0f129b2c54d034a15b29b1d3630b4a16849285363a22a167488b50c583c207748624101820248ec2d1928c820316742cf923c81fb03f40b8810085070c7c14147318e621e7a9b0c03106ad4d7e1a5805101360e1a9aec28725a14d6e91b83e92505090601580e904820a6a9acd23707da40a29abc06d07814d56088810d07811dc642e8770a6a715142ae812726a320549a7c8530e8d4d3607380fe8d171a343458598a697179c30e41cf835a073a9a4c06d07854b460d692d0a6774d1c91d933b24554d1e9a383d507a640b29a3d26f07da406a9a2cf771f2e0f4c7c5534386460cfa9a0c5a90ba54cfe34785350d894cf608384e6a6770f6c1e990088833154c04d8418a67301b41e253379eee3e5c1f68eeea66b17ac2cc5333a66648ec1f5902ca6670fa41f79008a05740ac94483ed24714cc63cb881b903a206a997c0e503420ae407f532d8d120424166532b864a1a64994c60b0df54c9e2a783250d361bea992c04306c54c8e32180cb04910566319865682af055c0b78158a64316bc0268370a63f1d6c398c84d0e614c76308862aa63700fc04441a78b56470c2d491e9034e3fcc87991eb04ea09c412f9073236a45f405f9319807e052406c53178036022298ac69f0a7d4c4e38986bea6231c8c3ae530f807e4c360a58088a6171a841f785faa6131ea43ce53078bc217da982c5e30bed45960cd80fa904f0d5c2fd876b8f421c8e41d8826834f43cc01a91eb034e166c2c2858106820fb4982827522fa41cc13880bf049646d416082d122ca01842f181f10ed61c8c3ce882306b6193c2fd53058b5243cc981c25f23d54c0633680f105351ef63de884b0f394bfe30f8452a5fb168c01d849d06b54bee2ca858106c94be6320869b04954bde33680f109754bd63de884b0e6d4bce0208362a5e3183c31552ef82e605c411186f105394bb63088222a5d71dec42e883ca5d31a3c27f45fd8a9a15b205ec34d017917e62db81e7051a014c0e845718bfa15c42fc52e781ea4b96079818aa5c717841eb85fa817b17bc03b83c2817702f405d818a8833186c20c52e186520882955c5530c361072364c131027a02140c580bb25551b1e36386df0d914aae0d68089005604c409e92aaa59706c496547698aa61062397c72f0ed11ec640887b0a5bf212c3de47a98e461ea23e5c8370f951f0e1a487c2a5b7212c3b54007800e000c2f181ee8fc3039c0c547298e521f823d5c5ab25b51c9639287aa8edb1efc41d87de8e571cac3b652dd8bf61ef44258822a5b70d241d483628f8716b41b2421d86520872395c72b0f851d8e4258762a5b320643a0c8370e814b5e07580ef005503a607680e900554b5607180e100550cf6191833ca5a71a3c08884fea5a3015c0e8484f8f0a21744274a5d817e092232dc6e70dc607d411046558cb6160432a42a5854a0ac415182af14b90a969688b63054a29f2968c2a70566293a967cff501423d6a966c3e91f294b2e05f863904914b260cd92c781ca03fa962c10d02220f12961d2c323b20fb48de52c387b60f548e352bd87da47ca0d9c1a703654ace0d68589047e074a8c0d18125664af4883825123194b0637386df03f20ba28c0d18104ce093c13190e6a57f1b9c36f810f05cd4af612a826b21b14aee9588919256f08bc45852b1846a08ac4625215a562240a906c34f069a0d248ff920d242a48741e884db128d4ace9599181a302096c13890d6a30343e412b9180a56743a48ba825f237110a695b92b308524ae62228c38885310fc2148c7aa56f4adc650844118754ade21b92b5887631a2959c4350872108c62352b1916e08b44a752af8dce1b94956c04f2557014c0c552a98576039407e52a780820d92952c03f01b14a8e951903907d64a62951c3ed07d240da950c1990661) (ReplayFast.packedGroup 6 0x4d92a1dc1110a0150e630183fea86f17041c25435a62217eaa19c11b0d361402a18c375083650be37884bca85b0b3c0f592e0a85714dca0c542981ce509e06780f8a84b039415f5423a6620daaa10c0e501f5507e04783fea83b04ac9a8836aa8371a3c28047218e421e72a0cc19f0ad1505e1b4839e8e7b1f3439e540b8c224b829ffc61b25c14fce0f5807b040d4f6e2d5835ea7b31ca43d153cf8d5a4f0e4178814867f0c8c19f53ad8eaa204a9d0c72d10251d5e0b68756a72b0dd425e53878d0a15729c1c7030a4a156a9bfc22325da18642e95377812608729b9c611043d4da63c6881ea6cf032c321824aa6c3004400e80d8a6a706b49e146c9807e1b2210dc32904351fb628987ec84830c9c12048278682209a110c1ad04414cf60d6940aa667133c9ec5329864e4e82985c32927294bbe0c99352a54306b49f9502b899e4f6a432d08f279d218e384937690c31674985485fa66640aa42ec32527fd13962a384e490a70f6c9c348518d1a4ca2426c3292759212e072937e90870c6c9b9483b86824e0a41bc34126c120762f2936890231c6c3154807869a4d9a2aec54726790ee60ba92ee83db06ac0f641ef835607ba1a2c34507710dae2a2855c86870d0c1b5437186860dc2142c31f050906f60d481bc837706a40dd41b9835206e21dac34507690a0618f828084ff0c7c13f42cb863a0b2a109c32104251e6e18d92a086630c6c198435786820d5a1adc34106b5118e1a3846286db0d0c1b6436f86860dba1b9c34306e5117e1a3845e88cf0d1c2334461868e1182273c54709cd0ffe2a583fe89c7151c27147538f361d4a3ccc79b0f311e363cd878c8f071e6c3c1416d903a05b23f4c81d0fd11d3640e874c8fab20743ea47bb903a201a3c7c81d0f75003e3c7800e8eef1e3c3bb47618f1e1d8239dc78f0e751cd63c787348e73204439c47e390221f8a41ac83710691f4e41b87d28f7320dc3dc47e790861f9a3bcc8430ef11fbe42187ee8f6f210c3db482f90a62142400c85310011f2642987c88f0f214c3c3475590ba1d52396c85d0e591ffe42e87fe8fd721743f547cd90ba1f323c2c85d0f091dee42e877a901f20bc40747fb905e1fea406c83b10191efe41d87be8eeb20ec3ba47f9909a1fe23ecc84d0fb11dce42687728e43212c39047db90961f6a36ec8610db9216e43286dc9043217c36e475790c61b723aac85b0db915ee410857a82db1d540b647538eae05b23a8c75302d91cb63a8816c801f1cb400747278e4e003a390c721001d1d1e0c985450aba20544298747020a04a442886870d56204c42e878504c20b32a0ac04306c90b2618e82c8859b0c7416642cf863a0b3a256c549095912be2a484ae8963152425843fd8a960ff2200c54b08010ece1a283b2876f0d141db43b1868a0ec2232c34708c9156e2a2855a8aaf15142ab45598a8a1562960c19925814f8e19293e2a5d3153c974456d8a9a15b219fc1a5067d4ee62a693b8a54f0d24953538b8aa24e2a9e0c1af27814e9619293a4a76b0d3c9da535d8b824d729b8c19726e107c62f281f0a6ab0d349aa5357869a4d5a99cc34d26714bf61a092fca5f306c497c532d863a4cb29a4c34d26914c861a19320a5f7010497d532586924c92979c34925e54bb619492eca5a714d4969421f8652087a112c329044910762a9841ca8270d34953436386920d8a27dc54f09f50d861a4836086cb0d241b2435f86920d7a1e3c34d078d0f061a683c0877f0d341df4a5d8362297220bc553082d10562a984148837154c20d4299864e0a6214ec32705390a7e193829e88df0d3c23742eb864a0baa172c32505c90b8e19282e283a306b40e841cd835a07320e9c1ad03a509160d88244849306c41244477869e11da238c34f08e1072e0d681ca870b0d2c1c244bf8aa212fa25ec551097912ee2a884ba85370c9c14d465b8126196a126c1b10499091e0d88246849706c412541ff835e07fa1c3c34b070d0e0e1a5838286ff0d2c1bf438186960e021e1c34d07850f161a683c488eb0d3c23a44b78aa212da25cc55109710ce6191833886770c8c19d433786460cda2b4c54d0ad1140e2a7850289ff153c27f44fd8a9e13f2280c54f0a014b161a692c48acf15342b345658a9a15922b5c54d0ad54fbe1a593eea7630d3c9d84313833a0c4a97bc55125ed4c8e0d89322a6030c9c98047ab80821eaa2fcc1ad0bf1504602187c2a81f16a4329540d809e073a110c1cb03a216ec110540b8b6e0742a04c0c101b1501e01d8358a80b16a42e994038b12194aa00c0e701f11fce40e87f28eff210c3bf53ff83e60b8a9fec0e5057e03f29fdc19b01f14fe60878150a7ef067419e53f583420cf29f9c04f27da073a9f8c1a301fd086e37d821b03154fbe02b85c1070d4fb604b809300550d661a08358a5831514388855aa163045c960508fa16211f424a8491211d42c68588489090a4242858d0b1093a48fa239c34f08e54f1e07393c6a7d7064417893e9820a04a23f6c1050a92139422e87ff1002217442987450fda04a40ae84aea7cf1c24267851f27a64f960c9881f02521d3e3cd874e89cb0424344845d09c94f8e34882e48abf15142af53e1899e131455853df8b6e17529eec60d0c16166214bc32701ca0a5a9edc1930a3e4f662a2870926ee4f5e33a93d5902e21064218840a7a7)) (q (ReplayFast.packedGroup 6 0x570e00e81d29ce70c941938e731b5a386aae0c1ff040956fe06c83150cb156f603581feab77053c10255b9a8e60d5aadbd5b106ad56d619283292b6717bc03b81feab631e9c6a2c73500b9347e6a28d1304be347aad7c02f263f4c7c0d955a5830605d419383292b4a4e72ad6c01106c956ae11a822f15e156a658b822b17d9569e2c383c2ab4b079c07f55a3864a0c9c6d655a18e521eba98fd31f00b94bfe1fb92feab3f10ec21b8425188d567619383292b37170402b81d2ab3316ac1d49324ab2f16aca0a559580c61d7c39c8082ab27100c05e559189d24ce2ac7c0650bca0edaac3c063010551a62d692a69c0718dc3284e01864a0c9c6ffc0cb0c8609326fec5ab254d37d639185f49be3060c0ba94689b5b18e41234d199a3236b26f7c0610105362e0a58d5380da022268ccdf103aa34640178d530ebe06cc2d08e009aa734640178dfd0f4a362c6fa85a71aa5362eac38def04ba362c12f94111c05354e1cd83591aa60d5a6fdc6371bf316a432b4d53892611ec24584911b1637ec6ff8e03018218dc9da84e91bf20f546a9958d82964a92ac5c5b50709562631880b908c5561e1928327048e540c31c8d8b04ea380aac2c18302ea03faac1c637276956060c1817501f137c6ac08def064e0c8c6d68251057e37c2ac0c325064e091ca8186391b16380c13a8daca98b1134a62557f85fa210aabec31d0d0e1d52abdc2f705fa2e52a39d473036555e62c483832ae955de0d781ad043d55d623584bea9431904a50557396be11045a955718cc208ec15382808d5b1a1c356556fa0e2478413a90f0a9c700ac9f694e2aadb02040c7812a83874b8411181f703861662ab5c1a301ce15a437084bcaad3197c2658674aacf05e428154a581225292a83c197011e541c2af47f1811e1fc43f587d3102610043679554aacb068419b5563809200c402e873106a9558608d869b09fd53fe38194feaabf041434382ccaabb0c2c9cd555b8cd60a7aaacc509075e10849365557861e0cf2957c6e3255e088aaaac1970882157aaa9c66301be0a123c4c77f0f11554688281e11edd553e296944caa9b1e1c410554b8b4e0d629e1d3c30d5d513617c944caa934b5c25e55478c924ccaaa2c0f1097d49ee32f8678a4634e44429923107da49eaaa1c0c9018a062aaa0d27920720f5492452a3a546491aa9fc5210a46146c50f4bcf8d0e1a145e7553d864a043c0c5553b821e0ba2a9cc6df0c5554de2178cb4aa5754dca958d02aa6f11142188cccaa6b186c04d841aa9e3037ca785533888a31aaa98d503230152be18694aeaa5f309c5f38427180951263449448aa5b10ec2208c3caa57329c2108cceaa53043c9d25527aa4e10ec2228ca6aa4f340c21e8ca2aa4b18e432b45d9820e144c9bc45d78bae15f42ec54b7821e52daa91c1f305d1201e30d93ff0136088c40381c103860e1420e552181be198c0b687810505547e04b81c70445542ea8581150489547622994f38c3653caa8dc21d03020a7aa85d3232a16091aa8cc71d0ad1545e1879374aa2b064c21c948aaa271a143565511a9ca04a2a87c26102c60a0aa86c30326e9542e32084feaa131ba497c829aaa0f0ffca82c7d310314cb611d932ca007400c0508f70a9f7037ca7d5503817e0912a80c0f1097953fe2ad94fda7861aaaa7dc549063a198c11d82830f06216aa7cc08f011a2caa9e7c703279d53de9f68222a9eb0d3c1a684fca9e7026c11154f18cc60a0aa77c64f01a242f2a3cd4790fa153b60bd876897a31a1c3428bd0a9d70adc9a194e98dc21b8ca6e54e7a89604aaa72c74d0f1551360828687289a04aa3a3c5250e8d538e0fa92e0a9c3039c9ca54df84720a6aa6dc1bf043e087437894daa9bb06fc11194db83020a72a5fc303297d53660f993ff81364ffaa6bc73b0f4d535634c81fb05d1528e19294a2a9a74f0c2ad514d9eda45340ec9102a9a316f41c254cfa5aa03faa66c57f0b1e195aa5cc1f92971532e4008814a99304aca63c74d0f2d510638a9440a98b1c642fe54c383360542a60c713263952fea4381f3067a05bc0b99482a97b1baca2a54bb9026157aa5cc23d005550ae38a942aa96f07cc9cd42cf820a0b3aa5ac10b021a00aaa59c0e709790b3e17c82cea96320043e754af821e4e6aa56c367080152ae0f98202a953199437d54a7875e529630483fea9471a5417394a18c7a1beaa4fc19d293b1c6c19e549b8f2e206c2af5499806e020aa4bc5ed03fd525634c82e8a9271a3c29886c4a92307cca2a817b2735523e08282f10255523638d93f4a9171494381836aa9131c5c9fa548783e61b7c37182e902f65152a42d2e926464e92a41d4550dd60ba2167c687059d1f862a887e0a90320bc3c9547f8f722062a3ec0d701aa00aaa3dd3bd02a551e63f784b0a8ef1c74a29547580820d82a39c7610f4d51c62988568a8df1a241d784e6a8db07dc2f8546b81d20a72a34c2a101ed519e0488400a8cb1c6ca2954638d36140aa29c1a128a551862a08500a8bf05cc0c080f6a8bb0da433180df0961516e072829aa83f180ca0f5459a636081aa2bc6950226090c175545583e64b82a29c2bd268551463ff8744a89f046c280544d8d5a512e3a78858a8930424273544783fe081aa22c173030203e29e7d3cf06d5510e2db81cea883067c29b856aa87f067c2fe543d883e) (q (ReplayFast.packedGroup 6 0x16cc37d5557833a555aaedc4cf2bb559a63308282accf0c24b32c1f32bc5598e035806725c154561b5950508014f0e38685f327865452b30c023002a0514044565f822213fab2ec19f0acd596e134826d1e49596637886eb0c8a4f72b2bc0550701488eb2b83990726488ab2bcf8507163deaabcc01d01d655e2b2ac5b90705594e37c86f10aa203bc25e965180a2062ab27c437088210ac63d564d8882110c21b8ca0ac97071414e5649980210ac5f15647ac8e02a40528ef2ac8f3e4c0509028ac8b5914834825720a55916137825921c1427684e825d04ea469284ed0af04be419a831d06304be097484e5063a0c609d48ce5635a452097c8c74d5d9aba358a904d4a1049547ee2649634a3e747cc1f483d3241147ce8fd83d723e5590e2a2854919ed09de11d8276ac8342ac8978275251558fe3098598ac7b1bac3b4563b811e10c43018400aa330694a8c563980ea13c41e256378dc61bac35f542d820605eca16548f8322523ab1ac70924f558ce1e683f918f958c62549588954f2a9c2648aa8ac5f18e432955e5abca2862b16c00106b15816a349604ac5707ccaae562988462a82b13c7b10ebd584e2a885532c254dae9b581f0ac4b02fc06c5623850e2972b10c049263d1d6e3ad81b2ac3f06ac108881cac3b1cd43d9561b850e091ab0cc24905d5585e1158ae8ac2b008c06c56018a9a153cb0054d7974208bc56d408386b6535c04156139b5e4fbc6e24757a9ae0d5a26fc6bd0cb1137626f84dd0ead58462a6854f0a26147c64c560f8c72583605f824aac17153c2a99356ac1301342d7836e8e4f1ca43935607a7aa19f23a8c7ef0ea10ede1e985e10fbe1ca43df87a3076e000c41d56058dda1b942a6854f0a7214ec0a786c0abdb06140bb95ed01f1580e1ea835aac03053429d55ff8c72092aafec54f0aa60f041df80130afe0d92afdc6cf06d557e601e947306b557de0c2817701fd1e7e26a87f90f3d57d60c2817701f157ce18a86c4aa9b1a24aa6932cabe305742af55ef83321c44342850b05fa55fca4086aaabdb15442a795e8a76318dc9d855eb82a214eaaf4c0c108e1579e38186aeabcb287c2858a16abc71a6c08d82e8abc315bc1ac55df8bc20c662cf8318a86f015ca1b55dd8896106aaedc5450a3a192443195d9a7aa19e2aebc2bb0539575602681ba9dfb075c77e55d18b6e39ca77fceff04be098477d4eff9dfe09d478955cb8b6a0e0aae2c68f09f556c62c481d0ab3b17bc1e25545862a083297fc5e107b60ed497f85f6a67314e42a092fd8222140a1dac0630bc20ed296ec06307b6020a872c26121c939ce14381d09caf1a4436043b587b60ed271dc2870491380607384b89be30fb41ab4de98cda55126e8c57f0afa100c1c18dcd80360f0a6e1c0630bc20f6c96e83b49b7300d40178ee88eeb07e408b82e28ecb1dd43b24db1864e0c8c0ea82be9abb169c01e8d5704ae35744158d771b6235ca6d9c5a7007a06ca6d8cdb10b4e00f46878d189b63122c3af87a506b60fa46be482b864a0c8c0a6882a9b3b18dc6cbc4e92769363638583310c5a19e2232c0b908c9361e1928323029e20ae35e831688cb18c423247e387a617842fd462d8f322122057c09f1b6618b40578d8704b236e2057c09f1b7a353c3168db91b660c9c1918dd7015e1f8c11d82ef16b11f8e6de8dd7015e0c94194832315c608ac5cd40af807e11ec2458dd11bba0304057462d9b7a353c3168de30b3e375c68c8d131ab201241cd81dd2b6118b63168dd1064a0c8cae88ddd029e0c5c35e8de9093a361c06092a48c5b11ec6eb45a58afe572a057c14b01b1027e04f85a5015e353a2bdc2f9173502be7008dd11b7a0c94193832906460914a818247015e008c6c385890c5a163c2c0863903fe37a46d88d8d0fc60c5c0a7857b1bba1a846f147e39bd237446de8d870d3e15ee6f185e30fc60d0468c81a9105615ec2fd85f50b5e0f7c30f8dc31b9a36461d385d08fc7121c3f187a508ca4bf426c83d32672371a6c6cde91b0e09cc6dc4d4b8ec606ea2d2c5a50b46167473645a5864a0c9cae2859f1b5a3b6a04fc239013e169c2d28e72813f56946c8809f2baa3644ad2809f04ea352a04fc09f1b1a09d4192832704de0914ad18d071cae053c71d8eda9b1b00f47008d192bae0d6c3d387611a1f075c0d94d07802a008c044431986b61dac2fb409f864a0c9c1238e011b3a37c4ad18da90c5e121411c858f1dae36342c085891a0e00f468c81a90632075c10881b30eb21d7c3ae92db0ec61f6c3d28775103a0d646cb83892672174426c861f08ca117cace8d0f001602dc0ca809f2a4206e2aebc493090e3ad2aead5a31b05574e0eb8d18ab8b08e473955a5864a0c9ca81559d842208da76bc325065256f271dc3e91dad364611c8325064e540c73982751b2138d62f188609c634c442fb4e198eb24b7c1da4db7845e17da6c7c63727453466ad28d189ab300f40188d129a4b0c9c19485b703a6006c008939d03ce38c46928d5901120c9c194939d03ce34946db803d03aa567471a838f0b4e06cc3af87a506b235646c7814b1c76122c71b4d8f864e0ca49ce81e71b6e363c12e95c51c3135660508d58aba3122c6eb55cf846a08bc57a55cd823e1502ae5c58f0ca556c6ad88358ab9318dc9d355c780960172ae2c325064e0ca412382450b12) (ReplayFast.packedGroup 6 0x5db637f81932e655dae08282f526f15da60bc82eaaecf102425e5765835a06c414c5763a7aa19eab99c3012e655d869b392f6ae67149432597330ab520864008820aebf16c42e9563f8b621742a5dc6172c7d1fc604783690fe2100425887cd0d9a52eabaec6ff0c9219e2badc42b28f14006905900123f95d66848909b071e3c2ababc0df2d315d568f491c307da3fcab80c2a32e01437686e883caea712ec25b80ef07055d461a7834b096d53ae0d8834f0c8616621dcc2b729d606fc1dc574f8556444aba6c27322795d2e13090e0add3198cb7457498856023ca3c467f8c6e195a33dc67f0d9a19eaba3c6bd0ca95d160d1856caca70dfc1c19401003a594c09a80d8ae87132c1b48081202d5d062ac85ff0de2205c40987e70f9a519ca53836706d2308460d853501ce12fc60889e908b60d4c06884a0ae731c0cb9c57358c961c24b9a55d98e12193428d95d8a847066417d9422ae7f2154b9ec8410ced5cee330911304765a4c41e815d0ef659a2b9cc5210aad5cde326864b155d5cd62ab9733902e2054420882f0cf21b4c9cc573187de4032b87c4bd2e1e12dab97cc730c9a315ab96c64d195552c6a3794b1294d5cae2818179097d51e606f947882531aaca258128a40b0ebc90257298c96193c59b547986d2198ca3c55d9abb2155aaa6c53528752c9e2a3954c962b2c5458d8425164d2c56217843b16295c9e384855e8e7b1cf405657258046007404e5723834a15b2b90c0f1053d5c7e18096dcabcf155421d9678a9a7534caf3571d81be12baaa6c31f2a994f969f2836aae371c24561509da13a5c66899904f2e2f098486f56c9825e5b22b8ac7672ba95c4e381851d0ab551e6a3c8400ae23149417f933090671c1c419570f81d611d2b86c3530a52403ab85c01107055c2628084fb022a4e8aa11c52328455c1e3889423a8461e6a41fc82f107d5c16386855ea9f71c342ab50638d1253ea826d06320995c0e2988500ae030beca4d56ff82d21002b7ec03d06b5497692e8f96adf7031c0c54feda5863fdc7f583d31fd95be62d485ab1f015bde17d9330adeb49641c79236ade70f4c41d4e19807a0f4c70c81b2ade303c414e4d4b9a961d62b77c4d10c9219fab76c6e328a55bae2f180070bed56e601e95b89beb37d43ae4007904620b496d8761000e06ca92ed23b071e4972b74c0df0f694b660cb84d30abe4b6405655d58b5e57528e5c7d508011dce8df8f55071e472a3adc7730eb55b9e0c882ff10855b96aa18474aa27041ca7395129f0f3bfc7d08f87071a3dfa77fceff244e0e549244eff871e0e6c932415b85720742097ceff1e1e09747a5412d825a056c09756e3883e17f2b70c64b29164f5433b53e781a24f9a7f3c25f1fcd5b7e15c8246adbb1494a459351025d1d1e3818746adb74fbc9af821cadb30e0c04b821cadaf5b2c02b861b2ca900060008356adab0ab45b056cd94f60aac52d50dd8ef6554a551caa32d9a2af2788c05303a1076e0f281db1e21413688f904d04c24372893d367053d445688a8fcd07aa449ab44d689222a0f847e656d3ada65b541ce83971e315b56886839b1e395b4e78f912d07324442b68cca70992324ab67cbf5184a1084601513f82360baa885d10b224e44541e8913ead9b108454d56cb80ae073ab54c0532d51432e78f81dd21955b2677f8f24ad8f5b1c198569d9e3a5a7488656c78c5a19f2b62c64b2bb2157ab61c6612bb55b06169824aad7f1de43a456bd8d0e53eab5dc23b2cd15ae637f864b0cf15ade2fc818aad6b3f1cb59c0a11e395ac6899825521bd5abe0ee90cead5b1f5442356ab87a620da3d8c2bd0bad1d9e3b387b126415aa614681d0ad4f00fc07c569fad3e5a9c78c838d1e355a9e1ca839b2211526e0cc949aad4b102402b8382ad47068c2fe5119a2120f4c88c56a19e4a0e3c88f569f9e3e44441c7911cad3b0e3c88d47b586d2505c25887eb0f6951fea3f855ead3700b478c4845907a21243bd8799050a057419847b98f722112b4cc36909615a5e3308678a6634b04998879aa9371c44a4d879aad2b186c22a569389a6581eb03855ead2306fcaeb5125880a02f2889c6610cf9442e892911307ae442a892c3d307d24492b47d3d50abd20ce312867d108220cab46c819106a1892b45c64b194d3ff6616864b18553fee10b861c9f8b3ff41e98ffa9f873f1488583db1f853f161f683d31f895a261ef83e71f8540061ea9000ad0f0aec52e527fa4a249fc1ea9040ad0b10149a456838b0215f41438e73003a0932066c10b01991b260d686c8a9c755dca7141c3a726070aa90c5492a4154e637595388483165412048278b3e209ab37c6652cdd357604f8d5cabb71bfcaed55df87a6577a3f8c42b0fe1541e2179506a9df14aca77474785ee1d1ab39c4912ce55a0601a81b2ac0700dcb0147e38b3e1f8a957c097255d529e04894a6a8df0424a3748638a8a218ab3dc5a72cf559fe38d9342ac9703b4b2556118a525842aebc0e52bad577630795dc9b7300f46dc55758cca55d2aafc2f92abd52de18594b6a917064ca45567d83464d3240ec1ab10391e6e388879aa5a7153c969567b807a0d5ab3cca91085e2a62030c0612cef178c0f756758736124c1ac56738b460e6c1ac567189d20f12b37c5970b2a4b5c015837b097959b605d80d8aa0319b4a80566b8b62)))) (q (q (ReplayFast.packedGroup 6 0x8ac4f3958d280217641c48449269642840688c0e8bb316c4be885d117ca0e142c082492fa5029e37181a30bfa1eac20f85690b6217fc37891cb07120e9c22494b30c3a4d2c68185e92fae197c10280a705da5b1c57e89b115922bc438388330be6444c58088470a621d3457a85d915f1472e37181a30bfa1eac2b485b10de25eecbe885d108121604a5982491a06197c8e58afd1a6e26f28e5c23515de5634be94f8595e217cc5804d378322601a681cd03045e08ac60c43f987f20af415085b11712173c2ef8b29145b28b411a93aa965313242678b29045e08ac6074b298bfe1bc468194b306ce0dd430e85e9040a0bb457a82350f362ca43cb808f085e472a681caf7046a2cea5c4cb891a0634dcbfe8be29a6f340c2688b3304563032681c4d3099e340c1158bdc9a07133c2698b0697132e2c5c4938e97172d141158c269713133459b822b18211cbe2ef872f145a134cbfb4a2d984a08ac5a1472f846a08bc57d84d315dd177e2ef8c2b04562d222efc23527510fe615e98050b9e0e240f382a10b6207543788a2d074a0ea415d94b31712549c2ef861d269617a40548f2d1f423e147c68f370c460fe41088b288bbf17fc1fb80a91a7234dc7968f1f1f423e142d086232c125f6c5c587b30f5a19f43978723107a57543aa822b0bbe309421d85f697134a148968f93005e16848b6931e945b60142e783890b6207543788a2d1a064d2c5c44d0387560e240ea840f17135fecbeb4a2d8576173c150841f074e52cc5168d032f2e2e2461293ab845e2bea681c709032e157c40b88410cfa444c32f8b8b046a2d6a516ca2d1a064eaac02c2bd0b620754c02822cb00f0becb6358058b96189c305860f262e4bcc1c197c9a4465f22bfdc0a92feb48dc94297f52ff5600e91b92852feb0f4c935422d8b620754bdd97cf2fa2174422c859b045a5fdc1fb97f4845b07541168e19846a08bc577422d87ee08b491196d3081e3862012c017004a0222c00c37700b15ffe7ac80a923b55f269a497c8affb08ac58657c9afae02a4be457fba46e4a14896859f2b714c5e0089316aff3341c12557f7961e08ac5f257f5a4465b4c207964d1c315cae37586f12e555b0637c86f70de20a7c0c596fb2d815fce17a8ba2afe30bd45ca56fb8df21bdc06196faafdf1bac37183150cae1b02bf6c309041157ce37586e30a6e57cabf5c1f900f15fa63878330afcf01ccb7a547fa8fe0e7a2c9c58d0b261872bf2c70b066127964f28b9f05f230a2bf1c3d523f15f862f9929ea79f0f5484a50e58be64f3a82ad0e520a95f7e31c8248afbb274c5d082f513cd5f6e384870b18495f6612f906aad8f1c2cb6357c78dd6080417396f4a143424485090b72f8e414abebcf1f1f1a3e847bd97c78b425f1a9b6c0532f3945b6025804922ad38667c99237250a49ac943802f0bc20f4c70c81b300ca1d748b6872304024db4907422d887e10d458d822d17e52e2e32f86611715498e2f98bf69f3f491c7cf838f24c55f5677f8fa0afa75a7c82696c9071e492c12f9192adeb17a40ff5223a4465bd47c95797af2e2792be8c5a92c7d5f3e2d5963eaf9b004ca2357cb8b720dfa516ca2d13d15f26896928524b249ac7c992370b420e3cbe3c3d32b715526ba8954893af0bbc17d82fd13ad27461778bd506022742be2c1af040d5f0e1588b70af431c2c3878c6eaf3f5e7cbd084cb098a2f72be0c6f90dd61bdc371966b0c3a17a410357bf89a6132458457bd984e131c60d4b898e160a84bc0879510825d3c33e865f17115b3eb6797bd1802108c5f957bd885a10e45f54d038542340ab6ec1932db9340e17d8d02945b26fc1168a2caf2f5e5c51457bb8df21bac37b86e32cd658fc2bf861caf2f08b44dd547997ba30245ac947917f54cc6998879b0a0a1e54b1b88412f2d5ece2968519193153260c882fb29925e02bd8cafb182e300404897b09a07526cbd98d02af730bec17789ae93a70bec17789d2945f28bc11697b896c72f9c60d8c0528f22d8abdcc2fb05fa2702517c2fb05fa28babcec6f90dd61bdc371979c9a07340ca4d8c2aaf6f179c1e157b5820a5482bd9c22d16895ec65f18c0128f22d7aaf8c36908021f443e687ef102657c4b4c57af80d2019c0c557ad8022004c04e57ab818e0b4c12256ff80a20e0a258c65f06d25bfc25857a981824c62bd3c23b29e15e962918a92af472afc2638ab4aca71b8c37894b32ca615a2bd0cbe709863042bcfcc1b17be134460456538b72594abced3af03a55c7e0c9971eabb3133caec579b84960a7a9c4d3890ca55e66bb288ceaf2f191c33d57958f120b22bc9d75112ed5afe28c8bf084ef041432680d104ee5afc09257918caa4a72bc7c193020a5c149b482c8af1b148c977578b854207a2a8dc1af035a06c4a8d57898de2592c98080f12caa53ac25f57878c4e17f2bc2cf2b03c24322b52c5b92d49109e21383690abe5414a33578386d218e488d826b24bd5c2e0d1856d0c1a183c37186f1296615a4b29d70b2ca55e060c882fb06615dfe0d681e8aefb210433d577b832e10bc2af577983c23cb2b7bc2b12ded5dde0c882ff108618b4bae57758b12163c30e57738a0602f4175544ba8964e62bb4c46925a54d4e37c86eb0dee1bc49ee9353035e06c4bb4577185360a6407681ceaed35da414f576f82de0cf2094c52b0251) (ReplayFast.packedGroup 6 0x5ec4b2595d7036a04945698a2c824b177c15892bb0de20a9cbcc97b101ca0cbcc04945b00f617fc384819717162bf4bfb808d24ae340c32f84c90abe205c409881510821dc49a78675042609b41338ffd03d6049408181052aba2e825c5c6f1054e0ac4bd8945b088a495c5c58d02a4af1bc49c580fd270253ac9b380cf0bd25c7caae98049717111411781970e120ac432f84c90abe205c42086750c9a2bd2595c0ab0b9e177c0538b8b165628b25c5c5cf25761bc45c58087010a066c92f82350456495c461964b01ca0cba92fd50f299d495e11a822b15aa2c74330843b2bb22cd25c5c1970b9e16c43788b8b2fee301c68194b316520e9c8ed4c078e12197c2649606971708d411589bd05f62d74b88933116952d762678b3496830274b7d4b2ba7e22b4c9b681e8865f0214a3e916481570cbc05580a715a703949f847f1819611d2255c5310d7d109e7af838f23910cbe05386f10156592cbb285b100f617fc21385cb0c4e182c30797890706575ca2d8b89036a53acbff832f09561fc41bd8be315de2f6c5ef93dd0a8a1c240cb8321011a197c959977b2b7a2e5440b8813102a0814abe88410ee21d549a782ed17d219d410982c7062a09b409289d88fe3183c3138ad31802592460b891506d21fc49ee863924bd2b4e31387090882555440b88410fe255a448793dd0c724a1a3f8c26b225912ae30797bb18362f9c602952f2f064f72197c19504560cbc15894f917162cf45958b112a5a0da43f895f10956495a213c0a72f9e5f44516872f1c32110422c8ad3084d2b5eb4e826b247a497c1c78f9895a74a1c13596d2935b0c5c10244278b625fd2055c6e301562e240d185fd0c4e164a055c6e30156068cbc3842690672bbc6038ac8884f029c2d885df0ba25f5c0d340ab814e16c403d85ff0de2602c2e586270c1e02ac41982b1054e5e645a98b572ae623445af8ac927ba023c38481972ef64b64213881710262d6c3f387cd01ce10045ac8367071e193425f845b08d2127c2838b5c9067183c37586e30bfe1bc4a7c88332f762e2c5b193dd2a5a065cabc89ad17ce301457f8c1115ae2b4c18a8bf70d8a146cba04ad39822065c03d92a513d2147c06885591026206495387cd0e824234569840095af30440cb807b185e1954381864f0a3a5deca83977d10320eb495383670e824e7c569c38f015926b611582a315ad02ae3078b41135a02ac30785ff0de24c7c07397691226300448a8c0d27ba023c32691e1295a19ea4d6c6eb0dc606541158ad32fa60bb417d86c10d8a26b40a597ef162a18e4838825922f52b4e0ca822b2e92603417e949b2ff62b4a5a0c60f0c161bac37185ff0de220ccbdd8b8b16c64f74a9681972af2477c5a08be7180a2bfcbcb97c9062a4d245fb86c523a60f5cba057c998224a944f480d120e15e5e60886552f2e30ba5a0cb412f91602e2ef97f52faf0ac415397b1af622d82055d6492ae602acbeb57978c9e4782ba4c0ab2e9255ccbeb9648ae9308ac58a4c0795e65d2457b4b2d96ca2c04603979718392b6656c8b2d16265d2459f49ad935a26ecc0589b2b01b2b645a38b13301719841559692b013279cc03c22f13616016616822f16011ed621587b4aff7198415596c6afef111421d8bf4af1316c42e5860b0c1e5e22bfac72f034e1742bd8c22f15915df63819514aed3065c38497d70abe2d6440b864d2ef95a4e0cb9692a63f5ec40cb87092fae2d4c5ab8ac9084e2d6a5a0c60f04562c542ff8b8b10664c7c58f88c916561c44a83949b27ba0ebc17e8b412ed22d32975c66117fa301ca7892eb2d7152b642386370faa52b425f57d78cc21c24b49911317b6211c40d977aad271c242209692afa75b1c998866115a55f261158b8b2a5a26fcb808ad6af77247411588c8af2f0244bad53ab8cc22b425b1d4f9263e08ac5b18c0508562f9a98fd4f915ae2c44595975b1679472e0b7856a9067246c11588c686f722cc11588fe845b08ac56a40a78b62075437180a7010e555c11685cf0b96189c305860f06c650fc1bd8b892f910dee37c837f2dfe066ca0081310fc108b637180a72aae02142d885df045a164c1bd8a2d239650621bdd2bb09920dec681459390661cba116c0a70b621b8c1169419287e053c2c993aa845b1b8c05395570bbe021404382a103aa28b41168709032e4c7c681865f0cfa211c40d855f2a9310ec222934b963a08ac5fa531f871216c4378931f2a1e55241d283a706ea4d2cb6797f4aa1f245c11788aea63f0e242d886f1046a08ac4618b1d2a9210ec1d283a706ea4d2cbfa51cba63e50fa2c9c44923950dee0cd86f129665384a00837b0b2651f29d5c0a703361b8caab92bb010a021c2d885d1045a1614a0c92d5029603e2116c6e3014e555c116531f8892053c8e5c61d0bd208121fcc38f24cd029e37183f9014e189cb5140a7857a029a850c4492d45029e2ef83f900f61b8c37880a7106642848e581a30bfa0e9ca598d03098a303a8e5c5df05421c2c11589bd05f65e043ca87970efe21043a682bb27722b542828661299204b4a878676a1430fe405388330bbe1b8c3788235045e068c2fe83a72966340c2628af49067177cbdd88331c333864bfb48338dc61bc42658d0303461766a5984090bf9029e2ef83f9054216c40ea86e30576068c2b485fd0f56341c98b80a7045e)) (q (ReplayFast.packedGroup 6 0x197cb6348338de216e4ba997ca8fa3169cadc461d8cc20a022ecc34b06920eaa2d8c1f3021e0c24174459383e60c2c10244af81821912256d48b26d20b3a24fc2ef17ad09de08a94608427084c17982ff13a9084e51882f117ad05760d186e30de21762053c59303461874109860b014e127cbe685930b9e5c2c0d1860f2f8a1b8ca2985ff1682172c59e84af04ee0a9c5a98b4f11a22b245ab8b5b08560da4265808d0cbe10043e887cf0fde4d3cb4c84ad02ba116cb2c86552be6270c5ac976b0a522d5213bc60d0c1e0dfc2ff85b1165a57ccbcf836310660c8404689dd159a2d6c5ce89e1181209dc5f74acd959a2d4c5aa8b5913860da41a9808120092b36bad8b9513b208ec0c797b493bb2e645ab89dd17f62fac13bc18f01020bd413b45b18dfe192c566854b0b622b442658b952d7a2d4a568c65f0a961bfc93d8847107a1fccabe8b952eae2d3a566cb9916ae5af45fe44af8346183c115819505622b64af997b92fca1e543f7877f108212bc5668ad115ca26e4597936d16312b3611594ad0cbe08ac9d5864d160e5d5c56744af964a2b34bd38ae0893f029c3788b292c92084c2c985cf2e16068c30786e328a617fc59e8ad9165a2cfc24f842508562f6224fc6e328a6084c30785932e16173cb248b3d03462b642ff8b2d167e192c306837f093e0a9c5a98b5b06d2132c32a9266893f1b8ca2982130c1e164cb8585cf2c922cf40d18ad92f3e1b8ca2982130c1e164cb8585cf2c922cf40d18ad90bfe2cb459f80a710662d74190808f0a96192c37f86eb0bfe12bc5ad89e10cc25cfc1808679108e20f43ea87e90eaa529434283ad182a046ca2785030a0a2fbc22d86af28f20f4c24f44af8642023c2a586ff0dd617fc32f952f24f62d4c4ec8847107a037c0c787f30faa1d5439684af294a1a14081845b075a140c5f04b3f8c961bfc37585ff15e62d5c5fe8bdb0642198415380df0a92132c97586790472211c41e87f30eaa12bc342845b167e2ffa56cc6e30bfe08ac0ca82b10e162b64abf864b05fa1e543c98841105e15a428286ab0da619da59ec2130b26173cb85860f0dc6514c2ff8b632f3e08ac59e536d810209da99fc315267d16c65ce85b116b5400e38496c4979f4f5c2af4b898a420daa5aec309041916c617b85b096530aec5ae4af985a2081a3b8c70909925a3c8fd45b18d0e1e322c9c2130dc6514c05385cf0c4e2e24b2342138426068c05385b1278e029c10686f704261dc4af981a303021be437197c501ca4db4009966d0b62038412294530bfa15a435e97c12d92102422480a1209a164c70c8361145f0e3c80647718dc6514c10981a32576029cbe29257145e2ca43b8885b0412068ca0c814d01f11dc637194530bbe17fc07380e51a0608b4b0385490dfe2be43b88bcf0f1a585c5d04a2f8dc6514c2ef92570c96029c51785b1062e195480145b18426029c96385b1040d274e7fc80a11ebd16c610980a72f8a07e49b685e903461b8c37c86f7041a0b5c0c589d30b614db60d186e328a64aec05392d526da07a407985fd008a0ea4be7407982f2060403c92d4ab9f179c20283be945f495c517830130114f1e42d8206a58f068c30ec2bb258d16c62d8861c93a710342fe42138dc6514c2ef80a70dd628b4384819704264f1c4e9819b062a1b0436282092a92191c282885b06d6039c07288171a0608b442082a723f5274e37194530bbe084c51689d33012535c08282f527ce573a4e9c22b046a274c57489bd020a4f9c59a53c78dc6514c516819724ae4f1ca6b82f70d0e48c4ae7d5cf181d216e37c86f70bd207fcbf3806f03151e3618e8661054e08ec42d87830f1a5076b34816305994f1e0cb822b046a0bf4574868724622cd2109c6e328a64aec05397c5165250741094b298dd61bdc378819b021e0c24a9d815105ce07e406b80d528fa4b54b56953c8427029c3788b2904262d76a2d872f840e0b4410642138de21b8ca2985df145a495c5ae81970dd608b4153821309921cbc68193c7271653849c093230c3a17a41754b298dc6514c2ef8a2d24ae2d740cb82a1042613243978d03278e2ca25aec22b046a0ac44de8b5d2ed9495e92b823530095ab602780992bae5dd41245649814e5076185820ca723065ca0e52318c92133c28e94fe90a74e44918885307de0fac91956078a665062af8c2f7172d50760408523283918b6316867aaa5f0da4265952f24f555ce31696b8968309140118b40a71b4e347f780a11ea955761d7901aaa5f5ab4a33552d8a4a0c04a458815105e4e6436987032dc130769b38de8837b01340de4b3f82365dca3b8c2fd0ee11ab62f986ac965b2fa460e84cb16592b665898ad909962cfa5a0c245003a2d02a87d5bd0409541e0358204a9f30bd417b89eaa95b132c2628b06967b2d8c5888b3d09862cdaa11c53328754eae115870b24f64eac33c539f85fa0bdc5d15331889e1592831d6bf17f1332e2128cca95f30a9c11a8707045e2be48318adaa63f192c37f8195056255fc316927aa5b3053ca0c525f84de42ba7fed5cf1ffa303a92bd80504562d2a7fec22b16692d961538b64971706642af4b2b8a3e5bda3b8c2f717410cbe41786a6845b5ec411a822c84271c24c04973330090496388942281572fdc1158b1e814f1b8ca2980a70b621bc405585cd0b9e177c59582a70562) (q (ReplayFast.packedGroup 6 0x1d6e2c3857f0ba9056e38d945302b50696a50824682b7184419f81a50ada1d6c9ed815a8eb715fc0fb94fc82b71c6caab93750622184419f81a50ada53143c795190a9a0c8c3ad85f90b6e14fc41f815b031520fe2db85f909da13cc25c86fb051e4f7c2c0866e8eb70694a629375297e0c4419f856d0f1e20fc3ad8a1d0b025cbcb39805b178932d608282cf29ca55b25e2d69f04be5b7cb7c4a1d8c220694a6294292a324dd4188871b2aae14fc308821f040207ac9768181297e06942b694c50f1e141441f875b05da153419185d50b1259ac2d984eb097a5cbc50e8bc5211e5834b4f864d2d1a097c02d96f8978b287c6468cd919d65d0c65b4a1d8c9e213c3258bc5196a335c50e951106d2020413a911920315cbeb97864f0c963152b7ccf451e820e3479f5511831e0414a8882cead6f5adc4b7864d13295ade327864b12d955a6b5b92eca17742ec84a83d1214950a605e87770785505e31f863b0df5280633286fb0c7e12fa427cc8d0c96322a41fc6110a9a1c6c1918e391bf11dde04992e08eb706942b687770e364c743ad883e82b7025c0ad475ba2863ea4107861f0656169c3ad483fa4a21eac41f80a120811dde3bb871b263a113c42791170f5620fc42ac0a11f9d213e38d8777263a113c107861f065616843ad883fadf20d7c7c0475b805e1d6a3bbc71b263a11340d287770ad11e3eae585b52dfe015c976475b83c21d6c11b4777a82e1c6c98e844f0a0a4dd419f8611041e187c18894bf2aae50a4a7e81eb017a409442a8777057a1e3a3bbd02526ea0cfc19587770a0a32ac0c782cf0f161d34bb58c8a8eef1414176884f0ae220b43bb823703aa20fa42ac611067e1c6c98e844f29fa02f4812937505da280442a89cca9fb38dc10f4a01a04a282242ac2a10c2238dc976821f0302025c05e95cb204a27b450586870dfe4e6442a88410cee55a432e84bd140150a62e5820703d602f4812883f8a0a0bb4a14878f0a0a0bb415094fd13da282c50484d10d0e19ec41f93988f1f298c3c78bbea9fb1414a7e8cab059e063c3c5874d2ed553f628282ed109e30fc54f84d100b63e8a427c6ff0d0e0b3c42786aaa85332344ff8bb719161a1c167884f2731505e9ba833f0c220694b31814f0402022410f803f0bf203e271cc6350c661bea71bc1e727bd2ee6381851d0c9e1a1ca7e8556976b38e471b818a8f1f5c0c3c787e984622e5a3c7c33f05425d145d3805b176e1934ba28ba70e322edc26881a30cf6211cb71878f2e8a2e9c5db84d12e8a2e9c1cf836703461fa4a6294b3176a505c5dc47e983461b842b485050bfa107c5db864d2e662e9c268867b108e1e3c3f49737298a2ed402d839f282e0d9c5dc80e70972116ca1484a2ae6f07542eb573383461b842fe844f2e0708cc5de56f1a3c647ac24291c281e319b407856e186ea4e54b6bc18108355afe38696bead970ef420e56c586ea54d2b5fc197088a157a236c46d0a055af61c4947524455ab6b568a47045629eab5cc5bd0df558a6b1485d6ace75cdcb46557baaf659ca8e8d38502a50fe692583f91f45109e21391d0ad5b08d4b4cc22f146d5a3ea1b82230c365f2a086c0d701aa0ca49f6818b021a51f2b46caad0c9e2b1ab42ca7d046a2b0a112c1ad044959d615d92c8ace72fa41778bb2ac93144422e9294ac5307a4af9c5b70ba155e62c485d0aaeb130c4b6554d8cbe132cb4c552f8b125bfaa94c38500a21da2a56c04306c152262f583bea8f30c44a4454678b8617243455127aec24c02078c0f12a024bdc5ce9126a8c3039414f544f8b8a172c345483983c23fea0b2c3af0c061c042f985150d0a189441c87bb0faa139c0b283fea5230d2c94849e5933a29fc17c8a5e93a327444f253c7805a59d25d5c5e917554eae38397daa6db1a3cb8153698c12519a99dc6652af14bae01896729ff71684b404c5f8d1e55325fdc66d2de12e762e096ca96e3179cb424b2d81d655d2186c30d2a5113762a384dc855b3fec5968c6b0982317a154cb9d05520ab45fb42a985520ad45bf42ad855a2d52594cbfb16e20ab415a8b528b7716ecb6b4ab195622ca25b8cb7105522f9a94bc4092ca94a462dc85989f3b4cec7ce83df07ce0f348034fefa5223fbc1ef83e71fd53fbe7f783ed237d4a468ef91c707c23fda863c7090ab542ce1e691bca06f491c81b83d524ed2cb67fd84cf16593fee6298c550992313a7e9c5e7077d3e767ce83cf07c248ca7ced0110792408a5ffc865211e124c23d90b2901b20343d04aa38a2e148c66d482580ea13dc08e442d954610b421c96288fb31f64412857097fb16ec0e64bfb94de2a341558a5097af1c34b46836a967b2cf453d4bab8b763fea5ceca9d14e20aac529442d953210b45484b9987ce0f3480f4b639912321c2168c7496bb423c89e8865211e2d6e23d913696af012402590c6969f4d141e483df1f1d2d062dd81ce967f44c41e9912088cb0edc2324b3d94d60bc44d34b2d898a316a21ac435086610fc4a64435929210d44c34b29951a2a242648a8695635e8c26584d315612c965468a85099e2a2258cc47b09223e72572cae52492494423e924295cb2b9423d8491252d2b9694e848525212b8602580491fa51fc632187f095b300e47824ad18b3e4d8a566c50d190928c663782ab16dd2786083810517552776aa1847093ab) (ReplayFast.packedGroup 6 0x5e6438c843d19a219246674933879a0f7c72e4447883e24cc223880b8dc61b84b704447883e111c40589330dc25d4462d84690e32174262dc5890b1a0df4bab493388d215244998c5b0e3233ec21e8c9498b7107cb518468926711a440584472d1a152c2a4841f18b633f432489330aca17f429881731982531c3b44933ad1a33f432484690a921c6438a8933192d531ea638c8e99fb11a420f854919065a8c38c97da98b711a4405968d0a92107c37185650a625f4cbdd860f2fb624ce324843d19f911a662d893308d20dd4bb0968d0c9a590a234c41f126611a41d5576188d224cc20f83ab18b624cc2a485452ee511a662d89331016111c2a48545083e5d84bdc9773069215242a28cd308d2259cbab57b9aec224cc1c4968d0a9615241d297e71a723adcbdc8e7eafcf15242a289332ec25a341d283890a965f9c3ee977d1a6a5d0c73e57e78a921514499976107121fe426a577386ea334abb0d68d088e202c62d94c71266107c1d28415082e1bc40c0939518b6183c2a48545300a33d2ab3c6e30829531e1b280431c525d8427494c7092a122475b54c79b4611f46cf4ccd9c525d82647cc8f0922123423e8e6909d2398a647ce67090a125c75b84e91d89316e2a585452d1a32c43268ccc9267152c2a28933188e316c6478391073a34b2647ce7f072634e262dc5b50a8a152c4998c47088e531c1c149339016111cb468545083e323c1a78c5b08d2559c4998c5329765d5c259837d0b320eec3b481872ee65f3e634843d18715dce2a1854510a231b43248c6aaeaf52ec20a841b077606045e28598ac7b5dcc7335567888e0d7cbab4c8f991e316aa63c01106c65d5a99ac179030258f42814c8f9016107c67f8c8f0de21bac20795670975323e073841f19fe0df41a5880b088e151425d86e90cca25143b483bb0b3224cc20f8cff088e12ec40583bb06961514bf397b0928b05ec20885029017152c2a385490a8a107c4a28c8f19da330c67f880b301933fe25c84b703021bc420d4cc78a8e15142a48ced0de24e2a647ccff0a92151c99a85470a92331c62c8437191d33fe4a2938b083e1b84b514cafa98e0cc24a2c549195e151c67f841f128a331c38c8cef26ca08d460a53358e3233bc21e8c8e998f15242a3854b214232e2657c41f19fe2514b46854b0a8e4cd41ba8caf198e107c67f96d78e2a5a8a99ac1a30bfa1b843718715097a5b5cbe7494599fe151c4a287193025251667f9811083e4d941a784470a8e150c2a485fd302605d4c0b98150c1e505c3b4841b086e323c4a284b306fa4cd437d58178a96151c6228be10c1e1da488c822b27fe2c2ac0ac54b0a8e10dc63c5813b02a604c6325815886e110c64d5811883e05cc2fe871930215f3e2a585472f9e32bac08c5473022110cc09c43d186d60462a38c65086e326ac06d80d18c5603e2a28547301933fe2a2854719b65a342a385450c9a33fac06c4371931602e0c084beb00b10f464857f58d1e140aa76c4fb09fa1baca7654638236518abf7c9332fcf10dc4a457bb8a961524bdd51cb8e2a472abedc43d19a95f4e64a8c970c92320abe7c54b0a8e331a8e5c53123964db2be4d72b08295f0634986970b315eee6568cbf0c923302bdcc04b2efa56841b657878b465e1a62dc5490a8a324421b8c5a886b10d449957b58be639babd8c5b30cca1662bd1c7130c555e66640864918fd331e663864919915e5e1f183e706ca01046bc4d538082354abc1cd932ef709d46df40038a96151c0015773891a39a2bb0cda5092a3b12714c48d0936368a2f2c3e51afd0d1601b936f0f7a0d5a032c54b0a8e01942f283449017152c2a385490a8a33b41ba8cc28fb30ec440597528faf1fc471444478b56111a2cdc5332cb9111eb46859b0fb2111c73783e7079a359472e97731b7d111e3ec859b2d1a5d5c2a585451cde5e0cbb087d70c46111abb9c06d2ef65dcc04457618afe4b7c3ed83b11cba5644bb08e62af07166c0528d64ae6f193c6e147d98b365a34bab8e6f1cd20f8c350854b0a8a188c3ec8446a86b178ca1a43b387c639ba001c7ad0f521efc3ce83b300060d5a9b7c54b0a8e5cda2cdd68d2eae16042cd879d2f2e4b7c0548d431a2a0f7c1d8803d2e9234bc69a84e9276a09d4688459b8b365e6401888372f0e4dbcbc157999a86345401e936eaf2f1e8c40780a91a8634f41ef84972ea55e2624884971d895d4e2a385452ea55e0e1ee9782af0f1214bc3578387c20f24bc1578786b24f64bbe57838afe3b4c6bf8e9b2b223aeabbec5470a9218bc22f577b8296053c6c982731c7d5dce01f976984ea364abb0c62f0a8e152422f975b88fa399ababd7571cce0e74695575787320e5c69c57498a8e1524242862f2e9220eaba9c6a10a5d5d269ec845eae87135402587f70f520db2ba0c5490a8a11fc26a97330fb61fda1d8c54b0a8e17841d8573780c60eca1aac03b090e0d549ec97338a8e1524059846090174b7c405570780960db26c5c03f1b155a360548d4686731c5c19c559f89da11d4238959d8cca52ca687c5a71a1d5446386836aa9fb0664b8354e5ab3e30e42178c30a55b19743788285036a088a88cc0772b39170602b85c09fcb068c2b34fcba55a074a41fc83f04ea097c8304cb79f96097c7f245c18b820e0a5e2c66909792876b648395209920fe825826121b5))))) (q (q (q (ReplayFast.packedGroup 6 0xf3e9429039079e49e2736c5870afe174a71ec58b0b06174a70dc58d0b0a174a703c5870afe1742112c1af044936f6a808b9d17f5358e19487190c221bea694c5ab0b6a0e942ea41ed9a3234a40ee80491d5a027c70d8e6d1ac6381c2f18e831b7a168401781b30eb24b6c3b181ed047606e26b1ce3d1ac63ab60508d289d2f16847188ffa9c7b36f41008e3d00f6027c12b8e1a9d0734641088e069cd70d4442f83e107ba40f26f0c5e30bf535ee4ff8c8d0a4a321a69fcde11a7e39ac74b8d7b1d053a5e2a88553074a104a6bdcd7b1a7e39acb058e970f563ab476a93350aa658cc6bd8d3f1cd61eac75686231da94cd66bd8d3f1cd61eac37b86e50c5534fe6bd85a71a7e4cd4a0e854f0aa64d5c74b83d31da950760f095b89af734fc0508d7aa66b0e242a88553071e104c7414d4b8872544267fc70329a533ce0d391eb23c6121424491c3282a41ca678c45102b6114a668c0410111333e2d3839b2b7133066a581b2970f0a9c11d86610d0e1bfc3258b87107a19da60ac1a301f12e1e3bd8785283924ce5ce809b0b811866088819f0a6605522b2c3290c321bea223cee31df2097c77044138b6a0dfa1d9c9710b5a159c0b78e030ac90df620f8b8707662e1c20f96d70826111c66085470a960df42a48cb92822259c29f4413982a0df42a5854718f224cc9ab8412998f020463c4cc1883e3f945c34c15883e2e1c1d9c3b312e31c544b8456589fe1b7c2b24b8786fa111c2a585490a8a32ec0738b87097618cc6fc4b879bf6111a209cb87082639ba5e5c30f29392f2603883c2970f0f9c1ef8d6492cf039c9fd49458222066c0a9440fa9ce1aaa1becccf06fa259c20f880b128a1514207964d2f9d103e1be840f088e1c4c32849678a9215144a2837d179633d43898ccf081e194c223494586fa1c541d9440f86fa103c38e8715128a111c31c86e10c8e1b5c2a381610da2152420f896719e630546788fe50a0a2f2462d82a10556516c5c34bc98a8e152417682ff05e6288495f8bc898b71aaca4097e4881f15144a28547083e0df437086e3088e18dc2a48ced29da103a4a2c4470c6e0df437186df0dc215242a2841f128a316c27f965f02f2330466384bb2dc2334c51185291d7211fc23d8da5282239a2663ccc106fa1b7c223863718b613fc0bc86e10a92151425d8c9099830df420f86df088e18dc62d84ff02de159a4a2c415128a1da262dc37d088e1adc32a496786fa111c31b84358dc24e2a207d80b08350df6223841f086a33441be86370c66103c4b393350975259e22386370a86331c660440f888e0df431b8cd10a86107c660840f19fd0df622385a9083e3344b719643086a0df42a1854512ce316ab21c34f069a0d2cbe44c5ba976316cbab97c10b320eec3b481872c861beab71c43506fa151c2a28cdaa9db0dd4c064cd1886a0df42a4854519a52f2e2a28549300925c6298856486fb107cb51837d07671954223437d8a8e15142a4837d19da111c2a1841f0d1e0ecca76853519222f2c66889710ed210540c389451c724e8c00a8d0706ca3e724b8c5490a8a151c6768c9119a214d451184470d1e25c44b9841f297618dc28180d1022a5b8cac694111f392f2e22385a90a8e15142a4837d19da111c1d994ed09e2324429a8a230d1e5c24b7194112a4a0b9c5e582f51c7e0f7c72957098a8e15142a4837d19da0ecca76853501a2288ab71c4471b4e0f9c1ef8d4d2d1b51a46c954ed8a8e15142a48ced0bcb1a3c36243b38a8e15142a48ced0d1e111c20f86bd29da32441d985ad28265e5c2f28ed2a9db5c2431b94eca72b1504ab04cfd82361a6c173497d9d76121c7374435883e5a8a1bec37d086a060422385470a8a25f467e8c630b5205649ca4cfd86fa603c4bec43502e65b8a1bec43502e6107c2fe837c88270f846bf437d886a104c1be968d083e590c20a84e9077619a40c38543088e38e42a2897d0b5233f24bec44712fa161432b497d869a111c20f897d2ead5b862238ec507ba0f947338d750b5a504ab46c413083e10d41be8cff2c871ba4259894486fb061c0c08543083e1becb21834b06fa0dd422385452fde16a4be05643897e13d420a54c790464c12209c43503021bc420984bc92fb16b41d9c3b312f9325e21e8abc92fb39a41ef8ed287670f741d94435888e10d464b86f112fa33ee31b938a92fb1bc4ba8844712fa16a4a5d4c97886a107c20d83750a8e107c978981292fb151c2a2841f2d4625f230bc5ad06bd10d620f84350ed2106c1ba8ccf06be325c30b4cc19c7218dca634c97886a107c6678c97088e0f7c67d4c97883e106c1be83750ed20eec1a684470a86151467e8cc10b32325ca63c633030612ea660c54519822524685c1a3298933f61a6863709d216642b2894899f7106c1ba835f0a86342c71c8656999f16a422346179cde3b2423d848b1d7613a47694435888e16a4223841f199e18dc37897510c26185c21a859899a3111c2d6893392663a6c1e48e6e999f1bc467f84bb081e4cd221ac6f1083e005c6678365086a50fc2fe802502e212f42078f9c886b183c378854529c210d2667c545083e333c0b885fd1291333e30786f1272a33064a684431245325ebe086fb0ed219941dd859888d30e941af444788d2107cb518469088e1c642a58c97196610f463a4c978a965a342348715088e) (ReplayFast.packedGroup 6 0x160c32b86c6b03309c4870463f8c7e11babdcd7b9153154f696894f2a22b066ca9e4fc39f864452c0bc23117f160561188becb027068438d981185724d0ac07c23117e560362958a04964b2c94c068abf09a22aa2c06c4d3099a2ab2c02c2f324615fbe26984cd18215fae88b91c904d2425ab90d72115355956b2a82710e415956b2a905704b64112b2ac25904e6439a3dcd4f32caa088a1cfc7b9073d5f9e9ba8458afb708c41148af0afa7505c23a57cf94de08ac51c57c98e325062bddc44109a60ac4a4d53f986124fe2babd75715795c46b88899eaf732684b888a9eaf330ae414b5797822e5faa4ccc99b135649ac4cc577394c249ac5475761a46e4a1c24e90a8a8ff134ca3f4a178a12148c28d8a1685b317b416c81fea9df2a4c54f94ef134136b6290851b155d20fe41f8dacaeaf08bc522573b94e208ac51d572d912208ac44457278b4e51cab90c61f046a3b1a834d0b920a6097c834570984d6098c90c56eb846230b2b72c6e126855b8e36f8644acbb052cb2e560ba9e65edcb054ec79d8e29c2b70c22b1379590e6d8963381964bda8e9c3d323a5582e05e821eab4f0ac453d55a383ee0812ac1d111226a121c8295513862e0832a88c63708e94e5e1879396a8e700f4a398358aa0f11143a35489814a103a971d2e32d0950d60cd810d01f54b8e1198231185547068e08aaaa5bb53cc05e51c18462303a8d1c233046a29ca5d2c301174946361178a48956b133c2608ab49caf1c5c72b50dfa38211f48e450b7a12e1234849506da0da42dc24890bea0db124c24e929ca0bf3ab48188485207540d6274853c9d9708a41188af4980310946004d738b1e35ca752c23304523a92763c23317e93b0e5f984cf17d93ad65f984c917dd3a961188afc86f3109455040eb86960de407584bb08d61662747c611014d392ea83820c9c4f4c24b3d416588460592707c44d25e137be0cb97269baf03947884db18cda5c826d6d035222d36860d094209b0f07ec34c82ea9ae707dc985478985ee08ec996878929e1003e23f800e89df17ac27783c4938f100c2e0482da2324ffc1e0474380e2101c1e045798b1216042e8437189de5222069c0d307da028479f434783a24e7402792e081a74f6c41683e70752565c833407d9ba2100c1b180110026569c1c1400f81660d1c019804b072a12a44e385790aee0dc43d98743001e01f406949c7816600cc2548463138e1f9260ec40307052ed61a3804b0952003c3f28462939316ac1b2482d905a0f9c26d90df04ea09bc8d29747230d271e3a1808101a520b61f383ef21c609d48d691a30752185a415c6370e7313a423a473784be09c413a905e8e431c8412e826f23191c86843825720d91abe15e95648bf70c0432586ae8257041417c812a84131464a8941b7983a4c020c3c233046a29fa058c3d107ae4922003c1871d863b1c6eb81b71c96001c6b982011c1e02c40f68d190f563a941f185a103ae084431196ea830f001c6b981b71c96053c10440079d8e375c01a80071a320c9419481d71ff61d643af92db0e7206a470795b325ba3a3a003cec70e6e3b0c3738323036e392c192811f062e1a7c05881ed1a321bbc35f85ad1bae16840c38d730402383c10881d7000e4b8ca098e8e830f375c2d0873706460c940db8e4b023e0c5c3908ec30d3e060c0c3817502fa0c9c1f781230bf6368441695030ec2389c7fd82511b622ed239bc323036e392c192811f062e1af4a888eca8e430c9419485e30bc2383cad98e8e89b716ac1d4835e84130c8c19281b71c960c5c35e8ecb1d8e167434f80b103da34641008e0f1bae178c0eb8211000e17d431187ab1d4906de10481b71b420964ad18e2688cb275ca7c89c8841306dc6d082731d9506de6eb8325064e540c12b8e2681633b1c19283272a223b2c0588dad1c4d02c66eb81b72b0202c4707803d2a223b2c2cf8183064a061c0ba817d0646095c1288e4b176a05246c383171b623b0c34f81b307d250d20dbcd73006e0fb40588e0f0b3e119408f82091a320c9419183170d3e37840db882288cb34646f78737036f4b6c0d4c21100c102c60588e4b04ae375a058c329064a56cc74783d32a223b2c2cf83411a3206a419382011ae600dc03184651b4202c441584db0d7a3b0c0918499136a271cb0181b70e4120aea888ecb06520c94ad9820108ca05d40be974702a5136e1928323062d119674795111d961bbc0be882b0a023b0cac18eb509b6120423255b98b1e11d2a88cdd7064a0c9c13a825f1b42540c71354ed8b1216042ea54cb86220cf2a54c55129510b2e188949c84ff08ec40b88130efe1e1416682cb02c607ac13f81b5043d057e1d78689021251bca65880502be1f4c1ff4bcb820a0b22169c19d17950936169824c887f134c386843f2e75539e68c81dd1a25534e28483af29970daca6584e6a83b1b4c1665403885e522a9c8c43b27210ce61888338a6b3163c9a446ad8e021ab299ac57d280549ae17b8b86a3c7026ca0b96e4a0e741cc820901307be40ba427c84f0c9e5cb2480c903120200aa1f2c3e507c64042839d07307c20fb49465073a4a20f9c91e4d5d9aba353a735c3df1cd540f60a6820ca06b20fc8cc825d212d3b561f083ed22613ab623d849120693a0e8e191e3090e41ca5ccd35907ce0f7c80643cf879e2e6493583db2051)) (q (ReplayFast.packedGroup 6 0xa9cb5d50218476557a3a9c31f297e063c3a980db01be48a481088f124d625e2914d81f12f540fe06f80db26ea0bb481088f1170e25e2810c34b069e12e280dc34d069e23a4a318930996f51e40af499386224dd24a7d14104ba46b2468c15f11a20c3c35782d31c79252e1e9926c91a3057c01380190112234249fc99311ee1d1c4c448eb996e40fa468d4d306920d34429893f10ee23444a78431297e0fc447589530e8e54644a548d186920d34429815b0e364c744a5841f297e23ac1f8874712a50fc6188820c863b1c5c183976f2749057e18e861102bd0c76a698907069a0d3c0af8903084a0fc448a831d11ce518c48883af11a2224c040955c91a3534c483815f07e2245418e88e712060d3c1a6946312220ebc2128027069200641a5808928aa16c40c0890b0dd212fc487845d245a49a41a9844f11fd224e1a4834b069a406c80a9007089e23fc1c6901e863b0fc448a94d3120e057c18e88931242240c212944111a221cc18a856a91a3113c47f8903004e0d2400c811f01020224b86890a91270c741f8891529a6241c481815f004e00641a686872f9221cc044818f010214b417c954720421d141d78785285a53d4488431d87e22454a6989071206057c1a4834b069a0d3c1fd8921063a063c439982d2e8a244448588ff075e1b3e1a9921f06d2380448743fb92061094013834900320d34a2085370a62113c43980891222242c47f8081075e0d4c803431d8a0a0c74a698907084a023c2a5834b069a0d3c34383fb10e6020408282f9196a551c0f587450e961e143ff872d0e8251bc06d80ad122250b410f85030dd212fc48780df11a206fcba2889300b623fa1fdc505063a1c64a698907084a023c2a5834b069e60b448883af28de042440288090ea61f4c06d83fd263a113c47f84b906d2243a1f8d4d3120e240c21285950b060d241a5834d069e065ca1c8505289a2444a3188e707e21b3c49087030d0e0dac40a882f284e0fec48e890b0ca2192435383d32451551e040812aa84f50e428294d3120e240c21281970d9e2484381836b10260d3c1a6944d1222518c473854b2afa2474969c34b30511b3e1a7834d289a2444a3188e728721414a69890712061094969868f10e6140c040810502de05e448e8709284e4bba1f8d44d122250e4282819729a6241c4818425011e009c00c834d069e57ec1f883f32a8e1b3c38183ff12421f3496988130112242c2ac847b2039551ea69890712061094a1c8505011e065cafd83f107e65134488802700320d341a7836b10261f341ff86d92a8e248496980891216407423d901eaa8f1414485954712390fc6a698907011e240c212819728721414afd944d12220d241a6834f010221cc62f92fd1242242c340870306d6205441783f107da02847ba43f1869a0d3c1f886a7090a49d2afdc7c70f961f3440c95fb07fd5136a698907120650e42828197084a023ca26981b06d65fb4409581b8e122472bf6d4d3120e0ebc3e687ff07fe51bc36a88e70aba55760f997ed10e55136a1c815f0652009c00c80890296051409c80f901fa06140c09568a873534c4838903004e00641a69439011248344888509075e247493b84c9303e243aa1cc349069a214a919d20d12212f5e269891c82cb0344327812882bf2464a6989070c0610c44818165122a11540cb870d2466057c49085f30a422f5a0afd4d3120e0d3c96994b71222239c284815ea467240c013834900320d34811c0891f390596481890712320d341a78165204660ac488868f0a6213ea811c903120e24641a4834d12421c042f99023305a50e448883af2465408e481802700320d341a78873011214b4040944d2046239c1d7981aa87324642f98701120e10c4047834d305a244434283af0a2a50e43e7882f24f2242c24886a6a883240c0138019069a51048e5887301122444040955c82cb063c439942b12420594488982d8a664832c15c027069200641a6834f277e242c29b8903011221cc1d78081203a407c23d9006b053197432f94b3121d534e30d94d2b04f239c342981ba8c62442a69c34b069a026c20e53318ad621ec9988947b036251ca699823304b0d241a7928eb04716542c18658b0430d2c1a6860f08394a3e9479247090a4a6ac0fc34b069e3802c0dc4cd09a2262aae0c349069e4a3c92384872169534e38986c50dd618ac38986c50dd61a441c480270b220d2c1a68451083a25fe04d95c0928f48344a3897f0a1e252a4a3d20d0a36141c4a3549f8c1e1052998c56b10f62204998851b10ed4cc644084cd0692491c1a988768ad721ec1a597c90ad655ac43e456ba66221d438c8027069200641a5834d034615ac2268877011221e41a98369200a48941ec921ea6631c64998520d822253d243dd20d10f54a7e1a4834d10a62502906d20d0222259408788ef02f6040cc0d8969253e242c38881990d12527c4aa842f29a62502a4fc34b069a107430d860f117208bc4b5529fa93e48340bd981b12d204444b2834b069a4a7c20b89552ab2250294fc96b241a05ecc0d834b069a1154117929eb0374dd4c0d890ab03b08d44b5581b846a5f244b552ab81364aaa9fbd2bf27ed4a7e95588b8a41b16542c1981b0cb225bca7a8965241a0bf4485819d1282527428a896b0be65adc94f520d8b2a160cc0d865929ea5adc906581b8b2a) (q (ReplayFast.packedGroup 6 0x14744a0436f92a60cdc40b88410c9619d219bc65d0cbe5d444a142c5858a036c2b5822f11910b1606d870d0ab2176420f82c5108e206cb9c8b8b29f60084282850928a60d341a786df0e2e13ec4c242c581b61c342ec841f058a197436c865f2ea2258c28d94fb103220d431285f312f60cdc1508339046a008219bc64d0cf50b1606d870d0bb2107c33e82a1058a5ce45c5970529f600840c6851b26861c5c4b742c58692036c38686750c8e19f42aa834f10260b1428d9825211e0cdc1b7853b0a7205340a5831300420cb4252d7e31ffd0dbe1a4834f094a2b9219bc349069a0d3c917848524e50b1640c88351026036c386867d054219d41628337094a036c1a583490bb2107c1c486250c0618047d092652492012c01885a306de13869848358894b0a8406d870d0a8a0d241a6834f07a6188473287550d024e0428143378692036c386867d05420b1440c8835102615141a7833707a6399491f86210eaa13844b2433781b61c342ec841f0c4a181406d856b11710b1606d802700320d347c680a1046a407c01093970111036e2ac85cf0bb20cdc4c4844912ba023c4c784a5118a057c0ca80db05564b1c46e40db82be1c2c18d844912ba152c2c8867d2d8e20f4176877b01b625dc96388dd01be53c43968239058a040c42e88f681b70d2c1a78de92ea212e446e80db03024ab22c8c65d0cbe5e4a252c20f28ee4aea19bc98f083e0d2c1a6834f0aaa065c22a94d325620084053841d094a05cc0c0833709720a8460389768ad708d40af45599c7a17642ac88a50ad6604c15880208ad72294153888a8ab3107c1a5834f1c7a113c44f88a5032e1c246f78c07102e226c4208de92226222a252c30f06220c0c49f8882837b16bc0de44a186920d3c847924b07f742e4243929284ff1ba436040918b2a00a415d81bf29b60a5c0f9824a8043057c95d80290042009c00c8901012224842b5827f07f61644483982110d2112c0bd8173030223fc25284a1121512961a6834f2fe912860488921122a2f5c282874b032e156440b87e706a612941a5834f122214ec39b81510d9e033c37484a1097e117448747378a76024418a89208d9f02449e48920894b14141a6834f0c8e1ac435e84a50a06033caf5459187f624543a5819704fe14142b5815f1162164448894a70f9a204cc0d836a8b23057c0138591069a0d3ca31944687f709fc04889210ea60fec483427f84fe15ae01380190112242c1a680911242317c4888315023e01ec2b5814b02be22c4046834d0122248462f8911023e0c542b58537122a065c3a586cf120e60840c09165123a0a8496995d88d9f143ca5383af0f9e1f34afd880110260fcc1b5855908f61b2c271456b8a1e0244490871302be22c42b593310d8a245447f86910e9621bc473844b2962241a048c87901221cdc327890a81231b3c48a809110e61414285923290f31b3c48a874b883e1114217891910d2241a39bc6cf122a1c0c04888730e6e057c458890b0e9648344888197045e0dac48c8813102a1f3441786ab05da251c47f8903294e21bc22589068e971b3c48a87030e6e1a7c1a6834f032e0dac40a882f0d561d2c29c486f869a21a4aac890690d30d2c1a6949e8e97518c17b88e68d9f0244439982d1222067c481890b0e961d4c48383af0ada1b3a3a5c903123217cc485869f0b2a160c1a4834f0cb22b9239bc34d069e1a1cc134091812224540c98703120614b408f869f004e0d2400c834d069e022421d885306d614f440a9463269e551c47340919206047c013834900320d3439b89192046057c4588753120e0244481852d023e009c1a4801906960d341a7841f089e022447f818f0102224c1d7891128c6239c485954706a61d2c802900d0e820e54056475386960d34307844d08291cde0af92b68d9f240c483834906960d341a786cf11fd09fe1a4834d10a6240a0afc15f11a21d4c437886910f214141a6834f0e6e545ca5f830f272e0c4caab82a10dbe1b8c97e827f0d5e22a213fc27f24d61abc447427f931e262c47c8bd126e20bdc13f487d860a4fda39bc1d51c791c8639b872090f321a471e82bd10d2220ca6988790862141443e8339110d21f619f8881069e06849a183370dc2221417682a72e6a13249c5887c90d309f446682d328ca21a2466c2d30042162c0ea81d125da056ca698879110210bc0ad888102e65274176967f054206042828885119a5cd4a3c8886919b0d2c1a784c9097221f2437c75302be234428288ed10de23349cb48d9851e0742466d4bf2a2e0b4c46c88cd0572237246cc2b911b123369b88815105e0ae447188cd11c21a1c17b939890df1654014886f297e092c47848ed8e2e0c4c43781a130211d4e0af88d1196e52fca698753011e258447688ef24d6257a3a9d4bf0a0a1d4c477c18f0a0a1654014824b11de23c447088e3119a1bfc325868705f2103c04088d491e3068415c80e52dca0a6a477c029069a0d3c0818107020a23cc466850305720394a844753a9a623bca5f834d069e1d4c0818107020a23cc47d85030d0223e418086ff0cc24e64153864b2e7d23be1a5834f0a92152c70089568ea752fc0c794d30ea6207c47780db01be23c4914903f05f22e1c4c5940312bd23c61a5834f097223c2477c31f0e5a05b43a287810f16408447d830126f223ba810d021132a) (ReplayFast.packedGroup 6 0x57e331815e8b2b08ecbc745838a3e5daa2abc1a105721c5c183833a894b00c4adb43fd8e12155a1a7c69106164f221a6d27f204a48d41ed901286931a1c0cc9804865f47cc90591fd07a2486a162c65f104213920afc45d2e39024618285ae80530bf4158879a804f0be49f4401980320242010c32f10290066c0f815f003213141a680270042224a00cc15f058a00a400c896d01b20d221a6c88502bd0d2e38b94ca858b009c0af8893110a0b141a4802192d25464ba2981d00410d2644280270b2a160c1a4834f098a2ffc4c593bf0ca10b164428027241a16542c1834f0cae0b14262898b13064efc4ca96b72c910b1608f887b02924a7a013c027303e21bc162888512d10b16013981f10de1304262898a804f0d2cba2887506961d4cc0f886f004e00641628089305a21a41a68925125a1964494434d869a607c441886e869b607c43784c306961c643a9887500f6009c00c8089029e0514c16943f293a21a44aa841f00420ebc0478369032a1d2c1fe839b0e790d2e0138875003202241a5981f10de21d42ca858306920d3c0a5942b0ca2223c5ff892c86972254252981f10de21d42ca8583004e0d2400c834b069a0d3c044814b285619445ff896b12de17cc41a83af10e6255244ad81f10de21d40138019011260b44c184c512c9224e4478939098a24b2447c4cb2ae919661a6834f08ba0ebc3a58493213d129643a85950b060d241a784a5029650ac32c8940894b129443a486f911e21bc4b9488f90ea0d241a7888f094a052cc118bff12c5223e43a8027003250ac044488ba1be124423d91e4910f066c9dd8150910b1304264896c91030e6c7b1487986d24da243bc20d040e0c0c0ff487590ea22141a4834b069e21e443b874b07b62204805487986960d3c43c883507aa40cc2549018910b250426289509107130c4a04881895240123a5c34906960d341a7874a90ef0fb41e9887690f30d241a5834f248612a491346598cb22ffa43bc34b069a0d3c80a84a9203921d6c0f815f90de25cc4b1815f125e13444bc415fae8a057c4bb4873a1421124ab3486f92c6133c4bc486da8c614f2434c965098624c241ac34b069a0d3c93a84a924a9057e117823502be22ea40ccead201611f4809475588fe124c8fb474ba45a12a490f4737875e4e1a396c1e12b8d181634287050d5518063398fec82ff05fc37d45d9a0be40322d7c10f05c5162e40e83d325b6531a2b5c5490a8e119a2adc5a72bf113ee138826f217102c6aa080b1245e0f6c806437ba60645f2162c02700324c32058c3d30ad502461a4834d058a48bc048858b249217842c185d10c3e0dec0ea80b11ef6444426fc02f0b4238c40d944a5804e0064044437b86920b147bd837b03c244421bdc89701630d2c1a4837b058a0d3491797d507b640340588f9f004e0064044814f029647e4848826f2d3d12862d78cc086f70d241628f7b069a48bc0488027003202a40509237201a022425094d311660dec11782d3126d12864948451075e60b449842c5812213ec162815f004222cc302822f112a519449b42c589f6024449284fb0122129443a82c505e2137c47442c5858a009c1a48019069a128226fc4fb01221294162832b004e006404494ab06f51296252832b09f602441a68c5f285624c449a8711033214242ad88130ffe137c47494b706f5137ea37892929a60dea252c2c50e5a075427d80911276137c2ec901b12620bcc90685050949176627d80911276137c162872d03aa145417e84a586920d341a79101240e484c90b85a7094a052ca3984872101137e16284fb0122009c1a48019069a21d417f84a1a40e022425242c589f6024449284fb0122176443a8349069a0b1426f90370942448c1ea8fc889bf0f441f5901e8943169c27d80910bb221d439681d528e605342ca858309be1282162c149029e24b416295c08bb3009c00c834d023e1cdc2ec80890c011cde08f872d03aa13ec2ca80290b06009c00c834f011202847e490310b4e51cc243905f2b7e3eda396c4fb012208c444a46cfa20207847b54605846208a40af88b28c033e341ea8ef28bb3024427d89248ad70fb480f45598b3e164227dc55906960d24b4f84fb0ad6036c2ec838f1e5a06f43b187591a1d17662b5834b22ae0d3492983492d3e169c27d80910b06162c2e8861f2faa17841e98e311a1d15ae04885831c6e15aa2c8c5e107a617da2b5c34906965a7c2d384fb069a16441c781e124a64734134826b04a2098c84d92672336480cb0782d1058215ac8b4459186920d2cb4f85a709f60d347c68f5903be09a4135825104c63c2c7d196f91ed6583c16882c11e6e15ae9b581b28ab30d2c1a4859504fa00a4124969f0ab25be42c1825f0cae3e8a2acc34b071e165413e80290492466c2c1825f0cae499a27dc031007a3c7a1b7c2bb04910cde2cf96aa81b7432c0eb97788123024406d82310452057c45b40db8122009c1a48019069a08c4119822902be008446282d3011221b4aa08081201a0f4c80f40918ab2036c048833702be0084117947711810cde11a80da858b0d341a783d1090249ca048c0db0ab2173c2ec841f0e1a0b144a8833706de13ec40b88410cfa0a842b5832b2e9e485404888d48ad70ce401044fb8e1a2e2cb82802103260c4c43b436f81b60b144a8870d0bb2107c4a9836f29f6)))) (q (q (ReplayFast.packedGroup 6 0x25ca048c2250b9e0894a32808b012208ac48d40918122233c330822528ca210c01288d31a16239404548d3ad26022c11588fc919f0894012946511be233c16582ed0b9e234c68597bb11ad210e11281b1035a0a84a328297120a210c15888ce920b09f4153884291eb3efc7fc825f1fb1236e13a905c9087237c151891a844b23d40458843045e089446d48f58596022c421822f131a0c44181899124d623d221fc2a7087d00964828025121a00944898025123e24f421b9745124d247e212842b2e8a248a489c913127a10bc4a44913884a10ec4ac490d92b610944a64905804a10f4218893c91cb08ac4894025804a25bc165808b12ea08ac48289130a961824184831511ca247c3438703121a233c935891a921b022c19081b1035a36c4486891b0992197c9d68dee92eb0c3c165496f92de00924b9c08b041e08a4b96496f92de5f1438c92d9059525be165830f108525b647d80f892d70154b2849698a42352a4b2c11b2909258e1e285eb0d892586883826121b1257e04c802a92bb065c918495785d6062c10a940c858f1a1c1634955810e021447c4953973a10642e0458d87be1f422c2c58d0b0a17524a8cfa124920e6494249478d1e1b02422c70b111a0aac330884492874d24a314941836e17045fd4767862a055a0dec767037924fe016805c927716e4b5c4939856255ccabf4019803250d249bc01929ed24d600c8d7292630064be0492f80325ec2496c019296924a600c944e821b00640864925803251aa490c01928cd247600c94ce80f3006403c4919803252e248bc0192975245600c935292230064b2c490f8032538a0e1c0190385242e00c947c921300649c9490780324a82481c01927b923fe00c930a8d930064364468b80321a2a074c01901d123ee00c92d491f3006496b402b803200aa2ccc0190b3123de224880b21410b963ca87910efe1e141724777817a20b47e9877691e71a842b848ef842e081a355c64f0a3a1aaa0bfc17d02fd222617f88888b07064c2c1486f891a21ba39bc5150e6d23b6185949091d30bb4b2a48e7883e39aa1a2c3d50689238e01e8d0e91c3593ca72415d8346057246ec06b2f8d09062cb82409137044c44d48d58e222e2a468d5d329cd0936063824c919b1c6c98e48cb85723682234c5ab08d111b62a68d62822b0454236407d874601f2464c37d1b35231e1be8e60918b0df469848c386fa3aaa460c37d1c4522fe1be8e0c917b0df46e748bb86fa35ba45cc37d1d5d22de1be8e88916b0df475148b386fa3aca458c37d1cf522be1be8ea6915b0064107808b27d922ae0c993e48963132c25848a986a22d3a0aec15d2ca5229e1588d3691431bfcb77489f8a424f0a120c667048122762948aa291330bbca7c489181326002446c70b2e9d21c69ff96da9087022c115884290cf465c0698fda908708bc48b45ff8a624efa2d7c7152925024615d809089bb1c64b51440186fa3912189c56d0a790b1e0828164844b06c40d69798812306c40d682968117022c04882250626227c22a408b8122227404585af085e22a2045c1af09ba100444e8843012206c40d681af2aee087437186eb02f605cc175808b111a224419e95570622219c3a388a68117024420095770de2546c371808b28a6233a045c0912aee06b40d7937308022274450891703621bac10e817b05d62394386884311325dfc11d9187228e4584150831f011617fc0cb8545123610fc3c68b87058e247ca9083152e2a21c4a8a851f12112286b769576913355dc3718225120a514c44c4401913a210c0488235035e22a444f88a10802137617682048803023c0cb81ad035e55dc10e86f10bfe1bac0bd81812a36236cbc5871106361e6ca7e87970a0a1f5420083ff06ce0eb425e850112ea260433180df09b922a611281ad035e4dcc4ad489d86260244421889d113e261cabb86e3046a514c489489f835a06bc9b94843812206b40d79373108521ae26797129087075470d45e5820a4e422d7c31301220894222843112b1139628984e4844b026c30d822486270244abb80250dc65064be281af2b7502460488025804a5f12048c3130b5e22fc04885052f9116be0488505062616bc45a85210a12232c45e87130bc916be048831510d6232a048c5af115a0b2c176831511961a1c04888af0e0a06544218793105e227c35548a5a43a440c12f918a91131464302486b8a4222d2421c091115e0bf40d881ad10860a841518297115516be0d881af061216ba189c8c3012208d445742cb835e0812048c1b1035a0244bcc88aa81230c4c04888ad0362231c165823b24d60a9c8ba831111950b2e46381a1012222b415e926b119621ac16588c290d7187c70d4313812222b417a82f711960c4c43542e5a83a0a0a048c1b1035e024418193e305c60b940b786df0676232c44f886b0602165c2c281ad057a194c4449151220e07647b8489f8c96231a44dc23d05d5225e30d97b6912b01b498d4865a7c22a9a1fdd08f10ca2ffc1fd487ba44621d643d8875072e0e347c1489388822f62447d31b2801221617e8a0a91075a9c044487b90ea3dcc1c88f7690eb0e541ce839b244121ce2f18031104d21be248847d248121a6246848b08f2491241ac5130a56147c68048219d4a5ab23a9c50309fa1a3c2a0474ba346470239ecec704625c8232cc5a306b1) (q (ReplayFast.packedGroup 6 0x44f2722c49d2075390e2178bea9c83065c4ae86d32bb538f69358c6a9c7306040b980fe9c631a642cc4e2f8342256a715c90b01f9389608680f89c471aec37d4e1fa79e429270dcfb11f720f4c7d94e0d893a126c9234e0389261254247924e9be724ec1c14ded8cd6199c2cc45eb8bd61bea6f3d06d2491376e9918e009bab1bec175894d0cdd35be6b78dd51ec60e2c7b04dd587260e648f84dcf96a60a9c5f34dcb92521b1225ac05509693716037809c9b8302f47ce4dbb817a02c26dbc2cb0e2624843604db58dbe0b9a46cc5bf11b11d4e3a9853a9b5f05ec0b981549b57051409c818a9b43079c9e84d9b9a46413a449cbe30876224a6c4c19b0fc136068dc827520dd35ce05f8cb68487090c2cc4ceb99d648426b7d2011ece0e3c8fa4d6d883a11526b3c26d220d24b6496818a9ac702fc015440f820e1a142074d618b5a380a6a5c68b0d7d352647d91649a7f0a9c5af4d3784d209b489e4d318dc21bc43154d278bc236da691c26904da44ca68dd31111e5345e1158bde9a1f23e425c4b6b85562daa684d12d250e097c8d04ceb84ea41f266bc275243132de4a68248995f4ca42d985d489f313e40bf4a83885e2a0a64fc9310a010b8617081fe97ff08a41188af697af0c8c38d895897a31bec35f8325062d2e2e834827504ba46aa5c3cb8704d209448334b87a0e209748bd4b4f822e044c0154aa1885611045504acd873207842c644b5896a534255acf6b071e480a553c64f099e147494d4aa3864e03940c541198046046497c850294071c240cb805b28fd258607380188e431c844b0904883fb07f408b948294030b449b349ff891613524eec71528e1265625984eb09da1bec4b592968ea3152c18f84cb01be1d44a2e42b5ad9a0ad4b6a49918b4e5bf24c7c053009e062a4c6c5a3280d262e4ad813103152626151879a92af01cc0c5465182360ba417380bd29d6518a31ac65112ae18cc31a86270c521bea4abd5790ca102d605a895692d702d44b5493b816a24ea0d2c0b50349261e05a97d2930b02d488a4019816a00622b2c0b50ac9260e05a89dc930302d4500497b816a4822086c0b5021925e605a956892ef02d4bd74975816a505a4b9c0b51c7125be05a8fca92b702d4b364959816a59aa4a6c0b52941247e05a9542923702d4a51421b816a086a428c0b510a1244e05a93ae8d9302d4364490d816a4caa482c0b525cd23f605a92e4817702d405d46fb816a1bea0c5c0b503151cc64ad8aac8e5b0414343840e8def06441788caf27d51bce0cd947a8dcb02d44b583828ce3188c26f4553a6224c1a263c4c719ad15461d585b50ba5153e2c085d28a9b162432b4543805e0764b1040b5929a02d20c4d61d12250616017954b0e6206220bbc3ed0fa102d605a8177030a348c12cc6391bf1061605a81770b520614a928db4830b078412c80b50b5257b40bb81852a4a135c7124259816a16a40bb95251c55061605a85a902ee54946fc8e1f25f6083205ac185016a37b472c826f1b563b3c6a4825909ae565c73b44d788f6118e1cd9726879711ecb934259816a07846f640b5816a393c05a83cb1a7e349c12c8e412c0a136c6b080a31c8d096605a8d2707364bac3d387351b7600bc2a88553031237cc9f7872d1c850626017804903b2017205bc1e72ba102d6138818503123704af688fd1a2e4bac3d187fb0f4e1cd43ce87db0f520e6c0188485121a342431783cb0a86584c4ac804b09ae118c1b684d50ce202d405b808f085e065c9d0836a831309c413995971b110616af68dd51d8209c47244177830a05dc482825b04b2095c6f680ff0b524ec46c48dd51bb6195c2c78d17031236bc0f393d10c3e379c37b86e50a9e154c31584db1b820efc23d80312bbe372a0c4cd170a9a4ec46ea85a903121bca2a6c54d0aa2247c15683951b891bce11c86f3030a06d414f82ed0dca05dc48d41898b9e0af40c4847b282a37020c4c1b503121bdc1118ffc920b24144a6c94d2be924360da8049121a01724a6c3cb2c0234fa482c94d1c5e393c6dd8e551a4e168401781e1036624143af81e70e6637cc024805d07120e5448f8e42920b15342a8890510ca256e55a8abe92b337542549612929b0a84afb493d8b6a0e1a493c4a912265684ac44923841a081c0fd831689bf078426f491f8aa2154c209491b867a0afa489c4a9264124364868d1703ae346a486c1dd03c236ba482c54d0aa2219455646ed8996334a0ccc1990992197c49c44e7899233aa1e5c5050dda1b9427386c50795139e2738315079523f67278ddb04e23b3a285cbf10a162fe21e5c3cb0a9a153c3e38c99194a144464347c78f8e14742838c9e8f8f32342858c848a1b14342928c9e89cf0f2c2a784e707b30f6428f8acc87b3280c28389fe87971f1c1ec83cb0f5623f474e83d11ce123f61f483d71cbd0f2e1e583e307ae3a2a1e5ce9d07963ac21ecc8fd1b020f6474e48fd87de0f5c6b647c78a9e154c9ab95fd0f8e39c41f78d668f8f0fa41f58d8089cf15342a784e7143228142878a2489cf15342a79611113a321a1f9c107075e0fcc3e387cd0ffe0ffc36a84e691cb186c2a9832923c5237e2e588d7920618aa469d05504ea5f62467c52129f9210e1158231148916165ce9500844b16a4b174091a646518a012c0910b0a0894012844b0c1e18ac04882250e36) (ReplayFast.packedGroup 6 0x325e222842f18f9159621d8c9684371594b54821aa48b07cc18b485b882e1054a9a81730302216a921c72f04954156a179054a4833ac43344e71864e39c291ad53d2a6948ce9d183faa42307dc908522d98f610c46505229a23233f4ad9522388361bc43758645122d153e2c4854ea40f12049494a1fa40e2a124e7c9cf143e0bcc4ef518da4464632519c22f1465489e1198229169512b64d48abf158e12b45365223846608a45a4518da31a2b0a90dc9170835485e4848222a42b2a6c2228a98963b08a41198b1ca427547c487521183921662395c81d0e56563a8efc17102a1475e1ca95c6a3a70394bcd42c785ee0b1a355c7030d5504360cd810c9c1b12547064ea783063a9a501c441140537862d08de08a1b148c2864937aaee24da49ac57f126932d62968cb4838700940e148ff804a23fa866c641219947460c9938283fb024c0fe50b7807a552a349c431283d04563498114a12313a42bf83c50046160423a4913836a244a0b2c30102c925e619489788b17167c2c545fb8dfe17ea83ac0c92b3d2ee617b8bb8996b0be465a4f638336474248cc1b11231390e7218bf294b3282c52c8a1897335f6cb9d43e184de09c483a43c99732492481c83e12509090e12183df23a5090e8ec83c923bd044e08982429c07122c7b1449b8936380c85b449ba48e492c24d9090a30f475c8c345f1804a17c20ccc19915293ad675a8bf69ec712447b1520da49248dc1f19246a4133b2c904520ba62e081a904d20914e5348e691956ea41308ac51f5207960e089c5ee5203845208c4577520184622f62871c27104b6438a57bcaf7180e2bfa8fbcf9503c244ba7c1cf830ba947ce8f982b1055e2a728f9ca7105662fda8f2c2070e5e07fa8eecf5503c243c28ebd1d707ba0f8c8e34c5b8dfe316a492d7651249373e6e782a32f8528268ee91e316fe2fdcb808a08a3c70ac41538b54a3bb328c1588bf28beb1dac2fa51bb872a46ea8ebd1df237e0fa48ee51c192ea12ea8dcca591456149c50c51a3861607fa8d0ca99293629c28c5d0e903c23d32174c3d323ad090e165824305d1461e8f691c507be47728bec0c7031545d65fb864b17f135de6bb83e907d635f26bbced107da35da671c4c9190d1bb63768ce2822f008c08b9618a2d30bf454f4a4f94fa293c52f926b14fd45867a783ed1eb9455e07394b30dea4152534cc3d174e30fc9358b6694b314a42968ce493f329645608abf24d629a24e2c9c513f1451e122933b048d1bde38586f6a27f5914840910104ba46224a3c6c7128e14ea636c6ff0c9619da5b6cb6d18d92e96b7a801b2f390b9ebf78be7099e2f72121c1fb04860b9a44cc8991749448e2c785ed203a1bea88ec8f9097517c648185f0938b272c4fd926b13893e3e5048cab0e8e2efa776cf8f1dda0f4c77b4f8f87da0f547c7511598e627e43a38bb094171554a9f8a0a898f133426984c693cb275c4f25113923e261a505cd7b0a3a147c50540218e0600841b5510992521bea334c6690df518b632584d30c5a00a286fd6fb0489430686b8f1503ba430286cc7130d89154e1e9855297fb18445fe50d783ae07840ef8f26a19b0b5412350cbaa020afa1e0c075078142962e485989e5f0f347ba4b2d965a3cbc0eb8f20a13f0b544bd509b9eb20784879508f92e637e2838c691279141be34786faa0d31bac3624eaf8dd23aba489cd19122524362c3858f0cde2432730d3551cc116162c28db0a0cf11cc1fd4d5d9aba560250bc3d91932321c2898a0487b3285c1ec505da0ba268428d89a2a0bb147cbd2505593022f142cc503f8cca393a81bd7b914e140c6192818a944f00fc4ad45078a0e289a1c3c05501ce0e1a7b9cf731239409647c80e920393ab647d802b017603ea1c8cead07220e5c884502387863e725dac47d17693f167e283db257940864a38540a03f36c42e09500a03b16cc3374d9b978a074a625cbb11622319ca588c4a9a47366c691826b215d406e1cd83952c69405e5c5883f07365b2280ac1a12cfd400e6f6945a9fff06042fc82229fa738e49764fcbad922e2c1cd839d107e1eac84e4fb99bda0a7a779c1a106464cbc9c08ef29f671c249eb95549f6351149764fa189661bea2f8c5f10b313e7e77981e8965b07840ee90cc81d759bc0758b2c9f1b25649a04f83a7be556a7b9c03f01f92b462d185a715a2450a718c2eb0d2a38c2329c5a912e6194a7b1ce0321793cde036841c9e5b413441f838f2d913bce2db896e938727a415389c2945f3bcc51790169d9f0f4493c4ec7842e07a2760d63326013ace2da8bc49c9f0c9437d890d1c9d3ac637a818309793abe2f8892e92a325447578f7f072e3e5a757c39b073a48ea755c6e91d553ab6888838b22393aae2f88dec9d4f030c65b4ea58d3644fa751cb3715c62ce49358ace9d3b4c04a1b4e8b92ea4e8a71ecbe9175b192c5f34b6d975a38f45b64e8992d60e1273dc023013921964b986570afa19ba398c8650e6139deae182489c471ad47114e719bda1bea735c6e905aa0a6a72cc329043e4b840278e589ccb013c0e84261a1f2435c1309046951f2ac45378a8f2e222a22730c13b10a5397e55180e5042a0a7a72cc91303a1395614786fa87e7145c1f94e4f8d2a1662334d4a90cd2166269fcd3f184d392633082a72005391e8cb825d21292e2e8348b8b2e96))) (q (ReplayFast.packedGroup 6 0x246c96b51b5817e25ea6e6c37f0702161c6e64dcb804a372a8d9c9292625435e8dd8f5921ae470a8b4cbd904562c0a1c5c38b1e0d43ce203818a9f6f0b748da4f7d87da3df279bc0671e6d0c661f683189e173c2c24e8fa29c8b39147db500d9ef6028480650d7871e4732550d1611dc90c6601b831887bb48341ee83df25312a0e5508a8286af1dac1ab4ff7a2d229c27fad0d71fea0fac1f691ec9feb3fdc1f48ff485d346cc87983e905d146ce8e391ed07a2476281fc0252b6640fc9e051b194be0bdc53f437986f259e28c3c031007a3c52879d1c507ae46f286dc9770111435e8e391c507de3faa50fd2032f9d15ee2bd8a1f2e8a4f6a50fca1f0af60cfc741d3811c72068c55182a4943f15ec86b844f089a3a0c2be81a7143e38e40d192ed1bae03fa50fc33f2cfa4e04ac281a306fe4ac450f4e838af6435c22794ed0eb61134313833f0e3200942ea93df0b6a436c7418e3925da287e0ed91bb151a2a1c2628a1e9d073d648e191cd071e3a0a86dc5b50b663accb8784b7248205c42758568a1af13742bd50b391165bc2780ceb30b3224bc8e04bfb9ebe09d47804a4f92ea11ba2bdc57b0b6e375c07f819b202a561471c80fd0c3e4d84a2181d10c22502ca2a8a4f0b0216a42d585c92c1a4c04a2d94370dc21ba45fd8a6f1f0e5a7c99592752166080418b8a2f0d3e3fec3ae87230ae2028486b50b38d82279455a4bfb8af616dc07e8dd701fe066c9b081d12886184471c94552b0a293c2c0960d2602172480a8bfb164a361e118979e949f502c0fb861128aa07d480a8025149e400c120894d007e1c4ca894cafa8aa544a5fdc57b0b6e43cc0d385d48427084c7a680a923652ac63089212949f0094908940a93a3436c12a91169017202c13582551e25202e7a582511e4915ee80a880b0b5615ec1529329195e0ea4698457b901615ec07e90f32959202e2bd80fd03b638e49769015101642cc1529329052e199c05f92a52485202e80a90f323863d640d385d52f9e0e3c973457b83b60094405857b0b5634a44e883a90c4e18a43ad91571561274669894b30e61202e0ed9015054a2fec398457b83b615ec5924739a2ee43ac12f91c88af703f40ed8e3925da4054ac29381004a15ec490880b0c4e0e9c39887131b123804a548dfb01821afc39c92a51fda2e62405c71301fa461c94892f12cf115ee2e481db1c724054ac29381004a15ec20f86270c520e9c3988d8917f6455c70093231b0e293c4f289f9062e47e4a7e91b107d246da2bdc0fd03b6461c948857b0c1e59e22bdc0fd230e076c948862b0e6203f48c3880b2cf1084e2bd89d1099e084a93cc1fb0b3147e653189a1153e1d1c54c51bba4f246ec7a74ab5956a47e2879c3892ffe112c1d48e83a38647a493a90f31c065c9c7419754a64329f4721c22b149130066008e429d070f4c1f491d523ce4d5c6c584e91d054c0e0ef81e51e3917d62cf85f506b1461e9908fef0296461a95bd501256d32be9ef8cae94df4c0c53782b115194cae55882b3055e5ef49815321848622547f74d1b8b42346c0d95311aa52104a986cabf056229e2859d2c9054932fe21790b3099e130465f52919eaa46fc66790f0a16754dc21784c919590de6af383789beb37d40d942438486471c85991be9c07470c3e890f28427084c70151e194de08d454551b58bda1a7214ec5c1053933ee073866920aa1bc467d9290a2f747848bd50e9a1d246d2985c043123912d625a841ca42b068448e4a8395062a225e2c0e72a022f140e84e9781023a5a2b2c565242935b61d38d6ca61316d47445303855e0acc5f352fba67a076a93ad09b24ea079484d50d787da3dea860c41b0132510a0edd0c121ae076a97cc9590b314b9e2da91cca5cb16ac9e8429d97f60dfcb2b85bd05394b66540843b151149de1e99276a5af52542cc43478b6e0d1a96ac6fb127619ba969cded05314af6bb8939ca5772e741d552b79e2212f28f0d1e104be43c2958c98f288516fe97b92d1096e12e42df8f10a4f30e6c1c68f50a4eb077c78f50e9ae124404133913c9b03360487451b5a1e646d413891ea922f45f41254835922e1052283c8350a3a141a92fd5f117f1493617782fd1781380e93c8ba305f230ba4fdc9fb17d20c044ec4bc784ba460a4e7ce03093515ee5e389cf0af6304a4fdc2fd05f627ea807d275070933ae5cf82f71851239e138925e90bf33ac87f43e590be239c1f24ccb887a332a5e3c9cf05fe0bc45e34c01887630021f2c3e5249a0f9c80752ad83ee37b28cbcfdb04be404a7f3c25f232d3f368208fe71f99227644e8a188847108c6584489a26a414c244913ca54344841ed9130a53f48f494bc25f23214656927825f23294a4e12f8866a4ff49fc1388257233149fe88b825b21b523a688b911108fa443a390c8e90e4122164428bf90602276a442c2fb1109348eb448d22a4f3084c4f45275a6f624ea8efc17923bd49ce0a3813b031549a60a293169d571bc4755517d818645f2528ca512ee62a32723c7150ca9387e0698e469c37386c70f83db07da422a933c207248a0832932c5f319c949562c783bea4a759c42c78738a22713e4889522d8e5e0c5a818d7df0c723b5606380c32062091a691d10d1daa3f1a5c3cd230c722e1a837c71720dd17ae18195b28bcf179c2f54c97992e48b2238c4e908e1) (q (ReplayFast.packedGroup 6 0x142461145078a1a141aa38c19b12d951be0508fb4a8830354364542d842a371249ec93d07554e6e0a591d8a42f08f4a205123a6c2516cbce4cdf8a12148466f4d01aa620f82286c50d1a01427e01292169f671b7c7d9506f864641ba72bc3071cad24d601289349ac706c46b14dd5864a37525dac62f17692196370886481d7160407540b5864a02d2757c6f11d5d39862f49122826f04dc730440f8a32103a328c69b0ca1262e01f898a8c6b16a431a496380da258a316c2b10c590e461c8969c9f671bac84f4e2f864638ba6bdc4d31f65141eaf285071af5477e2e38598a31f463c2c093a6a1f30f8452e9180a10f0ddca164925a97e4632065c0cb0c8624925adc49116b5031e1248247018e4e6a823c2bb284136068ef93fa924b22b4484c90925c1071ea8f81c70de22492364c1b51a321b226b3d0f90fa247221f0c3e1210e36046b390489b03099c132905687c336041f090f904e6411aa35c4c11719519e4348a58a8c30e9c20e54478c924b8a90ed3d103b533660e280ed1121303626782b1181923e688e88f919b145f6beb85dea10f09a4131826b210d335e8be824489f7335c27d974d20a53406bd98d00a0c702240348067120927ae83189da93c7511c4f189eaa207420c88182752439515e26784c51921335e8408cd7220142f65fc823519513be605480a51dbf3b8476f82751df1253e4a790bc90db21b418b544f846a601a04cc419173a0262a26c43d084a32f2a23c5170a5a308aa20d0b10055278e28a89e2a56b593495a543f830e5bac5625439a88a4b82a1ac23513b5463eaf48111231d4eb60e093aca85f0704487489d8b82106444e4415882a0afa739ce3b0b1239ca8f0d4f323c150b64af841aa84f41dc13a91fea53f4a7c886541f864a09129d7c1f5275d47868f0889699b31b8466c541d926e590c9bc54179ce20afaa06c3350e3d466eb7c9193a3260e3c8cd5407992e566a913d227149608bc5624c97a7fe325aa01d68f012e026c1c048ff91fe515c9d753f781423c2264bcc970b8215f4b6c53ed804a25b29f5c32310414fa67c0825f1e7d4f9649794b293bf08d44ef53e382e615a2680cca50a2e34029f0c091048d4f760ee81d71e391dd611f877490b756cc42d53d793ae42729e7c4831ff93e6e7d184851f354f0e0f69727015d4eee9d88006a7673ad411a96d11941016602c802aa5bb4b74ad953b1945a177c2678ffc933326644d453af915a08729d6c217121d4e661199398a5732b1c55f852513514ad695c843d25694e864cb8081147528ce5198a5aa73326f411489a6a7271c2433c5387846608a45a145138a1e27b46198513186d143e2878c510a2e27c2287c50f0a5227ca9c1c08712d94df604089a89cf74d844ad8e7b01b14dee2ef8d03098a3ff25eac97517a94de69af8222a6ef511410e536ba16a09d494d51e1817a4dda665cccb23c14aae9ff911925554a3e018803b1df5338e6458ce3190548fe042808700552d0604280870336242c4b6489da86e4bdcacd43d987b248fc44e499b85de266a4efcb9b05ea277a20acded2661026620b841501322d028c7d3a72bd2162464f4ccb846608c45f24c97a7fe170447f952f0439275e64b843b19951dd63ba80e8895f087c47f821d0de21bac45680bf095d22669c586f5251d0a7e1cd8395231d0a26144828b053e05fc0c5446588ca275c44c495f812a257a9aac9db05ea2e5a4e5c2ef13954ae6b2692b918754d4e5ec82fb13d94cee5ec823518754cc6a3082bea6574ecc89c4cf789a2130c67b50f3ac7243ca66cccd90975492e0a080f8a26b44d4242913ca40f04541224141828204d40c548a59b62229497b4ebd84de09c484b4cebaf5a062a5ead3b509d63e844374917892211ec75e4641a1f6460c12f91fe85bf540c52e86412a750a7e0c582df122d03a6074829e8c7f1a3c31f440d848a0694123917d081a5dd24d5c01d1ce521be4ba93a690d321a42958529153d21a64d585271341120e437886917aa125c2414bd590d2481c9254bd385de2f4a50bcceb05fa0bbc5ea489d87b2227450b5295a5ee0afa947c0e7097646263709188981b13246044a19981a286417f8ce490df4a3c437924f08f64a5291fca170a1e14a451244fd822213f26bdca2b0a22289252cca591af548666448bed846a2fb28c4c6e90de219a2452c8a50fe11bb637682ac914b578c9b34825a1c62292064c0c910493c4e792825b1e2545063f8966526cd438e871914104ae46b276aced52312096cc0c5189a356095c89e4ed5a432462412f910099b31ba437886f50cd1239e76a82488ddb131c3764483890648fa273ccd909ce339242fc8e710bd4b9e390932307f5239e473913304e6413a96bc0e50031459648591648bef49cc2a0435786ae17da6a4d37d1efe0fbc77448879a92221a958c353173149e693c82b105462e12948caa31b9d2d965b28c2ea4f32d641538c10a48302044ce520d886e110454c52039416603465251ed83461c642b451d99a0e4a925e7c709179d46de48d9279236d471e01d80311e05306e34586c0971b2e341518c1a9a7f25ac0c586e5012a00aa037c96b031601bc0154b8f9a7e0a8c1588b8ea38b2d9c5ec82ab187947063898dca80b323ec02c4ba783d215ea37bc9ed0dee2e9a6a4c087010a35228ded1e317ed255e0378956a36f) (ReplayFast.packedGroup 6 0x1a2c8348e711a4941a6389831505964194a668c1a9a4b1c4c1658c1b211e0a946928ba6a0cb16dc5d35061a7be2e9a6fac5a11be93dd685d8f7521260f5c8455039a0ca0f4c830480d901a0d6a40cc0352b2a5a0225ac1810969176640c85d89daf4544861825f2289398625e84b90dc21ba428089869c774e8c24142898512239a4d5c5810afa26ac71d4c239cc2124c6114e61a21e11fc8254d7da6465584a854d6ba9e61e3a470c6f725e223826acc1e711b135067c38ee9072a0e6c90f83db2009159e2b385690e32114a67bd2f31ec50e861a984d107410a1614281b529e5219632a86b310c9322e645870d2e35322e55e8707157d312e1d395ca8eaf00dc3ab9498983b081c72581f9062d180630092a2970b48ec91583d72471252e1f4894a96d71b8c83446018c025cc49244ae1a6b64a124f5c627211d20ae07e81a3261518061f583e92071179e2da83a7183914de314862717a9144e31485d68827183cbd14319923e20aa0c1c6492ec65c4a0bec6fb0516069207dc5cf055a1c64a3281a30ad214dcba3818301f61bd40be83250dde5604ad28645029a0304af4831708e24db207dc1830b1e173c1568719034615a429b80fb2e8e079c26e93db28ca5e7c3138d0b082625d44a683190bce27741df8eed055a342ca3284dd0e32068c2b485e7069e277415085052f3e107c0ea8601121a30cc28989e181a227b2486cad11f863ba4376c0a115c256ba300c2a100f608046839373254a45a41fd8c4b13e21c2c4f094c88bcf0c5c29f9463017a3a9218cc2ad27b61c640d185692e8e342c209814d027651141fd89791e5a27aa0c1c5cf055a1c640d185690a6e03ecba382bb27b6342ca3280250b9617142cc866f121a060c07c95811cc221442f38317029e01e20c1c5db0c3e4e9c0a6831710a207b46ac89170306194410380bd1afa577c6b5418383da0c640508d4081f7173c1568719034600942e585c50c02166407f81790302060c0728f9f1cc2502a062d3a3274e031407d46018b9e0ab426e87190c4e1804ac289748c031bb42e782ad09ba4f6c38c862728ca342c2e595850b1e5e7c0128973129a400c3008b6b1116373c261c4c317192dae6458b85040e02f41518fec8c035e7c5b58207017a180461984cb19052dae262888b09a22daa376c5cf0a6e03f415681a30e3215a40a786519a0e4c6229bc5cf055a068c38c80250b96171429b85990ca20834102806b2832560407d80e51cc119462e580250b8a14dc2cc85cf055a1c6415d820d040a01ac73094192b0114de2e782ad09ba189c0d187190b9617142c78537057608341028ed700d6506407c93851ffe509a29bc0250b9e0ab438c85c509ba172c29b858f034615a43138d0b0ca208340a583e08ca3306c29f8651126239c468045378b9e0ab426e87190c4e25cc2e782ad0346060c07c87190ad2195429b84c7898e4a9410644c79a0e0832156c6ed055a131c67b4c3b987610c461852b1a562287aa58c9b50456276a68bcd1716114ac6958920893d708ac58349e393c627aaa0cd31b261e5062093c18f0102049aa55c98f11b12eae1478baa9cab53cc30d8e54a9531b84b715493861e0832a13c2cb1cc246dcade522f87ae48ba7dbd42721f53d264a68fb70df53b8e77180d31e91408625985bd0c7619ba29dd0210a7551ae165896c91fb04cc47e53dd9216511289acb8f24f2133ca354b5b8dc61bac36048e996b644d447446f7a7ba5e12210ccb308423382289cbd9187a144c37b540d8a7e3f928d0c54d26814616060958ca3071a4438a86c0950f2a1c2628a8c96b72d6c4745075aad641d4700493b92760e1280dcfc303c23ba24e5d49305f6272a7bcc47d1ef13c6e2bc8df880f303cc03c4eedad3e406c78d4b3f967e4432774ceed1dd117b68f991a085c31aeca06417f8a760f92039c07302fe17b41704f3da3063cf41c79184a9472f745b482ab18a94d8e41f909d07be234e46991af2286097485f4ad195a24d8aa50c1ad00ae00aa432c8650df54ef62d6932492df06d468c9421277a25ba2a6c57d0a9901e60228078a93f24bc25f40c78c72031aa4ad40325552eae5d586faa9275fc44ec5099871e4262789cf1304ae09c47a5541fab1621ea5e3cbc721f547f61f4855a97230a8c1588b90a29f3e6478e825f1e85347e0f680070736347a78dd6f92d3e4fa478d825f071a0fe2864d0d104224322767c3e91d9d18060588601069940067f6834d04d63f0a278cb7d24d62ef21e0c4f107813f167e290009f1344148fe8f6f030a453a7a0cf491e46097c7d44f1b9e363d0412f8f88a35346a494d825f227149fe54e84cb1529497e535822f146949360fd8204a18b393c8da50a3a8aa0c5a7bfd2bb266133f6993828b19f93cbe926925e9e533cbc7bf4f19a18a3c640eb8f289eeb0fa41e990a29dd33dfc7ba83db1dd1376ea808dda906b06fca794641a4fe1902286c3751069142e28585210a1947267e3902f04ea3ed265bd41f196d45de99391189ccb502c732821e9f4f2fcc1158b1a9e8f472412f91769e433c847d3825f1e8d3d167d18f4504be3c7aa48d03b1fc6097c7e453038a8a15242a58cbaa3bb4c0c8ee548584522bfa44dc89b1561520e07293faa8ff5114a05547d9f320284817547bae461502a39c91303a5414667e8464984711ec828450d8a16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108421c84229c2717348ef4c3f987e50ac9a945bd897612e42de83829b5700bc01c8f088e1f36ac3878705195136ae5fa870117f136a65fa8ca705562df2587c20d2346081a566cb0f04522a2a48fcf0f20ae384c85c90bf1b56425c6d48acd03c242bc0bb87d12e4e3eec1e983fb139e429c23ad59109d2163c3a184752cc2247a709d0b91b56425c1cd8f0e9b574f6c1d490af01523c3a0f1c1e32b5d366e12880609a774c8c9f09463240d34ceb9592fd083a1ba4c054d1f836a346498b804f00a636aa681cb2104562fe2110d40b044217140e94917ab36366a346c6150d191b0e98b94428b233aaca2d4211813e00fc83140afab564d2a04fc007013e16440f68d330dce05d42b480af230a245a057c21106520c8c7fe409f800e01ec2c880af1a32075c361809f03da34cc8c289171a3e5c9a412ca2d1a0613242ef46c38d86052469986ef0df21b9c37a832317a11b0e69986c30b222092479c491000d209603d809f10491b0e2c881ed06460ca410888f300f602bc3738d330dde1b0c69d4e0b8916001a69dca2d24ae1474290855a91e70754108832927d5164610881750dce1eac2fe8329000e0c8c9d8421191a234cc37c86e700f618ac3d581ed015e2b446d987590eba4b6c3918d3b11e6187c68c82110b223b44987806b2c3e384a108cd191d323a4c987805f00d6382c10896769a772254ada8149040923ce03d80af03da36cc3ae87231a662b4404f861f11e63b6c12f8e2c91e716441f488f3260a3a7cada8e169a6734ccac28327259634640da86f506464cc2699cd330dea001c6fd8f1b271603ea699d41100f607541c48d1903da02bc9e185a7000e122c23d85431a66461469d4c8da866525ca1d4083806e020a239cddb08e52d060128b4096ef32346428bb716ee1e2464142198432081a861c025010a4e0a85dc19b004a4f2c9c18d80a1274fec071819b004a2d049fc4c3f987e0bf45ec508ba1164b2418482dea117066c838c0d703f241a6012891c85bf043c16f82e2a0cb500ca9a50619f7e07847724fe99ebe097c79d4289929a0a227dbc3fb18a911be23793b528013d2ea1586550c9e4a6a788c6e1051632da75ed4bd109937a619180071d6220842b68730858b1a242a382c4939b4d5417d82ef1399349e98d80fc998330cc21d8c52931b0a4c0f444b7a31212da499c4dd055916ee2d0854288cf12744c643f78712185a1c9d0610bad01867a5800d01524692006c3932292439c0eb91af001a1d644718ffb23321eac7f4400d8b76467c1fb90e7235e16841c9914903ae4b6c3b187db2baa467403e9593080646648b1803d0bc601840f78fe9001200349ab83a7198213646e68577094e119c8d384e9235a46ac24591fc8b7746bc6f48fe90b760f4c3d591988b7737a47f483932292439c0eb87ab23321f4475e8f4a87ef439c8d785a1072645240eb85bb1fd2034c7fd875d0e460fdc693919e87ef439c8d783932292075c2dd8fe91ff61d643d4821122c6564c05e919d07ee58244998f4a8aa716842a988e28b773d2c1c991490f5646648d780491e2246741c785ba9e23439c1c991490f564664471875d0e4608448b191af0b42564c8cf822f0b210e4e1c98fe91bd302847a54933872a46aa2c6c0570bcd0e4e7a583930b1a24cc8ce45bba1ce07842dd49338096439c0f091af0b771684ad7458d8726439c0f085bb074e0e948d291990b1a46ba2ddc0571bd216dc1c285bb03ce3c421c9cde907120e4c8ce8fb703ce16ee5ce89330b7608049704fb78726467402b85b707120e146f48f11a6020804a034de99bd21c821c9c38f072646643d591a49bd346bc6f49597233137a67a591ab21ce07846f48cce9d7b0e6c8d54de981a60fa41e98fe9235a362c8cf4daf89d24462611c2bf1bd24d9c6d84b6b8dc21c6c998496f931e4cf20acc65702b218dc88e468d8d1a51b246ed27725310c366119582819b0c540668dae82730214043946a81ef51843b440cdaa8a16a418a82cb1d7a03dc2e3813916d60214043819b11f6195ca6686370c720c34066802b11ba079c36481c112dd237604282cb010e23ec06689372a1d033606a80cc827353340a59581062a081475e8139010a021c07b85c70b520b2c2cc8d250c72237410c88fb1b5503de07b8f1a9d7b03dc8d083151b5f551404386c702960b2c042947084ff1b8413f4d258d6e1ac44b992f8828b021c1b240f7862a0b2c0a28921279203dc4bfd469041903de18a82cb028a24849e485c90b9e53341698713062a0b2c07b8d25282d0516a15814508a225fc74797a292ff53b46fc8145062a50ac228854daa724f220a2c315041a15343078713062a56040a2908f27911b1687783d321ed05162a686c52b02051409c80850c1e0c5416586910d1a13bc4bf818b083a255498449638882321a3b3cebd1f6d1b163078713267e0c5416586c70d8a1d9c2d4868b12c616d46d7841c8a9b1c4c18a90651e22372c2a65065862a1b1c0a5820c9e23052caa2454d8b5215342ea4d2581ee0b4c18a86f916d60afc0729545029651146d540f781ee0c545ad860b0c22081472581ff04b20c3207bc713062a0b2c07b97a3041a372c494814b2b0227ac9e440f78e260c540cd8d250b5241c49e486e90dde3c44a2d80e5236a03da788c57d174e3c4407f4d258e260b4c18a82cb20ca) (ReplayFast.packedGroup 6 0x146c66f480186560032092c71502491ffe3788f10896b1bc425a4775842e2e9204ac0952d95013e027942c83a31bbc7d941cb83a216240d6857d1212072a2cbc1d524390b2e165877486af167c1ab406f835e01ba0d8ceb120a903ae2cb80ea819706c406547cf8022421a3a4c1d527311d1658c8f9a8dbb16d498845178596306a28ac1af2421143e21e8425189112ae7df87d11fd50c9e307908e824b1a3c255400d801a0c7c09297fc863f0c7c006822b136650ac3a48b12863f386450f8e8f0e3218ac2269169001a009418f822b064e02045828b0b1626145c1d784e315ba523ca28944889c7172c192830b069e372c9268d24863f1d24006ce190a2a00345f18719063e45a45f48e0f17b650ac4ec81a313ba2f745f0850f01a2139a006c515271e386450f8e8f004a155438491690dba2fa4271800d13b20204b8f80cf25511b7638980cd13b2172c2e2852301021b749c892ef05da272c0679385236d1b760818105172a0c2c8db45159c32287c747841f2f462fa418f889289c71d246e7831f17c6065c9c78b532d862f7218fc749271e1bfc70c91690e8a2f8428a86850a8e1c6457783212d46342c20f8bdb0c12529c1d787cf0fa6200418f86dd09c62d4c32f845b25ee345a3a4c2fd024a5ff48b48749045606541938b071616149c30288590f3255fc158938e8e93192c9c747459c321c64b03938f0dfe1a7c71e8e19143e3a3c8b4871913f627642968081031e068c32a8bdd058e03445ca812d123e0c94993811b0e9219744208e0f1cf631b4bd69290864f08ac588822b22d21c2c1588327162650ac33789b315ba020408294c90a522c1a193ce19032a08ac8b487190c96581c4d9852d064d19be18585ae84cb0bfc38582652dcd0c9e17f870b056255fc132cc5b0f2a1b4cb9e41c58d0a316a092ca1f1c323a3c9c782b11c3208ac3378b132f46033420f89b3024a2c0a006c69f175a0994176800d038a55ea132c2650d0e2e5418481c5001909965f182e7032e53fc2908bd8838b4afc11e823f004a07142ae9216801b1a7c9c78e19143e3a3c012874517c638f40cb800d0ffe0bb4abd810f1236237c20f87711a2e19b42e585c51c9d00363a28be3032e1a7c71e938f1c32287c747802517ba1954173851d10d62054417800d17c20994a7f86d3266509960cd82a105da55ec13295e320e2247a006c3270d3e1a1435582ed2af60994127862b021e247c00685cb0b8a53546f690c48fff2f8c9c78e4117b91d169c797fd0cdf08ac15882fd1c822c1a0e2ca1f038a1b84aeb455d810e490a18fc31f0dfe198436e44e7811e041c1d781270e8a1f343ff83ff0daa1572189c2291d450b6e4fc84c914ae2adc9358a66849b039c4bb888e80e751e412684db06260c8c80a98130e36093431380731ae603cc329948d03422f5caab82db074e4d8433794c52b950b6e19181a1291a01cc80a80f317ae0c4c16d98130e3609343138d730ca619bcba294c509cd19be52c85411e42028447544f381823802189c2db06464054c09824d00e603cca32948d03420c4c337857d11c213cc5ebc03f0292436a470c0f306461c6c313865303422384b7f8c4b11fa004471748e1889a102c0c585f70906408488944f3849a01cc16d831306464054c09871b0c4e35cc079865328ca52340d084e7089a13cc437846f018252cc37488e111fa0534203943a91c31d6c9b080d9267a004ca79887689cf189c38d81a1064633c42289519029a139c73d86fb2f5a407483a818a89e712e4279466f8eb60c8c38d86270ca600942ea8f0117ae21bc241814d09cd13ce15685d901423d12273c3230a8214fc0ad94c509e633ac73d43138646604c38d86270ca6107ca32948d034200941d3856d0b8617242cc83131c02030498c955726c2150499e8303040e17bc42991f91e32036c2458b2c862719bc43786fb09061a5c0a6831285b70c8c80a98130e36093431380731ae603cc3299465291a0684012858f0b0225d4a768f010ada0b6c2418397829a150216dc3230ca6555c9b0854114b24cf45968731235101ce191871b049a189ca469813034201cc0d290cd2f560b444ac94011ba901ce1268627072e0e9ca32875b29da604c9688d6b0b6a1c6ca4681a106465004984958b25aa19bc03982db0d3a0444905439786461c6c12686270ca63cb4191871b049a189c32981a1072e500407c83fb01c23a2a1cbc3230e360934313865328ca5234c09901503420e5c2b696c9280203e45c584e70bf23ffc39881dd03c208a4867864b166d0e5e62b8c5516d20c0c9358ba8849b195412685c90e36604c315948d03420e5c470830321be540ca2248e18e3618ac01289112aae108c84e80a92d91108e0219408872f1c6c3158025049a17241cb89110e3618ac305860d25e24c74a4681a106460eac1c380f901824c64211817b0266256c009887688474bc498e896b0316371410343978e364bc4698948d3026068419197ab26464e2c1d5896b12790936c0994650e3618ac5fe860d25e252340d0832329da1754a0785ab084621ecbe586e502ba09341cb8a83253e453c1cd8d08872f1bdc78c839701b5108ea32871b0c56604c5fe92f1291a385cbe5815d11c2108a70bd81328ca5234211981328ca1c6c3158bfd1a624c7426e80db296608a458897bf1619108e1818a508843)) (q (ReplayFast.packedGroup 6 0xd1e883911f222e0e3c61f421b815e18443ad942902120094107821f27be16a410d84d909e2213c1a3872b1f22078489443479e72078486a421b815e1844a8f8007015e502c0b9818102b61c64308821f27be08141038bd70b5616a40bd875b0f1e53b416282c1021203f40578d59043652cc34e863f0a210b160038109015e056c38c8611004a1fa40f99455043e325c162817b02e606041a381c907fa1ba434a8e4f0b5216ac103820517ae0c2468394b308ee14461fd9814868f02bc0ad87e9015e18440f98347043d042605786110212298c0f9821f068e001c057861128aa06040b9817b03e6325c10f8a810e3200940e483fd0dd2393c2d485ab040e08145eb82d51e590ff60e4846d052602d2162c21f0d363a9499382931cb1042654080af02b629c4308802502122a5c162875b09e22a7c17983fc89e31c64092868f0b5239c21fec0af02b629c40ca8a81056e2a7c8f997e50f2a21044508a92858b02bc0ad82b714a60b04538819515261344bfd82f3139a033454f41099522023c057815b14e2065454082b709b204241628a530ea22a540d194ed0f1e11bc70042c5800e02bc5488a8102b61c6430882b7004a1d6ca76878f07fa37b484793db05890ff6057815b0e32184415b85a90b560b143368a9506d2001c54a84d91526293c22e864d24c10b1600384d905821beca59869d24fe2a54a15865f0c7e2a4c4e689a10fda033c1fd42b7953a08cc1188ca700e62fda057c0af00e602bc1628b1d15360ff465482b7194214440fd8a06856f0cfc9ba8ca7056e0c0c2784511994e14943818301031e192c3578303177a1a1c08294890e8d0ff6a3c80ae858b02bc11782c528f22c82162c22f046628ec05782c503f626d2162c2c515be0c8618186ae858b541c58d833f163e0adc9358aca83f70c3c35740af815e02ae00395a9110202ac0128b99014e173c2e285cb001a234468186ff03f60ff47d387191a161bec72789311e5e19d45788beb172e2fc4190860924d61444162855c8ceb1934158867b10921e640ca97e48abb2d545f782bb12810ff632680250c5a065c2208d7b1c92060c5dc86d316aa0a845cb895d28b64ca4b25823d2566393c17688850aba42c448041fb8156234468186ff2b521934440865d1a6219d420f8847103607ec7d3851d07f907eead48881015619344688d030dfe197433a88470faa20f45cc8d31083e173c00685cb004a029c68581fb032a24e20fdc6e10cba2bc45f5854b0c124da4a5288792afa0d9c1d68bef172e455c0fd8eae91a3001c5cc85cf001a4f6c05595a90c9a220401280a70e262164066908f0cba52c445380d120562fcc48f8d0b26c2572c1fc488181562e6426885cf00192166003871322110b3e9f982ce8d17001c2e280250e26214428b4225800e171401282250c721a2c389890309c605f240cc4031b991f8e0d184588df31244249891e8deb07541198acc8ddf01cc15f46e790b249bc1e892888ce32ad4210c421072a0e347b04421910247c2194c60f2a6a430203ec32920ee01f43d5907d210a108483d83cd0bc241243388f0288430ca483b807d0b56504a03ecfaf1e064124842883900fa028c83e407da0920784194907707521d74391875925be421482485a1084241e403e92ff20f510863af8733209200d48eb908086533c0c82481e1065242021b1c497123d0ca6003839b210a333c26b817707d20f4c1ef907f1f5e420c83d847520f90c960f988fe86470c2c8c142e383e60b8c0bd8ebc83db10845b141a9a61e247a04fc6112d29001e00386e706520c8c04f81a907525a8c9dd41a98652027c00385ab064a0d8c9798e072f99027e04f800702eb173c9ed409f800e23449ed8329000e05d41d28de8810719849c94063974e2082003c00716220832003d581013e56940f686ef064a1be437386f506520c8c46881a90fc614146bb8ad117a2047c10395b31032001c245855b0106018c6e347e38352027cad281ed10321f8c1f688e31db6097c6f148e3ab4a38b240ccd571a9e097c6c147e383da06a4468809f064a0ca45688819040e56cc3f180a11a251f8e1918325029a0c5c34f95a51a32238c2ad875d0e462c643f188f31db52c66710825f1d3d206637783250df21b9c37a832906462f446ee811f1032081cad98e928353234404f81ed1a320c94194974716322e946ee88e30b4e1d643ae92db25be1c8c6bb87d107123b440d48e112b663a4c05292ff1d512e960f68b1911a234641f58ba50ab6001c689839b2ac52e9670581ec96333574588c09f2b012c2e2db92bc960b190cb114b03814202a48164aef8c52189c32949158ffe18e411297df2bfe1adc35886fb122a3e3255bc6bd0449299e11895c694af41bc4e64a1f88064d224c5c4c9218d25de5ee823115091f1e580822914fd146e24d8e0d139e126494d410b821613dcadc92c487170e2c1cc909887170e2c784402d9b56413c0168f1c84f7146c3e3427984f609e415094de8a2f47042e58d250a2d252e3a59447287d0d96848836500260054929491b9c960222484c02f11c307840d948df8f521f6c1b683af08bd224e683824889d7224c68395111b1e13ac12681730ac61164228860f1f421072449c5610d6e1502075c58f01d5223e04f898a90d756946b9485987be252a3e7c6f52955007e00f87ce8a37) (q (ReplayFast.packedGroup 6 0xff63498bea86cf50d45034199821202bc012819903d2070426f940b03ea38ac07e8007033204242e780af03d2070426f84b12806502c0fa861128aa10641fe8367037e172ca3281d5264a4c6c23b820d0e265e8c4378865083e5a7c5048cf30ab6470a26fc0250126517c10a890b28b112c608480af03d206fc0e081990b965194308802528aa070c4b0866510b20c5c32a8d0088ef4c6ca89441983d207042e594650c22009407e8e39281651540e181f5121603ec98d8665041a216418b43fd86ce066408485cf187a30e41fe84cf18650ff60cc81090b9e519405781e9037e47145b38bd9187a07040da8025111a211441e82ed0ef60814aa981f3186a25844e64367821202bc0f481bf036a06642e794652cfa0ff41b38c3d17b22d9c8e28c3521ba22321fed67d01f50d9e0cc810928ca0d9c1fe841905462fda20cc109015e07a40df819928ca478a1fec109015e07a40df819928ca2d541588b7e86cf02bc0cc81090e324c7420f85cf2cfa500c68581e9037e519430f836716aa2dfc5ba8b790e16197c1b4867d239e3d44876884709be1fcc3ea85dd09610d9e0cc81092cfa342c0d181e9036a5194012836717de325442282ed041a392c7b94367aaa61e043bd87f3107a51745f5888d18fd0d1e003819b12590b161628c7f192a2dfc61e842b2dd10b161628bef17d62d545ec865f01be1ed2162c1952ff60ac44ea8b78856f008c9d74199856e03f40cc8109058a4cec22981e90b8252b443d42c5800e0b1471c82b701fa066408481d5015e00941c4836728aa088c0e081bf12164c6c10685cd2a2650541a38e0307fa59f438a886510de222c90c43fd88aa4e321b3c2c501fa042405781e911de510498d43479b5208d48de42c5815e07d401180fd1c964c6410342b781fa02bc0cc93ff03ea009408494f30382242c98d81f7106a075415b8389058a107c22483a7075217349f293b31412380a162c0af27fe07cc0fa84192d8a20b4a8989712766591a15bc0fd015e06649ff81f5004a0424a7981c1121607cc4e688352a064ceca5682b708b24ad499d810903aa5b4caf985a9229e4a7c6678d08856f53cc0e0802527fe07d4a56890b03e6068cb3e9403100e19c44ee831685530bec1778a07296e2ef213dd42f126d066605794bf0212514c38b9477272e066465195271f1d066608494530e2e213c07e80af0212514c32d93970e2e0684a3b83b903aa540c98d865500c206641c485cd269a50546b382a704a22de45bd84c92279066632a92b508b251f2084c0af02120664162873d272e52fc19c827b0aca47e213dc19902121cf40d093430dc202bc19c94bf056e5c0c154926b04f6516c465960d0b02165a162c19902120cfc39e419982121cf40cc8109056e02bc15c94bf28f209ec154926b2e050aa61198ca884f708cc5be419982120adc057873d28f20ae4a5f8a9f14a649ac531410980e604220adc5ab07524f7a084c109057e09ea084c19902b6042405782a908a24c72154c007015e53cc308951f056e0aa40cc815b24020424c07827b0542395416298170c5a065c5018441180e0d9c5e28bee858b02bc900980f0d1e4aac1b38a0284f709ec154c19902b6042415b8a991502134c22085ed015e18447fb88ed019a27320ccc109015e0adc37083471532066415482c509922a54a5992d1057e3f4a0ccc0af0c22547c1a38713153e042454c8a71056e00941fe819925ae004c4d080fd0a4a4c6c2a091f3259d0ff654c82a1058a133c5494347846209ec15f8109056e3b0c3898bf9068e0424c0782b707fa5db44ed43fd815e1844a8f802501ca066c7124347854209ea162ca990e262a7c53886df206e16c45318349152506660848a99015e0adc5588ec1033109ee93a8109301e0adc2679814843700fca89415b800e02bc30880250b92170c0ad8935174e16644a6841482b702bc98e844b0c220ea41d3841f0b8617241c4861f02b609ec10d91f323d23d648e1803106ae176c2f0942923a9086e8f9821a84f718440129501256e39940fb892e8437042415b8eb5032a08c454c8c071529056e00380af0c22170c2e4931d004a056c4b9859903ee3994147885115dd056e05782a1263a0e9c20f8109056e056c54c8197180e432c54a415b800e02bc30881090b86172415b8025301e605426782bf051e1bec4908931109e14e413d929a821302bc38c8109023b113c98e41099a1602bc084811d04361e3c0ad82a924020d1c057811d02b60afa10dc5ab264a4f7c7d8411d800e02bc0ad821b0e3218443c782b729da042490082c5058247cc08e801506c20d1c0d1908f07fa605426880da87fb001c027961b01763cb208ec007015e00940ad82c505821c6430891f30eb61e3c084920112f604741a385ab27be4b4a1a3d1bb2135047600380af0c221c6416282c112f6056c1a3820d043607d43c794ed02123ffc7c181a30b5216aca80856707fa053418b81251c4604743e78d8701b50ff6057815b246660521a3c007015e056c10d81f50c221c643ad94290f1e53b416282c10212187ca3a8201068e47cca0c83fd139a341c7b095511eca3c5c78191c712f617841ab825d1e790ff600380af0e324c74308815b019a18647978aef0d3a462c78b817d025d0d1e05787190c221e3c0ad81e101ca001c0d19475211e0d1c427942b1105) (ReplayFast.packedGroup 6 0x93612d87e9049a01cc229429d867e4dd4a3b82b9060628fc188831284b7068c3f48b3715ea06542b385050562096c4db942b0a662ce459886852e52099617e8c5a84b72cdc3f48af524122c1c591842b03462c5c2b385050562096c59780e704ca2ce44ee8b3101f2033c2734265832a5ca4132425b8e1606545918b0709960da414e8acf28ba1fd43f587830f3220f4a78833104b649ea14ec2bb053a4732403c4d92b9509369b284dd04991fa642287e906972cd47fe8807160e2ccc15e8441034255941a58303272e2ce45718747136d1fa64228b33160e2cdc0398af50fd25eec57a47e98fd20bec4db47e9819a1fa2422c8451a162cd2422c23515ea51dc403c233147d1fce42980908fdb0fb404847e985fa2ce23f0c7012a9d1f560cb93328f6b1c4c31f426184c21ed448f87cf84ba01823dac25f11b5093657a82351669001e003824c864f001c19344eb800e13aa3c6c00712291e2e0038aee88eb001c23a4787800e2f5a110c00704411e0600389568efb001c432477b800e34923b2c0071cc112de00384b68ea3001c4b74537800e14da0bec00702f91cf6003893a8513001c1444319800e0c62395c0071ca91c3e0038baa8df7001c4f546e5800e23f236ac007144d1b4e0038f488d9b001c92546cb800e3e7a34ec00719ad1a2600390c48cfb001c437467b800e2f522fbc0070bed050600381408ceb001c73d440d800e1032334c00721e5194e00391b48c7f001c847406f800e01ba31ac0071a7d18b6003900e8c33001c67d4615800e4c22304c00724e5181e0038eac8bdb001c71145e1800e3a222eec0070ca515760038df28a33001c6c44517800e2652288c007131d13c6003863489bf001c37244d9800e25aa0d2c007034912c60038986894b001c4c14499800e25ea23bc00712e910fe003897287fb001c4ad4367800e1f821b1c00712b10d7e003894c85d7001c48240bb800e02ea167c0070df5062e003818a825714940c9948b26a204aa166c04b09490b2624c8362858b0344326891e856f09ac48f42a9800e255c0ff42818026585213dd60f01f906660d18389034e3d6407e80ff2cfa505407191c3071e562c8e640dd804a3dca057c0071f1a1acca02409189be03742888b55012203345fc8bf7015e08dc9358b968213004c011827a81bb0664057809101ba0424012816b25da025c9ee410983ce04220b5c013056d037626f8199054214440b580dd0f2a210414090bd096208d465382838cc231b2140c0cd012105ae05784df05fa05ac85e40dd8122066415082812856065406e42818332137c150870f032a0cc211bc309032307cc102416b846a0aa206ed7e90f363282048c4df02d60d9c048869f01b9024626f816b06ce02bc85e870f0a2222140c784b1046e06445fb926b172e07cc048869b040e2fc403d840e846f137c0b5836703320a8485e96e70f2620bc11a851109620644653888924d6326c5de869b012106ee40a934f10261e14167812a82d70664288816b09be1c4c4428109015e173c2e581e70c524dcc6b581f314d20c5c10692f31add05ae00384df015e066408481e726e607cc2e794f30b8a172c49a8611004a16644e68fff1ad6260428881f501f60b141af894d12e605ac34f851701ba08044f680a1145d05ae23b83170e41024606e869f0caa137c06e8191015e1a7c0f993ff02d608dc37181bb043a05ec0b982eb05060a0422a85690a7e144404842818d3e02bc107828109b2146494596a30a790a0e37180af27fe107c2fe89d6837706ec0844281a2e61cac93842378c2a225c9a48c1c83231a7c8ba82352d1505ae05781f328aa05cc0c080931106081a06ec0af046e164c11b84df02d6037408480af004a27345cb8bbf03221c2cbf282350f2a2ef4420861110b2197433b864d176d08de26f80dd178242f405781f302124dcc0ddc1e70331037627880dd09be06ec2888b548377137c08480af004a06642888b7f0962184442c85cf0b96079c32e88a716ce35ac49a84cb27ca2de20b5c2a10331037626f827d031e037415191bc81bb041417a84df0aba08ec057820f01ba1e5c3c882e50faa1e140b482c9265a0b340f5872b0da61b549ff8281036a4dcc10f821d23c205ec0b5823507f905ae64d8c7d26da275c1ff40dd8476041417a84df0aba53c408480af004a0a0c0b580dd0bba1e2c3ea843f03765e04bf489892fca1b3437e8ca3194e325414085cf02ba06d46b585cb126a455a0ddc4df021207540578025041e2fdc5f79571036a53cc49a8beb03761e343838bf50b9e172c3c793e48377180c30382370eca06ea21fc007047653c426f8109015e009436586d30d021a24198828117ee2fc45f781b5126a10fc30887130b9619a221fc0af036a53cc5f5810903aa083c5fa86932c760eb4b8a8389087e114c8e58bf28bbb08ec17a8105015e0b2499682cd03d61b2c369833105022fdc5f881b526e6087c10e91e117ea05ec9b68bed27ce2fca2aec23b09be02bc10787810efa1dec3ea87870f220b2499682cd03d61cac36586d527fe0cc45f58693011e2fd41ff8611083e5e8a141d66905062fdc366978089e3137c6558bf903220bd4082870b05620cc43ca87910efe1e142788b810a23042415d819889e302bc11d9571059206d40f593732179137e08482bd033112c65aa823516f9)))) (q (q (ReplayFast.packedGroup 6 0x135c75f440f87a60ec21c2cd47005e1684470435d91660d743d58d8486bb02846a3434b807a152c2a481e100960e3c0d9962706d90cb6767922f24910c4e46e9246815f501435c80ae84cb07e49c6424f9eba3d541f38ee483f30e241d4814182823fb47fa975503f23fac7df8ee508c6135c24884931fe23fe46ce8fac83f302848b04199a1d60fb487b4141895602847a787d11e29038eb509116818b04440cd80e706ce19a42058d32812b0e14208836680e3066c04a8199061e0c2407181412c0e14cc2cd81110dc21b7c224942309fe4d9c06280710786161c0fc80d501ae41a4483933083f303140c08c14818b050408885332c0e1b7c27f809501c60664187974503362a8c28c82bf0a9e03120a0c1990336050407381f9031604cc9c241f9849e0504012858103f2163c44c41f9833605ec0a080e70cca12f40cc846b03f2035c0a4806f040d093e0a08967028206640cd814d276a10d42b441f992ce05060cc8141029a51140a08199029a03f40a08199033604ec55180e3061e0afa0a0c0951fca112404880e303320c3cba28141285619540fc824f287e2084971894b0eee131493e97e119de0ebc65e424fa85619547a5929b0c9a0c4c11a8d0483f3149ca1f4141812a038c0cc830f2e8a1d2a071c199061250ac0cd92c703f24fec4b380fd288a038c150869d16823d8c32a85330f06093c4278b77123e018412e81410911093e0cd81f9012a4e149fd80e31682259c7b185330f0650ac0cc865506124b1ca22869d01c2093c0558135008a0d740e194a907525a8a127c0952e8a50ac0cc81f912ce4fec0718b411ec6093c0cd85330f06195418783a907f63ff2127c309061e02acad9937b079d07e604a8199029a3f941d48199033605340a480d701aa0c240fc86e5115a081c105d5b30fe507e60cc814d033615a4963813301ae41a432d86ca8333081404a9745041a021c85d965d0296066c04280d5004a23ec44788ad2a32045ca0c8e472ad6257c05e918f2b324f3a09ac025115a07d409a415fa84a30520a0c91f00c211fc12e9136815756ec1034095833602ac04a8141295a259c9c28cf70afa17820a0c19b0156159c7f2809508061fcc08bc19b004a2d04042808709b204c44b64095815602549fd8f6301c62d0204ac0ab2ad6066c2b385690dc61b7cbe495192856009406a80d7295a19544af841d012a597c2419119022e03fc44786e50415045eab580952cbe52b406b942b004a039407988fb24f23cdc2bc81171fea2dda04ac0d7004a03544af841d033657a40858095026b23ec0c540ab8a660d2c0559093033602ac01280d7029a04d4964891d03f20b7a09ac14b033614cc09a819927b603cc0a086cd10ea1d0c6a080908157066409a819b0a6602ac195942b02be052c0a694ad049e03cc0a086cd10ea10843a18d411e5d093e0af94ad033204d4055832b0a6650ac0cd80ff2592038ca0f85610c5a46ec93c84d10985057e9ed93fb01ca51140cc8135033650ac0af86550d3a28720e2d3fd27f506660cc813501560cac29985052856066cb9781c52cea039453793fb0d9a093c06a80d7115a13141158b08838b0cacb978dcf049e13146308c59032a0bf40e2424f98ce31cc17e81950e0a0cc4a408604833302ac19585330a0a50ac62b8c51032a1a1462a819929465cbc1324199865659d44bb4135833204d40cd85330f0602aca15865527b60fec7db8c57263e313a0ccc1350156066c06a80d7033203cc36688ad10010666055832b28564b24b9786551b9e47aa09ac19b049e04d430a824f295a05340558671081e0cb40cc440fa95a21ec0a58533033603cc366874304b702c4048424f833614cc3c180ab285603f49fd80e327b6507c2fc938527b6511407e832b09e20fec1278979011708ac045424f88a653cc7fe415fa7f6038ca0f85610a6650ac849862c81574f6ca15853308de545c055896701fa0a849fd80e502be066c3c180e3283e4e1427883fb18221854609864b07f1057e5ee8bdf17d22f845a9815f0cc61fac41e975d17cd02ae23795170a6650ac0cd80d7029652b4055825b25921e0c207824f10f619543c4424f833650ac299846f2a2e035c0a594ad0156096c20780ff0f064b2432a824f0f132f746e78cf2849f06648de8f87029a19c40a58a2f0ac214cc05883ed2b9e3dec753824f2325103e07f80e3004a247471c840f0ac22064bcb862c881f507c1e48bd8815714cc055840f028102ae06a80d7004a066c07986cd12be22b4a56814b08de545c299942b0156137443d86551c7a2f64287928681571d0c22980b1015511bea8b846e8283066c01280f301aa035c09a814112be13641c04783abd25114252434b8336103c1a5446f8a6611bcbcf80e7097a38044b386652769139e6098c0918162e6c3c48b5889a7052c81e446faf3e14cc207c0e7004a066c9fd86cd01aa035c09a805112be18d42de858927690d2e07384b9097a19942374313985e2fdc61585270c9e5f8214ec18f081d096e0cd934c849b022c12d8af481170cac904824d0b9e022a12dc073049b3ff459a8233147e0a74a3c82bd0d5e2ccc59c9397060626dca838ae281171fa45918b0708562cdc1268b330e12065c269855f103e1e641a5807315ea08c451f8e8f011600a459c408b960e2ccc269808b019a21644db865d114d) (ReplayFast.packedGroup 6 0x14dc2e843d7876e35a42da88bb074e0d142d48d0d0baa00c439a834503aa01740248d552e8e079c6af8d5104c6356a1dbcd0d1aea0e341a285490a8a0e143d787fb09aa11ec6fd8d70817318c405c856a869722ec1a584db1ac90d2e1a584931ae90d2e1a58d0c86b70dc42b082ce86970d2c6b285490a8a35d41cd84d50ff61e8c9e3859f1afd0d2e45d83450c2e0e8c6868d690cb235d21a2c34b068a0f5c1ad8d4d04ea35421adc35b2b320eda1ebc35b0f560eda1e8c54b0a925c1a1adc34b08020d6cb1e835b08025e241a5435b8c0a10041a583d7006215f423787770a5e12142c68e9b07a20d6a2c6c34b112a05241388e528a5f10041eb8605006215f4237877706963b4c2468e95112a05241388e5086b70d2c2d1835b0f46203c3ce92df0a8e1514242852f1d361a940328e5304023852237c40107ae1814018834b08de16341a587271d891dde1a58ddf090a3792237c34b1b4a12146d343d7869639bc2008e6907ae39741a28d650eee22540a4846e8eef5e0c1a546058c0a34aa1ebc3d70fb11816200834b2f1210043028d3c8e4f121476446059a860d2c242803d1a2912162d184848afb0d2c2d183451afe35e4242c3e9101a5d4a233cd3d07d2350a200c4011b7e0d2c20084672ed111f6036806b0af9119e233918508f9119e1a5840108ce11be71f82711b7d119e23e840108ce364c1a5846f1cc65df43ef87bf040238240328d8b1cb9119e200977b0695100623e83b70696100469c8031090a368c30287272f0e119c75b879d09d21ea49ab8385080639fa393c389071e12ac73f44859a7200c4764834b230a3adc242848d1b163a42331c03100763442316c38907360e3469684030b6a0f0426f44ab8806179c1e084510ac61362200c34b0802350c210834b0b46124425584011a5a11f41db854b0a8a34bc6c58403143e161c1c38c151961100624884008957152c2a48545071a13543fb87fb0f521e8c255460586963b246d18e9100761274246447d868a11f46b2458d893a10062a48545080112c61cd8d0c891b103c3de96f288fb0d146ba8345069615242a284911a1a1006975839b0f3d0ede1a583b708fa1004464447d892a22ba200c34511760edc200834b08fa461445a447d88fa22ba1dbc401068a22ec1a583b7118e010445e82751192052cb12825f118112262a485450c0a166a1dbc401069622e41a288bb117a02441db88b507a622dc27495910b1e4ed413a88c8876f151cbbe83b704ea22dc6c588c888030d2c45c88c30802122446383e92ea6203c3d18991117912264618401068a22ec2d592f30712152c2a48545074a22bc4629743116110061a5848d115d0d161a2834b117212c446188bd115e122445a848d0b1a203c41482711c6a097c20088bf14022302258c345069622e4457859d0962231c01b83ed09220d6c3d187fb092215242a284d507362312258c489116a0d9445b88bd0a960ed43e2873b07b6122445a803504ea561c25888c88913122446388af08fa5df43ee87f90a9215149ed838909a9181664388f71905122601b8726868b12243f686050689144e6488081144511c62a5854519610d161a58dbf068a1224238862d1cba02442898e6307de39a403d8daf040d144ebbe82750fca364c3b0825f04e209ac7fd8e1d1c7e38cc0ea80bf03a21ffc28985d70c4e0b3a316c48907b60242258c11f084511c61a2834b0cc611c4bc48ccd295a39a2238c489068a0d2c3bb84b10f0652b406087891cba365c31684710c7652ca3c4c54b0b3a5cda3c1c4b10f06125426d8d928f07399ca568dd904ea368a258c491093a368c06083ed006e0d442ce854b0f0615843278dc31d2213a4ae784b08f0716742a585470a8a32646478e91076a1f1439d8dc32b0e1a7cae64777a7b611bc01b84911d6e1c9e1f697488d9b15242a28c908d970f6c1f68e5c8cc70d2c1a2848d092e38a4a568e668cb3152c2a48545072a5d0a244c4891cde18161a293da89130d141a585a3006e3b2424884891d3619643028e848cb30d2c24885490a8a0e343cf86588c0b152c2018d43073631021a2c345075239bc01b83a71d0a3b241c4834b092219643ce87a90c090d161d483448b1b0fbcba9434586960e242a58549074e0d147338d2b1cb6012c1b687af0f5a1fec3df83b51cba15d424a847d191e364c73195e92b3a4ed22bac5490a8a13521a2c3a7069616741c485470a8a00dc2c683ed06ba0d143d1880f0aea39fc73c84910b365d4c2248e8109d232622bac389006e0d743d087230f3a1ea41a5859d068a0fb42c6854b0a920db41a18385001215d46978d390eae209c4308491023e1a7c69e859b089240d2316c403191e49546cb4605870a350a2cdc54b18e916361c4834b006e5e1c75d835d0f3a1ea42c683a71cf916361c28d348afb38240328e5c89e3399c261c3951a5512aeb16836c89130f549b787bd2c0511bebad8e6288d7210c53c822915f50d2e1a58edc886b5ccc059872688430f4c048434b869637aa1aec59f1be10d2e6a3835d1cea0d2c6c283ed08423a1c1c78e27070910861a58d8506ba39d46a385a1116610840bb834503b23a842c68e048843351c1ae8e7507363b321c2c54b0a92012c1c7836c869722cc1ae8e75070a1d6496f840f1d42351c2d081e106963a1c201809126ae0fa476c84e91d9a)) (q (ReplayFast.packedGroup 6 0x15141ea83ed1d36369c20184e91d0a25f40b08c5282cf055c019834b0a8e151464c8c6307aa0fb40b2ce9b08063a140b0c38d1d9104a6062803306a20d2c1a285470a8a04a464c83ed07ae369c88c8e150a7252bc35e8cdb179a394c4be849305861f5a094c12902a70f5c04841298a6a042c0ab844b0712141408f80c5069600cc01b854b0a92100c27481290b3e0fb41ae879d0f521d5c004836d1b2a0d5473e4129818a00cc1a883450c8e0df436d86d70da215146d3897d19c2339431288310d4d042e062803306a20d2c2a585470a8a330c0858c7b07da067c2748cb112fa369a085c5450a960314019834b18f60f546cc8cb109263a42062c0330696054c1da8345018a18dc9d383f702ca054c0ab854b0a8a31ec643810b286604a4a0d8c5f02f205ec0b3841d02c212cc52b41678c6e4e9c378976682c305ec2a5854518f60d1420e84b306ea13e461c86b919461344726412982ca15141fb8153021650cc5dd8c87019e0d1432386d702ce05843688ca502520d140628637274e03040b2854b0a8a31ec4a483f702221002085c345018a18dc9d380c102ca152c2a28c7b12920fdc276810b0a82100628c80d712bd042e1a286bd041903161fb816502a6033c1a583450a8a1b346438401018a1ac428181790a8a152c63d84b919460dd40858c38818b033c0a9816507ee151464384010a9631ec36681572672150434b80c48803518c2a28bbb068a191c36b816702c21b44ae284fd194a04a60948a0481731ca405c43f78a8e15140b2815307ae32621f5c76d017105961a5854b0a8e01c41f58165198e283a0b2c3eb00e2068c0a986d70a96059c0b086d107ae27744fe8c7502ca32021f5c3eb03460d144ee865487d7055c224815300660d2c1da8547190a30dc64e810b89a2042c6ec43d780660d2c1dac3d507da3a6a1d9c07126c1054e0a983b1833a02420a9c34502ae054c20283b10ac218fa1d8c3451b3a00cc1a585490a8a0ec40ab815308060d146ce8e0082a70d146ce83b31c02054a1d9c3b302ae0e9c22843b382ae0f042b184d90bcd04a617c812882a7055c019834b0a96151c2a48cb9260632b463b853306a6054c62143b19922334c1f68ebb08f63b220cfc19d0a96151463d419d80660d2c1f683eb1da5055e1a580330fda22e2085ce9102163b2209bc5470a8a32640408a24806704dc01983f7068904de1a580a11a5504862d4862906c61752085c54b076a4b7c41187c50ec216847fd8233260d00d6038845880670ecc73783b31cce0d2c1d980351b2610041d881370242055c0ce844b033e00cc36585470a8a042c66d8ce10a6a4992085c34b076600d46c98401076204dc0908157033e00cc1a284b108fe14e473186bd0216530a019c11f0066151c2a28c99190e11fc73183d709d239720cfc3b302ae0d2c01a8d930a8a39a4733848f1cde0fbc643419d82ae0d2c01a83b31b26152c2a28c7b0a8a152c2a38cc31cde0fbc3658e6909d2398c658847f1ccd055e1a5803507620ecc20081370242152c2a388f7089e50ac7378485198a31e42f98cc88243364c2a5812111ee113c0ab89fd01a231d20abc54b0a8e02045078a131cde0fbc2f98e690a622852090c3450a9615140ab8a11024604847348e3f0d7a15020abc09108960d142a28081145239bc1f785f31cd228ac35e8e3f04de36fa09bc40107620d2c2a48545026e144c0a9c54b0a921124506808118ed04de20083b30762152c2a38549026e054c22485331971054e2a385490a8a33b498185350896324467c97b519e904de20083b3076200d4734819d02ae152c2a48449033e31dc09b8152890b14cc088819f02a5100601a83b31b260d2c20084b71cd2048c24289ec896f100401a83b31b260d2c73384b7186627846c944b78a8e02044f984b113e1100601a83b31b260d2c2a38545080201c46318c3918a6399c258c47f1cc613a43658e6e88030ecc73480350696151c200819f02a6044461b848587de39ba200c0350a8e15144a28c62833b14142a385490a8a33b498181110896054c67a819d046a305a1d9c3b307610f6e2d284b687af4dbc97a958687670ea430b8344876300d41a583450a8e151446388c907620f5c461812307b627d41d989f287b70d2c4618123068a152c2a383db08020ecc50744018696230c09183450a8e152447b83b314410f6e0918545140a0fbc45c43d7868a16b446487c30c2e005400b88af2e8222d431b83652a22363c45b850d07ae25c46b043d78a96151463d83db11710ec645788c906960d142a385450762230cba088b506ca358445b88b918be50ac1ed8c98876314147b14035868a10041a583d7068a121429784b1076200d46df43b18a96151c2a28c45188e14cc618808113dd00d61a283d7090a100c72e8e6f006a1b5c2a5816702c21b442d086cb0762370c61987c50e760594ac344b186960d1425883d68a5f0d2c1d383d689631214734834b1cde0fbc048448587464ef21ebc34507ae11bea088e5a8803504446343d7876e10043d9876107ae39ba200c3d11a550f5e1db8d2b076e20e46df43b7a8220d121a5c345069635341db94111ac90ede6ba83b71af2122c2a4854507ae27fc3fd87a3216e35421ebc4b11ae90ede6ba84b1076e35a46ba834b1a9a22ec1a285490a8a16a41d385b507ae1ff426a847b1ae2) (q (ReplayFast.packedGroup 6 0x58635c86b3059d0566313845482af4ec43004153a2163dd4137832e82732d6c13f868a826f3e74048412985760912091c891068d042e22a8dc0818b04fc37240b9833604e2055c9cf0936146c16490b480ff330421b896280d316f41c0404781e603d44474037865a0c4a019d31b288900161448720800716a421f8598800300140008003006622bc01b8ec51d9202441e98e910bce564c0559316806f024400183e91d91000600180011cfd001600183451cce16b4002400b9d3a501a002c003000200cc73f88af00d2399a001c345006e16d42d480050006002c249803b0a92151445e8d15074e0e6c2ea807f09aa07540238d450ff9001601b80050b6a0d142d488c5074e000c0058493007600cc2ea81d51a86156cb93848d08ce34bc2f392690c590016001800b09260e6c002407f806e000c0058493007622f46f285e7091a372201bc0011a5a0004001800b092600ec2a48545073613543fd87a306b2167c742400b800200cc1a2800b28d2396a005c00b1b7e16d41a285a9006e231c00180cf01fa01942ea822504ba387201bc00b074e231a001c00100660d1400180371192364c6ca85ad00d30e8c9794037800600cc1a2803700d201b403580f5076e11f46df8e331cba38243e2876f03e20b04128960f1c3901a6019813d263500de001803700660094034807f02621364485407f800600cc98d806980660d14033806915460d9c96595c928d211f473183eb1c3900de000846f0689000e0198345006e18dc00193a700fe068c05c8033007e009406083b3005502e6033806906cd01fe01980c1017201fc09e92a4817300cc01280c1007e0004033895f005611c4028848b261e3a0203fc033007e01fc0348131011101fe1a2863706ce4e9a001c8c9006e34441cd8da700fe141405c800280ff232403f80c51b4e11240858da507d2166a062c07f1b4e232401b854b0a8a0314238848b00060f4c63d40c58002365446485490a8a100c1ba8d9907a6324203fcd11073600046ca88c9006e00cc1a2854b0a8a01fc0628c470806314c085896709d50316688839b00fe00046ca88c9006e152c2a380c5188a310408585630ac2145a062c0011b2a23242018d991b4e02e619b87bd081d01fe0008d951192152c2a48c430806366461a83d31b4d00de01b8d9f0cc634441cd807e80cb16a42da8d90806f00dc1c4839b1a6a000401983451a5a031400d806d00d6562c6978d1d25ee019496587c101723482062c0011a5a16d40128033007e0d1406285a902b2562a062d31b00aa007401f8131027a18d201bc0c5007a00cc03f800509163ae46c58e8d006e3aea002c5490a8a001203fc5490a8a11ec03f40c58a9215146e9847b1a2a00c41cd807f89aa151c2a487f70ff61f6c3d1845f0ae60d62002c79f216d00060918001000a3aea001c0331b3211d46d2400180fe000c0058005068a231c45788b5118a167c0008637070a22dc3d4879d106e4f1c1f488c91b2e230a03fc3450b52002c002807f0cfe398a03fc07f0006001400081291a72031424583e9091104a6001859f070a1ea43ce883707d2048c1c287a90f3a0014094803280ff0014019809100fe0f4c1f4859f018a0e143d4879d024604a675b8eb9278e4e6c6cf41239bf60d12062c0331a6a34f423a8d2e80ff000c1a285a9001600140198e631a56012c1e887b30f5a1cd43df847d00fe03146c9893f03aa4f7a062c0c10d924c6a03fc00b000634ac0058df707a21ecc3b08dbf0b4200bc0ec81b28007002c278838f071a34e2000c54b0a92167c1e9840f00064b7c1b6879d000100de1e9840f0f7a59ea005c3450b5a4a9c019400580660d14a34800b000a399a005c00500660d14005847908fe00dca08939b1cd1002e00285490a8a002c3ee87f900fe130c26a407f80661eac32c88c4801700141a2854b0a8e1524b99846108be002c2bb83730f5e1fec2ba8389072a00dc9de8d2a806f00ccb468344800b152c2a38549006e11ec1c6807f08c2117c002815280ff152c2a487dd0e521c943d1834306da15bcb164037806600dc24384811b464e6c7624037806e1e743d48128806f151c2a4815708c2117c002857306b20e3c69c40338066031409b812300fe00dc6d184872e66055e3ee872502530e1469c403780fe04dc091834b006600dc2a585470a9211ec1c6812908c2117c0a9c00b0ae613841b64129806604dc091838d00fe11ec1a580370a9615243ee87290e4a1e8caf0834280ff04dc091834502ae054c1d8807f0ac604a406280331b3e3adc24986591a6904de0ab8153076201fc2b1856108060f041b884d9074e1572091c1231cfd04a627487430631048e01980c51b2a124c091815700fe0d2c1a285a90252112474283ed0b3504a62a38c5100fe0ec40a983450a9214c4274892b07b6313a091c15302ae0ec403f85630c5a00ca085c4930916369203fc07f021604dc1a5407f81220d2c040834b006615140858a0507da152c508887f0a92288c09180c502ae00dc1a8834100fe04a422c83d706ea13a46d38ebb1d0a25f421a804b1a8504a61a5803307da0f5408585450a9628440ab844b02ca27d2091c129021615140ce8123140904a61a587ed0065048e062834b1b4e048c769410b818a151c2a2810b033a251464c410b821604a40b38091018a055c01983510696) (ReplayFast.packedGroup 6 0x484a148c15b0e261c6c31480370c2238e4976940b28aa16dc6eb80ff03360a4471c8cae8523080493a89e51ed602a4907415b81fa0a4498e80370c2200940ad85c90b860ea42258ba7083a02f40fa81f700064e04801933d0ea200440cd8089086b4004048415b806e03f4148931d0c2201cc71c92ed281651542db815b1bae4f7c0fa80ff03364c6c21a81a704b6564c53781b104a25a7a21ac5b71bae03fc0cd81a326c20ab4893933c883b502c103820502e606043c34291806e18441488cb7003a106699e8ba685232e9c308829105260b3c20c81f31cd6081220cc65301f9103ea8092f70a2e1fc42c288e5203d0f9e1f3809088030f7c04843f782d6582a090c03702410fae08283dba72202421ebc5230121060e2678182816b2d3c05a43d5a04602421e8c3d1056e2fea1e8cf152cb63bea0eec1dd1dfa3bea1e4d36513ad0ede6e08090876b00fc05d94a08767112c307881086ff1324b5f437399c6515c64a84c119450d761d385d6868713fc9749335126105d6a0785a90e26235a09dc303027328cc8c6922724d6497a07dc8ef014d03be0be809081733cbc50b850b0a1214845e94067a0a6127489e40378122019c0f385cf027635ac05c820d040e03ec01b8e8f0b96171401280ef0bde44646d780772b262c3c498974706e503be0ba8343017203bc12d8e1b1f863ba409c839b017203bc1ae825d1c3d0d7612e8fda868702e410680ef006e2adc0ba81479c363f0c13a834c827702e410380fb00ce03bc0f38037288a4bb409d85ef223202f46d7807725ba2c3c6859394827702e409c817502f904e6077806703ce173ca32834281f703bc0338e8f0b9e0b4c07d80b9040e019c0f3820d06124b7401b813b028e173c2e281391a16137c9ed817d9a82096a09cc0b9040e019c0f3820d06124b7407780371d1e173c2e2813b028e0aec4b394450bc21a7420e8451079e5d1c50e40fb801a3ffc9fd40b981de00dc07d814f017103ee07d8d07262e173c2e592f300e603bc03381e7006e173c09c817d06873ec4006417d9d1e172c2e785c5004a14fc2a089310e32342c16783830ffe414433841399d1e0cdc09c40fba62e173c2e592f301de019c0f380371d1e00941009373068601cc006887b0c5203ec49484e30d7a05f479640fb8b9e172c979806703ce4dcc006887b0c52341c74785c5004a0c5c72787ff01f50d0e2e795cb1a1615042e7958b1d1e172c01288592f46179c757429f9a16150207dc5cf0b964bcc077969f01f609740d8d6f9053e466a07dd75906860e6c1ca908881df019c01b80ef02960842077c5cf0b964c9403381e7006e3a3c2e28207041a5d1c0a6835d01de096c2f780bd01ea03cc33440ef8b8a172c033820d1d1e00dc0f385cf264a5d1c0a6835d0c52081c01280ef017a0dfc6a083b31ffe24d40d880fa876701cc006437f841a05349b095ca81df17142e58067041a3a3c01b81e70b9e4c94ba3814d06ba18a41bf8ad1040e07540128d0b29e60ecc0778fc31dd20d3425a8db903661d7c3d292eb00e600341da867b1a810ed60ea85cf0b964c942e2837f029a009430f886d01ea1a7c271878103fe176c6fa8fe681df03bc2f58eed00190ece0128859059e24c429e435d840e34c4a9c97a310223e746e08c1d1b5e53cc1ae40ef9032179c2018011003a03bc22883c10ac618d21d8d03920d50e8e36290ea871f362c07e4373841a081c6988811248a0dca01bc175006e3a3c19b403780ce079c74785cb0b9e171401b83e510a61804314838f01f65114976903f040d0e3e07980f527721144203818b040e083416b92dc806f019c0f385cb0b8a0e3c01b806d2c160e8c1088149040a446496e9229278208fc6be43a3a3da02ac033838f006e00948d98e8f0b9e01fc570862908a2101c1c28a59171613ec0a18288871f00948d98e8f0b96173c2e283a301560e3c07d859923da01fc4b3889914b211dc314964087470844be482110262052401282ad01e6035408b8401040a02f43b2438f8b1e079c2e780fb28ca4aa44b389351a0e00341248fca80cf03f40338ba6870b4dac89c438181220fa41ef912e86ff009443582c90d110df60178ad886e70d741034371815251ba1b6c35f24850d769e085ef23ca191215bc269056d0d2e3738b8486873c141c68f0680cf01cc2e794ad0686019c2e58e3706ba373c2e7834306950d760ea814086ab373c1a5c1bf00190d0e03385cf295a0d2c1a1825a8697172c2e78e371c724e0403385c501f614641068207083208849b081d2868b0f240484343ac8e40344e38f870fda28ba110d2f714024c0209ec3ed0ab5019e09e9317027a4c6c033806b04423a3c035806d00ce172c0128eab2816173c09e8e370b8a3bcc2c886890dbe1c4c2f8823f135904f601f85cb0b9e38dc0128149027a04c428883430d9202144aa820501823b0447c81f7122d0d0e09e814b2f9200fc2e585cf1c6e0094156891d029601b4992803701210d061a08fc901423c7a1a0c7d120190cde3da8654865b4c84118948483bb07840ee904286330c644ce82f514bd0c6617d899a86271dac6f0423d804608f40ff42c985162632161c60101210b06a9582b12d9d089648981ce83e30f14058419f88120dfa0cec025120505e6008801b20d105b649090d882cf03cc0864001800255f20b2c00102d9))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c33d92e30cba0a54b6b80ff0e960f540c6864d21664ccc98641f9807e027400a85890cd6490c2db8298827f4d3c2c14139807e038c04e8013002204e4031815b05ae23c404e80e50022004c01f809d01c604e4031815b05ae081c1068221083e0a6c32e86e10dd2199c9a080ff031a04fc93386bf274e158c1ea81f9261a4b8c3a58c0d0c9a2f3a1eac0e307aa079440543d580860c7e859874a85af038c01f820703e6153cb064063839e21dc0314139840e07dc0e78ba71cd9038e04e8043007e005c00981e9037e00dc07185cd014e04e4106820705ae17bc3f9974708690b5e106820705b221dc7388b0f0e3d060e2f7813682734b1c04e412598e208bc58940e3806e02740f481bf007e004c106820705b2038c053847110ee2c3c38f82cf0cba177c92b8a2d1ffa192c28e87d481c700fc04e8013008607a40df833f001a00dc2db849b08e22c3c8f29301286e177c92b864b084e0f14071409d830604e4a3b80d7008600fc008809d03d216dc01b81d305ae049493342d783d2068ca3b85cd040e03ec9338e3903861c544ee843f01224464800409d807e0c7c103820d071203cc0c180d70272075402180130022079c04e830b277e1c54b6b97472142024496e8c4b1219027610385cf041a068ca3b865524ce0c5c2ef8ffd05ae19340c5809d089241cc048431f830604e4a3b80d7007e004c01b81e708e23c6c1709267063e177c7fe864d09a23e8c050903a85c32c3ca8e96d6830700fc02183d5027200dc10381e7030653cc258418387aa00fc0218139006e08341038013014e0b640c185ef08e21fcc09b838905c2107c167865d00860a840ea803f057a177c51693b11ffa57641a0418387aa04e401b803f0542004c43b8b0f0bbe28b492b819703063ff21eac13907aa173400881e90b6e074c01f8207042a070c00a81f3048a07dc4778481041a010c00b847f07e22e3c93c84ad099e13045c6842d1bf62262256c38903aa12b41c481d50d7a17b431d88e915ca17640bb900c88ff04e41ea801103d216dc0e9803f040e07cc23f8480895b18041a0447f802a091401f8655085b0f1421643d5827200dc22c83d4885b202c0508855083309547de43d5807e04e40f485b7008612dc216801103a6081c10a820d08e20f5420c9064885b04e401b803f07e2049220cc0e70bed0f5600983d486bb2074915413989fe004401f84fd06ba106400a820d0606091410381eb05da0ce497d833f272e033ca33813919161954a79842d095a142c4cc810508fe0a9c526450b93f222ac4cc44ff80224cf21aec4fd007e004c1ae88770b0e15fc37785d286bb004499e94f3007e081c0fb804300260f5402184fd007e0fc432a8ad100e61ec41c48011267a081c1ae8091017a3ba47e1901b0dd913f615f82a5008600fc0a0820689f3072c10e414182820d6a278c82103d216dc0e9412583d200442db81d3008600fc10384f108e23c6c0928043007e004c04884591f3a0f947f7967124f2373c5c785d9014213343a28f7a824b0494b3e949489e3114c1db41af835e13c405f932f01e603d406c8a5d0f0226142c788ad10ed13c643e84f080d701ac27c82d3263513e601f81af09e221f415e82b90a9e2972278d3612c4a2d3c6da93f489db07cc00644eba6c202fc4258e7301fd138e2e190a489c3379c8369095092a494203ac3c522f500ae4af802b00ea1da21eec3dd15c1130e1818311138901d603a818a896f0f9404844b580e25032221cc3b088610ac63e44b38c22183cb9244b188aa0eda013c6872896009a0ddc1bb23a112762bc940e886310c467a449b8b52096a0e6c1cd119a0afa247c057016d12364d593d0871b0e34b1893d9216d122ea998c6e891331bc11a8be6890f1954327891e890b375c9f8435b9eb202441ad91c323d212141e983e923aa0e3c8f3448581423fca1adc35b1fe61eacbff435ba3d2136c1f391da834f056ca21417188920d6a0a0c0911fda3fbcac9814120c245840f0819880a717e407e85b71bae075407380530bf205c4240958b04b616ac0a081a682e305c40708053030206b491f86d4828346ec0a0448183aa099223fc47d13a602847ec825f1f7d11f67f48f1488f3338421d8c88807700f49474039807600e4b4d44718b0e15fc12d446fad2253a4a6d82970de207cc111865328bd119e0f58cb488c30784b57445f84ea3cc20c4c36304b501360268395031224fa034c40b00d10b5616782d50931001600283e0883b36b456085271551103e1378271123d0f161358d9a84b7175401b85d08437010448d4213aa6a216a0b3c21b02b600dc3088025040e08340f981f5057e547c0b38317052217b46ac960b0426096a148d3130fe61a3c88c421b8c22056c01b8073040e08340fb81f303ea071415f9445062e547c976871311b20b3c2f6868f078a1fca109c611044605cc0ad8fff01f23c643088223012e4dcca79815b1ffe00dc012807302ce0afc1098731164a3acca8092951b62172462587f10c864d9c9e097a30a8250ca109c03702b6184403982bf044605cc9b994f30ada1c642b484dd017a35ac207809102fa2a1c4bb415b843600dc0ad871b054a0a440ad87130e361c6431480370c22086c71c938125da51543a8819b062e084a10dc6112a3e009496b815b0dc2516c389871b1c7203f4a2a80bf0436) (ReplayFast.packedGroup 6 0x1bc01a806b057e0c24027828d02f2033401282eb12be048ca6a807102660e240d7882082670ab409984512d7907ee1848204809f009406a80d7021e422c175895f061251040278202835f009427181338caa5cbc156813282f3540403788a480d7035c8458309057201ac16f4133a27a3e8c94e85bb22bd01ae03581ae82470c2408780d501ae066c45685b110ba2a8c34a88e6818b2d9415182b1172500d60fd80352cea035406b807103360094062895f024641a409993ff0c3601dc07b4133806e04ca091c03501e6079c09140c5806e01c422a80350b9a066c19480c502f24d34a0a893c818b035406b88ad018a011c1064329819a59d401b80d500e21c7c32a80a724ae3ff451685df276232dc553814d1da904ce9d8917d06b5048e06a80d7004a257c0914035804a035419480850262066c06b813312be201c456803506c241a443d82bd00190ca6194820c82670ca401a813101aa035c175819b20d20214ab283610266003409a8202865305240a6803501ae0d8425b413386ce185443d4035806e00d2098c13302620832193c3c506f5069e2c081a6838f11ec1c640118022071a17bc03706510bc62d0930485c310dc28740eb8cca03aa0cfc5b9033d0b5e01e837c85ab16b433f401f803a007a165c6f122450b1e1e28f46853316a43bd42978c521bea14ac389283d0a3633382ca84a71be472241f9996e0a4c16a41f184aa09b482241c9923e01841298260834f163c31c9002831b483496c409391ea0f1420c8fce803306345638093157e0064038807313522b0c0c78701155a0b1ca868a6c831b024c55f899300334b8c0498abf003201c44d4411d8e32047200cc18d158e2a749908611034e024c55f97450031069ea2a92e108ce29b20c6ca9d023e29f40498abf26fa06340d38aa5011e07242988aad15760fcc1a997451519072604991ed157d069e0498abf089a5304721418d81262afc2128d0b1549024e04989a9031a29b408281c9158e0be438181a6831b0634524822f158601cc196418d83922b1c04994bf03e65a14a05818d003107260e481f1124a4b8a0f8ca6d153a15540e480931352041464582f5272107260398a7d0e26024c4d48aad0a3e07c40e48a6d069e0beca7e842f064e2a920e4c09313521c440e441f180e615540f8873105420a9489392f71b7a4c04185914083e3024c4d48aad0a3e01cc53e8193258220549a7976b14da0cb430888ec83930bc408281a7a7222a72049c09325c646340498ac3034e033456394bf14da1a1c17b8197153a06a629090e48127069c0668ac71146024c1698a7d153a0cb430881a9119e0a94a8f92d6835329f417e8ac6834f10ec54e410d8e062e22049c2d3032e03345638703153a10ec290836b103e1e64150957f14f90066556801913522a34049809106a64df49ed852b0d3e195432780d1249e06a4809401980e2025c55f8b2516822a341698a7d019a2b1c3829555103e1e644518097030205ec00c810d29860a84176879a831b4b8c30888ed158e29f44d482ff03e64ffc5529745157e4ae421794fd29160a9440a882f155a59cc32a86ab01a2247c34080171135060e9018a5882cf17cc3f04139a2ba45c4b0f926e81ff2e3c22280ae81c73dec7bc8f80815f2e445b082a7185502760d38ba6802700fc00a801324861cbc8f2854f106a540a031c28d042a062a00bc063013a0aec09c80e300c60274021803f002e0054009820d040e07cc0fb80ff01ae039407a926702ce1d2c0c180af0dc21aec35c87f309064d9c0648e5e815f081c395870f015e08642a796c0815f0db405741838d1e1ad441687f2815f0b3c333866d274602bc2ec88e901421d149f441678c221c4c49085c91ce104e6031809d0576018c09c809d0572208209cc0e300c60274021803f002a004c008820d040e04e416c8167030634c433685cf089e112c04880bd1b76406c3984183840e0b3c2f4860d1d1e21dc0e7933082cf004c00a803f00c604e404e8183006e2daa071c063013a059c071818385760044a2140e380c6038c0b3809d051e00fc103820d01fe010c30880d724ce05842f6829082cf035c0b380e3006e00fc103820d01fe018c04e8043002e004c0088923245a499c6d8800d05b22dac20a873d0b525a7c77681b104be0fe20b3c03f01c600dc07f8063013a010c00a801302ce1d6c5874167806e0834185820703ee18449768d6b29da0cdc0bd8c2323a64e8c0b386e92c16140c048834d03e2406c0be84911509038e07f80e3007e081c06b818303ee499c0c694f3007e004c1708456831b00fc06b80ff0086018c0c19267040e0834071809d002e005414781bf11de05842f687f3138e06342c095011c761d2a0c6c1c9042a0a1c0f98d4b0a2a52a407a80c91545060e031809d01fe0aec4104139a486163c8f240ff80c60ae404e40e3807e018c04e80430026004410684b7029a0ae4103820d01c61cbc0f980ff001a507c0f38db081ff13b42c2941e81c7060c25b831703fe0edc35a86bb0e55018e03180e3013a004407280ff052e0a6c37086e9044a056c2eb40ff807e1cbc03180e329da5832031c1f90272018c19c833f007e08340218397096d018e01f82070022004c021809d01c607e409c818300c607cc10684b7029a141400a926729820edc35e86b50d7653cc30d821306da)) (q (ReplayFast.packedGroup 6 0xac4673416982d2023c1828cb3170649e4142433ba77e338219bc43b012109261248ea486630334674431d819a286a182c08d011e093441a8cb2824f041c09342ff898a0cda17bc03508450bce37c976085c30b842214279ad6a472413a93f683ff1a7c24341b1861621320d2c30b2749054633684bc812b136404a413f93ae036a064d69f21ae09440d8409782ea0242043c0c90349009e09f8ac5012e29ec0438ab9004e269c0388abd155605e4150864f2bdd04fe01381fe812f009c03789a6810f009c4d3808700de29ea043c027134e01c455e8035033603345628111027e15940a88aab0a3a00941158a472cca4f2c0438a6b11f60bcc0c594fd012e0a848b2413f9556009c4d38071157a0334562813f14f62084b338a6b0692006209fc2ed1556009c4d38071157a0c14535868712ba0062013caab031e006417b8a6b004e2af428f8863027e2052013c019004e569c00c802714f61c2c08f82f7167a29ac13c8ab30cbe2aac262818f06625ddc3cb8ac50f7617fc2728ab885ef09e455980190cbe2aac262818f0c9a0bdc0138a7b05f60ac46c642f780322aac32680d104f22acc262818f023e2af4645851f10c65bdc042881714f60a9c3f38a5b0946155c22d845d272a2ae216ec45b272909e613c802714f6006415882f704f2009c53d82dd158a2aac29582ff2dce1e5c3a6812d01022a6a17bc0d115550b7613c81a313ba2ae40838a9b01024efc282802714f60064145c70b0562532213cc18f15562af428f8279158a0a2c00c8c8b10c61934b7b8817102a29ec420934f0e2e0684bb58a6b060e155c19d8a5b05425a5a145cabd1556133c00c4279957a039c00c8aab0c9e0344180851f031e39044319231099e0a9c40b88150d0633fc52d8779269e19b413c8e970259009e9ba871d031e0bb41888303158a29ac00c926b14b60ae407293b9278a1414067802683ff03344d341f7b012513cb7041cf846a585a0bacdc1040d054e00b8145806a589208bd4dd255a536a089cec729b5036e1a5809081930914259869c80c72e7417b405980c65d1402c406380c6032401b86ef01ca068c0388e4b11060832031c0370dde0834145803729da11c4725820500c601c426e87190c4e0b3c68382dd0495018e1458003002a018c0ff86290c4e33f436940c9800600dca76940f01921c82031ce4b041a0264001803700b253b4a078205041a005423895bd10be01cc276846b0866024202cc04f01b6018c02c40db806e01cc15f80db1a6208141068015004a56cc6a981451efd018e001854080b3000c32a84c701b617242e18015004a00dc9c28c9f0a0e01646948b9d165a018a02cc20d0756010432a8e4b004a54e40399445270a0afc64f85070226016414387208227044c232910281b7170c1028e4b041a005400180370c521e2c22587ab017a013c29d8183262e073c596931b00c7054ca774015802a018c228817500c6081406481f3006e53cc71b96830e4103261068e4b0131018e00a862902ea1844012820d1c9608140fb84e300c6026601a931a80c70d7c39040158c223ffc099820d0436009400a820503ee138c725820d0b8605d430883ab00c6005c075935f26f203d41da4063a88a4bb42478720802b0054a79820d006e0bdc98e94871c6e5a0c832923501324ffc69881750c223ffc25d81170192018c07a8720802b34c401b81750c223ffc107878f097a005415680db15064a1c8968f9322b24964942859d005e45b425040158f1e34c43088fff097a4c74a4388cd000600dc71b85ab040a21ec10a831d003a005415080252af60d1c54789330d9d0c7671b85b7263a521c01b968302ea073455880170e4105d632a8003804a1c4c0ba85c31b6e081418e861103ee000a18ec31d019a08341b0c0370d850c760ba8db70b861c4c18e8025126a1844001431d841a033468382051c9600940ba816d1b6e172401b83612f4634c4b7a878d063a4cc21b0c175052e36da0bac03729da05d41b0845082eb00940ba854c86c3033410682050e260d842d4894686c311c40c48e370d2253ccade4337997e10c465d42db85b60062130c329012107c6a2195ad257501d68bd80752d61072613081c904d607c20c1ca0b2372060a0b3c18f0102059a194c2df019a0b7c038841c85bf0b7c43489a30a5a2aba16fc2df20ba0ca42948aa8865f0ae419f4329a0ba269416fc505277d0a3611a899c840700d44434145847e49342714131806a066c8618130826700d49fd413180e204c40388203026600d40cd8c27061205145cf420380e20334614813304160aec6138b5f24d6080a105c03529060afa101c309173d07ee01a8f62835f066c01a940082f300d407e4145a4d650845af4133806a3602098c0cd1851048e10883e48173352405c410f806a0842071d39f093e30ba06bc0cd0ca903563a280e281733bd47be8fa4810b132493d93d5131501be187804fa17600d60279493004a035406b808512be05ec0cd804f061e527401a8071247e136422a806f0bad0216098804f061e0bacab2404f809e01aa037c9c9075501ae1028149040d013e06a80d70336013c0988134809f134c06b806b02922724027820a80d7013cad984d300e2083404295bd191a03342bf858f0b4a0514b068091065e02e4871404f8612083408780d70336035484580f303f6) (q (ReplayFast.packedGroup 6 0x43f201cc039209505562d4962881df024492b852d03ed03764eb93490695015e9668f9680a7015c7ae809101de136c7a7916107d20f4c7728f5b1ea601b45b884ef00a605c416786290d6e1c7c0d080dc80a7015c04880ef074e3d441ad84db22c23b947ae8f4f07d23d6c1e98f5308ea3d5c0298633203a05541498f3b038e3c520aac057012203bc26d91611dca3d747a783d31ea60fa47ad863300a6407413e85b3074e3d441ad84751eae12a41c48f27174e06f40ea934080a7015c04880ef09b63d3c1ad91611dca3d741f48f5b07a63d4c23a8f5708f60e9c7a883890972014c793892704b23cea02bc0911eba055426d8f4f07d20f4c7ad80571ea5055604880ef9eaa3d7412783df28d23d3a02bc4db0b5202448b08ee500da13bc0909628803716dc12d8013819a15fc00981e700ae510c00d9317161d015e0b4801303ce26ac2fc83110b5616042bf80cd00ae172415f828f02aa17b49df81e7057e0a3c0b28207027e5384077874a833b005c1fe413f817a04fa0b2c2012cc64ffc1e1813f88aa04fa0aac61b042e081c1088c15028311549eb40ef9c76120c06080aa80af03bc02b801303ce05a42eb93ff051e1c4c308931d0bda4efc22840ef8026015c14781690b56080410b85ed05220554009405782d2004c0f38311057d004e0b485ab0afe015c00980370b9a03bc0df8141040202449ff934905d206741214141840e16ac02b814081df0694009c16901fa004c2e48057062216ac066831f002e5022009c013022205a4188815b001901d698b809c802701d40b4831108b2004c665407580ae014c9f8405782d20c440b28057002603bc2d5858114de172403a93672c1a1d2c15b8b5c80eb29bc2e482a528b61b84b5192e300ea0ac41598a7b088a29e2077c5cd06a9015e02b80ef037e06960b485cd06220a6a077c057034a05a418881650b56160407785c9074e06dc07e93a70e9607062ec80a101a9015e0b48311054a05a418885cd1b9e00dc0d2820702ca1dd40d680571c7203f40e08109002e1f8c30341a582d20c440b280cd034a074c14281bf0537015c0064285819a05940b48311034a074c077c5d701de29ba0e9c5810afe16dc0d68e130b923a0c71c80fd1bae583444a829b0de235b20d2c169062216042bf81ad034a384c15241a582d20c440d2803701de2ca20d2c169040216dc066931708a64ffc0e9419d8d761ad468f845327fe51ca0c4c20d1c96349a0b4c20d1c9605a4066931b0e4105a60b28581019a5fe4106416582ca164c0d6857f0b02384ca21830b041a347c36341658b26059472b800c82cb0c8c1a7838908b2004a02bc3890222015c0aac1e70bad015e02b83890026044438a845880af0ce400984db0222015cacd917d21ad015e1c481110bae004c26d8057014e0b3c34880fd0ca6516a02bc3890222175c164866d00ad03262db825a80af50dc06440138b6e0e2400985ab04b5004e1c4811102aa079c43d8013037e57cc2c08389192e164c87c8247040201d40528092802721ec1c4943702aa079c088959b00260c2c893401383ce50dcacd930100ae1704106820508e256f448c801307c105561c485d70223044401b80ef071253045ce93df0b5621ea0a3d34511523ca2088c0ef006e0e24a7681470de2183c306819d093616ac2a68ba710f620cc1a783110221051e07797a2824f1c4c2d486b3031104469b3933081df00dc31380cd01de044409393172886598c98d8059040250e2093c1110712049c09086b300b1049e0888059069e0e2407781110f5603343138713006e080410f86ef01e24c5c68382112b1612647964111974e03bc0ad80cd06c103be1c48471006e03bc0ad81112886006c5874111974e03be1c4811109b6081c148838902220d3c02c80370dde136c31387130d6a17b41b1828f006e081c377838908e24b740778147012103be96e80e501ea005c077941d0551044609086b300b200dc081c5a90725001e0d18006811b10f4048408b99ce040c0458a1b022233a404694bf060e2f0c3a3926b19c20cbc5c1408d811a009c114824c822351e4081c74b011b0234607810328f233a2081c08d181e0c1c0458a1b28ee1abc67083030e8e2f0a046c2850656049c66a8ce70cbe04443ca87970efe206c0aa8103011a05a4126415599c21324182410399ce04443ca88410efe1e5c0938cd50cbe0c6c0458a1b031e4b1c5c180df29e2059411c8103020a2f0c0d28c6d19d1049e0458a1b031e339c38581110f2e206c09381a302aa3382093cce702221e5c0938ce70e16206c670808b1436063c0aac47907ae0daa093d401019e339c08887970e9a022c50d815519d24efc4ee850519ba049c048415599ce04443ca8841269a0aec1418b8282231c2c04597811435022e198811119ce01c46708197011614140aa870306d60a8e40f87990051055603884788117022c088c06f181d022e0388ce1006a024421d808b19ba14240668ce9022253f415093b705461bca088c0cd05fa33a2045c09100e2338401a819b022225140aa82a3011633a2151c2ed087608ac126832b119e0a843a5820129b60a8c5c14307a87a11e2045c0910116044408d8a1b17860cdc19d408b81220cec18e833717860c1c607962b01150c1e183855712c90cde08282f527221c44a3c8c0e860b338419b88d4850b) (ReplayFast.packedGroup 6 0x5ec19f939718d210a43a389f682f731bc93582b916dd05be1888204818f030c5f280c728f231c2063c0c317ca049454586f5297e2ebc0f5806f13ee32d404840c38656200466581b1046a065419584890562332c0ea8801041e2dbc063819305de08ec93597e518e21e543c880cd01be1dfc3c281c72ae25e9c5e580c32e2a07ac64b9178818f08d440080c702de0bf4638416fac560c2c348816f02f60b8ca4390310d81030e11c823514622dbcbd0832b09122004012932305f65e0406387950326091c122877f020a5e9c2c4858f0b02007406181b518ba0e0ca4f41b1837e0aec23740c7865606c406381c6836308d440094d918920c242d8966703fa1a641e38c650122114c1709204818f5e841958489100207cc64b8ccb046a0ac4bc087950f261dfc41781bb29b62dbc10b8c7111da1a4418586e30362031c36042178562192c4448c65037a08e46ed94f118b906eebd0832b09120ac4bc087951082332c11a88010b2631c415d828316dd037e01b8125019a071c150800d0b2612240c980df17ca1c1c4e58b53020a08ec0da8bdb0c0619845938be10bfe2f9438380cd038e0f6c5f141b5a9e64ffc0da81eb2f2a187206fc125006e03340e3800d0b26064c082818f054212244e5820f03aa08d4bf28b6f0f2a1e4411d82e50efe1e1406f861d179631740da971503d605aca798c97043e08748a397d12c6e0864987904c83272e5411a8bae824b519410b94530e2e1bf435782ed28ee0af49cb8303052e049441a93ff098607ac0c98c7118e62dcc5d98445051e16520c9c19303762ebc5d88b51088a0a3c72441bb8a4a1d1c0dd828f09150496092829105261d1c0c985250916192c052872c852f31a45b6822f106a2c3210bd4530e2e51dc15e86af08524e5c1818217024a0a44149874718d208bc586429393ee08bc4d94291975e08bc56e421788520af49cb87170606085c37e81d5041e0ee42618b6d03260a3c2af881710261dfc3e6829118e22dcc6268bb32c760a9cab897a72e290a460c98e4916de541c5a8428f899e2da45d4926b18ad0a1603381e10487090c7c08f05092a3dea137c3fb08e606da121c6f91e15019e1218067222109a639c839b08f908f69318c2e842b005c02241d383a602420f1c23d24850736087820c819316ac06441adab5e012c92d4101ab2e002205ac0090202078c37b91dd05ee01342d5804303aa06b42db85f925ca073414389110c5654e4bd18335006a03d418b93610169078e080800903b300d40cc410183b200248ee86f7009a085408081e103c63c2210ac1d5119a4b92080c1d523ba1bdc827804d2266040415f41d983b207be0f091dd1e1201340f1c2751f3107660ea904f23ba1bdc026939d226604061439716805f3c2482781d920b50026134802f02b6013491e94c100123ddc88681e12ce500be01781e3071200247bb85b52682443408081ef0a86454a0f7c02f246e00242da9341247a3ddc88681e1003219cc8df935d252d078e00485d7005e00247bb8269221a078491b878f1a162c92075c0171ac5002600491bf03ce09a401785b529e603acb7f8223192e07cc8a98f770092083c0ea804d0202443448487590ec606e413e923d106637fc94b40eb9eee00248df804d02020a44886400984d23ddc886800927fe0284804820104c647d2004c02f04d23ddc15081e9221a09bc484875925b617049f783890b9a02840f1900900120a140f780eb002e2e1a0f7c02f04d23ddc886826f12121d6496d820f0b6a00940e18599042a176c0f7916684d30a3c886826b04d2098c128923d211a47d48c8960f017e1cbc18492a4851f48dc88691bf009a04041478f7703ce454c01b82bd0a86177c2688ffc8523079c8a983890a850a3e8df9237005e2e748a9910d1eee013408085430712175c03984dd08d6133490441378bd6080409b4285841e07d4036835d22cd00be8869221247616847bb802f03c2012c484875f0e6621ec02e426f8b4248ea132c6932a0a4dc212ac5b704b6165c13242438df2412c24a9116842f445463541bb832606ea0e7c1cf29ad074e0e98feb1dca07c61cd835a83a70e247fa8fef258612ac86b41c793ee08d44ec41bd83e63a920dbc83f0df22e2a0d2c4db0bf9066610d820c82cb438412a913c82c3013407e415783323efa09fc61301ed048e01b804d174e056c585404d809a195435e897f0caa033402686bd02460844106412382d216a409f975f014e05a42d4813f2ebe51149c28655019a013435e82bd03aa048c1c48da1213e18dc31c93a523c2024489f81572fba277c186826f04ae0ec20abc07d0eaa2f1c0b28f88827f195402686b70c7d048e0268169004a16a4238849d2c7e0a62026c1691e3616a40b48da1004a01346fd80352342533432a81d5057a22649df813f024611541c494f30422055c1b98340824700d40918090827f5044026c5a902d23684012813f074a0ea49c28fe5034a075432a82d5019a0d0c0b094f307b2275c92d92812156456c7ca804d250505862d481a50cae18cc32a82bd1fca54940b48160834b05a48d0413f8b5205a409f854f0cad04fe0b494450b5254946d082bd0caa195c9df863302c253cc09f821c82c3029c9d88161227d05a612c86550b5201cc01b82bf01ca3e0c01287130c7e533414b861103e23ee20b2c3d32e4e)))) (q (q (ReplayFast.packedGroup 6 0x3a601280e8826f00944154079804a01e2093c025113104960128e308247009430c4121804a486a081c0251a1d037e0128e70818f009481240b7804a400a05ac02511f502ce7c28afc812f1c241ed402d807a1a8424b802c80eb01d41068f17009a3dc413a810f00f901d603a80971ed60ea47b083891e2e3d340ef826b1ee20f2c6fd8f68812f01d4059820d0f563d847258f6f1e2e02441f483d31eda3d94277930f0242025a059c0750bae136c7b080b31e9a079c00684532fce0244a7983531ff902ce78b82a102aa09ac7b840759e2e01d47b08f6708023dba03acf6f1ece01d4acb80b2812f025c03e40b380fa51a404bc2751ee101d61f38ee6803747bc12f917e800701d400d831106724dd4001407582d200dc06680748037006c02fd74500630444006401b806236dc001801b174d00c60669317006e00c438986b50402017c3089373059e356404e405f8e2600c406681110d6a080401b83631a0e56346fe809700be163c30585f10c5611d41fd920880bf00dc1b1805f00da0f0c978844b0ba9025e2e4800c80bf341cac683630be2017c9c2875280bf00dc23b860f02b2003c58a8379044e300202bc07308d500ce15782b1003100c6019803700621b1c012816d020500ce01881690d8d00c601b8033019a341c98b83110062015c98993cd03a24cc202bc1690067033498b8ba700631c4c01986b300620892019c0252626248400d403182d2056a017d105041a00bc00691011e2e0e743d590fe805f0ea46fe90ff07ce3f02016c3131075003e017802d001e00dca9c8d31041a477437b80150d8500be016802f009a4772017c035001e217a016c02d02c200ba00ac46d002900be007885f005b003c106802d029600fc007891a805b565c004802d0c3e44bc9448db30eba1c8c2ac803324d900b60488037065202d41f49131006e0ca405a83e90a0a025a007c03101865acc01880c7006e00bc05a800f065200b413a947c801f00c401780c70202003cb204031801e00c41a8809100ae017c006839b07b9017e007805f0122025c100803107d245bc2f1803d0c3e47dc6fa803707125c9c00c8649018e4a2a04bc03725120ca40f08f9680bf00c40078381226100c60078037016a00c4130912e806300dc00480b5001e0244194947525123e541c483a50b4206b2016c101005a02d4007861f2156413c8568d1b123d003e0078097006204048544031812e017c1008031001e169c05981e112121d643ae92db0e4642a41a88d8b3006169c1a880370c3e1f44091838924ba254c09c40b39f26025e02f82010062003c30f80971f2e3c2479a81011b16178c1a8803d028e3e2c1ab8553071221d479591851139025e02f814f006e025c6fe8009262e341c04e804d254a1be204bc03100be07842318dfd0011017e018800f005e04041b88f088063003c01b904f02020d440188097018e44cc1038137225a12449044031801e413c08091310402362c86883510bc600dc30f8f1d22422cfc018858b06ae083c8648b9d0721003e048800f018e44c413a928c801f033c0078201029e017c0f780cf029e4c5c07e804d1bfa002417997270712044443d85b5053e0e0a02fd0d10356178c98b803700be013404e405fa25a033c016861f2266125402f8dfd00122cfcb6985f509d24c5202fd133225a3c7498b80cf005a44ac05980b728ea33441d2805f176a446a05bd12d22661254067802d006e187c00496d3013a17d4b8c869f016e1bdcb39400f81860fb400480df1e3a4a8489683652256003c234911a82474c1c178916a81bf09d4063947c805f037c0618123005e04940bb82752159049606f81ee805f048c01b80df012e049413a838b173a00ba092c03702460d4430f80c3003225442d396810eba1c8c1f6813d0c9215c2091c0c70246030a06fc0c301be031c091cf9902460e6c9434123a51a3e640f0817681bf00dc32380df071253b413881230736342405f92428247453c7b38af92c19037e06f809702461f4412f86f7273a0a1c0f08f4282470d44061933707da2c0a06fc35101be048c1358fee824747743e840df812e0d445d38b9d0c8e2b5c3b940978c22037c01b809706a20e9405a811d02b634c47ff84bd0e62591a04bd4c10c2254e469884b708da08340ad8fff012e026c2fb40df8122037ca5680c91f61037e01b8f9d07ca081c0ba83f71b5e16fc83240c784b234c409140c39f8e3bbc81481e101860e6c7e383512e4e1f4426b849109264d1c1f29027205e36747da40c382023ed4061902f04ea3f1a061cfc702023ed412c825d1fc1026605f81f8806701b404c400d818601cc00680c300b2031a006c0c3018e00dc105800d0186031c308803700661c4c476812700364bb49b98d6b18465114100867d295a07044bb4033818600343089267062e598c0199454818f00340ad80c38186049406f8be302de373c06382e706b5037e092816f1b9e031c061835b2cfa5e7a063c0c7024a122438380c302de2d4c665800d01be2fa471e926b172a07cca6c8237040e071c4fd807b053a2f840de93231286163c449416f824a332c0d8800c824b031c092816f02f600641978707045e28e4a5f806f151229844cf810505ea0f6a0bdc12502de031c1178a39297e51e4528416f8466031e0618be5024a2a2c37a94bf175e031c9ff816f18e2) (q (ReplayFast.packedGroup 6 0x2e60ac80f300e222540068091295a068c0ad85670c0202e4201839b072a3bfc91283ef2009056e23896390cd22f240c54159834638e4038819c82a304a407e402d87d200b2028c18100a1001e038800680a7013402940138b52004a053c0a70005050617c872c810f021c2064069887206a2028c05100d104ee405847c812b025426f4133883e0f22077c035038a013415d81e7006e00d406680710336511484980ef0d3a53cc0a040f5806a01cc01b81c481e303349f880fd01c2005c06c40ed86b60c9c0b240eb878a09a419340bb9a6e0adc82940ab856e5fac136904a810b186cbce402f805e43ea02fce4b01d500461f08d01002e00446b1405b84f251f202bc89f0121000e001822900ae000c117802680af013c02f80588083010472580b50266086a027c05f2aca007c41040038006015c027805f00b2076a02bc057009e000c02f8b9d273a510c076948d065a016c042807505663c5404bc05304e23d7a042c19704620794054815115ed016e02f8059009d015e001823100be015c9ba804f1a162bcc047832d02625d144d8800d031e016c2158091010202b439f87b70742093202bc057009f000c02f882126ea4e1c410805f28f2489cab282b9054246340018233032e2b54b61808a8007017c00c804f148a000c0398027088a559403794790542265ca9692268007013c5228821000611040424003800603d451b804f148a065c00c8b9905460432001c82100be000c106404f80be4dd44108d0b147a013c227800f084a0242027c05f26ea20846858a3d011e1c64006804f0122025c06685af01564e8452192b107e5025e02f937501ea208400680910652342c51e8019146e1c2c03880ab274200ccbc0828b0c961e540b180bb0fde55345204085885e003400a8a3c80bf017c1148097019a0214169805f05da01c42358231065a1f1c1598158812f021402f82ed046208a40788073061626c41968adb020a025c2358d0b15e60244212800f089e00c2078c05f045208c404280f100e626c2078c05f045208c404280f100e62bfa078c08500e6017c1598229046202143e3864b0dfe04ecbb6846b1a165d1405d8af3001a2ffc02d842b06d20e7c078413b85da017c04282310f8e192c159822902762ffc05d846b02b33904126413b89961324006974508d503c68fd927b08d6132cba2800c8177039c68587192e8a068cb85862b0bba47b40488007034a11c41a684ab077e13a425c408580be208418783110606489c8c6864b056608cc114874915d249ac56a818f045208cc8c686ff10420ae4078833f16764e1c292808480bf017c05d8821004e0c3c0b440bb80e6017c05580cd01ea0c2405d8687003201c423582ed12ba4822055c9970456267202fc0ab00e6017a00ac44b0029017e055811f2412034409d8d0b00be482407a81ff0346005c33a413ba412034400c864d023e0bb4235870927ce133c28f93d3020e0414b7b8817017629dc3f3830b05ba128a07aca7f0456292a05dca5f045628d2055c82106220c0c09d92270572497c0138821067e541cbab409d851a009a04dc245048e0074ad84063846208cc60c404f883e10ac98e92f1147900ae1948a70803f00dc2bd4015ae8a00ac00780370766018c209804f002a2e9c00f873106e610ec0e2804d0a82060c1f280ab01ba28648a6404f81ce5114a18401f809e00562e183b3006e00ac307801f2886375c04d94551a6254e407e8133062e0052027c063174e0134ba2802b013a013c2a0818307090276094834480c700aca2284692bb900ae307801f006e0274978860f003e03cc07a8037002e00ac05d80bf0136018c5b540bb817600aa0a1c1a1057a4d3201dd2670c1207ea01cc03b05ae00e2094c0dd006a050c86140ef839e495c2ef926b0459037606e80031a0e080410881591bfa03bc1888091009a079c094937726c60e9c1378ffc82530c2c09440ef81ba0c2c00182111a0e03bc2bc824a81df01347e5800c81bb05b406dcdfd012205641088201262e036c18b815b009a00dc077800d06a60a5406e845282b701340778d07006e20fc2bc836e81df173c0f385cd0b8e51149c2821d024a419c7fe40dda7fe3ff206dc159006e341c1008159000e150418b82bb1bfa0244108871f01b64ffc0779257014e177c65b804d02b5036e4eb845501ba036c2c7824926ad05b615e815882b7192c4a741599bfa056c026821102b20c44001826f0e9505660ac816d02de51ec100821102da0c0c0268d07262e153c1259445265e4cf410e9227231a04ecb64864b08c105be03987b082db0564108815f0a81056e0ac821102da056c00185412e46057a0adc21102b201340b683a5074e16d4100816f10e205d4185815b07f64d9c0db4175800e15020b7c82106224d942a0416da62e572c2eb8003053d05a6117899682b337f40268159012208441009317015605b4596933d057205a20b6c0ab02b6268c55781692a320c0c5548a6508761d1a0b4d20928fe1d2a0adc00306221d2a0acc04d02b25464188818282b3024416f82010422056c142815900061d2a0adc2111a0e4c5c6a9804102b6000cb1b890f1041056e18b943302be141a0acc09105be0a143a581831d96502c38c93e2804b009490a414f804a069a08bc025022d00ae012802a829700941014147804a488a09cc0251c25) (ReplayFast.packedGroup 6 0x3340488a7f00ae29dc3428027088a065c0ce85f30c96008202bc02700ae0bb41178a372cca46c2034c06900ae047c18c406980ae0bb4070820480af015c0138197040a038452f806900ae081404f80e1804e07ccb4c4057804e067407083090616267453f864b00ad038652f8027032e027c034c0cd14fe1a1c0348090813f297c013870d07d62672043c739058e274200dc3c50035020e153808280f30c0c357800280e7193c262979080031a1c00086210d51018e9df80f100c65b5c2988095089201cc058809080e71d0c1e082ea80c75b5c26d96d7277e158c07c806300e617b407280e1280214c4a2284a501fa04a435e86b507f601142fc901d126e16040ba819280e75b5c9df807300c61af42988563010e0c4407e9445280203e49c2812900f212940708045026a0fec0c9408789b65b5a031d42b0332021cb6b93bf0a62158c03180b928025252031c16100c61c54a15918316b6024404f8d0709321c82031d3bf2dae018c039827f02e1027e70d8fc504e60d32043d6d7277e158c38a8161230603e407280870e4101660ae93a903fa07ec617815d037e309c22280e313d2522c40a87c90a4a05b4048823d02ce02041fa8ba301860eb434d811b2a4606f402c809f04ee07e4a7941fd83f630bc0ae81bf184e111407189e90a4a01ec095822f17462bfc0de81f32e3e4ffc0678c0504ca06741d692a91a75038e0ae81bf012207ec6178c27032e25a41178aff102a20bc29096671746038c35641fb837e309c0ae8091019a27a41178aff03f6046cb1541fb82ba1c345d197f30bc906fe0df8ba302ba2fdc03889e902ce17fc61741bf82361a6c0ae866f185e08f40ce81812a4606f4b3381fb0a0235f40df83f683f72fdc4f480812e8e304432780d1208219440ff41f7a6fe000a0abc35102ae0e8c1f48d8b21e907be97084f90de2516a0f6c42502c9074e35c877c82eb0af438b836302e9032600685b70936032423881b703ce074c0df81e3260250dc0f641e383c6081a0e9c1b703ce07bc0f385b709360034064809303a6566c0f6ceed01d9074e00680c903ce07b40e941ef94ba03f20f6c5b7093606dc0f381bf014210b452e83d08397000c0b581f50395018e35b80cd0c7e018c140816080c7225c053400f801e018a0aac00f02a902ce00780b283d7003c12a41cf801e073a07fc00f01fd022e007808a804f003c0134053801e014a0e8c00f0581042e007810a838f003c27840af801e02ba0e2c00f093904ce007813280cb003c03241c1801e07da0ddc00f22f906de0078578836b003cbfb41b1801e15420d6c00f289906ae00792568353003c95a41a7801e275a0d2c00f0a9d067e007874a833b003c9714195801e08b20c9c00f1ff9063600795488317003c4124185801e28b20c1c00f2755060600785de82fb003c15a417b801e4f420bac00f0ba505b6007871e82d3003c57e4165801e300a0b1c00f13cd05760078c2a82b7003c612411d801e2e82088c00f183d040e0078b4881eb003c57440f3801e2d0a06fc00f1379031e0078ad4817b003c60c40b9801e114a04ec00f08b1026e0078c928113003c616407f801e2d2a039c00f080a573c298845480d7003c24640618e5e0a1c04d4059801e115201dc00f25c61d2c326891f01a200ec00782330462279a01dc00f013900de00781f71ffa0b142ef4031801e175a00fc06b0111005612b8060801f007c01880b9006e024401d85c9001e3e7442986290c4e000c377805900e603bc0ad86b50d1a037a007c03b002a00dc26d800f0006233408e83790462300201dc0f500e602e41068207006e000c00681f302220c5a018c01f00fe136c05e8015018e00c401d40c78172085201dc07f017a100c01b803b2556000a01dc15d017201fc1068037017a0054a7684db080e100c22683bd018e058c01d8333031613dc08180f2807702f403f80b9041a101c01b803b0005058e20385f682bb02e403f820d09b618a405e8403089a183c00a82cf040e01dc88c82d909de13d47ff84bf01e702e415682c280ff02f400a93db017202f400a800f02ba00dc0c694ed08e201fc25b80bd002a02e4b1c8d9705d6104470080f280ff0134142807e82bb342c05ec0bd0172081a0add7450a810566789807482633fbc04840f392660d1205cc0b90252016405cc0fd006a4762008c0112301025e09889b080a754ac17f81ec805b014c7aa802d09b63d3a029c0911eba107c1f183cd049e3d6c1c78f52805b3d7405c8f15005a025c03a402d9e2a03cc7ad82011e6600b40298f5e81e702e407e8d8b08423d4a05cc35115420242058c0b90142565c08780f3012a40447ce80b901625d141c485551f860e9c0269019069a124497581850f463f5c3fd81e709aa129c254854f274e40ca079c0b9012a02c408795971f3a0e240d180710aaa0e9c026834d15a23f0c0798491200a012c7e1804d15a2406cad740f384be150c0ac80f310ce2c147e8415987a65c9c7ea8fdf03aa13aa079d007200a402c02584a90c5e135446f87f68173043cacb8ee88163043c05883a9079d02560ac8091001a025405c810f295a02c4774839b02fa214c079815d033d03ce7e1804d069a15840d1867b00a20a2494940b9812a003404896a30dc652b443d8f9d000e1b7204ac00d034602e47f294ad10f616d423896390129))) (q (ReplayFast.packedGroup 6 0x1ac030806f040a07cc0d2960c80df103c0f0807480c30184008800f03990186007806080d7004402f800f03aa018410281f30576540a030cad10072103c3b381b300ea01f43af87a5278e13ea008c05f001e392c10281f304f6004202fc00300be003c0308153009a0aec973406183aa017c007804d15a2079c035972700c209c47c0854322a90186b93804d15a2018403a406b80be01ac1c481b72d0d01ae0ea805f001e0134207876709f6118c03a405f8006017c00781e901fa02fc364820c80bf000c00781e90b6e01ac31c8e770592592c02f80fc80d7003c26383e080c3150c8a5400f82a60584007405b8b5205ea007c15101fa016c007802903aa0784030806a801f03f41c4816f00b603f41c4803103aa003c1cd81e7040e28041fd855b032653cc6dd400f8486003c09e8ede80d7075c22f81dc805300a4b93405b81fa2b4402d80710712150c03781e700d501c607e8ad100b624243ac876303c200c40f3806f009205bc01881e7040e28041fd8193126a06dc10382d1048e09f40f1820f037101be8aa827520b1016e78282751f01015e0f081df00590156069809080a709d43e7402984a605dc2704027a97e0006001800128ee009c57f80910002018c0598b010aaa00a404b852d0bf500a6013800100c62c0404880290aaa215c3a68097010214b4180812c805309340008555004e034404b4001804e00a400082ed00a605a43868055062a0c2c4d883eb00e5000601480010052009c001805302d22c0402b824d099e1934b5f88171082020c56482bb21d2053c6fc40538052014c02d4029804e2bec03c802880b72d1402b8054804f08d4126805b00fe018c079806f01be009c081406f80b6033403f405b8d3e000c02d80c70576015456980f280b7040c155869f00aa03cc03880df2dce1e544208282805300a4037805580aa016a037c00300e651dc0378029168e03cc4dd8167163501ce07a8073046a2b6a039caeb00e601545739477000501ce575806315ce014c0e7405b80022d3202cc04d1da9015e014818080ab014c0008b01046a01fa029c001005201bc4e0800306422bb40828709057a55941769391164100a638b94530005009e2678b2a800300040378181000201bc02980010d3e15540b4818d004e0ac4014949a80a700040cb8003088a014c02a819b006a411c724819480ab01bc0004053899e0932014c1af0315000601489bf00a601543258815105e204c06f870300060c840a186af135e26e4176865f0001015606f800306fe050c4dc4053a89e037a014c091032e000c21d8081021a04ac40a881f105e1e64014805303020c8457540538be614942fd40298006040c07a8029064205a2021c04302aa06dc07e804100a606a45698a5c80a7021c09d83990019010e20f8041075616d402185cd00a6069c20f8041075616d402185810b9a16a40298e3902f203f41ba837700aa0c44181932f2c1a4cf407681db05b5015600194f30c36004c8514053a6ca12149f88ad3070e0154a7981c68087107c02083ab0b6a38e40bc80fd0086018c9b293f11fca5a8c5698317070e1b8ca6c80f71b16107c0dd81308087107c71c817901fa069c0218201112a4ffc05387688087107c02083ab0362069c1bb8043027203f400b938d040e07a40298069016e053c11f80912b664002029c08501fe566c08480248087107c07e8e3902f2069c020813f077622540bf809080834f6c0208059074a0ea42d5804306720c0c1a88e3901fa4cbc08082f70caa540c0a3813280874f6c02d8059074a0ea41a881791c7203f4021810105ee3804039807706b6014c0a2805708360b2c0f44077a7b60ea402c805b01fa01cc1a88101008638e40bc83a50b56074407f812119b2105c12080771aa6081a039c179050204da034c113022d016e02c85ab02f638e40fb40418082083202cd3db0752013402c805b03b2217a02dc059009a4f6c1d483510252040402d405980b204a40204059a7b60ea41d2804d1df20bdc10396470152029477584471dee3bc46ed872f0c4612a410981ad0135015e26d9534805f02ec1ad402b8056098c133911707363c92015c075073600bc13591fe804f01fc17e8168804308c411a8026801f3ea478682751e45001e0038233001d004e009817a801f00840b181af0042058c066815d017a197c01081630116003c0ad81970112576c01a819b054250840be40218116003c0ae818302b60084003851f099e37bc40b88410fce065c15980d10c9a1dc42518679017a116c32e938a8043003c04681b502b5003e010800f012900860af80fc801f0244038800f00c6001c01580210466001a010c02113c6058c044816502220574040818f0dfe023c39b8107075e200c402880910821d043e587d30e9e02b41fa83ff2ada079436c86a30ced00ae2248063001e12d2010c43d03d9003e00781a3269a003c010929509d23f941d3956a8043003c0738020801f003c0ce4021982a02c49f8400f8042018c0038187001e067c2f980728043018c044807102c614b4040818f017a001c04580590dfe13143248141023a000cb328655056640ec06d835a800f008453c8071004229e40318a7f004e067453880070be6018c3259790800f009c0108a7900c629fc53885f3248206745398649098a29d40038655208100860158069133a) (q (ReplayFast.packedGroup 6 0x27403b4003800e0014000800d008206dc0e280032d0e006a001d0e90056000a003c0090002001c0064009801200040068005008203240f3807704025a94005940701322b4c997816c8013000400681e9008201dc2da825b1ba204a40534005800a01040008077001900160008011001e000423880410026002403a8a1f025200140398090800b027405c85630ac2102420580048027000402083d1001a00bc001839b0155003e000800f002301340aa400f8002081c1068471036e010400781e70012405c03a92431402008c00e8051011e0222007c001019207a2004c0010019001e0208074800700b40f8805e8003002400081e90006001c00480170002514c0468021004900260018007034a00249978a5c8013000c00b8001009e001c0d088f11c724e04012934300de072a003c0070002052c0c440078006033c176800100820e240bc8043000e00542e68009001e01a403c80b700fa060c008807b04025b74051830b224e031c03f810500a600f402b804b2f1a21ca008c0010006010c00380150b9a003c0348009040e088403f8053014200fa007c0090002000c0218007002a173471c8179019e0bb402080b3015e2e3c03882350b1e270c007807b04025b7400f80c50de21b8c375830b2a0600446fd9747024649e489a809680231afc8c28644801f00040018043000e02cc00a81e902f2005c10380fb01860124014809f074e540c27981d30859002600080030086001c00a85cd0b8e4e040bc801705da018c56993f1062e02cc06280af016a00a409280c3015a08d4380806d02320244007807b138617cc0c78033007a08243398c20800f01041c4802d00aa017c02c8009230e167c41b83a70f4e0184008873503aa299c003400381fa0006000804d0082000c00b814500264dd41068ed5008e00d4952817301820cf415e80b10dc2022c9c580928027000c00b8001009a0104181830f0622036415c82bd018202c4045823300322954557926b14c9000e009804d0e42000415e81a50006009cb6f401380020c3c06e8041000201141038333019a016c9f640018002073400080350002005c020804d0026020406c80c10161004e00080130b9a079c00b8041009a021405e8095062e0804031810b0121004e001801300020afc0038017009a010405d815301d21bc404d80c10162032a009c0030002004c08780c2800303bc01d8039009a1c8402081e700ce08342e682a1057651149918037017e0004042807100d6049c1228b5b26b2045405240398082013401d81d503ce019c2e6944500720204038806b00ca18f43718201010d00e6020803915a20e24b64883f06b21e9c39a805d0152020c1d3909c8077013401d40cd857a000a049c2330e61021e0488093010e44948bb92dc814f021c04840a5811608d42734049814e02a40528048819708d4045400183220002034c069000100260048156806f083c01b4003841e000a027c20f009d019e0048066818f083c0e740c3a4ce000205fd5a3000102f61928000817705ac00040b7841e0702059c20f037502c600488e8815b032c00040a780125ad2051c20f0355027e9d680008137484c000409780124caa04ac4af0001024e0048d22811f083c8f2408d841e3bca044c7b90001021e0048fc2810b53cc000408380122d5a040c20f032501fe107818a80fb083c0c24079841e060203bc0092da501d6004969e80e70024885407183860002037d2af000101ae111800080cb08740004061801243b202fc00921d5016e0fa800080b3002487840578012444202ac00921ed014e0048f1e80970024869404980123b8201fc0091f9100f6004913a806700248a1402983e60002010c65b0001007e9708000802b00cc0034011801200b487682cd21d5003e9c483168013004400480fd1c7205e400b8015262e003a00ac0090022007c71c8041041a00542d4805b03ed007e0048056801f246c10080030022003c0f740098022000c0488021003201040268031071200a40878035040e00240f99727003e193415c9361069a4cf496e4029802200c41c4804d008200840078721107e04a401440218122003c0f08021009a043c7a0844700820fb49f44021809a003c0f0812e803f008400340098712003c0268ad127d20154ad780a3009600241d39634803719040ac839b1da900460ea800f002207a400d80fd230200f401f80d71235006e00d81d5002207a40208015007a00fc0a482010502007a01ec041001e0124128803d00a63b8c04840539b661d7c39980411b72003c02991d7014202a47ee80650185014e00780a11fc500f6007803d1e7d01262d481ea807b02847ed401b802203f200ac00f078a072409d808706b6118c85997a9002900460ea800f0036010402681e7002219040ac8ad11dae242401e80490ebe0164399839b00b9006e094804d001e006c7e680a11e81006e00d81d50082013400b800f00a64fa4223813d01aa030401a80d880a70754020801b009a005c0078053029a024402f83ed2922118ca04905e80a70134020800f00a601841f483ed11d50186007919507de0152029c04103aa01340298ccf00bf028402ac00f232d014e026800f0142524200dc129001e013402988d3123e097c02a8faa802b003c049801b01d605dc0434011801e09c400a400f80820044026805f001e) (ReplayFast.packedGroup 0 0x40188001001a010400180630002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36636 : (runProg 6 (evenMask 217) (s36636,get4 s36636 0) p36636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h8 h24 h26 h68 h72 h76 h82 h86 h88 h90 h102 h106 h108 h116 h118 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36636 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3735,(R Z6990 u118 118),(R u1 Z3 1)⟩,⟨(R u86 Z1110 86),(R Z5159 u102 102),Z7698,(R u86 Z1110 86)⟩,⟨Z2002,Z5728,Z2002,Z2002⟩,⟨(R u63 Z2811 63),(R Z6286 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u8 Z262 8),Z4176,(R Z7123 u108 108),(R u8 Z262 8)⟩,⟨Z1363,(R Z5268 u102 102),Z7819,Z1363⟩,⟨Z2141,(R Z5795 u102 102),Z2141,Z2141⟩,⟨Z3124,Z6587,Z3124,Z3124⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4518 u102 102),(R (R Z7243 u82 82) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u26 Z1519 26),Z5463,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2345,Z5865,Z2345,Z2345⟩,⟨(R u63 Z3266 63),(R Z6736 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4698,Z7577,(R u79 Z751 79)⟩,⟨Z1813,(R Z5624 u102 102),Z1813,Z1813⟩,⟨(R u113 Z2527 113),(R Z6096 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3578,(R Z6847 u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3773,Z7012,(R u65 Z27 65)⟩,⟨(R Z1179 u88 88),Z5178,Z7734,(R Z1179 u88 88)⟩,⟨Z2032,(R Z5745 u124 124),Z2032,Z2032⟩,⟨(R u24 Z2863 24),Z6418,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4242,(R Z7147 u108 108),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1394,Z5288,Z1394,Z1394⟩,⟨Z2158,(R Z5811 u102 102),Z2158,Z2158⟩,⟨Z3194,Z6627,Z3194,Z3194⟩⟩,⟨⟨Z688,Z4552,(R Z7265 u82 82),Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5480 u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2362,(R Z5979 u68 68),Z2362,Z2362⟩,⟨Z3317,(R (R Z6760 u68 68) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5064 u102 102),(R Z7613 u108 108),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1844 u52 52),Z5660,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u49 Z2548 49),(R Z6150 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3635,(R (R (R Z6876 u68 68) u108 108) u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7036 u118 118),(R u65 Z68 65)⟩,⟨Z1277,Z5216,Z7755,Z1277⟩,⟨(R u8 Z2048 8),(R Z5761 u106 106),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u113 Z2956 113),Z6496,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4356,(R Z7176 u82 82),(R u65 Z441 65)⟩,⟨Z1447,Z5309,Z1447,Z1447⟩,⟨Z2243,Z5827,Z2243,Z2243⟩,⟨(R Z3225 u118 118),Z6672,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z710,(R (R Z4596 u102 102) u106 106),(R Z7289 u82 82),Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5501 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6022 u68 68) u118 118),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3395,(R Z6809 u68 68),Z3395,Z3395⟩⟩,⟨⟨Z949,Z5101,Z7646,Z949⟩,⟨(R Z1919 u102 102),(R Z5679 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2636 113),(R Z6196 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3666,(R Z6906 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3884,Z7097,(R u1 Z200 1)⟩,⟨(R u26 Z1298 26),Z5248,Z7786,(R u26 Z1298 26)⟩,⟨Z2105,Z5778,Z2105,Z2105⟩,⟨(R u63 Z3025 63),Z6543,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4464 u124 124),(R (R Z7222 u82 82) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1493,Z5446,Z1493,Z1493⟩,⟨Z2312,(R Z5847 u106 106),Z2312,Z2312⟩,⟨(R u127 Z3249 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4648,Z7416,(R u15 Z730 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5605,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2494,Z6060,Z2494,Z2494⟩,⟨Z3496,(R Z6829 u68 68),Z3496,Z3496⟩⟩,⟨⟨(R u24 Z982 24),Z5142,Z7672,(R u24 Z982 24)⟩,⟨Z1937,Z5712,Z1937,Z1937⟩,⟨(R u49 Z2706 49),(R Z6220 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3703,Z6964,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3741,Z6994,(R u1 Z8 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z5163 u102 102) u124 124),Z7708,(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2009,(R Z5732 u106 106),Z2009,Z2009⟩,⟨(R u63 Z2826 63),Z6311,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4194,Z7128,(R (R Z295 u72 72) u102 102)⟩,⟨Z1370,Z5273,(R Z7828 u118 118),Z1370⟩,⟨Z2146,(R (R Z5799 u102 102) u106 106),Z2146,Z2146⟩,⟨(R u63 Z3140 63),Z6603,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4526 u106 106),(R Z7248 u82 82),(R u15 Z634 15)⟩,⟨(R u86 Z1534 86),Z5467,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2350,(R Z5886 u82 82),Z2350,Z2350⟩,⟨(R u63 Z3270 63),(R Z6741 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4712,(R Z7583 u108 108),(R u79 Z755 79)⟩,⟨Z1818,Z5639,Z1818,Z1818⟩,⟨(R u113 Z2531 113),(R Z6104 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3593,(R Z6855 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3814,(R Z7017 u108 108),(R u65 Z32 65)⟩,⟨(R u24 (R u8 Z1188 8) 24),Z5187,Z7740,(R u24 (R u8 Z1188 8) 24)⟩,⟨Z2036,Z5749,Z2036,Z2036⟩,⟨(R u116 Z2902 116),(R Z6431 u108 108),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4252,(R Z7153 u108 108),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1399,(R Z5294 u106 106),Z1399,Z1399⟩,⟨Z2191,(R Z5815 u102 102),Z2191,Z2191⟩,⟨Z3199,Z6638,Z3199,Z3199⟩⟩,⟨⟨Z694,Z4560,(R Z7271 u82 82),Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5485,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2366,(R Z5990 u68 68),Z2366,Z2366⟩,⟨Z3324,(R Z6769 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5071 u124 124),(R Z7623 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u116 Z1856 116),(R Z5665 u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6166,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3642,(R (R Z6883 u68 68) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R Z7042 u82 82),(R u1 Z91 1)⟩,⟨(R Z1285 u90 90),(R Z5220 u124 124),(R (R Z7761 u108 108) u118 118),(R Z1285 u90 90)⟩,⟨Z2061,Z5765,Z2061,Z2061⟩,⟨Z2977,Z6512,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z450 65),(R Z4364 u124 124),(R Z7181 u82 82),(R u65 Z450 65)⟩,⟨Z1468,Z5432,Z1468,Z1468⟩,⟨Z2248,Z5831,Z2248,Z2248⟩,⟨(R Z3229 u118 118),(R (R Z6683 u108 108) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z714,(R Z4606 u102 102),Z7331,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5506 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6028 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3454,(R (R Z6816 u68 68) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z961,Z5127,Z7651,Z961⟩,⟨Z1925,Z5693,Z1925,Z1925⟩,⟨(R u116 Z2685 116),(R Z6203 u82 82),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3672,(R (R Z6912 u82 82) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4124,(R Z7102 u108 108),(R u65 Z225 65)⟩,⟨(R u26 Z1302 26),Z5254,Z7797,(R u26 Z1302 26)⟩,⟨Z2121,Z5783,Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z6555,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4476,(R Z7227 u82 82),(R u79 Z550 79)⟩,⟨Z1497,Z5451,Z1497,Z1497⟩,⟨Z2326,(R Z5851 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3253 127),(R Z6721 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4660 u106 106),(R Z7456 u108 108),(R u15 Z735 15)⟩,⟨Z1770,(R Z5610 u106 106),Z1770,Z1770⟩,⟨(R Z2503 u108 108),Z6067,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3506,(R Z6833 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z5146 u124 124),(R (R Z7680 u108 108) u118 118),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1941,Z5716,Z1941,Z1941⟩,⟨(R u113 Z2739 113),(R Z6230 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3713,Z6970,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z6999 u118 118),(R u65 Z19 65)⟩,⟨(R u24 Z1130 24),Z5168,Z7717,(R u24 Z1130 24)⟩,⟨Z2016,(R (R Z5736 u106 106) u124 124),Z2016,Z2016⟩,⟨(R u127 Z2841 127),Z6334,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4210,(R Z7132 u108 108),(R u15 Z320 15)⟩,⟨Z1381,(R Z5277 u102 102),(R (R Z7835 u108 108) u118 118),Z1381⟩,⟨Z2150,(R Z5803 u102 102),Z2150,Z2150⟩,⟨(R u127 Z3154 127),(R Z6611 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4536,(R (R Z7252 u82 82) u108 108),(R u79 Z648 79)⟩,⟨(R u86 Z1541 86),(R Z5471 u124 124),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2354,(R Z5959 u68 68),Z2354,Z2354⟩,⟨(R u63 Z3274 63),(R (R Z6748 u68 68) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4726,Z7590,(R u15 Z761 15)⟩,⟨Z1823,(R Z5650 u124 124),Z1823,Z1823⟩,⟨(R u113 Z2535 113),Z6130,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3614,(R Z6862 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R Z7022 u108 108),(R u1 Z39 1)⟩,⟨(R u24 (R u8 Z1199 8) 24),(R Z5192 u124 124),Z7744,(R u24 (R u8 Z1199 8) 24)⟩,⟨(R u8 Z2040 8),(R Z5753 u102 102),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u49 Z2932 49),Z6454,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4328,(R Z7158 u108 108),(R u1 Z414 1)⟩,⟨(R u26 Z1407 26),Z5299,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2214,(R Z5819 u106 106),Z2214,Z2214⟩,⟨Z3209,(R Z6648 u118 118),Z3209,Z3209⟩⟩,⟨⟨Z702,Z4572,(R (R Z7276 u82 82) u118 118),Z702⟩,⟨Z1629,(R Z5489 u106 106),Z1629,Z1629⟩,⟨Z2377,(R Z6003 u68 68),Z2377,Z2377⟩,⟨Z3352,(R Z6778 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5091,Z7633,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1892,(R Z5670 u124 124),Z1892,Z1892⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6174 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3649,Z6891,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R Z7047 u82 82),(R u65 Z127 65)⟩,⟨(R u26 Z1290 26),Z5237,(R Z7768 u118 118),(R u26 Z1290 26)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5769 u106 106),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R (R Z3012 u106 106) u124 124),Z6519,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u26 Z478 26),Z4428,(R Z7195 u82 82),(R u26 Z478 26)⟩,⟨Z1478,Z5437,Z1478,Z1478⟩,⟨Z2256,Z5836,Z2256,Z2256⟩,⟨(R u63 Z3235 63),(R Z6694 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z718,(R (R Z4616 u102 102) u124 124),Z7352,Z718⟩,⟨Z1712,Z5588,Z1712,Z1712⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6035 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,(R Z6820 u68 68),Z3460,Z3460⟩⟩,⟨⟨Z967,Z5134,Z7659,Z967⟩,⟨Z1929,(R Z5700 u124 124),Z1929,Z1929⟩,⟨(R (R u116 Z2694 116) u124 124),(R Z6210 u82 82),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,⟨Z3683,Z6922,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4146,Z7111,(R u65 Z233 65)⟩,⟨(R u26 Z1306 26),(R Z5259 u102 102),Z7802,(R u26 Z1306 26)⟩,⟨(R Z2131 u106 106),Z5787,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3083,(R Z6564 u118 118),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z557 79),Z4492,(R Z7231 u82 82),(R u79 Z557 79)⟩,⟨Z1503,(R Z5455 u102 102),Z1503,Z1503⟩,⟨Z2330,(R Z5855 u124 124),Z2330,Z2330⟩,⟨(R u127 Z3257 127),(R Z6725 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4678,(R Z7472 u118 118),(R u79 Z743 79)⟩,⟨Z1789,(R Z5615 u124 124),Z1789,Z1789⟩,⟨(R u49 Z2510 49),Z6079,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3536,(R Z6838 u68 68),Z3536,Z3536⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5150 u106 106),Z7688,(R Z1048 u22 22)⟩,⟨Z1945,(R Z5720 u102 102),Z1945,Z1945⟩,⟨(R Z2750 u118 118),Z6246,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3721,Z6976,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R Z7007 u118 118),(R u65 Z23 65)⟩,⟨Z1171,(R Z5174 u106 106),(R Z7726 u108 108),Z1171⟩,⟨Z2027,Z5740,Z2027,Z2027⟩,⟨(R u127 Z2850 127),Z6402,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4222,Z7138,(R u79 Z344 79)⟩,⟨Z1389,(R Z5281 u102 102),(R (R Z7844 u108 108) u118 118),Z1389⟩,⟨Z2154,(R Z5807 u102 102),Z2154,Z2154⟩,⟨(R u127 Z3165 127),(R Z6622 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4544,(R Z7257 u82 82),(R u79 Z659 79)⟩,⟨Z1553,(R Z5475 u102 102),Z1553,Z1553⟩,⟨Z2358,(R Z5966 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3298 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z768 15),Z5060,Z7596,(R u15 Z768 15)⟩,⟨Z1831,Z5655,Z1831,Z1831⟩,⟨(R u113 Z2540 113),Z6139,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3619,(R Z6868 u68 68),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R (R Z7029 u108 108) u118 118),(R u1 Z43 1)⟩,⟨Z1235,Z5212,Z7750,Z1235⟩,⟨Z2044,(R Z5757 u102 102),Z2044,Z2044⟩,⟨(R u113 Z2947 113),(R Z6476 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4344 u106 106),(R Z7166 u108 108),(R u1 Z426 1)⟩,⟨(R u76 Z1426 76),Z5304,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2237 u108 108),Z5823,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3216,Z6659,Z3216,Z3216⟩⟩,⟨⟨Z706,(R Z4584 u124 124),(R (R Z7283 u82 82) u108 108),Z706⟩,⟨(R Z1654 u88 88),(R Z5493 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6011 u68 68) u108 108),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3378,(R Z6792 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z938,Z5096,Z7642,Z938⟩,⟨Z1897,(R Z5674 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2632 113),(R Z6190 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3656,(R Z6899 u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3879,Z7058,(R Z139 u68 68)⟩,⟨(R u26 Z1294 26),Z5243,(R Z7777 u108 108),(R u26 Z1294 26)⟩,⟨(R (R Z2082 u72 72) u102 102),Z5774,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6532,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4456,(R Z7216 u82 82),(R (R Z510 u90 90) u106 106)⟩,⟨Z1482,Z5442,Z1482,Z1482⟩,⟨Z2295,(R Z5842 u106 106),Z2295,Z2295⟩,⟨(R u63 Z3241 63),Z6699,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z723,Z4634,(R Z7378 u108 108),Z723⟩,⟨Z1736,(R Z5601 u106 106),Z1736,Z1736⟩,⟨Z2476,Z6054,Z2476,Z2476⟩,⟨Z3488,(R (R Z6824 u68 68) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z973,Z5138,(R Z7665 u118 118),Z973⟩,⟨Z1933,(R Z5708 u102 102),Z1933,Z1933⟩,⟨(R (R u116 Z2699 116) u124 124),(R (R Z6215 u82 82) u108 108),(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩,⟨Z3690,Z6959,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z244,Z4160,Z7119,Z244⟩,⟨(R u26 Z1313 26),Z5264,(R (R Z7810 u108 108) u118 118),(R u26 Z1313 26)⟩,⟨Z2137,(R Z5791 u102 102),Z2137,Z2137⟩,⟨Z3094,Z6571,Z3094,Z3094⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4508 u124 124),(R Z7237 u82 82),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1510,Z5459,Z1510,Z1510⟩,⟨Z2340,Z5859,Z2340,Z2340⟩,⟨(R u127 Z3261 127),(R Z6730 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4688 u124 124),Z7569,(R u79 Z747 79)⟩,⟨Z1799,(R Z5619 u102 102),Z1799,Z1799⟩,⟨(R u49 Z2522 49),Z6087,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3566,(R Z6842 u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u86 Z1057 86),(R Z5155 u124 124),(R Z7692 u108 108),(R u86 Z1057 86)⟩,⟨Z1978,(R Z5724 u102 102),Z1978,Z1978⟩,⟨(R Z2777 u22 22),Z6262,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3726,Z6981,Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,Z6991,(R u1 Z4 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5160 u102 102),(R Z7700 u108 108),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2004,Z5729,Z2004,Z2004⟩,⟨(R u63 Z2814 63),Z6290,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z272 u22 22),Z4180,Z7124,(R Z272 u22 22)⟩,⟨Z1364,Z5269,(R Z7823 u108 108),Z1364⟩,⟨Z2142,(R (R Z5796 u102 102) u106 106),Z2142,Z2142⟩,⟨(R u63 Z3126 63),Z6588,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z618,(R Z4520 u102 102),(R Z7244 u82 82),Z618⟩,⟨(R u86 Z1528 86),(R Z5464 u102 102),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2347,(R Z5869 u124 124),Z2347,Z2347⟩,⟨(R u63 Z3267 63),(R Z6737 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4704 u124 124),Z7578,(R u79 Z752 79)⟩,⟨Z1814,(R Z5635 u106 106),Z1814,Z1814⟩,⟨(R u113 Z2528 113),Z6098,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3579,(R Z6849 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3810,(R Z7014 u118 118),(R u65 Z28 65)⟩,⟨(R Z1180 u88 88),Z5179,(R Z7736 u108 108),(R Z1180 u88 88)⟩,⟨Z2033,Z5746,Z2033,Z2033⟩,⟨(R u24 Z2875 24),Z6423,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4246 u124 124),Z7148,(R u8 Z366 8)⟩,⟨(R u26 Z1395 26),Z5289,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2159,(R (R Z5812 u102 102) u124 124),Z2159,Z2159⟩,⟨Z3195,Z6631,Z3195,Z3195⟩⟩,⟨⟨Z689,(R Z4554 u102 102),(R (R Z7267 u82 82) u108 108),Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5481 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2363,(R Z5980 u68 68),Z2363,Z2363⟩,⟨Z3318,(R (R (R Z6762 u68 68) u82 82) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5066 u106 106),Z7614,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1845,(R Z5661 u124 124),Z1845,Z1845⟩,⟨(R u49 Z2549 49),(R Z6151 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3637,(R (R Z6877 u68 68) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R Z7037 u82 82),(R u65 Z70 65)⟩,⟨Z1280,Z5217,(R Z7757 u118 118),Z1280⟩,⟨(R u8 Z2049 8),Z5762,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u113 Z2958 113),Z6500,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4358,(R Z7177 u82 82),(R u65 Z446 65)⟩,⟨Z1452,(R Z5310 u124 124),Z1452,Z1452⟩,⟨Z2244,Z5828,Z2244,Z2244⟩,⟨Z3226,(R Z6674 u108 108),Z3226,Z3226⟩⟩,⟨⟨Z711,(R Z4600 u102 102),(R (R Z7292 u82 82) u118 118),Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5503,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2401,(R (R Z6023 u68 68) u118 118),Z2401,Z2401⟩,⟨Z3420,(R Z6811 u68 68),Z3420,Z3420⟩⟩,⟨⟨Z950,Z5116,(R Z7647 u108 108),Z950⟩,⟨(R Z1920 u102 102),(R Z5690 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2679 116),(R Z6198 u82 82),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3668,(R Z6907 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3885,Z7098,(R u1 Z201 1)⟩,⟨(R u26 Z1299 26),(R Z5249 u102 102),(R Z7787 u108 108),(R u26 Z1299 26)⟩,⟨Z2107,Z5779,Z2107,Z2107⟩,⟨(R u63 Z3037 63),Z6547,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4468,(R Z7223 u82 82),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1494,(R Z5447 u106 106),Z1494,Z1494⟩,⟨Z2316,(R (R Z5848 u106 106) u124 124),Z2316,Z2316⟩,⟨(R u127 Z3250 127),(R Z6718 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4652 u106 106),Z7422,(R u15 Z731 15)⟩,⟨(R Z1761 u102 102),(R Z5606 u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2495,Z6062,Z2495,Z2495⟩,⟨Z3498,(R Z6830 u68 68),Z3498,Z3498⟩⟩,⟨⟨Z984,Z5143,(R Z7673 u108 108),Z984⟩,⟨Z1938,Z5713,Z1938,Z1938⟩,⟨(R u49 Z2707 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3704,(R Z6966 u108 108),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3742,Z6995,(R u1 Z9 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z5164 u102 102),(R Z7710 u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2010,(R Z5733 u106 106),Z2010,Z2010⟩,⟨(R u127 Z2834 127),Z6318,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,Z4204,Z7129,Z300⟩,⟨Z1371,Z5274,Z7829,Z1371⟩,⟨Z2147,(R (R (R Z5800 u102 102) u106 106) u124 124),Z2147,Z2147⟩,⟨(R u127 Z3151 127),Z6604,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4528 u106 106),(R Z7249 u82 82),(R u79 Z645 79)⟩,⟨(R u86 Z1535 86),Z5468,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2351,Z5915,Z2351,Z2351⟩,⟨(R u63 Z3271 63),(R (R Z6743 u68 68) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4716 u124 124),Z7584,(R u79 Z757 79)⟩,⟨Z1819,Z5640,Z1819,Z1819⟩,⟨(R u113 Z2532 113),Z6106,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3595,(R Z6856 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,Z7018,(R u65 Z34 65)⟩,⟨(R u24 (R u8 Z1190 8) 24),Z5189,Z7741,(R u24 (R u8 Z1190 8) 24)⟩,⟨(R u8 Z2037 8),(R Z5750 u124 124),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6432 u108 108),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u24 (R u8 Z373 8) 24),Z4318,Z7154,(R u24 (R u8 Z373 8) 24)⟩,⟨Z1401,(R Z5295 u106 106),Z1401,Z1401⟩,⟨Z2205,(R (R Z5816 u102 102) u124 124),Z2205,Z2205⟩,⟨Z3200,Z6639,Z3200,Z3200⟩⟩,⟨⟨Z695,(R Z4562 u106 106),(R Z7272 u82 82),Z695⟩,⟨Z1606,(R Z5486 u124 124),Z1606,Z1606⟩,⟨Z2367,(R Z5991 u68 68),Z2367,Z2367⟩,⟨Z3326,(R Z6772 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5072,(R Z7626 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5667,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6168,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3644,Z6888,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R Z7043 u82 82),(R u1 Z92 1)⟩,⟨(R Z1286 u90 90),Z5221,(R Z7762 u108 108),(R Z1286 u90 90)⟩,⟨Z2062,(R Z5766 u124 124),Z2062,Z2062⟩,⟨(R u26 Z2978 26),(R Z6514 u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R (R Z7183 u82 82) u108 108),(R u65 Z452 65)⟩,⟨Z1469,(R Z5434 u102 102),Z1469,Z1469⟩,⟨Z2250,Z5832,Z2250,Z2250⟩,⟨(R u63 Z3232 63),(R Z6686 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,(R Z4608 u102 102),Z7343,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5507,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6030,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3455,(R Z6817 u68 68),Z3455,Z3455⟩⟩,⟨⟨Z964,Z5128,Z7653,Z964⟩,⟨Z1926,Z5694,Z1926,Z1926⟩,⟨(R u116 Z2686 116),(R Z6204 u82 82),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3675,(R Z6913 u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4130,(R Z7105 u118 118),(R u65 Z226 65)⟩,⟨(R u26 Z1303 26),Z5255,(R Z7798 u108 108),(R u26 Z1303 26)⟩,⟨Z2125,(R Z5784 u124 124),Z2125,Z2125⟩,⟨(R u127 Z3062 127),Z6556,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4480 u102 102),(R Z7228 u82 82),(R u79 Z551 79)⟩,⟨Z1499,(R Z5452 u124 124),Z1499,Z1499⟩,⟨Z2327,(R (R Z5852 u106 106) u124 124),Z2327,Z2327⟩,⟨(R u127 Z3254 127),(R Z6722 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4664 u106 106),Z7461,(R u15 Z737 15)⟩,⟨Z1786,Z5611,Z1786,Z1786⟩,⟨Z2504,Z6070,Z2504,Z2504⟩,⟨Z3517,(R (R Z6834 u68 68) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z1023,Z5147,(R Z7681 u108 108),Z1023⟩,⟨Z1942,(R Z5717 u102 102),Z1942,Z1942⟩,⟨(R u113 Z2743 113),(R Z6231 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3716,Z6972,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,Z7000,(R u65 Z20 65)⟩,⟨Z1155,Z5169,(R Z7718 u108 108),Z1155⟩,⟨Z2022,(R Z5737 u106 106),Z2022,Z2022⟩,⟨(R u127 Z2846 127),(R Z6342 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4212,Z7133,(R u79 Z340 79)⟩,⟨Z1382,(R (R Z5278 u102 102) u106 106),(R Z7836 u108 108),Z1382⟩,⟨Z2151,(R Z5804 u102 102),Z2151,Z2151⟩,⟨(R u127 Z3162 127),Z6614,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4538,(R Z7253 u82 82),(R u79 Z656 79)⟩,⟨Z1542,Z5472,Z1542,Z1542⟩,⟨Z2355,(R (R Z5962 u68 68) u82 82),Z2355,Z2355⟩,⟨(R u127 Z3292 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4728,(R Z7592 u108 108),(R u15 Z762 15)⟩,⟨Z1825,(R Z5652 u124 124),Z1825,Z1825⟩,⟨(R u113 Z2536 113),Z6131,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3615,(R (R Z6864 u68 68) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R Z7025 u118 118),(R u1 Z40 1)⟩,⟨(R u24 (R u8 Z1201 8) 24),Z5209,(R Z7746 u118 118),(R u24 (R u8 Z1201 8) 24)⟩,⟨Z2041,(R (R Z5754 u102 102) u106 106),Z2041,Z2041⟩,⟨(R u113 Z2940 113),Z6455,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4332,Z7162,(R u1 Z415 1)⟩,⟨(R u26 Z1409 26),Z5300,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2229,(R Z5820 u106 106),Z2229,Z2229⟩,⟨Z3210,Z6651,Z3210,Z3210⟩⟩,⟨⟨Z703,Z4574,(R Z7277 u82 82),Z703⟩,⟨Z1644,(R Z5490 u106 106),Z1644,Z1644⟩,⟨Z2378,(R Z6006 u68 68),Z2378,Z2378⟩,⟨Z3357,(R Z6781 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R Z887 u22 22),Z5092,Z7636,(R Z887 u22 22)⟩,⟨Z1893,Z5671,Z1893,Z1893⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6182 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3651,Z6893,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R (R Z7048 u82 82) u108 108),(R u65 Z128 65)⟩,⟨(R u26 Z1291 26),(R Z5238 u102 102),(R Z7771 u108 108),(R u26 Z1291 26)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5770 u106 106),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R (R Z3013 u90 90) u124 124),(R Z6527 u118 118),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R Z481 u12 12),Z4430,(R (R Z7197 u82 82) u108 108),(R Z481 u12 12)⟩,⟨Z1479,Z5439,Z1479,Z1479⟩,⟨Z2259,(R Z5839 u106 106),Z2259,Z2259⟩,⟨(R u63 Z3237 63),(R Z6695 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z719,(R Z4620 u102 102),Z7355,Z719⟩,⟨Z1723,Z5598,Z1723,Z1723⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6038,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3463,(R Z6821 u68 68),Z3463,Z3463⟩⟩,⟨⟨Z969,Z5135,Z7660,Z969⟩,⟨Z1930,Z5701,Z1930,Z1930⟩,⟨(R (R u116 Z2695 116) u124 124),(R Z6211 u82 82),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩,⟨Z3684,Z6923,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4148,(R Z7113 u108 108),(R u65 Z237 65)⟩,⟨(R u26 Z1307 26),(R Z5261 u106 106),(R Z7803 u108 108),(R u26 Z1307 26)⟩,⟨(R Z2133 u106 106),(R Z5788 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,Z6566,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z594 76),Z4496,(R (R Z7233 u82 82) u108 108),(R u76 Z594 76)⟩,⟨Z1504,Z5456,Z1504,Z1504⟩,⟨Z2331,Z5856,Z2331,Z2331⟩,⟨(R u127 Z3258 127),(R (R Z6726 u68 68) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4680,Z7473,(R u79 Z744 79)⟩,⟨Z1791,Z5616,Z1791,Z1791⟩,⟨(R u49 Z2511 49),(R Z6082 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3546,(R Z6839 u68 68),Z3546,Z3546⟩⟩,⟨⟨(R u86 Z1051 86),Z5152,Z7689,(R u86 Z1051 86)⟩,⟨Z1946,(R Z5721 u102 102),Z1946,Z1946⟩,⟨Z2767,Z6252,Z2767,Z2767⟩,⟨Z3722,(R Z6977 u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,Z7009,(R u65 Z24 65)⟩,⟨Z1174,(R Z5175 u106 106),(R Z7728 u118 118),Z1174⟩,⟨Z2028,(R Z5741 u124 124),Z2028,Z2028⟩,⟨(R u127 Z2852 127),Z6410,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4232,(R Z7140 u108 108),(R u79 Z346 79)⟩,⟨Z1390,(R Z5282 u102 102),(R Z7845 u108 108),Z1390⟩,⟨Z2155,(R Z5808 u102 102),Z2155,Z2155⟩,⟨(R u127 Z3166 127),(R Z6623 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4546 u124 124),(R Z7258 u82 82),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5477 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2359,(R Z5968 u68 68),Z2359,Z2359⟩,⟨(R u127 Z3299 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5061,(R Z7600 u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1833,(R Z5656 u106 106),Z1833,Z1833⟩,⟨Z2541,Z6143,Z2541,Z2541⟩,⟨Z3620,(R (R Z6869 u68 68) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7030 u108 108),(R u1 Z44 1)⟩,⟨(R u26 Z1236 26),(R Z5213 u102 102),(R Z7752 u118 118),(R u26 Z1236 26)⟩,⟨(R u8 Z2045 8),(R Z5758 u102 102),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2952 113),Z6478,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4348,(R Z7168 u118 118),(R u65 Z434 65)⟩,⟨(R u76 Z1428 76),(R Z5305 u124 124),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2238 u108 108),Z5824,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3219,(R Z6667 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z707,Z4588,(R (R (R Z7285 u82 82) u108 108) u118 118),Z707⟩,⟨Z1655,Z5496,Z1655,Z1655⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6014 u68 68),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3380,(R Z6806 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z940,Z5098,Z7643,Z940⟩,⟨Z1911,(R Z5676 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2633 113),(R Z6192 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3658,Z6900,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3880,Z7061,(R u8 Z160 8)⟩,⟨(R u26 Z1295 26),Z5244,Z7778,(R u26 Z1295 26)⟩,⟨Z2083,Z5775,Z2083,Z2083⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6535,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z512,Z4458,(R Z7217 u82 82),Z512⟩,⟨Z1483,Z5443,Z1483,Z1483⟩,⟨Z2300,(R Z5843 u106 106),Z2300,Z2300⟩,⟨(R u63 Z3244 63),(R Z6710 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4638,Z7379,(R u15 Z726 15)⟩,⟨Z1737,Z5602,Z1737,Z1737⟩,⟨Z2477,Z6055,Z2477,Z2477⟩,⟨Z3489,(R Z6825 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u24 Z975 24),(R Z5139 u102 102),(R Z7668 u108 108),(R u24 Z975 24)⟩,⟨Z1934,Z5709,Z1934,Z1934⟩,⟨Z2700,(R (R Z6216 u82 82) u108 108),Z2700,Z2700⟩,⟨Z3697,Z6961,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z247,(R Z4164 u106 106),Z7120,Z247⟩,⟨(R u26 Z1314 26),Z5265,(R Z7813 u118 118),(R u26 Z1314 26)⟩,⟨Z2138,(R Z5792 u102 102),Z2138,Z2138⟩,⟨(R Z3095 u52 52),Z6575,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4512,(R Z7238 u82 82),(R (R u76 Z614 76) u108 108)⟩,⟨(R u26 Z1512 26),Z5460,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2342,(R Z5860 u124 124),Z2342,Z2342⟩,⟨(R u127 Z3263 127),(R (R Z6731 u68 68) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4692,Z7571,(R u79 Z748 79)⟩,⟨Z1800,(R Z5621 u102 102),Z1800,Z1800⟩,⟨(R u49 Z2524 49),Z6088,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,(R (R Z6843 u68 68) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u86 Z1058 86),Z5156,Z7693,(R u86 Z1058 86)⟩,⟨Z1989,(R Z5725 u106 106),Z1989,Z1989⟩,⟨(R Z2778 u22 22),Z6270,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3729,Z6982,Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z6992,(R u1 Z5 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5161 u102 102),Z7705,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2006,(R Z5730 u124 124),Z2006,Z2006⟩,⟨(R u63 Z2815 63),Z6291,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4184 u124 124),(R Z7126 u118 118),(R u86 Z281 86)⟩,⟨Z1366,(R Z5270 u106 106),(R (R Z7825 u108 108) u118 118),Z1366⟩,⟨Z2144,(R (R Z5797 u102 102) u106 106),Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R Z6595 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4522,(R (R Z7246 u82 82) u118 118),(R u15 Z621 15)⟩,⟨Z1529,Z5465,Z1529,Z1529⟩,⟨Z2348,(R Z5872 u124 124),Z2348,Z2348⟩,⟨(R u63 Z3268 63),(R Z6738 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4708,Z7579,(R u79 Z753 79)⟩,⟨Z1815,(R (R Z5636 u106 106) u124 124),Z1815,Z1815⟩,⟨(R u113 Z2529 113),Z6099,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3589,(R (R Z6851 u68 68) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,Z7015,(R u65 Z29 65)⟩,⟨Z1181,Z5183,Z7737,Z1181⟩,⟨(R u8 Z2034 8),Z5747,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2880 u52 52),Z6428,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4248 u124 124),(R Z7150 u118 118),(R u24 (R u8 Z369 8) 24)⟩,⟨(R u26 Z1396 26),(R Z5290 u124 124),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2162,(R Z5813 u102 102),Z2162,Z2162⟩,⟨Z3196,(R Z6634 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z692,(R Z4556 u102 102),(R Z7268 u82 82),Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5482,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2364,(R Z5982 u68 68),Z2364,Z2364⟩,⟨Z3320,(R (R Z6763 u68 68) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z794 79),Z5069,Z7617,(R u79 Z794 79)⟩,⟨(R u116 Z1847 116),Z5662,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2550 49),Z6155,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3639,(R (R Z6879 u68 68) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3862,(R Z7040 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1282 u90 90),Z5218,Z7758,(R Z1282 u90 90)⟩,⟨(R u8 Z2050 8),Z5763,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2961,Z6507,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),Z4360,(R Z7178 u82 82),(R u65 Z447 65)⟩,⟨Z1453,Z5311,Z1453,Z1453⟩,⟨Z2245,Z5829,Z2245,Z2245⟩,⟨(R Z3227 u118 118),(R Z6675 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z712,(R Z4602 u102 102),Z7321,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5504 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6026 u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3451,(R (R Z6813 u68 68) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z951,Z5117,Z7648,Z951⟩,⟨(R Z1922 u102 102),(R (R Z5691 u106 106) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2680 116),(R Z6200 u82 82),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3670,(R Z6909 u82 82),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3886,Z7099,(R u1 Z213 1)⟩,⟨(R u26 Z1300 26),(R Z5251 u106 106),(R (R Z7789 u108 108) u118 118),(R u26 Z1300 26)⟩,⟨Z2108,Z5780,Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R Z6549 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4470,(R (R Z7225 u82 82) u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1495,Z5448,Z1495,Z1495⟩,⟨Z2318,(R Z5849 u106 106),Z2318,Z2318⟩,⟨(R u127 Z3251 127),(R Z6719 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4656 u106 106),(R Z7429 u108 108),(R u15 Z732 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5607,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2501 u108 108),Z6063,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3501,(R Z6831 u68 68),Z3501,Z3501⟩⟩,⟨⟨(R u24 Z987 24),Z5144,Z7677,(R u24 Z987 24)⟩,⟨Z1939,Z5714,Z1939,Z1939⟩,⟨(R u49 Z2719 49),(R (R Z6227 u82 82) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3706,Z6967,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3745,(R Z6996 u108 108),(R u1 Z12 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5166,Z7711,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2013,(R Z5734 u106 106),Z2013,Z2013⟩,⟨(R u127 Z2837 127),Z6323,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4206,Z7130,(R u15 (R u8 Z308 8) 15)⟩,⟨Z1375,(R Z5275 u124 124),(R Z7832 u118 118),Z1375⟩,⟨Z2148,(R (R Z5801 u102 102) u106 106),Z2148,Z2148⟩,⟨(R u127 Z3152 127),Z6607,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4530,(R Z7250 u82 82),(R u79 Z646 79)⟩,⟨Z1536,Z5469,Z1536,Z1536⟩,⟨Z2352,(R Z5955 u68 68),Z2352,Z2352⟩,⟨(R u63 Z3272 63),(R (R Z6746 u68 68) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z758,(R Z4722 u124 124),Z7587,Z758⟩,⟨Z1820,(R Z5641 u124 124),Z1820,Z1820⟩,⟨(R u113 Z2533 113),Z6110,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3596,(R (R Z6858 u68 68) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R Z7020 u118 118),(R u1 Z37 1)⟩,⟨(R u24 Z1191 24),(R Z5190 u124 124),Z7742,(R u24 Z1191 24)⟩,⟨Z2038,Z5751,Z2038,Z2038⟩,⟨Z2912,(R Z6442 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u8 Z375 8),Z4322,(R Z7156 u118 118),(R u8 Z375 8)⟩,⟨Z1403,(R (R Z5296 u106 106) u124 124),Z1403,Z1403⟩,⟨Z2210,(R Z5817 u106 106),Z2210,Z2210⟩,⟨Z3201,Z6640,Z3201,Z3201⟩⟩,⟨⟨Z696,(R Z4564 u106 106),(R (R Z7273 u82 82) u108 108),Z696⟩,⟨(R u24 Z1617 24),Z5487,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2368,(R Z5995 u68 68),Z2368,Z2368⟩,⟨Z3327,(R (R Z6774 u68 68) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5089,Z7629,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z5668,Z1871,Z1871⟩,⟨(R u113 Z2575 113),(R Z6170 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3645,Z6889,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R Z7044 u82 82),(R u1 Z104 1)⟩,⟨Z1287,Z5235,(R Z7764 u118 118),Z1287⟩,⟨Z2064,Z5767,Z2064,Z2064⟩,⟨(R u26 Z2981 26),(R Z6515 u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z455,Z4424,(R Z7184 u82 82),Z455⟩,⟨Z1470,Z5435,Z1470,Z1470⟩,⟨Z2253,(R Z5833 u124 124),Z2253,Z2253⟩,⟨(R u63 Z3233 63),(R Z6687 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z716,(R Z4610 u102 102),Z7349,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5508 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6031,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3456,(R Z6818 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z965,(R Z5129 u102 102),(R Z7655 u108 108),Z965⟩,⟨Z1927,Z5698,Z1927,Z1927⟩,⟨(R u116 Z2689 116),(R Z6206 u82 82),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3680,(R (R Z6915 u82 82) u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4132,Z7106,(R u65 Z227 65)⟩,⟨(R u26 Z1304 26),(R Z5256 u124 124),Z7799,(R u26 Z1304 26)⟩,⟨Z2128,Z5785,Z2128,Z2128⟩,⟨(R u127 Z3063 127),(R Z6562 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4484,(R Z7229 u82 82),(R u79 Z555 79)⟩,⟨Z1500,Z5453,Z1500,Z1500⟩,⟨Z2328,Z5853,Z2328,Z2328⟩,⟨(R u127 Z3255 127),(R Z6723 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4668 u106 106) u124 124),(R Z7469 u108 108),(R u15 Z741 15)⟩,⟨Z1787,Z5613,Z1787,Z1787⟩,⟨(R Z2505 u108 108),Z6072,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3524,(R Z6835 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R Z1045 u22 22),(R Z5148 u102 102),(R Z7683 u118 118),(R Z1045 u22 22)⟩,⟨Z1943,(R (R Z5718 u102 102) u106 106),Z1943,Z1943⟩,⟨(R u113 Z2744 113),(R Z6232 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3718,Z6974,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7001,(R u65 Z21 65)⟩,⟨Z1167,Z5171,Z7722,Z1167⟩,⟨Z2024,Z5738,Z2024,Z2024⟩,⟨(R u127 Z2847 127),(R Z6343 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4216,(R Z7135 u118 118),(R u79 Z341 79)⟩,⟨Z1387,(R Z5279 u102 102),Z7839,Z1387⟩,⟨Z2152,(R (R Z5805 u102 102) u124 124),Z2152,Z2152⟩,⟨(R u127 Z3163 127),Z6615,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4540,(R (R Z7255 u82 82) u118 118),(R u79 Z657 79)⟩,⟨(R u86 Z1546 86),(R Z5473 u102 102),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2356,(R (R Z5963 u68 68) u82 82),Z2356,Z2356⟩,⟨(R u127 Z3293 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 (R u8 Z766 8) 15),(R Z4732 u124 124),Z7593,(R u15 (R u8 Z766 8) 15)⟩,⟨Z1827,Z5653,Z1827,Z1827⟩,⟨(R u113 Z2537 113),Z6135,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3616,(R Z6865 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,Z7026,(R u1 Z41 1)⟩,⟨(R u24 (R u8 Z1202 8) 24),Z5210,Z7747,(R u24 (R u8 Z1202 8) 24)⟩,⟨Z2042,(R Z5755 u102 102),Z2042,Z2042⟩,⟨(R u113 Z2943 113),Z6458,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4334 u102 102),(R Z7163 u108 108),(R u1 Z421 1)⟩,⟨Z1412,(R Z5301 u124 124),Z1412,Z1412⟩,⟨Z2235,(R (R Z5821 u106 106) u124 124),Z2235,Z2235⟩,⟨Z3213,(R Z6654 u108 108),Z3213,Z3213⟩⟩,⟨⟨Z704,Z4576,(R (R Z7278 u82 82) u108 108),Z704⟩,⟨Z1645,(R Z5491 u106 106),Z1645,Z1645⟩,⟨Z2384,(R Z6007 u68 68),Z2384,Z2384⟩,⟨Z3359,(R Z6786 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z917,(R Z5093 u102 102),(R Z7638 u108 108),Z917⟩,⟨Z1894,(R Z5672 u102 102),Z1894,Z1894⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6184 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3652,Z6894,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R (R Z7051 u82 82) u118 118),(R u65 Z129 65)⟩,⟨(R u26 Z1292 26),(R Z5240 u106 106),(R Z7774 u118 118),(R u26 Z1292 26)⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5772 u106 106) u124 124),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),(R Z6528 u118 118),(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4436 u102 102),(R Z7201 u82 82),(R u76 Z486 76)⟩,⟨Z1480,Z5440,Z1480,Z1480⟩,⟨(R Z2264 u12 12),(R Z5840 u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3238 63),(R Z6696 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z720,(R Z4624 u106 106),Z7361,Z720⟩,⟨Z1734,(R Z5599 u102 102),Z1734,Z1734⟩,⟨Z2454,Z6039,Z2454,Z2454⟩,⟨Z3465,(R Z6822 u68 68),Z3465,Z3465⟩⟩,⟨⟨Z970,(R Z5136 u124 124),(R Z7662 u108 108),Z970⟩,⟨Z1931,Z5704,Z1931,Z1931⟩,⟨(R (R u116 Z2697 116) u124 124),(R Z6212 u82 82),(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩,⟨Z3686,Z6924,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4152,Z7117,(R u65 Z238 65)⟩,⟨(R u26 Z1308 26),Z5262,(R Z7806 u118 118),(R u26 Z1308 26)⟩,⟨(R Z2134 u106 106),(R (R Z5789 u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3092 u52 52),Z6567,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u76 Z603 76),Z4502,(R Z7234 u82 82),(R u76 Z603 76)⟩,⟨(R u26 Z1506 26),(R Z5457 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2338,Z5857,Z2338,Z2338⟩,⟨(R u127 Z3259 127),(R Z6727 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4682,Z7567,(R u79 Z745 79)⟩,⟨Z1796,(R Z5617 u102 102),Z1796,Z1796⟩,⟨(R u49 Z2514 49),(R Z6083 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3547,(R Z6840 u68 68),Z3547,Z3547⟩⟩,⟨⟨(R u86 Z1052 86),Z5153,Z7690,(R u86 Z1052 86)⟩,⟨Z1948,(R Z5722 u102 102),Z1948,Z1948⟩,⟨(R Z2775 u22 22),Z6254,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3724,Z6978,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7010,(R u65 Z25 65)⟩,⟨(R Z1176 u88 88),(R (R Z5176 u106 106) u124 124),Z7729,(R Z1176 u88 88)⟩,⟨Z2029,Z5742,Z2029,Z2029⟩,⟨Z2855,Z6411,Z2855,Z2855⟩⟩,⟨⟨(R Z349 u72 72),Z4238,Z7144,(R Z349 u72 72)⟩,⟨Z1392,(R (R Z5283 u102 102) u124 124),(R (R Z7848 u108 108) u118 118),Z1392⟩,⟨Z2156,(R (R Z5809 u102 102) u124 124),Z2156,Z2156⟩,⟨Z3175,(R Z6624 u118 118),Z3175,Z3175⟩⟩,⟨⟨Z669,(R Z4548 u124 124),(R (R Z7260 u82 82) u108 108),Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5478 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2360,(R Z5971 u68 68),Z2360,Z2360⟩,⟨(R u127 Z3300 127),(R (R Z6757 u68 68) u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z787 79),Z5062,Z7604,(R u79 Z787 79)⟩,⟨Z1836,Z5657,Z1836,Z1836⟩,⟨(R u49 Z2546 49),Z6146,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3632,(R Z6873 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R Z7032 u118 118),(R u1 Z45 1)⟩,⟨Z1273,Z5214,Z7753,Z1273⟩,⟨(R u8 Z2046 8),(R (R Z5759 u102 102) u124 124),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u113 Z2953 113),Z6494,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4350,Z7169,(R u65 Z437 65)⟩,⟨(R u76 Z1437 76),Z5307,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2240 u108 108),Z5825,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3222,Z6670,Z3222,Z3222⟩⟩,⟨⟨Z708,(R Z4590 u102 102),(R (R Z7286 u82 82) u108 108),Z708⟩,⟨(R Z1656 u88 88),(R Z5497 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2398 u102 102),(R Z6015 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3392,(R Z6807 u68 68),Z3392,Z3392⟩⟩,⟨⟨Z941,Z5099,Z7644,Z941⟩,⟨Z1912,(R Z5677 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2634 113),(R Z6194 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3661,(R Z6904 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3881,Z7095,(R Z165 u12 12)⟩,⟨(R u26 Z1296 26),(R Z5245 u124 124),(R Z7780 u118 118),(R u26 Z1296 26)⟩,⟨Z2084,Z5776,Z2084,Z2084⟩,⟨Z3018,Z6539,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z529 15),Z4460,(R Z7218 u82 82),(R u15 Z529 15)⟩,⟨Z1491,Z5444,Z1491,Z1491⟩,⟨Z2303,(R Z5844 u106 106),Z2303,Z2303⟩,⟨(R u63 Z3247 63),(R Z6711 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4640,(R Z7381 u118 118),(R u15 Z727 15)⟩,⟨Z1754,Z5603,Z1754,Z1754⟩,⟨Z2478,Z6058,Z2478,Z2478⟩,⟨Z3491,(R (R Z6827 u68 68) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u24 Z976 24),Z5140,Z7669,(R u24 Z976 24)⟩,⟨Z1935,(R Z5710 u106 106),Z1935,Z1935⟩,⟨(R u49 Z2701 49),(R Z6218 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3699,Z6962,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u8 Z249 8),Z4168,Z7121,(R u8 Z249 8)⟩,⟨Z1341,(R Z5266 u124 124),Z7814,Z1341⟩,⟨Z2139,(R Z5793 u102 102),Z2139,Z2139⟩,⟨(R Z3096 u52 52),Z6579,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4514,(R Z7240 u82 82),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u26 Z1513 26),Z5461,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2343,Z5861,Z2343,Z2343⟩,⟨Z3264,(R Z6732 u68 68),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z749 79),Z4694,(R Z7573 u108 108),(R u79 Z749 79)⟩,⟨Z1808,(R Z5622 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2525 113),(R Z6094 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3574,(R Z6844 u68 68),Z3574,Z3574⟩⟩,⟨⟨Z1063,(R Z5157 u102 102),(R Z7695 u118 118),Z1063⟩,⟨Z1999,Z5726,Z1999,Z1999⟩,⟨(R Z2779 u22 22),(R Z6274 u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3732,Z6984,Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z6993,(R u1 Z6 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5162 u102 102),(R Z7707 u108 108),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2007,Z5731,Z2007,Z2007⟩,⟨(R u63 Z2823 63),Z6310,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u86 Z290 86),Z4188,Z7127,(R u86 Z290 86)⟩,⟨Z1369,Z5271,(R Z7826 u108 108),Z1369⟩,⟨Z2145,(R (R Z5798 u102 102) u106 106),Z2145,Z2145⟩,⟨(R u63 Z3128 63),Z6599,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4524,(R Z7247 u82 82),(R u15 Z622 15)⟩,⟨Z1530,(R Z5466 u106 106),Z1530,Z1530⟩,⟨Z2349,Z5883,Z2349,Z2349⟩,⟨(R u63 Z3269 63),(R Z6739 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4710,Z7581,(R u79 Z754 79)⟩,⟨Z1817,Z5638,Z1817,Z1817⟩,⟨(R u113 Z2530 113),(R Z6102 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3591,(R (R Z6854 u68 68) u118 118),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,Z7016,(R u65 Z30 65)⟩,⟨(R u24 Z1187 24),Z5186,(R Z7739 u118 118),(R u24 Z1187 24)⟩,⟨Z2035,(R Z5748 u124 124),Z2035,Z2035⟩,⟨(R u116 Z2891 116),(R Z6430 u108 108),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z4250,Z7151,(R u24 (R u8 Z370 8) 24)⟩,⟨(R u26 Z1398 26),(R Z5292 u106 106),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2189,(R (R Z5814 u102 102) u124 124),Z2189,Z2189⟩,⟨Z3198,(R Z6635 u108 108),Z3198,Z3198⟩⟩,⟨⟨Z693,Z4558,(R (R Z7270 u82 82) u118 118),Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5484,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2365,(R Z5988 u68 68),Z2365,Z2365⟩,⟨Z3323,(R Z6767 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5070,Z7622,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u116 Z1850 116),(R Z5663 u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u49 Z2551 49),(R Z6163 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3641,(R Z6880 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z3863,(R Z7041 u82 82),Z88⟩,⟨(R Z1283 u90 90),Z5219,(R Z7759 u108 108),(R Z1283 u90 90)⟩,⟨Z2051,Z5764,Z2051,Z2051⟩,⟨Z2965,Z6508,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R Z4362 u124 124),(R Z7179 u82 82),(R u65 Z449 65)⟩,⟨Z1467,(R Z5312 u124 124),Z1467,Z1467⟩,⟨Z2247,(R Z5830 u124 124),Z2247,Z2247⟩,⟨(R Z3228 u118 118),(R (R Z6682 u108 108) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z713,(R Z4604 u102 102),Z7325,Z713⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5505,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6027 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3452,(R Z6814 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z960,(R Z5118 u102 102),(R Z7650 u118 118),Z960⟩,⟨Z1923,(R Z5692 u106 106),Z1923,Z1923⟩,⟨(R u116 Z2683 116),(R Z6202 u82 82),(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3671,(R Z6910 u82 82),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4122,Z7100,(R u65 Z221 65)⟩,⟨(R u26 Z1301 26),Z5252,(R Z7790 u108 108),(R u26 Z1301 26)⟩,⟨Z2109,(R Z5781 u124 124),Z2109,Z2109⟩,⟨(R u127 Z3057 127),(R Z6551 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4472,(R Z7226 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1496,Z5450,Z1496,Z1496⟩,⟨Z2319,(R (R Z5850 u106 106) u124 124),Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R Z6720 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4658 u106 106),Z7446,(R u15 Z734 15)⟩,⟨Z1765,(R Z5608 u102 102),Z1765,Z1765⟩,⟨(R Z2502 u108 108),Z6064,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3505,(R Z6832 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u116 Z1005 116),Z5145,(R Z7678 u108 108),(R u116 Z1005 116)⟩,⟨Z1940,(R Z5715 u124 124),Z1940,Z1940⟩,⟨(R u113 Z2738 113),(R (R Z6228 u82 82) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3710,(R Z6969 u118 118),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,Z6997,(R u1 Z18 1)⟩,⟨Z1129,Z5167,(R Z7713 u108 108),Z1129⟩,⟨Z2015,(R Z5735 u106 106),Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R Z6330 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z4208,Z7131,(R u15 (R u8 Z309 8) 15)⟩,⟨Z1376,Z5276,(R Z7833 u108 108),Z1376⟩,⟨Z2149,(R Z5802 u102 102),Z2149,Z2149⟩,⟨(R u127 Z3153 127),(R Z6610 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4532,(R Z7251 u82 82),(R u79 Z647 79)⟩,⟨(R u86 Z1540 86),Z5470,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2353,(R Z5958 u68 68),Z2353,Z2353⟩,⟨(R u63 Z3273 63),(R Z6747 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 (R u8 Z760 8) 15),(R Z4724 u124 124),Z7588,(R u15 (R u8 Z760 8) 15)⟩,⟨Z1822,(R Z5648 u124 124),Z1822,Z1822⟩,⟨(R u113 Z2534 113),Z6122,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3613,(R (R Z6861 u68 68) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z7021,(R u1 Z38 1)⟩,⟨(R u24 (R u8 Z1192 8) 24),Z5191,(R Z7743 u108 108),(R u24 (R u8 Z1192 8) 24)⟩,⟨(R u8 Z2039 8),(R Z5752 u124 124),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u49 Z2920 49),Z6452,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z4326,Z7157,Z406⟩,⟨(R u26 Z1405 26),(R Z5297 u106 106),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2212,(R Z5818 u106 106),Z2212,Z2212⟩,⟨Z3203,(R Z6647 u118 118),Z3203,Z3203⟩⟩,⟨⟨Z697,Z4568,(R Z7274 u82 82),Z697⟩,⟨(R u24 Z1624 24),(R Z5488 u106 106),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2369,(R Z5999 u68 68),Z2369,Z2369⟩,⟨Z3328,(R Z6775 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5090,(R Z7632 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1873,Z5669,Z1873,Z1873⟩,⟨(R u49 Z2610 49),(R Z6172 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3647,Z6890,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R Z7046 u82 82),(R u65 Z126 65)⟩,⟨(R u26 Z1289 26),Z5236,Z7765,(R u26 Z1289 26)⟩,⟨Z2073,(R Z5768 u106 106),Z2073,Z2073⟩,⟨(R u26 Z2984 26),(R Z6516 u108 108),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z459,Z4426,(R Z7187 u82 82),Z459⟩,⟨Z1471,(R Z5436 u106 106),Z1471,Z1471⟩,⟨Z2254,(R Z5835 u124 124),Z2254,Z2254⟩,⟨(R u63 Z3234 63),(R Z6688 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z717,(R Z4612 u102 102),(R Z7351 u118 118),Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5587,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6034 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,(R Z6819 u68 68),Z3458,Z3458⟩⟩,⟨⟨Z966,(R Z5131 u106 106),(R Z7658 u118 118),Z966⟩,⟨Z1928,Z5699,Z1928,Z1928⟩,⟨(R u116 Z2692 116),(R Z6207 u82 82),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3682,(R Z6916 u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4140,Z7107,(R u65 Z232 65)⟩,⟨(R u26 Z1305 26),Z5258,(R Z7801 u118 118),(R u26 Z1305 26)⟩,⟨(R Z2130 u106 106),(R Z5786 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3068 u124 124),(R Z6563 u118 118),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4488 u106 106),(R Z7230 u82 82),(R u79 Z556 79)⟩,⟨(R u26 Z1501 26),Z5454,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2329,Z5854,Z2329,Z2329⟩,⟨(R u127 Z3256 127),(R Z6724 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4672 u106 106),Z7470,(R u79 Z742 79)⟩,⟨Z1788,Z5614,Z1788,Z1788⟩,⟨(R u49 Z2509 49),Z6075,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3525,(R (R Z6837 u68 68) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R Z1046 u22 22),Z5149,(R Z7687 u118 118),(R Z1046 u22 22)⟩,⟨Z1944,(R Z5719 u102 102),Z1944,Z1944⟩,⟨(R u113 Z2745 113),Z6242,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3719,Z6975,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7004 u108 108),(R u65 Z22 65)⟩,⟨Z1168,(R Z5173 u106 106),(R Z7723 u108 108),Z1168⟩,⟨Z2025,Z5739,Z2025,Z2025⟩,⟨(R u127 Z2849 127),Z6346,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4220 u102 102),Z7136,(R u79 Z343 79)⟩,⟨Z1388,(R Z5280 u102 102),(R Z7842 u118 118),Z1388⟩,⟨Z2153,(R Z5806 u102 102),Z2153,Z2153⟩,⟨(R u127 Z3164 127),Z6616,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4542,(R Z7256 u82 82),(R u79 Z658 79)⟩,⟨(R Z1549 u90 90),(R (R Z5474 u102 102) u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2357,(R (R Z5964 u68 68) u82 82),Z2357,Z2357⟩,⟨(R u127 Z3294 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 (R u8 Z767 8) 15),Z5058,(R Z7595 u118 118),(R u15 (R u8 Z767 8) 15)⟩,⟨Z1829,(R Z5654 u102 102),Z1829,Z1829⟩,⟨(R u113 Z2538 113),Z6138,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3618,(R (R Z6867 u68 68) u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R Z7027 u108 108),(R u1 Z42 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5211,(R Z7749 u108 108),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u8 Z2043 8),(R Z5756 u102 102),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2946 113),(R Z6474 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4336 u102 102),(R (R Z7165 u108 108) u118 118),(R u1 Z424 1)⟩,⟨Z1425,Z5302,Z1425,Z1425⟩,⟨(R Z2236 u108 108),(R Z5822 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3215,(R Z6655 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z705,Z4580,(R Z7282 u82 82),Z705⟩,⟨(R Z1653 u88 88),(R (R Z5492 u106 106) u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2390,(R (R Z6009 u68 68) u108 108),Z2390,Z2390⟩,⟨Z3372,(R (R Z6788 u68 68) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z934,(R Z5095 u106 106),(R Z7641 u118 118),Z934⟩,⟨Z1896,(R (R Z5673 u102 102) u106 106),Z1896,Z1896⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6186 u82 82),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3654,(R Z6896 u108 108),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R Z7052 u82 82),(R u65 Z130 65)⟩,⟨(R u26 Z1293 26),Z5241,Z7776,(R u26 Z1293 26)⟩,⟨(R Z2081 u72 72),(R Z5773 u106 106),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z6530,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u76 Z496 76),Z4454,(R Z7215 u82 82),(R u76 Z496 76)⟩,⟨Z1481,(R Z5441 u124 124),Z1481,Z1481⟩,⟨(R Z2266 u12 12),(R (R Z5841 u106 106) u124 124),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3239 63),Z6698,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z722,Z4628,(R Z7365 u108 108),Z722⟩,⟨Z1735,Z5600,Z1735,Z1735⟩,⟨Z2475,Z6050,Z2475,Z2475⟩,⟨Z3467,(R Z6823 u68 68),Z3467,Z3467⟩⟩,⟨⟨(R u24 Z971 24),Z5137,Z7663,(R u24 Z971 24)⟩,⟨Z1932,(R Z5707 u124 124),Z1932,Z1932⟩,⟨(R (R u116 Z2698 116) u124 124),(R (R Z6214 u82 82) u108 108),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩,⟨Z3689,(R Z6930 u118 118),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4156 u102 102),Z7118,(R u65 Z239 65)⟩,⟨(R u26 Z1311 26),Z5263,(R Z7808 u108 108),(R u26 Z1311 26)⟩,⟨Z2135,(R Z5790 u102 102),Z2135,Z2135⟩,⟨(R Z3093 u52 52),Z6568,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4504,(R (R Z7236 u82 82) u118 118),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u26 Z1507 26),Z5458,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2339,(R Z5858 u124 124),Z2339,Z2339⟩,⟨(R u127 Z3260 127),(R (R Z6729 u68 68) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4684,Z7568,(R u79 Z746 79)⟩,⟨Z1798,(R (R Z5618 u102 102) u106 106),Z1798,Z1798⟩,⟨(R u49 Z2515 49),Z6086,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3551,(R Z6841 u68 68),Z3551,Z3551⟩⟩,⟨⟨(R u86 Z1053 86),Z5154,Z7691,(R u86 Z1053 86)⟩,⟨Z1977,(R (R Z5723 u102 102) u124 124),Z1977,Z1977⟩,⟨(R Z2776 u22 22),Z6255,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3725,(R Z6980 u118 118),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R Z7011 u108 108),(R u65 Z26 65)⟩,⟨(R Z1177 u88 88),(R Z5177 u106 106),Z7733,(R Z1177 u88 88)⟩,⟨Z2030,Z5744,Z2030,Z2030⟩,⟨Z2859,Z6412,Z2859,Z2859⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4240,Z7146,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1393,(R Z5284 u102 102),(R Z7851 u118 118),Z1393⟩,⟨Z2157,(R Z5810 u102 102),Z2157,Z2157⟩,⟨Z3177,Z6626,Z3177,Z3177⟩⟩,⟨⟨Z671,Z4550,(R Z7264 u82 82),Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5479 u102 102) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2361,(R Z5978 u68 68),Z2361,Z2361⟩,⟨(R Z3316 u124 124),(R (R (R Z6759 u68 68) u82 82) u108 108),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z788 79),Z5063,Z7611,(R u79 Z788 79)⟩,⟨(R Z1843 u52 52),Z5659,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u49 Z2547 49),Z6147,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3633,(R (R Z6874 u68 68) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,Z7033,(R u65 Z66 65)⟩,⟨Z1274,(R Z5215 u106 106),(R Z7754 u108 108),Z1274⟩,⟨Z2047,(R Z5760 u102 102),Z2047,Z2047⟩,⟨(R u113 Z2955 113),Z6495,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4354,(R Z7172 u118 118),(R u65 Z440 65)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5308 u124 124),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2241,(R Z5826 u124 124),Z2241,Z2241⟩,⟨(R Z3224 u118 118),Z6671,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z709,(R Z4592 u102 102),(R (R Z7288 u82 82) u118 118),Z709⟩,⟨(R Z1657 u88 88),Z5498,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6016 u68 68),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3394,(R Z6808 u68 68),Z3394,Z3394⟩⟩,⟨⟨Z948,(R Z5100 u124 124),Z7645,Z948⟩,⟨(R Z1918 u102 102),(R (R Z5678 u102 102) u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2635 113),(R Z6195 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3665,(R Z6905 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z194,Z3882,Z7096,Z194⟩,⟨(R u26 Z1297 26),Z5247,Z7781,(R u26 Z1297 26)⟩,⟨Z2104,(R Z5777 u124 124),Z2104,Z2104⟩,⟨(R u63 Z3024 63),Z6540,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4462 u124 124),(R Z7220 u82 82),(R u15 Z531 15)⟩,⟨Z1492,(R Z5445 u102 102),Z1492,Z1492⟩,⟨Z2304,(R Z5846 u106 106),Z2304,Z2304⟩,⟨(R u127 Z3248 127),(R Z6713 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4644 u124 124),(R Z7391 u108 108),(R u15 Z728 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5604,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2479,Z6059,Z2479,Z2479⟩,⟨Z3495,(R Z6828 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u24 Z981 24),(R Z5141 u106 106),(R Z7671 u118 118),(R u24 Z981 24)⟩,⟨Z1936,Z5711,Z1936,Z1936⟩,⟨(R u49 Z2705 49),(R Z6219 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3701,Z6963,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u8 Z251 8),Z4173,Z7122,(R u8 Z251 8)⟩,⟨Z1362,Z5267,(R Z7817 u118 118),Z1362⟩,⟨Z2140,(R (R Z5794 u102 102) u124 124),Z2140,Z2140⟩,⟨(R Z3097 u52 52),(R Z6583 u108 108),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4516,(R Z7241 u82 82),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1516,(R Z5462 u124 124),Z1516,Z1516⟩,⟨Z2344,(R Z5864 u124 124),Z2344,Z2344⟩,⟨(R u63 Z3265 63),(R Z6735 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4696,(R Z7576 u118 118),(R u79 Z750 79)⟩,⟨Z1812,(R (R Z5623 u102 102) u124 124),Z1812,Z1812⟩,⟨(R u113 Z2526 113),(R Z6095 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3575,(R (R Z6846 u68 68) u118 118),Z3575,Z3575⟩⟩,⟨⟨Z1075,(R (R Z5158 u102 102) u106 106),Z7696,Z1075⟩,⟨Z2001,Z5727,Z2001,Z2001⟩,⟨Z2806,Z6278,Z2806,Z2806⟩,⟨Z3733,(R Z6987 u108 108),Z3733,Z3733⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36636 ok36636)
