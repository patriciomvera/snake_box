import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s24162 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136350381572120) (lf 990902974870536252) (lf 90117)) (node (lf 10920940896786378440712) (lf 1135006070465789976) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 67626206978131) (lf 9150548930943806783542) (lf 67626206978131) (lf 67626206978131)) (node (lf 140754468946140) (lf 105015709368376) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1171595) (lf 112162669617210) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407855638) (lf 963856087935942684) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942181) (lf 138552156946556) (lf 942181) (lf 942181)) (node (lf 3227925) (lf 747672307484622856) (lf 3227925) (lf 3227925))) (node (node (lf 810733704834072708) (lf 1117010368419266646) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516151) (lf 112162266054696) (lf 516151) (lf 516151)) (node (lf 1925227) (lf 9298276029010826690656) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 7305739396888977145876) (lf 3260741) (lf 3260741))) (node (node (lf 1319055) (lf 900822189719633936) (lf 1319055) (lf 1319055)) (node (lf 8634004080183119200394) (lf 819754092523339828) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2040037) (lf 111063492804644) (lf 2040037) (lf 2040037)) (node (lf 3539321) (lf 801731999043043366) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1204363) (lf 963859940924637212) (lf 1204363) (lf 1204363)) (node (lf 1071961176664227982) (lf 113254932676632) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 1135017069743407162) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 111063492804676) (lf 2056439) (lf 2056439))) (node (node (lf 918820095555354756) (lf 117660831105088) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 35737953558569) (lf 918834390011133980) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990891) (lf 1080987069293920352) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 8117315064743311228936) (lf 3490079) (lf 3490079))) (node (node (lf 84626873552489231146975240) (lf 783705503086870544) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1663171) (lf 119852807749672) (lf 1663171) (lf 1663171)) (node (lf 7584210991) (lf 1004403881100640264) (lf 7584210991) (lf 7584210991)) (node (lf 3277139) (lf 91264028819492) (lf 3277139) (lf 3277139))) (node (node (lf 6509830173) (lf 1117002668415320080) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998050958) (lf 1135006070465888308) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712130775) (lf 1004400584578973734) (lf 16712130775) (lf 16712130775)) (node (lf 89619861889040) (lf 91266713419814) (lf 89619861889040) (lf 89619861889040)))) (node (node (node (lf 2617319431) (lf 136350381572136) (lf 2617319431) (lf 2617319431)) (node (lf 92487031319405306755432466) (lf 119860458373144) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103053766813) (lf 113263388508224) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 1004418178912763974) (lf 8658034785) (lf 8658034785))) (node (node (lf 1187857) (lf 119860190535770) (lf 1187857) (lf 1187857)) (node (lf 136901614297269) (lf 1134992876326354972) (lf 136901614297269) (lf 136901614297269)) (node (lf 7449944167) (lf 1135024767532761174) (lf 7449944167) (lf 7449944167)) (node (lf 3326251) (lf 74771354583048) (lf 3326251) (lf 3326251))) (node (node (lf 14698111123) (lf 702640711002193936) (lf 14698111123) (lf 14698111123)) (node (lf 127008023060679) (lf 123158993305640) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211053) (lf 105013292859412) (lf 7584211053) (lf 7584211053)) (node (lf 3318163) (lf 990893079265738788) (lf 3318163) (lf 3318163))) (node (node (lf 1368227) (lf 810733698323546136) (lf 1368227) (lf 1368227)) (node (lf 14430134419) (lf 8043708256622689763380) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070709319761976) (lf 14965833770) (lf 13872528070709319761976) (lf 13872528070709319761976)) (node (lf 112161125957648) (lf 828760192534904882) (lf 112161125957648) (lf 112161125957648)))) (node (node (node (lf 22541129293831) (lf 1008905283517022260) (lf 22541129293831) (lf 22541129293831)) (node (lf 33538930286629) (lf 1008926169741606936) (lf 33538930286629) (lf 33538930286629)) (node (lf 1843423) (lf 1135024762163740736) (lf 1843423) (lf 1843423)) (node (lf 3285391) (lf 12818677848) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 136353133387896) (lf 12013723795) (lf 12013723795)) (node (lf 137451705688242) (lf 8043708243428550230044) (lf 137451705688242) (lf 137451705688242)) (node (lf 66528037642281) (lf 8855419053356566134862) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522871) (lf 828743699055018004) (lf 3522871) (lf 3522871))) (node (node (lf 14832378013) (lf 1116971880478474256) (lf 14832378013) (lf 14832378013)) (node (lf 127556839325832) (lf 1080983764853276712) (lf 127556839325832) (lf 127556839325832)) (node (lf 2056435) (lf 122605479493652) (lf 2056435) (lf 2056435)) (node (lf 3178861) (lf 115454627168292) (lf 3178861) (lf 3178861))) (node (node (lf 127005338427527) (lf 123151745089560) (lf 127005338427527) (lf 127005338427527)) (node (lf 47834326425623) (lf 9150666023434607001652) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 122607492595762) (lf 16980599019) (lf 16980599019)) (node (lf 13086752792) (lf 1044936275599589432) (lf 13086752792) (lf 13086752792))))) (node (node (node (node (lf 155655) (lf 89620666974236) (lf 127550328864828) (lf 155655)) (node (lf 10994736874783047434250) (lf 1008906378532012056) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104576584825608357357961242) (lf 9150666024534118629430) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 122608834625596) (lf 1056863) (lf 1056863))) (node (node (lf 1187979) (lf 1008913531397734458) (lf 1187979) (lf 1187979)) (node (lf 135802102669479) (lf 1134992876326158364) (lf 135802102669479) (lf 135802102669479)) (node (lf 942187) (lf 1080977173689270350) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 74770817515528) (lf 3375385) (lf 3375385))) (node (node (lf 5838921751) (lf 1008926176385433690) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 112162400288808) (lf 1564847) (lf 1564847)) (node (lf 16040943819) (lf 105015709261880) (lf 16040943819) (lf 16040943819)) (node (lf 3211591) (lf 828743702544842772) (lf 3211591) (lf 3211591))) (node (node (lf 1269903) (lf 927820693310537744) (lf 1269903) (lf 1269903)) (node (lf 14765629642) (lf 837768491032854580) (lf 14765629642) (lf 14765629642)) (node (lf 16980418741) (lf 12818513956) (lf 16980418741) (lf 16980418741)) (node (lf 3391869) (lf 828753595465138214) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597587) (lf 1008895937198424092) (lf 1597587) (lf 1597587)) (node (lf 16107552912) (lf 136347495432216) (lf 16107552912) (lf 16107552912)) (node (lf 68725987057693) (lf 8043744288718243676218) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 122609640030276) (lf 2023663) (lf 2023663))) (node (node (lf 3154239499) (lf 123151745310784) (lf 3154239499) (lf 3154239499)) (node (lf 66524279136297) (lf 918836589034422300) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990819) (lf 1135039060915486832) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 74770817564680) (lf 3227941) (lf 3227941))) (node (node (lf 1946378259) (lf 79169132363792) (lf 1946378259) (lf 1946378259)) (node (lf 1459221259480481796) (lf 138546787123240) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194347) (lf 122604673859592) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 1044926379994693668) (lf 3424599) (lf 3424599))) (node (node (lf 4362346513) (lf 981896878617214992) (lf 4362346513) (lf 4362346513)) (node (lf 6510206993) (lf 1008916279774150708) (lf 6510206993) (lf 6510206993)) (node (lf 16577781975) (lf 122606687060006) (lf 16577781975) (lf 16577781975)) (node (lf 10939293760) (lf 1044926379995103270) (lf 10939293760) (lf 10939293760)))) (node (node (node (lf 79187223900077411688054791) (lf 107214061174830) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 6863008549520194945170) (lf 138552156323864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 139103322218701) (lf 131955086458944) (lf 139103322218701) (lf 139103322218701)) (node (lf 8657838145) (lf 1044957722384859206) (lf 8657838145) (lf 8657838145))) (node (node (lf 1187977) (lf 136352864952440) (lf 1187977) (lf 1187977)) (node (lf 16644513974) (lf 981894680399265820) (lf 16644513974) (lf 16644513974)) (node (lf 6912794663) (lf 1135026966556016730) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 1044909887320457224) (lf 3162419) (lf 3162419))) (node (node (lf 8043618171440365453450) (lf 8264843985735028801552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007486173319) (lf 963883575726948392) (lf 127007486173319) (lf 127007486173319)) (node (lf 13577380161132323242088) (lf 860285395295158292) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490145) (lf 108856349261860) (lf 3490145) (lf 3490145))) (node (node (lf 10773348927599102173218) (lf 112160655245336) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8929206034056095482002) (lf 9298086853637220974644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712016057) (lf 122610311200810) (lf 16712016057) (lf 16712016057)) (node (lf 1080953530431176720) (lf 97863783120946) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 9739988966106397196292) (lf 100066497396790) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11363464596172608782372) (lf 1080987063388209176) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1843297) (lf 1080987063388209216) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 122610311331932) (lf 3350935) (lf 3350935))) (node (node (lf 1220629) (lf 963883583041880142) (lf 1220629) (lf 1220629)) (node (lf 35738222026781) (lf 8265105201110486532124) (lf 35738222026781) (lf 35738222026781)) (node (lf 136905372803303) (lf 9150593980134220103758) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522875) (lf 6789149498030877360148) (lf 3522875) (lf 3522875))) (node (node (lf 270359) (lf 900818891184701456) (lf 270359) (lf 270359)) (node (lf 12175328513094792527882) (lf 1135030259721961512) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315731) (lf 14965620772) (lf 16846315731) (lf 16846315731)) (node (lf 3342701) (lf 127550597431332) (lf 3342701) (lf 3342701))) (node (node (lf 1035927981061849222) (lf 112161863352344) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1108007568553951430) (lf 918836590779252790) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 105015708975160) (lf 16846315707) (lf 16846315707)) (node (lf 13691543576) (lf 990893079266000952) (lf 13691543576) (lf 13691543576))))) (node (node (node (node (lf 1138821) (lf 837759151358033948) (lf 127550597431356) (lf 1138821)) (node (lf 25841409253391) (lf 109963645501464) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003542139083) (lf 963872580610555962) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 122610311200828) (lf 974959) (lf 974959))) (node (node (lf 1187973) (lf 1135009371618508858) (lf 1187973) (lf 1187973)) (node (lf 9076653869361651925142) (lf 900818891990007836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 1008923977697722454) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 990866690986508296) (lf 3375389) (lf 3375389))) (node (node (lf 14429642887) (lf 1080987066810892384) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 109963645501480) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68727060930661) (lf 860268901815189512) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162443) (lf 945837291111677972) (lf 3162443) (lf 3162443))) (node (node (lf 1826967) (lf 1080943082922835984) (lf 1826967) (lf 1826967)) (node (lf 7449731143) (lf 9297996781644673400884) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 127556167467044) (lf 2023543) (lf 2023543)) (node (lf 3539325) (lf 828753598149492774) (lf 3539325) (lf 3539325)))) (node (node (node (lf 4630585349) (lf 1134996726765027356) (lf 4630585349) (lf 4630585349)) (node (lf 63225878454323) (lf 117661166649368) (lf 63225878454323) (lf 63225878454323)) (node (lf 123709890977997) (lf 9298276008120105762874) (lf 123709890977997) (lf 123709890977997)) (node (lf 1958079) (lf 122610311200836) (lf 1958079) (lf 1958079))) (node (node (lf 5301985295) (lf 136350381572160) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023605) (lf 9297996768450533867548) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315726437) (lf 1008919579919646798) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 828737102790721544) (lf 3162407) (lf 3162407))) (node (node (lf 3959644179) (lf 981863889643962384) (lf 3959644179) (lf 3959644179)) (node (lf 47834057990151) (lf 119860189937704) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943823) (lf 1004418174752014344) (lf 16040943823) (lf 16040943823)) (node (lf 3277145) (lf 127550328487972) (lf 3277145) (lf 3277145))) (node (node (lf 15100813469) (lf 1135019265948090384) (lf 15100813469) (lf 15100813469)) (node (lf 1728595) (lf 927853685504589876) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1004413778718703654) (lf 2039929) (lf 2039929)) (node (lf 734172510832263184) (lf 101159096746026) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 13355786375) (lf 1008901984982138926) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 1080977167783411736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832738461) (lf 981897974504865856) (lf 14832738461) (lf 14832738461)) (node (lf 17249018097) (lf 1044946177043005514) (lf 17249018097) (lf 17249018097))) (node (node (lf 3422724115) (lf 117661435084835) (lf 3422724115) (lf 3422724115)) (node (lf 67624059232307) (lf 927853683893977116) (lf 67624059232307) (lf 67624059232307)) (node (lf 15638257863) (lf 1135039061183922288) (lf 15638257863) (lf 15638257863)) (node (lf 3375413) (lf 891787498916200456) (lf 3375413) (lf 3375413))) (node (node (lf 10478164982626875818004) (lf 79169132494864) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8486430125394151096454) (lf 1117005965339246632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990771) (lf 105013293056020) (lf 1990771) (lf 1990771)) (node (lf 3195235) (lf 127550328635428) (lf 3195235) (lf 3195235))) (node (node (lf 1368103) (lf 98959536488472) (lf 1368103) (lf 1368103)) (node (lf 14765670548) (lf 9150548929844295155764) (lf 14765670548) (lf 14765670548)) (node (lf 8389615731) (lf 105015306321970) (lf 8389615731) (lf 8389615731)) (node (lf 95668450738200) (lf 909828284765143096) (lf 95668450738200) (lf 95668450738200)))) (node (node (node (lf 900799099506311300) (lf 981884785264377910) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170901) (lf 1135039055815114776) (lf 12148170901) (lf 12148170901)) (node (lf 106390194929471084095537184) (lf 1135039055815114816) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260681) (lf 666607514057605128) (lf 3260681) (lf 3260681))) (node (node (lf 10182836931263069331474) (lf 1117005970372755534) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 68723570860061) (lf 8855446047466539712540) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506789388489) (lf 8855419057754612645974) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440961) (lf 828743699055067156) (lf 3440961) (lf 3440961))) (node (node (lf 221207) (lf 8043591143241168617488) (lf 221207) (lf 221207)) (node (lf 113813212455051) (lf 8855247898978539700270) (lf 113813212455051) (lf 113813212455051)) (node (lf 2040051) (lf 122607894986788) (lf 2040051) (lf 2040051)) (node (lf 3506545) (lf 91264028852262) (lf 3506545) (lf 3506545))) (node (node (lf 57727112241189) (lf 109963242799128) (lf 57727112241189) (lf 57727112241189)) (node (lf 9076798001593970114710) (lf 112163609296950) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 1004411580903374904) (lf 2072701) (lf 2072701)) (node (lf 117660831105048) (lf 5906137148) (lf 117660831105048) (lf 117660831105048))))) (node (node (node (node (lf 1138823) (lf 109962102800412) (lf 990900775847395398) (lf 1138823)) (node (lf 11142328850567594852366) (lf 1116994970222805016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191345281055680184474) (lf 1116994970222854202) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 7248535612) (lf 2105591) (lf 2105591))) (node (node (lf 1286277) (lf 13691805760) (lf 1286277) (lf 1286277)) (node (lf 35737953558581) (lf 8264952078723155656732) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925351) (lf 1008926176720978010) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 6789149491433807593480) (lf 3359007) (lf 3359007))) (node (node (lf 31337759285257) (lf 1135030264486920288) (lf 31337759285257) (lf 31337759285257)) (node (lf 581699) (lf 13422297128) (lf 581699) (lf 581699)) (node (lf 1639378441399517284) (lf 1004393985495842824) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178833) (lf 91262283989028) (lf 3178833) (lf 3178833))) (node (node (lf 1318945) (lf 927851484065415184) (lf 1318945) (lf 1318945)) (node (lf 113813078204559) (lf 963869282075672628) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147447) (lf 7248535588) (lf 8121147447) (lf 8121147447)) (node (lf 3441023) (lf 1044926379994873894) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122437) (lf 13423370280) (lf 1122437) (lf 1122437)) (node (lf 63225878437907) (lf 136352864600088) (lf 63225878437907) (lf 63225878437907)) (node (lf 16980353243) (lf 123158724870208) (lf 16980353243) (lf 16980353243)) (node (lf 8658067569) (lf 12818677828) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892706443) (lf 13691846819) (lf 13892706443) (lf 13892706443)) (node (lf 35737953443865) (lf 981870486714056732) (lf 35737953443865) (lf 35737953443865)) (node (lf 7315693605) (lf 981902380201885782) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 828737104132898824) (lf 3162411) (lf 3162411))) (node (node (lf 10537361547) (lf 1134986279256260624) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504384708614) (lf 138551887888424) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040714415) (lf 1044940126038065160) (lf 16040714415) (lf 16040714415)) (node (lf 3473755) (lf 101159096746020) (lf 3473755) (lf 3473755))) (node (node (lf 303139) (lf 9298140877041540218896) (lf 303139) (lf 303139)) (node (lf 12470512451469747699730) (lf 1080976072835465268) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872528070710259417144) (lf 1044957720237375526) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 89619861864464) (lf 127550328635434) (lf 89619861864464) (lf 89619861864464)))) (node (node (node (lf 13355901063) (lf 98966985769012) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579221) (lf 1008923970718318616) (lf 31339638579221) (lf 31339638579221)) (node (lf 794719) (lf 1135020364117164096) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 1044957723190165586) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 123158993305635) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 1080976071224852508) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577781959) (lf 8855401038958056620110) (lf 16577781959) (lf 16577781959)) (node (lf 3408183) (lf 1044909887320686600) (lf 3408183) (lf 3408183))) (node (node (lf 10478164998020239958036) (lf 963849490866176016) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 15570903238) (lf 1080981565829988392) (lf 15570903238) (lf 15570903238)) (node (lf 8255332403) (lf 122605479165972) (lf 8255332403) (lf 8255332403)) (node (lf 3539303) (lf 7248314404) (lf 3539303) (lf 3539303))) (node (node (lf 88859811120685952419553314) (lf 13690535960) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48934106587159) (lf 9150566944242804670516) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255332443) (lf 1004411580500721714) (lf 8255332443) (lf 8255332443)) (node (lf 107214597963800) (lf 1044936275599523896) (lf 107214597963800) (lf 107214597963800)))) (node (node (node (lf 1138699) (lf 102265520652346) (lf 1138699) (lf 1138699)) (node (lf 31339772796967) (lf 85766202261532) (lf 31339772796967) (lf 31339772796967)) (node (lf 1153045214564941984) (lf 119860459274330) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408145) (lf 666607515668217864) (lf 3408145) (lf 3408145))) (node (node (lf 10537312403) (lf 1008923975214694486) (lf 10537312403) (lf 10537312403)) (node (lf 68723570810909) (lf 9298275991627431346204) (lf 68723570810909) (lf 68723570810909)) (node (lf 1080992019110461640) (lf 9298239994716249522262) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3547567) (lf 801722102096216084) (lf 3547567) (lf 3547567))) (node (node (lf 516111) (lf 9297969740255699828752) (lf 516111) (lf 516111)) (node (lf 129207314800843) (lf 1135017068938100782) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990837) (lf 14965833764) (lf 1990837) (lf 1990837)) (node (lf 3408249) (lf 91266713206822) (lf 3408249) (lf 3408249))) (node (node (lf 31338833158153) (lf 981883680853491736) (lf 31338833158153) (lf 31338833158153)) (node (lf 66526963769369) (lf 1008918478931623990) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020102025499227422780) (lf 122607895248952) (lf 14020102025499227422780) (lf 14020102025499227422780)) (node (lf 123151745310744) (lf 108857557303356) (lf 123151745310744) (lf 123151745310744)))))) (node (node (node (node (node (lf 155653) (lf 136352529055768) (lf 1044946171204288572) (lf 155653)) (node (lf 32438747488267) (lf 100059853537304) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033349713947) (lf 8265123229802647207990) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056891) (lf 122607895412792) (lf 1056891) (lf 1056891))) (node (node (lf 1269899) (lf 927843788759089210) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123407757334) (lf 1008892084880736284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876647) (lf 963883583377424462) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 74769609555976) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 1135024764781297750) (lf 1237015) (lf 1237015)) (node (lf 516143) (lf 1008905279020367912) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 9298276037806919712880) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 7453313349478921994260) (lf 3293509) (lf 3293509))) (node (node (lf 1564833) (lf 9297996761853464100880) (lf 1564833) (lf 1564833)) (node (lf 8634058123378647646346) (lf 8264961099116549947444) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16711983285) (lf 122609103093796) (lf 16711983285) (lf 16711983285)) (node (lf 3187075) (lf 8117369124431514189862) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 963877533110681628) (lf 1335435) (lf 1335435)) (node (lf 1433745) (lf 117653516058648) (lf 1433745) (lf 1433745)) (node (lf 68725987057755) (lf 1008918479200059450) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 122609103093828) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 119857706909760) (lf 1171471) (lf 1171471)) (node (lf 35737953558553) (lf 8264961085922410414108) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925315) (lf 1117015866312949856) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 8560036922513145774088) (lf 3522847) (lf 3522847))) (node (node (lf 84628054252200188107210772) (lf 810727101253746704) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1728707) (lf 123151745286184) (lf 1728707) (lf 1728707)) (node (lf 7449960495) (lf 105012487749640) (lf 7449960495) (lf 7449960495)) (node (lf 3342675) (lf 909818389160312868) (lf 3342675) (lf 3342675))) (node (node (lf 2214797329) (lf 1135017066924834832) (lf 2214797329) (lf 2214797329)) (node (lf 1071978770998018190) (lf 112163609280564) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130743) (lf 860288695038050342) (lf 16712130743) (lf 16712130743)) (node (lf 89620667195420) (lf 7748542329347709157414) (lf 89620667195420) (lf 89620667195420)))) (node (node (node (lf 4764803079) (lf 138549404860456) (lf 4764803079) (lf 4764803079)) (node (lf 102816619602099) (lf 123158993305624) (lf 102816619602099) (lf 102816619602099)) (node (lf 15101305037) (lf 117661435084864) (lf 15101305037) (lf 15101305037)) (node (lf 8658034753) (lf 122608834773062) (lf 8658034753) (lf 8658034753))) (node (node (lf 1140973577) (lf 119860190797914) (lf 1140973577) (lf 1140973577)) (node (lf 12416630964) (lf 112163609083932) (lf 12416630964) (lf 12416630964)) (node (lf 7047274567) (lf 1008926176989413466) (lf 7047274567) (lf 7047274567)) (node (lf 3359023) (lf 909801896486076424) (lf 3359023) (lf 3359023))) (node (node (lf 12550627467) (lf 900805697044971536) (lf 12550627467) (lf 12550627467)) (node (lf 118210990497927) (lf 131955086458920) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211049) (lf 122605478903828) (lf 7584211049) (lf 7584211049)) (node (lf 3375457) (lf 1044936275599491108) (lf 3375457) (lf 3375457))) (node (node (lf 1466531) (lf 837755296490422296) (lf 1466531) (lf 1466531)) (node (lf 16309248211) (lf 8265069185507607035956) (lf 16309248211) (lf 16309248211)) (node (lf 16712130793) (lf 122608834625578) (lf 16712130793) (lf 16712130793)) (node (lf 927831143100301328) (lf 8560118010396182773810) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 22541129293829) (lf 1116991674574110772) (lf 22541129293829) (lf 22541129293829)) (node (lf 33538930286613) (lf 1080983764853276696) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827035) (lf 1008926169741606976) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 14966161496) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 136353133650040) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 8265069172313467502620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282196226605860044900) (lf 9150566958536455831630) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359035) (lf 81367887282196) (lf 3359035) (lf 3359035))) (node (node (lf 14832345237) (lf 1134986279256391696) (lf 14832345237) (lf 14832345237)) (node (lf 15570903176) (lf 1117012562409111592) (lf 15570903176) (lf 15570903176)) (node (lf 1990867) (lf 105014500835364) (lf 1990867) (lf 1990867)) (node (lf 3195245) (lf 120952453791780) (lf 3195245) (lf 3195245))) (node (node (lf 819750800901554310) (lf 131948911853592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 103367511432038939215151126) (lf 9298239976024551850036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599003) (lf 1044940128856637490) (lf 16980599003) (lf 16980599003)) (node (lf 13422059544) (lf 101162318069816) (lf 13422059544) (lf 13422059544))))) (node (node (node (node (lf 155659) (lf 783715955829489692) (lf 7248478268) (lf 155659)) (node (lf 10994736881380117200906) (lf 1080963973643681816) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825608357357895706) (lf 109963645550650) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 122609640030268) (lf 1007735) (lf 1007735))) (node (node (lf 1286283) (lf 1080966176089964602) (lf 1286283) (lf 1286283)) (node (lf 135802102669463) (lf 918829991964557340) (lf 135802102669463) (lf 135802102669463)) (node (lf 942115) (lf 1117005970708299854) (lf 942115) (lf 942115)) (node (lf 3408153) (lf 74771354386440) (lf 3408153) (lf 3408153))) (node (node (lf 12282159251) (lf 1117012567442522202) (lf 12282159251) (lf 12282159251)) (node (lf 11806208975238779568160) (lf 1080963973643681832) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846250187) (lf 122609640030271) (lf 16846250187) (lf 16846250187)) (node (lf 3227975) (lf 81368424349716) (lf 3227975) (lf 3227975))) (node (node (lf 1826971) (lf 963849490866372624) (lf 1826971) (lf 1826971)) (node (lf 1695823) (lf 900822192135553076) (lf 1695823) (lf 1695823)) (node (lf 2072757) (lf 14965997604) (lf 2072757) (lf 2072757)) (node (lf 3416479) (lf 828753596807315494) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 1008913529384468508) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 138546787123224) (lf 1466419) (lf 1466419)) (node (lf 1567305453124927516) (lf 9150566947541339553850) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2023647) (lf 12818513988) (lf 2023647) (lf 2023647))) (node (node (lf 5301723147) (lf 123158389325888) (lf 5301723147) (lf 5301723147)) (node (lf 66524279136281) (lf 8264979100320919928860) (lf 66524279136281) (lf 66524279136281)) (node (lf 1597603) (lf 1135043458961997944) (lf 1597603) (lf 1597603)) (node (lf 3260709) (lf 1044909887320309768) (lf 3260709) (lf 3260709))) (node (node (lf 1946378251) (lf 112159849906192) (lf 1946378251) (lf 1946378251)) (node (lf 1459221259480481796) (lf 13691846696) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194343) (lf 891817738707189768) (lf 16175194343) (lf 16175194343)) (node (lf 3490135) (lf 91266713174052) (lf 3490135) (lf 3490135))) (node (node (lf 6509830161) (lf 1008918476381487120) (lf 6509830161) (lf 6509830161)) (node (lf 7583948817) (lf 1080973873812209716) (lf 7583948817) (lf 7583948817)) (node (lf 16577781943) (lf 105014501081126) (lf 16577781943) (lf 16577781943)) (node (lf 13423370275) (lf 8560280133385698639910) (lf 13423370275) (lf 13423370275)))) (node (node (node (lf 9597689991) (lf 112161864310830) (lf 9597689991) (lf 9597689991)) (node (lf 8929061901273753084066) (lf 963883575726948376) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 123709890863261) (lf 136353133035584) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249050873) (lf 1004418179181199434) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319057) (lf 136352865214584) (lf 1319057) (lf 1319057)) (node (lf 16644513972) (lf 1008916278163537948) (lf 16644513972) (lf 16644513972)) (node (lf 108203214782563847118569510) (lf 1080987069562355808) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3227955) (lf 74774038937608) (lf 3227955) (lf 3227955))) (node (node (lf 1286173) (lf 8855139796094808195088) (lf 1286173) (lf 1286173)) (node (lf 127008023044231) (lf 981897974504865832) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175194345) (lf 1004400583371014164) (lf 16175194345) (lf 16175194345)) (node (lf 3514795) (lf 111055640952868) (lf 3514795) (lf 3514795))) (node (node (lf 10773348921001831055364) (lf 981870486713761816) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1810643) (lf 8043744285419708792884) (lf 1810643) (lf 1810643)) (node (lf 141303956185273) (lf 127556167467050) (lf 141303956185273) (lf 141303956185273)) (node (lf 1134996725959720976) (lf 1044932977064869938) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 9740061023700435124228) (lf 107214598045750) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11363464596172608782356) (lf 1117015860944044056) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 6510321753) (lf 1117015860944044096) (lf 6510321753) (lf 6510321753)) (node (lf 3457287) (lf 127556167499880) (lf 3457287) (lf 3457287))) (node (node (lf 29139004497941) (lf 1008919577168183374) (lf 29139004497941) (lf 29139004497941)) (node (lf 68723839311931) (lf 9298122869240100470812) (lf 68723839311931) (lf 68723839311931)) (node (lf 132506789404873) (lf 9298167932724164952142) (lf 132506789404873) (lf 132506789404873)) (node (lf 3350935) (lf 747678906030800916) (lf 3350935) (lf 3350935))) (node (node (lf 270351) (lf 918833289694183440) (lf 270351) (lf 270351)) (node (lf 12175328519691862294538) (lf 1117024657037197352) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315699) (lf 105015306240036) (lf 16846315699) (lf 16846315699)) (node (lf 3285391) (lf 801731996492840998) (lf 3285391) (lf 3285391))) (node (node (lf 8486322024707295297670) (lf 819754091852234776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 999917328870719638) (lf 112162400370742) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 122607895019576) (lf 16846250203) (lf 16846250203)) (node (lf 13691805720) (lf 1044936275599753272) (lf 13691805720) (lf 13691805720))))) (node (node (node (node (lf 1204357) (lf 89620667170844) (lf 120952453791812) (lf 1204357)) (node (lf 61026049810471) (lf 112162668757016) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003407855819) (lf 981886979388473402) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 127556167467068) (lf 974943) (lf 974943))) (node (node (lf 1286289) (lf 13423108160) (lf 1286289) (lf 1286289)) (node (lf 9076653869361651826838) (lf 918833290499489820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 1080981571735781462) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 1044909887320260616) (lf 3391773) (lf 3391773))) (node (node (lf 14429905047) (lf 1117015863829921888) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 112162668757032) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788193594314408036) (lf 1004384089891045384) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 81369766526996) (lf 3244363) (lf 3244363))) (node (node (lf 1564815) (lf 1116971880478670864) (lf 1564815) (lf 1564815)) (node (lf 5302181903) (lf 109963242897460) (lf 5302181903) (lf 5302181903)) (node (lf 8121147507) (lf 127550328922148) (lf 8121147507) (lf 8121147507)) (node (lf 3359103) (lf 91264028999718) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483200005) (lf 1135014318951071772) (lf 2483200005) (lf 2483200005)) (node (lf 32439284424723) (lf 119860189937688) (lf 32439284424723) (lf 32439284424723)) (node (lf 139103322218715) (lf 13691846720) (lf 139103322218715) (lf 139103322218715)) (node (lf 1827007) (lf 127556167467076) (lf 1827007) (lf 1827007))) (node (node (lf 9731956871) (lf 136352529055808) (lf 9731956871) (lf 9731956871)) (node (lf 31339638497305) (lf 109961632284700) (lf 31339638497305) (lf 31339638497305)) (node (lf 7047258181) (lf 1080977173957705806) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 7305739390291907379208) (lf 3309863) (lf 3309863))) (node (node (lf 3959644171) (lf 1008885487810838544) (lf 3959644171) (lf 3959644171)) (node (lf 12027736550504854511682) (lf 123158724870184) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943791) (lf 105012487979016) (lf 16040943791) (lf 16040943791)) (node (lf 3359067) (lf 828760191729549348) (lf 3359067) (lf 3359067))) (node (node (lf 15100813457) (lf 9298086833846011674640) (lf 15100813457) (lf 15100813457)) (node (lf 63228026216531) (lf 963882482523619380) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926621024345) (lf 1004418176765280294) (lf 70926621024345) (lf 70926621024345)) (node (lf 783715955024183312) (lf 909828284765110314) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 11208351879) (lf 1116999921649516590) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 1117005965339246616) (lf 1482805) (lf 1482805)) (node (lf 16980353181) (lf 1008919572671742016) (lf 16980353181) (lf 16980353181)) (node (lf 17249018081) (lf 1044957722653294666) (lf 17249018081) (lf 17249018081))) (node (node (lf 5570207763) (lf 117661435715670) (lf 5570207763) (lf 5570207763)) (node (lf 32439015923739) (lf 963882480913006620) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257831) (lf 1135043459230433400) (lf 15638257831) (lf 15638257831)) (node (lf 3391797) (lf 909801897425715208) (lf 3391797) (lf 3391797))) (node (node (lf 85837127663781805736280084) (lf 109960826781712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466154191170060422) (lf 1135020364117164072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986896979) (lf 81370236289044) (lf 7986896979) (lf 7986896979)) (node (lf 3228003) (lf 7248248868) (lf 3228003) (lf 3228003))) (node (node (lf 30239724216359) (lf 100059182333976) (lf 30239724216359) (lf 30239724216359)) (node (lf 1761367) (lf 9298122882434240004148) (lf 1761367) (lf 1761367)) (node (lf 8389615723) (lf 122607492366386) (lf 8389615723) (lf 8389615723)) (node (lf 107214061027352) (lf 945857082320977976) (lf 107214061027352) (lf 107214061027352)))) (node (node (node (lf 109960357789828) (lf 1008906383028650038) (lf 109960357789828) (lf 109960357789828)) (node (lf 12416622741) (lf 1135043453861691416) (lf 12416622741) (lf 12416622741)) (node (lf 140752589668572) (lf 1135043453861691456) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293449) (lf 6124985639985762959368) (lf 3293449) (lf 3293449))) (node (node (lf 10182836929063844724740) (lf 1135020366734786638) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35738221977629) (lf 9150593952646429409308) (lf 35738221977629) (lf 35738221977629)) (node (lf 136904835899593) (lf 9150566962934502342742) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473729) (lf 81367887331348) (lf 3473729) (lf 3473729))) (node (node (lf 221199) (lf 8264952072126085890064) (lf 221199) (lf 221199)) (node (lf 129207314784459) (lf 837765192497971246) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712097973) (lf 12818284580) (lf 16712097973) (lf 16712097973)) (node (lf 3539315) (lf 909818389160345638) (lf 3539315) (lf 3539315))) (node (node (lf 31338833174537) (lf 112162266054680) (lf 31338833174537) (lf 31338833174537)) (node (lf 66526963769431) (lf 963880283634581558) (lf 66526963769431) (lf 66526963769431)) (node (lf 68726792364093) (lf 1004413779926663224) (lf 68726792364093) (lf 68726792364093)) (node (lf 119859854393368) (lf 120952453627964) (lf 119859854393368) (lf 119859854393368))))) (node (node (node (node (lf 1204359) (lf 109964250284060) (lf 120953527566424) (lf 1204359)) (node (lf 11142328850567594819598) (lf 1135009369000722456) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675162) (lf 1135009369000771642) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 108864469516356) (lf 2105583) (lf 2105583))) (node (node (lf 13758603397) (lf 113260637044800) (lf 13758603397) (lf 13758603397)) (node (lf 31339772813353) (lf 8855247889082935050268) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990887) (lf 1080983770759037018) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 747672308961034248) (lf 3408159) (lf 3408159))) (node (node (lf 48929945329673) (lf 1135039058432458864) (lf 48929945329673) (lf 48929945329673)) (node (lf 614467) (lf 13690732584) (lf 614467) (lf 614467)) (node (lf 1639378441600868452) (lf 860285394489851912) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3211601) (lf 801731996492808228) (lf 3211601) (lf 3211601))) (node (node (lf 2214830105) (lf 981894679593959440) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717199) (lf 1008905279020466228) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986896951) (lf 14966161444) (lf 7986896951) (lf 7986896951)) (node (lf 3473791) (lf 91266713354278) (lf 3473791) (lf 3473791)))) (node (node (node (lf 10000343173) (lf 13691543592) (lf 10000343173) (lf 10000343173)) (node (lf 92484965266054652776169490) (lf 138551887888408) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14832853149) (lf 131954818023488) (lf 14832853149) (lf 14832853149)) (node (lf 8658067553) (lf 7248535620) (lf 8658067553) (lf 8658067553))) (node (node (lf 11745222791) (lf 113263121031246) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023593) (lf 1008892084880932892) (lf 66524816023593) (lf 66524816023593)) (node (lf 6778560549) (lf 1008923977966157910) (lf 6778560549) (lf 6778560549)) (node (lf 3244331) (lf 8117396129536604045320) (lf 3244331) (lf 3244331))) (node (node (lf 12550643867) (lf 702640709391581200) (lf 12550643867) (lf 12550643867)) (node (lf 118211393167559) (lf 113263388508200) (lf 118211393167559) (lf 118211393167559)) (node (lf 8855513644349823500462) (lf 1044957718224109576) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490139) (lf 101159633616932) (lf 3490139) (lf 3490139))) (node (node (lf 319523) (lf 9298167898639304491024) (lf 319523) (lf 319523)) (node (lf 12470512453668770955282) (lf 1117004869854494772) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710259286072) (lf 122606687453222) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 79169334018064) (lf 7248248874) (lf 79169334018064) (lf 79169334018064)))) (node (node (node (lf 13356032135) (lf 109964250480692) (lf 13356032135) (lf 13356032135)) (node (lf 33538661834789) (lf 1080981565829988376) (lf 33538661834789) (lf 33538661834789)) (node (lf 778331) (lf 981902372551442496) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 122609640243282) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 123158993854560) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 1117004868243882012) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781927) (lf 9150548944137946316878) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 8560280116893024223240) (lf 3424567) (lf 3424567))) (node (node (lf 10537361557) (lf 981863889644093456) (lf 10537361557) (lf 10537361557)) (node (lf 13490503816) (lf 1117010363385823272) (lf 13490503816) (lf 13490503816)) (node (lf 7718199347) (lf 1004411578487455764) (lf 7718199347) (lf 7718199347)) (node (lf 3211625) (lf 108857557303332) (lf 3211625) (lf 3211625))) (node (node (lf 88859811120682653817520134) (lf 113254932480024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 65426915254343) (lf 8855446060660679245876) (lf 65426915254343) (lf 65426915254343)) (node (lf 8255332411) (lf 1004413779524010034) (lf 8255332411) (lf 8255332411)) (node (lf 102265520603160) (lf 101162318004280) (lf 102265520603160) (lf 102265520603160)))) (node (node (node (lf 2885902347) (lf 107214866481210) (lf 2885902347) (lf 2885902347)) (node (lf 30239992635415) (lf 109961632088092) (lf 30239992635415) (lf 30239992635415)) (node (lf 140752589668512) (lf 123158994157664) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457297) (lf 666607516205088776) (lf 3457297) (lf 3457297))) (node (node (lf 10537312389) (lf 1008923977362178134) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 819754091852234792) (lf 1564735) (lf 1564735)) (node (lf 1117020816129425608) (lf 9150593986731289870426) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178821) (lf 8560090972305744085012) (lf 3178821) (lf 3178821))) (node (node (lf 86441664369572614215221262) (lf 819734301314039824) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 120410416439435) (lf 1008918478394753070) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980582629) (lf 108864469516324) (lf 16980582629) (lf 16980582629)) (node (lf 3424633) (lf 801731997163995174) (lf 3424633) (lf 3424633))) (node (node (lf 57728185999397) (lf 1008905279020367896) (lf 57728185999397) (lf 57728185999397)) (node (lf 1549304248486510616) (lf 1117004869988712502) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 114852675792889672121417788) (lf 1004423675531460664) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (node (lf 123158389325848) (lf 990900775847247932) (lf 123158389325848) (lf 123158389325848)))))) (node (node (node (node (node (lf 548869) (lf 138549404860440) (lf 1044950569250865212) (lf 548869)) (node (lf 58827831894059) (lf 112162400288792) (lf 58827831894059) (lf 58827831894059)) (node (lf 104576584825608357357961290) (lf 9150593966940080570422) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056887) (lf 12818350140) (lf 1056887) (lf 1056887))) (node (node (lf 1663115) (lf 981886984287633466) (lf 1663115) (lf 1663115)) (node (lf 101717107957927) (lf 1080949679992406044) (lf 101717107957927) (lf 101717107957927)) (node (lf 942183) (lf 981897981886939214) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 801715503818375176) (lf 3293461) (lf 3293461))) (node (node (lf 3691192343) (lf 1135024766928781398) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 1080962874132037672) (lf 1564859) (lf 1564859)) (node (lf 7315742763) (lf 12818571300) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 828743701202665492) (lf 3342661) (lf 3342661))) (node (node (lf 1826977) (lf 109960826978320) (lf 1826977) (lf 1826977)) (node (lf 8634058124478159274122) (lf 8855256909476329340980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2039989) (lf 115461539381284) (lf 2039989) (lf 2039989)) (node (lf 3219847) (lf 801732000385220646) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 981874339434151964) (lf 1597579) (lf 1597579)) (node (lf 1974447) (lf 123151745286168) (lf 1974447) (lf 1974447)) (node (lf 53332555816989) (lf 1135019268766662714) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 115461539381316) (lf 2056415) (lf 2056415))) (node (node (lf 3154255887) (lf 119859854393408) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023607) (lf 837755296893321244) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925283) (lf 1135030264822464608) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 747672312182259720) (lf 3178789) (lf 3178789))) (node (node (lf 84628054252200188107210760) (lf 819734300642705424) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 178127595151426) (lf 131948912050216) (lf 178127595151426) (lf 178127595151426)) (node (lf 7449927727) (lf 122604673794056) (lf 7449927727) (lf 7449927727)) (node (lf 3359063) (lf 91265370996772) (lf 3359063) (lf 3359063))) (node (node (lf 4362346521) (lf 927853683088670736) (lf 4362346521) (lf 4362346521)) (node (lf 8781650092016033906830) (lf 927851486481334324) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880279) (lf 1004403883113906214) (lf 16577880279) (lf 16577880279)) (node (lf 10939293736) (lf 8117477210822571278374) (lf 10939293736) (lf 10939293736)))) (node (node (node (lf 4764917767) (lf 837765199141748782) (lf 4764917767) (lf 4764917767)) (node (lf 100617462112403) (lf 131955086458904) (lf 100617462112403) (lf 100617462112403)) (node (lf 16980386013) (lf 119860458373184) (lf 16980386013) (lf 16980386013)) (node (lf 8657969249) (lf 1004423676470984774) (lf 8657969249) (lf 8657969249))) (node (node (lf 1224996691971784712) (lf 123158725419104) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 136351858475188) (lf 927851484870721564) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047274535) (lf 1080983771027472474) (lf 7047274535) (lf 7047274535)) (node (lf 3457327) (lf 74772696760328) (lf 3457327) (lf 3457327))) (node (node (lf 14698111115) (lf 918820095554453520) (lf 14698111115) (lf 14698111115)) (node (lf 127008023109831) (lf 136353133035560) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194665) (lf 1004393986301149204) (lf 7584194665) (lf 7584194665)) (node (lf 3408225) (lf 101162317971492) (lf 3408225) (lf 3408225))) (node (node (lf 29139809902597) (lf 85766202163224) (lf 29139809902597) (lf 29139809902597)) (node (lf 14698569875) (lf 8855364995867386429492) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456441) (lf 12818513962) (lf 136905775456441) (lf 136905775456441)) (node (lf 963877532305375248) (lf 97861098766386) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 22541666230281) (lf 1116999922052169780) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339638464533) (lf 1117012562409111576) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827031) (lf 1080983764853276736) (lf 1827031) (lf 1827031)) (node (lf 3318163) (lf 1044957723861254236) (lf 3318163) (lf 3318163))) (node (node (lf 14161436819) (lf 138552156643452) (lf 14161436819) (lf 14161436819)) (node (lf 137451705688218) (lf 8855364982673246896156) (lf 137451705688218) (lf 137451705688218)) (node (lf 13282160193960349040680) (lf 9298140911126400680014) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391803) (lf 81368424153108) (lf 3391803) (lf 3391803))) (node (node (lf 990879889489084564) (lf 6715425569931664982032) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663051) (lf 1080987063388209192) (lf 1663051) (lf 1663051)) (node (lf 1990835) (lf 122606686879780) (lf 1990835) (lf 1990835)) (node (lf 3244397) (lf 127550328864804) (lf 3244397) (lf 3244397))) (node (node (lf 1035927981531652258) (lf 136347495235608) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 103367511432038939215052822) (lf 9298276004821570879540) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 1044957721042681906) (lf 16980598971) (lf 16980598971)) (node (lf 13423108120) (lf 891813887195267128) (lf 13423108120) (lf 13423108120))))) (node (node (node (node (lf 77978150488493595035746308) (lf 810737553593761820) (lf 1044956066809086012) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 1116992771199516696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 104576584825607806998102042) (lf 112162668806202) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007727) (lf 12818513980) (lf 1007727) (lf 1007727))) (node (node (lf 1679499) (lf 1116994973108994106) (lf 1679499) (lf 1679499)) (node (lf 7010591510958326464662) (lf 6862999529118679597084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 1135020369217814606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 909801896485879816) (lf 3424537) (lf 3424537))) (node (node (lf 14429642899) (lf 1135026963804553306) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 1116992771199516712) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 137454927306954) (lf 122610311200831) (lf 137454927306954) (lf 137454927306954)) (node (lf 3260743) (lf 891794094777925652) (lf 3260743) (lf 3260743))) (node (node (lf 1237135) (lf 981863889644290064) (lf 1237135) (lf 1237135)) (node (lf 5302214727) (lf 918836590645035060) (lf 5302214727) (lf 5302214727)) (node (lf 1876149) (lf 120959097602084) (lf 1876149) (lf 1876149)) (node (lf 3441021) (lf 8117396146029278461990) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1409359877) (lf 1080953531236483100) (lf 1409359877) (lf 1409359877)) (node (lf 32439284441139) (lf 13691846680) (lf 32439284441139) (lf 32439284441139)) (node (lf 1567320846489067548) (lf 9298167921729048674362) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2023615) (lf 14965997636) (lf 2023615) (lf 2023615))) (node (node (lf 3154239495) (lf 131948912074816) (lf 3154239495) (lf 3154239495)) (node (lf 35737953542185) (lf 8855274910680699322396) (lf 35737953542185) (lf 35737953542185)) (node (lf 8929278100447367282850) (lf 963883583645859918) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 801715506368626696) (lf 3309861) (lf 3309861))) (node (node (lf 3959660571) (lf 927820693310210064) (lf 3959660571) (lf 3959660571)) (node (lf 1459221259480481796) (lf 113263120072744) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194319) (lf 1004411577682149384) (lf 16175194319) (lf 16175194319)) (node (lf 3539287) (lf 101158828195876) (lf 3539287) (lf 3539287))) (node (node (lf 6510092321) (lf 1080976070419546128) (lf 6510092321) (lf 6510092321)) (node (lf 7584096273) (lf 1117002670831239220) (lf 7584096273) (lf 7584096273)) (node (lf 16577650871) (lf 122606687125542) (lf 16577650871) (lf 16577650871)) (node (lf 13691543619) (lf 990883184735125542) (lf 13691543619) (lf 13691543619)))) (node (node (node (lf 10134560903) (lf 927837191689322542) (lf 10134560903) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 981897974504865816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 139103322218653) (lf 138552156323904) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050865) (lf 122609103208522) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805715081) (lf 138551888470140) (lf 10805715081) (lf 10805715081)) (node (lf 1531963) (lf 1080973872201596956) (lf 1531963) (lf 1531963)) (node (lf 16040927463) (lf 1117015866581385312) (lf 16040927463) (lf 16040927463)) (node (lf 3277107) (lf 74772696825864) (lf 3277107) (lf 3277107))) (node (node (lf 51131384569877) (lf 9297861653864642740240) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466157489772093634) (lf 1008919572671741992) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17248952553) (lf 1004403881905946644) (lf 17248952553) (lf 17248952553)) (node (lf 3539297) (lf 5906071588) (lf 3539297) (lf 3539297))) (node (node (lf 88255274414891845003001860) (lf 1008892084880637976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1728661) (lf 8265105214304626065460) (lf 1728661) (lf 1728661)) (node (lf 1153058410315186360) (lf 127558314950698) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 89620666875928) (lf 101159633649720) (lf 89620666875928) (lf 89620666875928)))) (node (node (node (lf 9740061028098481635332) (lf 109964250497078) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11363464596172608667668) (lf 1135030259721961496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8657838173) (lf 1135030259721961536) (lf 8657838173) (lf 8657838173)) (node (lf 3178761) (lf 127550597431391) (lf 3178761) (lf 3178761))) (node (node (lf 29139004465157) (lf 1008919579315667022) (lf 29139004465157) (lf 29139004465157)) (node (lf 33539064504349) (lf 8265123215508996046876) (lf 33539064504349) (lf 33539064504349)) (node (lf 136904835915977) (lf 9298239990318203011150) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375425) (lf 8117315071340380995604) (lf 3375425) (lf 3375425))) (node (node (lf 516129) (lf 7600869285471334072336) (lf 516129) (lf 516129)) (node (lf 120410416455883) (lf 1135039055815114792) (lf 120410416455883) (lf 120410416455883)) (node (lf 16309182643) (lf 122607492284452) (lf 16309182643) (lf 16309182643)) (node (lf 3457393) (lf 828753594659717158) (lf 3457393) (lf 3457393))) (node (node (lf 31338833174565) (lf 837768490630152216) (lf 31338833174565) (lf 31338833174565)) (node (lf 1108007568553951382) (lf 927841584031465526) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 105015709040696) (lf 16846250171) (lf 16846250171)) (node (lf 113262784528408) (lf 101162318233656) (lf 113262784528408) (lf 113262784528408))))) (node (node (node (node (lf 1335429) (lf 85766403784732) (lf 127550328864836) (lf 1335429)) (node (lf 61026049810447) (lf 963872580610506776) (lf 61026049810447) (lf 61026049810447)) (node (lf 120410684874907) (lf 1008908577555349562) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 127550328922172) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13758603409) (lf 13423370304) (lf 13758603409) (lf 13758603409)) (node (lf 9076653868811560468630) (lf 7600869292068403839004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 1117010368754810966) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 74774038741000) (lf 3490077) (lf 3490077))) (node (node (lf 13745439023113) (lf 1117015865977405536) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 1080966172666970152) (lf 1597507) (lf 1597507)) (node (lf 1639371844329750628) (lf 105012487553032) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3293515) (lf 1044916484390223892) (lf 3293515) (lf 3293515))) (node (node (lf 1826959) (lf 1134986279256588304) (lf 1826959) (lf 1826959)) (node (lf 100949364644899552838074382) (lf 112162266153012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147495) (lf 127558314950692) (lf 8121147495) (lf 8121147495)) (node (lf 3383707) (lf 909818389160493094) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 102265520603176) (lf 4630683653) (lf 4630683653)) (node (lf 63225878470707) (lf 123158724870168) (lf 63225878470707) (lf 63225878470707)) (node (lf 123709890977949) (lf 113263120072768) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445859000902036996286) (lf 127550328922180) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13892722831) (lf 138549404860480) (lf 13892722831) (lf 13892722831)) (node (lf 66524279119913) (lf 112160655540252) (lf 66524279119913) (lf 66524279119913)) (node (lf 7047258149) (lf 1117005970976735310) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 7453313342881852227592) (lf 3326247) (lf 3326247))) (node (node (lf 6107389979) (lf 1080943082922508304) (lf 6107389979) (lf 6107389979)) (node (lf 12027664488512300269574) (lf 131954818023464) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911055) (lf 122604674023432) (lf 16040911055) (lf 16040911055)) (node (lf 3391835) (lf 97860561813540) (lf 3391835) (lf 3391835))) (node (node (lf 123156108116112) (lf 8265105194513416765456) (lf 123156108116112) (lf 123156108116112)) (node (lf 50033618214931) (lf 981896881033134132) (lf 50033618214931) (lf 50033618214931)) (node (lf 66527500640313) (lf 122606687289382) (lf 66527500640313) (lf 66527500640313)) (node (lf 837759150552727568) (lf 101160975794218) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 13355835527) (lf 1135002774548742190) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286643) (lf 1135020364117164056) (lf 33538930286643) (lf 33538930286643)) (node (lf 9298167940976811278492) (lf 1080977167783411776) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17248952545) (lf 115461539430482) (lf 17248952545) (lf 17248952545))) (node (node (lf 3422740499) (lf 117661435977814) (lf 3422740499) (lf 3422740499)) (node (lf 67623924949035) (lf 981896879422521372) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911047) (lf 8043744299713359953998) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 945830694444744712) (lf 3424565) (lf 3424565))) (node (node (lf 10478164998020239958042) (lf 112159850037264) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8486466157489704943750) (lf 981902372551442472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986896947) (lf 122605479100436) (lf 7986896947) (lf 7986896947)) (node (lf 3309923) (lf 5906137124) (lf 3309923) (lf 3309923))) (node (node (lf 25841275035655) (lf 4295295000) (lf 25841275035655) (lf 25841275035655)) (node (lf 48934106587207) (lf 8265123228703135580212) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 105015306387506) (lf 8389615707) (lf 8389615707)) (node (lf 107214463729688) (lf 101160975827000) (lf 107214463729688) (lf 107214463729688)))) (node (node (node (lf 109960827576454) (lf 1116999922186387510) (lf 109960827576454) (lf 109960827576454)) (node (lf 101167217918100) (lf 810733698323644444) (lf 101167217918100) (lf 101167217918100)) (node (lf 123709958095008) (lf 113263389507662) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326217) (lf 6567707497755597504520) (lf 3326217) (lf 3326217))) (node (node (lf 10182836931262867980292) (lf 981902377450422358) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723839311925) (lf 9298167905236374257692) (lf 68723839311925) (lf 68723839311925)) (node (lf 136905372803273) (lf 9298140915524447191126) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506497) (lf 6789203541226405904404) (lf 3506497) (lf 3506497))) (node (node (lf 778267) (lf 8855247882485865283600) (lf 778267) (lf 778267)) (node (lf 120410282221707) (lf 112161863499822) (lf 120410282221707) (lf 120410282221707)) (node (lf 2072819) (lf 14965768228) (lf 2072819) (lf 2072819)) (node (lf 3252619) (lf 990883183660974118) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999399) (lf 927840484519739416) (lf 57728185999399) (lf 57728185999399)) (node (lf 53332287348761) (lf 1008916279908368438) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020102025499227553884) (lf 1004418177973239864) (lf 14020102025499227553884) (lf 14020102025499227553884)) (node (lf 123151745048600) (lf 127550328700988) (lf 123151745048600) (lf 123151745048600))))) (node (node (node (node (lf 1335431) (lf 112161126055964) (lf 1335431) (lf 1335431)) (node (lf 11745419407) (lf 13422297112) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956933029609626) (lf 112163609329722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 108858027065412) (lf 2105567) (lf 2105567))) (node (node (lf 1679493) (lf 113262784528448) (lf 1679493) (lf 1679493)) (node (lf 31339772813337) (lf 9150395794262824747036) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892547) (lf 1117012567778066522) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 747672309497905160) (lf 3440927) (lf 3440927))) (node (node (lf 48932092846101) (lf 702640708586242064) (lf 48932092846101) (lf 48932092846101)) (node (lf 680003) (lf 113254932676648) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 1004400582565707784) (lf 1957999) (lf 1957999)) (node (lf 3244369) (lf 828753594659684388) (lf 3244369) (lf 3244369))) (node (node (lf 2214830097) (lf 1008916277358231568) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998051014) (lf 1080962874132135988) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986798647) (lf 105014500868134) (lf 7986798647) (lf 7986798647)) (node (lf 3506559) (lf 91265371242534) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1220741) (lf 119857706909736) (lf 1220741) (lf 1220741)) (node (lf 92487031319406406334308386) (lf 113263388508184) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 139103053766861) (lf 136352864600128) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067521) (lf 14966161476) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892706439) (lf 117661166649379) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023577) (lf 1080949679992602652) (lf 66524816023577) (lf 66524816023577)) (node (lf 1908965) (lf 1080981572004216918) (lf 1908965) (lf 1908965)) (node (lf 3260715) (lf 8560117987306438590472) (lf 3260715) (lf 3260715))) (node (node (lf 14698127515) (lf 6641530507245635469328) (lf 14698127515) (lf 14698127515)) (node (lf 127007486189767) (lf 117661435084840) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974385) (lf 105012488142856) (lf 1974385) (lf 1974385)) (node (lf 3539291) (lf 891813885987192868) (lf 3539291) (lf 3539291))) (node (node (lf 352291) (lf 9298239956233342550032) (lf 352291) (lf 352291)) (node (lf 14698602707) (lf 1135019268364009524) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543862660726840) (lf 105015708942378) (lf 13872496543862660726840) (lf 13872496543862660726840)) (node (lf 107212047908880) (lf 120952453627946) (lf 107212047908880) (lf 107212047908880)))) (node (node (node (lf 7305658333200028598407) (lf 112162266964020) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538661834773) (lf 1117010363385823256) (lf 33538661834773) (lf 33538661834773)) (node (lf 778327) (lf 1008923970718318656) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 122610311200856) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 123158994116704) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 1135019266753396764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15503777959) (lf 9298122896727891165262) (lf 15503777959) (lf 15503777959)) (node (lf 3473719) (lf 1044909887589253128) (lf 3473719) (lf 3473719))) (node (node (lf 14832345243) (lf 1008885487810969616) (lf 14832345243) (lf 14832345243)) (node (lf 127556839325832) (lf 1135024762163740712) (lf 127556839325832) (lf 127556839325832)) (node (lf 13651140118578511626290) (lf 122605479329812) (lf 13651140118578511626290) (lf 13651140118578511626290)) (node (lf 3228009) (lf 111056580591652) (lf 3228009) (lf 3228009))) (node (node (lf 100617059360903) (lf 117653515862040) (lf 100617059360903) (lf 100617059360903)) (node (lf 48934106488855) (lf 9150593965840568942644) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255135803) (lf 1004418177570586674) (lf 8255135803) (lf 8255135803)) (node (lf 107214866432024) (lf 101160975892536) (lf 107214866432024) (lf 107214866432024)))) (node (node (node (lf 5033517067) (lf 109963646361658) (lf 5033517067) (lf 5033517067)) (node (lf 65424633258023) (lf 112160655343644) (lf 65424633258023) (lf 65424633258023)) (node (lf 843877) (lf 131955087179888) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 666607517547266056) (lf 3490065) (lf 3490065))) (node (node (lf 12147990677) (lf 1080981571400237142) (lf 12147990677) (lf 12147990677)) (node (lf 532543) (lf 98960341893160) (lf 532543) (lf 532543)) (node (lf 1117024664621465800) (lf 9298276025712291807322) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3195205) (lf 828743699323617300) (lf 3195205) (lf 3195205))) (node (node (lf 1319067) (lf 9150404794865009737744) (lf 1319067) (lf 1319067)) (node (lf 129206509461643) (lf 8265069182209072152622) (lf 129206509461643) (lf 129206509461643)) (node (lf 2072825) (lf 108858027065380) (lf 2072825) (lf 2072825)) (node (lf 3449251) (lf 801731997700866086) (lf 3449251) (lf 3449251))) (node (node (lf 57727112224777) (lf 1080962874132037656) (lf 57727112224777) (lf 57727112224777)) (node (lf 1549304248956297240) (lf 8265069186607118663734) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16980599005) (lf 1044940129259290680) (lf 16980599005) (lf 16980599005)) (node (lf 131954482479128) (lf 1044943972181000252) (lf 131954482479128) (lf 131954482479128)))))) (node (node (node (node (node (lf 90119) (lf 138551552344088) (lf 120952453791804) (lf 90119)) (node (lf 10994736881380318601250) (lf 963870381587218456) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 104575551798932480008470554) (lf 9298167919530025418806) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056879) (lf 14965833788) (lf 1056879) (lf 1056879))) (node (node (lf 10537279627) (lf 1008908582051905594) (lf 10537279627) (lf 10537279627)) (node (lf 101717107859607) (lf 1116978477548240924) (lf 101717107859607) (lf 101717107859607)) (node (lf 843843) (lf 1008919579651211342) (lf 843843) (lf 843843)) (node (lf 3326229) (lf 828737101985251336) (lf 3326229) (lf 3326229))) (node (node (lf 5838675991) (lf 1008926174237950042) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 100059853537320) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 122606687084582) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 8560117993903508357140) (lf 3162439) (lf 3162439))) (node (node (lf 1269911) (lf 112159850233872) (lf 1269911) (lf 1269911)) (node (lf 14832738507) (lf 9150404814656219037748) (lf 14832738507) (lf 14832738507)) (node (lf 2072805) (lf 122609640030244) (lf 2072805) (lf 2072805)) (node (lf 3375485) (lf 828753594928267302) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335443) (lf 981891931620196380) (lf 1335443) (lf 1335443)) (node (lf 1974417) (lf 131948912050200) (lf 1974417) (lf 1974417)) (node (lf 68725718605853) (lf 8265069188806141919290) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 115455096930372) (lf 2056383) (lf 2056383))) (node (node (lf 5301739535) (lf 123156241842240) (lf 5301739535) (lf 5301739535)) (node (lf 31339772715033) (lf 900822190524940316) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990851) (lf 1117024662405972080) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 828737101985300488) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 837748699420622864) (lf 1269787) (lf 1269787)) (node (lf 178125514752004) (lf 136347495432232) (lf 178125514752004) (lf 178125514752004)) (node (lf 7449731119) (lf 105012487815176) (lf 7449731119) (lf 7449731119)) (node (lf 3408215) (lf 990883183660941348) (lf 3408215) (lf 3408215))) (node (node (lf 6509830169) (lf 963882480107700240) (lf 6509830169) (lf 6509830169)) (node (lf 7584096335) (lf 981894682009878580) (lf 7584096335) (lf 7584096335)) (node (lf 16577880247) (lf 105014501015590) (lf 16577880247) (lf 16577880247)) (node (lf 102265520676922) (lf 909818391442309158) (lf 102265520676922) (lf 102265520676922)))) (node (node (node (lf 4765048839) (lf 95668450885678) (lf 4765048839) (lf 4765048839)) (node (lf 133603213615283) (lf 136353133035544) (lf 133603213615283) (lf 133603213615283)) (node (lf 15101304989) (lf 123158993305664) (lf 15101304989) (lf 15101304989)) (node (lf 8657969217) (lf 1044943978019749958) (lf 8657969217) (lf 8657969217))) (node (node (lf 1187983) (lf 123158725681248) (lf 1187983) (lf 1187983)) (node (lf 136351858475188) (lf 963880281889751068) (lf 136351858475188) (lf 136351858475188)) (node (lf 7449927719) (lf 1117012568046501978) (lf 7449927719) (lf 7449927719)) (node (lf 3522863) (lf 990866690986704904) (lf 3522863) (lf 3522863))) (node (node (lf 14698373275) (lf 8043483056850111528976) (lf 14698373275) (lf 14698373275)) (node (lf 118211393151111) (lf 138552156323880) (lf 118211393151111) (lf 118211393151111)) (node (lf 8657969261) (lf 122605478952980) (lf 8657969261) (lf 8657969261)) (node (lf 3440993) (lf 4563894308) (lf 3440993) (lf 3440993))) (node (node (lf 10773132748219717271556) (lf 109961631989784) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 120410953375891) (lf 9150512901047276126260) (lf 120410953375891) (lf 120410953375891)) (node (lf 17249018089) (lf 14965997610) (lf 17249018089) (lf 17249018089)) (node (lf 1008895936393117712) (lf 1044932977064640562) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 79790579942186610048679940) (lf 837769597188259894) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538661720085) (lf 1135026961187029016) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827023) (lf 1135026961187029056) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 120953527591004) (lf 3326211) (lf 3326211))) (node (node (lf 7748434236364146507923) (lf 963883580894396494) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026805) (lf 8043744272225569259548) (lf 35738222026805) (lf 35738222026805)) (node (lf 13282196222757368004648) (lf 8855446074954330406990) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440955) (lf 1044916484390027284) (lf 3440955) (lf 3440955))) (node (node (lf 270363) (lf 810727102059282448) (lf 270363) (lf 270363)) (node (lf 50033081278475) (lf 1117015860944044072) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880243) (lf 12818137124) (lf 16577880243) (lf 16577880243)) (node (lf 3309933) (lf 1044956066809085988) (lf 3309933) (lf 3309933))) (node (node (lf 1035923583015338118) (lf 138546786926616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 135804116164807) (lf 900822192269770806) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 105015306715186) (lf 16846315739) (lf 16846315739)) (node (lf 13423370264) (lf 909828285704781880) (lf 13423370264) (lf 13423370264))))) (node (node (node (node (lf 1106053) (lf 819744752848519196) (lf 120953527566396) (lf 1106053)) (node (lf 1433647) (lf 102258876825624) (lf 1433647) (lf 1433647)) (node (lf 138003542139091) (lf 927843783054721082) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 14965997628) (lf 1007711) (lf 1007711))) (node (node (lf 10537279621) (lf 1116999922454822970) (lf 10537279621) (lf 10537279621)) (node (lf 9076653869361651925158) (lf 810733699129049116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 981902379933450326) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 74772696563720) (lf 3490073) (lf 3490073))) (node (node (lf 12282159239) (lf 1135026965952036954) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 102258876825640) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68727060930667) (lf 127558314950719) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342663) (lf 909808493555843092) (lf 3342663) (lf 3342663))) (node (node (lf 1564823) (lf 1008885487811166224) (lf 1564823) (lf 1564823)) (node (lf 7449731147) (lf 9150422829054728552500) (lf 7449731147) (lf 7449731147)) (node (lf 1135043461781422260) (lf 122610311200804) (lf 1135043461781422260) (lf 1135043461781422260)) (node (lf 3506557) (lf 8560118003799113007142) (lf 3506557) (lf 3506557)))) (node (node (node (lf 2483101701) (lf 1116982328255512604) (lf 2483101701) (lf 2483101701)) (node (lf 63225610018867) (lf 113263120072728) (lf 63225610018867) (lf 63225610018867)) (node (lf 15101305051) (lf 9298239979323086733370) (lf 15101305051) (lf 15101305051)) (node (lf 1958111) (lf 120959097602116) (lf 1958111) (lf 1958111))) (node (node (lf 5301723143) (lf 131954482479168) (lf 5301723143) (lf 5301723143)) (node (lf 35737953542169) (lf 9150422815860589019164) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876069) (lf 981897982155374670) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 828737102253850632) (lf 3326245) (lf 3326245))) (node (node (lf 6107144219) (lf 963849490866044944) (lf 6107144219) (lf 6107144219)) (node (lf 1630279) (lf 117661166649384) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 909832137216704520) (lf 16175194287) (lf 16175194287)) (node (lf 3178841) (lf 4026875940) (lf 3178841) (lf 3178841))) (node (node (lf 10805813393) (lf 1117004867438575632) (lf 10805813393) (lf 10805813393)) (node (lf 184725470445646) (lf 1135017069340753972) (lf 184725470445646) (lf 184725470445646)) (node (lf 9150697582724241866934) (lf 1004411579695415334) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 123156241842243) (lf 1044926380263669798) (lf 123156241842243) (lf 123156241842243)))) (node (node (node (lf 11208302727) (lf 981880387217866798) (lf 11208302727) (lf 11208302727)) (node (lf 8929061900174174208146) (lf 1008919572671741976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16980353229) (lf 963883575726948416) (lf 16980353229) (lf 16980353229)) (node (lf 17249050849) (lf 1004423676739420234) (lf 17249050849) (lf 17249050849))) (node (node (lf 1204243) (lf 113263389204558) (lf 1204243) (lf 1204243)) (node (lf 33539064487979) (lf 1135017067730141212) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577798375) (lf 1135030265090900064) (lf 16577798375) (lf 16577798375)) (node (lf 3326259) (lf 1044909887320522760) (lf 3326259) (lf 3326259))) (node (node (lf 10478020867438799962132) (lf 810727101253877776) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 7896134315035445444742) (lf 1080977167783411752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140753663541480) (lf 81368088805396) (lf 140753663541480) (lf 140753663541480)) (node (lf 3162467) (lf 120952453562404) (lf 3162467) (lf 3162467))) (node (node (lf 10773348927598900822020) (lf 1134992876326060056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1810581) (lf 8855401024664405458996) (lf 1810581) (lf 1810581)) (node (lf 2056315) (lf 1004403883919212594) (lf 2056315) (lf 2056315)) (node (lf 13086556184) (lf 891813885987225656) (lf 13086556184) (lf 13086556184)))) (node (node (node (lf 79174032212100) (lf 112162401181750) (lf 79174032212100) (lf 79174032212100)) (node (lf 12416622771) (lf 1117024657037197336) (lf 12416622771) (lf 12416622771)) (node (lf 6510321697) (lf 1117024657037197376) (lf 6510321697) (lf 6510321697)) (node (lf 3211529) (lf 127558314983528) (lf 3211529) (lf 3211529))) (node (node (lf 10182728842672787832836) (lf 1080977171206242382) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860085) (lf 9150566931048665137180) (lf 68723570860085) (lf 68723570860085)) (node (lf 136905372803301) (lf 8265123247394833252438) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408193) (lf 8560036929110215540756) (lf 3408193) (lf 3408193))) (node (node (lf 778273) (lf 7896017190651223769104) (lf 778273) (lf 778273)) (node (lf 129206509478091) (lf 1135043453861691432) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980582643) (lf 105015708942372) (lf 16980582643) (lf 16980582643)) (node (lf 3482023) (lf 91263491981350) (lf 3482023) (lf 3482023))) (node (node (lf 22542605918217) (lf 98960341893144) (lf 22542605918217) (lf 22542605918217)) (node (lf 1108007568553853078) (lf 1116992771199598646) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 122607895085112) (lf 16846119099) (lf 16846119099)) (node (lf 117658683621400) (lf 8560280143281303289912) (lf 117658683621400) (lf 117658683621400))))) (node (node (node (node (lf 1597573) (lf 107212853215260) (lf 127550597431364) (lf 1597573)) (node (lf 11142112669538808283150) (lf 1008908577555300376) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9224371956933029675210) (lf 1080966172667019322) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 127558314950716) (lf 2105595) (lf 2105595))) (node (node (lf 1679505) (lf 13691543616) (lf 1679505) (lf 1679505)) (node (lf 1515577) (lf 7896017197248293535772) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 1135024767264325718) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 747672307753074696) (lf 3522845) (lf 3522845))) (node (node (lf 48929945346069) (lf 1135030262339436640) (lf 48929945346069) (lf 48929945346069)) (node (lf 565315) (lf 1135009369000722472) (lf 565315) (lf 565315)) (node (lf 1639378441600868458) (lf 122604673597448) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3457359) (lf 81371108704276) (lf 3457359) (lf 3457359))) (node (node (lf 8191210140627507527822) (lf 112163608985616) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405532717255) (lf 927840484519837748) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 12818677796) (lf 8121147479) (lf 8121147479)) (node (lf 3408255) (lf 91265371176998) (lf 3408255) (lf 3408255)))) (node (node (node (lf 4630814725) (lf 10939269160) (lf 4630814725) (lf 4630814725)) (node (lf 63225610002451) (lf 131954818023448) (lf 63225610002451) (lf 63225610002451)) (node (lf 14832853197) (lf 119860189937728) (lf 14832853197) (lf 14832853197)) (node (lf 8658067577) (lf 127558314950724) (lf 8658067577) (lf 8658067577))) (node (node (lf 11745222795) (lf 138551552344128) (lf 11745222795) (lf 11745222795)) (node (lf 66524279119897) (lf 927827290380304412) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315693637) (lf 1135020369486250062) (lf 7315693637) (lf 7315693637)) (node (lf 3424553) (lf 7748461248061741924360) (lf 3424553) (lf 3424553))) (node (node (lf 10537361555) (lf 1116971880478343184) (lf 10537361555) (lf 10537361555)) (node (lf 12027736546106338197510) (lf 136352864600104) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911023) (lf 1004423672310235144) (lf 16040911023) (lf 16040911023)) (node (lf 3440987) (lf 1044932977064558628) (lf 3440987) (lf 3440987))) (node (node (lf 1335331) (lf 8265123208911926280208) (lf 1335331) (lf 1335331)) (node (lf 12470404365078690807826) (lf 1008918478797406260) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710259417176) (lf 1004423674323501094) (lf 13872528070710259417176) (lf 13872528070710259417176)) (node (lf 79169132453904) (lf 4563894314) (lf 79169132453904) (lf 79169132453904)))) (node (node (node (lf 11208417415) (lf 837768497676632116) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579237) (lf 981902372551442456) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826911) (lf 1117005965339246656) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 122609640079442) (lf 3162371) (lf 3162371))) (node (node (lf 5570453523) (lf 119860458971226) (lf 5570453523) (lf 5570453523)) (node (lf 67623924883483) (lf 1008918477186793500) (lf 67623924883483) (lf 67623924883483)) (node (lf 16040911015) (lf 8265105228598277226574) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 990866690986934280) (lf 3359031) (lf 3359031))) (node (node (lf 10478164998020038606868) (lf 927820693310341136) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 128106595147913) (lf 1008923970718318632) (lf 128106595147913) (lf 128106595147913)) (node (lf 8255332435) (lf 105013293121556) (lf 8255332435) (lf 8255332435)) (node (lf 3342691) (lf 127550328700964) (lf 3342691) (lf 3342691))) (node (node (lf 56628540203047) (lf 13422100504) (lf 56628540203047) (lf 56628540203047)) (node (lf 65426915254355) (lf 8855419039062914973748) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615675) (lf 122607492431922) (lf 8389615675) (lf 8389615675)) (node (lf 100066497314840) (lf 990893079265771576) (lf 100066497314840) (lf 100066497314840)))) (node (node (node (lf 109960827576452) (lf 1135007172595253302) (lf 109960827576452) (lf 109960827576452)) (node (lf 1499191) (lf 837755296490520604) (lf 1499191) (lf 1499191)) (node (lf 1153045214564941984) (lf 117661436018774) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522827) (lf 6789068426640514777096) (lf 3522827) (lf 3522827))) (node (node (lf 10182836931263069331460) (lf 981902379597906006) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 68723839311901) (lf 9298239962830412316700) (lf 68723839311901) (lf 68723839311901)) (node (lf 1117024664621465828) (lf 9298167937122211463254) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522881) (lf 801722101559345172) (lf 3522881) (lf 3522881))) (node (node (lf 778263) (lf 9150395787665754980368) (lf 778263) (lf 778263)) (node (lf 129206375243915) (lf 112163609231406) (lf 129206375243915) (lf 129206375243915)) (node (lf 16980533429) (lf 12818350116) (lf 16980533429) (lf 16980533429)) (node (lf 3375481) (lf 1044926379994726438) (lf 3375481) (lf 3375481))) (node (node (lf 57727112241161) (lf 963869282075574296) (lf 57727112241161) (lf 57727112241161)) (node (lf 66526426882073) (lf 1135017069474971702) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020102025499227553852) (lf 105015709204536) (lf 14020102025499227553852) (lf 14020102025499227553852)) (node (lf 123156241842200) (lf 7248314428) (lf 123156241842200) (lf 123156241842200))))) (node (node (node (node (lf 1597575) (lf 927831143905607708) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 13690732568) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956382669815962) (lf 963880283903017018) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 122608834625604) (lf 2105535) (lf 2105535))) (node (node (lf 1679517) (lf 117658683621440) (lf 1679517) (lf 1679517)) (node (lf 66524279136309) (lf 9297969746852769595420) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892515) (lf 1135026966287581274) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 747672310840082440) (lf 3473695) (lf 3473695))) (node (node (lf 48932092846089) (lf 79167521751056) (lf 48932092846089) (lf 48932092846089)) (node (lf 1630403) (lf 117653516058664) (lf 1630403) (lf 1630403)) (node (lf 7584211023) (lf 860288693024784392) (lf 7584211023) (lf 7584211023)) (node (lf 3162451) (lf 91263491948580) (lf 3162451) (lf 3162451))) (node (node (lf 4362346525) (lf 1080973871396290576) (lf 4362346525) (lf 4362346525)) (node (lf 999912930287337614) (lf 1116991671687970868) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986667575) (lf 860285396503117862) (lf 7986667575) (lf 7986667575)) (node (lf 3539327) (lf 1044926379994939430) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1105927) (lf 123156241842216) (lf 1105927) (lf 1105927)) (node (lf 92487031301390908245950482) (lf 117661435084824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733389981) (lf 138551887888448) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658034801) (lf 1004413780866187334) (lf 8658034801) (lf 8658034801))) (node (node (lf 13892968591) (lf 117661167542358) (lf 13892968591) (lf 13892968591)) (node (lf 66524279021593) (lf 1116978477548437532) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892455) (lf 1117010369023246422) (lf 1892455) (lf 1892455)) (node (lf 3309867) (lf 828737105475076104) (lf 3309867) (lf 3309867))) (node (node (lf 12550627475) (lf 6862891436130552741904) (lf 12550627475) (lf 12550627475)) (node (lf 113812943986823) (lf 119860458373160) (lf 113812943986823) (lf 113812943986823)) (node (lf 62129856946281) (lf 122604674187272) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277149) (lf 101160975794212) (lf 3277149) (lf 3277149))) (node (node (lf 417827) (lf 85764591550488) (lf 417827) (lf 417827)) (node (lf 16309215443) (lf 7896134304032744914996) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445145505848) (lf 12818350122) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 109964250185744) (lf 828760191998033970) (lf 109964250185744) (lf 109964250185744)))) (node (node (node (lf 1122313) (lf 963877534721294388) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 1135024762163740696) (lf 29140480991253) (lf 29140480991253)) (node (lf 778319) (lf 1080981565829988416) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 127558314950744) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 131955086876784) (lf 14161191059) (lf 14161191059)) (node (lf 104466155454618) (lf 7896134290838605381660) (lf 104466155454618) (lf 104466155454618)) (node (lf 1908841) (lf 8265123242996786741326) (lf 1908841) (lf 1908841)) (node (lf 3506487) (lf 801722100888141844) (lf 3506487) (lf 3506487))) (node (node (lf 10805813397) (lf 1080943082922639376) (lf 10805813397) (lf 10805813397)) (node (lf 127556839325832) (lf 1008926169741606952) (lf 127556839325832) (lf 127556839325832)) (node (lf 2023667) (lf 1044957719029415956) (lf 2023667) (lf 2023667)) (node (lf 3309929) (lf 1044946171204288548) (lf 3309929) (lf 3309929))) (node (node (lf 127005875364007) (lf 119852807553048) (lf 127005875364007) (lf 127005875364007)) (node (lf 65426915254295) (lf 9298167918430513791028) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980599027) (lf 105015306551346) (lf 16980599027) (lf 16980599027)) (node (lf 10939269144) (lf 990893079265837112) (lf 10939269144) (lf 10939269144)))) (node (node (node (lf 9814001136677396004875) (lf 109964250529850) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 93696104730989123407855654) (lf 927827290380107804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 876645) (lf 136353133691000) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 8559955857719852957704) (lf 3178773) (lf 3178773))) (node (node (lf 12147925125) (lf 1117010366271782998) (lf 12147925125) (lf 12147925125)) (node (lf 516155) (lf 109963242799144) (lf 516155) (lf 516155)) (node (lf 1117024664621449416) (lf 9298240000213807661152) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3227973) (lf 828743699860488212) (lf 3227973) (lf 3227973))) (node (node (lf 1319063) (lf 837748699823554576) (lf 1319063) (lf 1319063)) (node (lf 8043708269824413548682) (lf 6863008549512073887796) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980582581) (lf 122608834625572) (lf 16980582581) (lf 16980582581)) (node (lf 3506553) (lf 7453286337776762372134) (lf 3506553) (lf 3506553))) (node (node (lf 57728185999369) (lf 1116991671687872536) (lf 57728185999369) (lf 57728185999369)) (node (lf 51133398278219) (lf 9150512902146787754038) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050845) (lf 1044957721445335096) (lf 17249050845) (lf 17249050845)) (node (lf 136347495194648) (lf 111056580591676) (lf 136347495194648) (lf 136347495194648)))))))
set_option maxRecDepth 524288 in
private def p24162 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118c03b447b88c211ea860c1c1218142f618290bca11f137484750798c9241e2855c50721554236190908c86ff0c841bf50998ada426283fc32120fd43e60d89070a0ef0bfc83b50878642421a835c31920d50f0e23183c2a07f0c1481f4221861208821d2c4670749105e2318416870b0c841c2439f88ce0e7a1cec46707390e8e23383a2851f0c1c1474293860e0a4a14ac3070529438618282e085bf0c1416f41e9838207a20f2c1c103c907ae0e081ea8493070c124424d838609321e4c3230791078e0e081e286a70c7c1a943f188ca0fc21f7c46507dd0fb623283ec851b0c1c1464291860e0a42128c1c304a1092e0e1824a849f070c1274355863e0d521a8c31f06a10d3618f834c869f0c7c1a7438186420e021c1c32107050fa623283e887d711941f5502d8a5a40b220fc463083d106e231841a8833118c20c441d88c61072812c321204911d6230847488e71184239447988c211e25f7c31f21c112ae2558beea0a71194829505b860e416a87bc03b2186040287ac12321e71d1c346c77d0d1943c681781e909a60d7a877c035065943b6853832ca1d7034c19550e9897a13dc873c49b0b1d1ade3be86b68e571d2c39546db8efa1b6a872c5ef17b1438e068832aa1c3016c26e8354816f02ec05b802aa1bf127400f81e6a1bb1164324847088ef111423b50dba1aa153a34bc6f90d2d43260d690c8a1b3179417050d789a613ea86ac52b0a5212b2869c7470ef71df43bd50d1a1a2434c4ea82a513a5434e15e82ab160d434615f82a90576280a867c4d309ed4336027803b00dd431e36486fa86570c5c01a80f3214e0caa586cb0d218d432e23285a906820fba4d0ca3900ca2682864c4590c9211c483e831097df127400f81e885c70c1417146c18dd61b02586cbef05720a8c5864bef964e0a9c5f750c7941a27941508a28a18b005c00f806ea187006c03750c1809e07a285fc4db09ae18d211fc1bf047d42f62f282e2a0e7193483946738e8219ca85dc1c109a6079285cc0a504350b9618282e4a16f0c142f282e4a16b18dc2fc50b38966139a858c5370a6612b21fdc3d507f511ee32a847aa15f0fdc1fa8ca2a05712cc1954b879d4e3bc408d8fb493ff40ac4ff90af17020af45c350af85460aac5cf49ffa05627fc4f582a513dd42b631086170b9940d618d8507206a42ae0de807d04151c0e3a087028d0b1d0434250a98a9a152c31a50a78e0a1a1e3758686a05f137481750a58c4e188c31081df052a063411043a188c202d41d050a38c7a0c3a80fc09f0126022c80f805300550ca618b84b7065142862ef864b0c69427e18f846708ca0d522e5c5c50b9618d284ec07d04111b263c186c8a137426c0fc81f31e41426e7c481ef1e75426607283c885030c04140509780620ca403490958cde1bf283cc2fd20f1424e0188328a1230c7c02a80bf06a9423e142902e86ff02141bf508d827a04e41bf508b88ca40cc0158137032d26961d683a71349422637686c38f2a1b0a349c78b0d2541161fc90448bbf17842ef84ac83cf07040f35087810a0e02817c1c1205d421625e85c909ed11062f184410c01420e097840aa10314840e9821aa077119c05f903aa0ff02141c143c38bce0f0c20d507d8dea1d263a58748a0f70c041509079835a0c4a83bc5dd026a0b6a83ac3050bda41ce2948634a0e311842238476a0b3123482c8518a0df0ae41538beaa0db12d40e6506b8992011c19c506983de419e0e5906580d6418e353866f8f0a19ba066c0cd097a3faa830c6590d51417e39287950d1141760fe81ca8ecb1bfc2a2865f8cbe1d9428a4325862e0c9282cc7610f061d3a0e4c1b90391415e2818514865b0c5c1964f058a0a1452390c3290a321ae637f86598eea1d92066d0590cb23cfc7ee8037037212bc24b848f1bee37e40e781cb03e207f47c58eb9009e079c10e80cd1e0a099c7ea4665a0ae1ae2066c497092a00ec015903d019a01ba32ccf3f1fba00dc18b84af06523cfc7f6807900323f7401b81b9095e125c24786fb0e06196433286b90d5a072c0f88f8b03ce083c3908fb4a0b31ab433287031e7e3f7401b9058a0b716b40898290a0b30c5c257832ca0af1e0c37d505581a603d2829c5ad02260fb2828c1a102f611c434c87950e85413e07a904d8d561a0e3b586828d3705ec39a878b0d35412e2e185c70c6941260838597024a16fc823c68f0e961dfa822c301020a166414185bf0dae1e543bb40778bc6106a03ac077001e01d228dc46108f5145e28d847f0a2d410e81e8100a083140c28c503f8bda0b8281ec0db01b2065a81dc5390741407e0ad815f0116065c06c81c1014200ac0ad815f203d40a60e1827120511ad623383a08cd319a435a47118f061c42383c6590e0d40e63c186b8a06f17cc28c47218a0a0822330c6610e411d6e26183368cb7196c3ad46cd8cc21b32384c65b0e1140d61b487158d7e199438a46b18f061ac2365c6cb0d771dd435d4005800a000c1dc467b8ede19ea819c10d022200aa818c10f021600aa817c05b03d140b6231836d07410c4617e8310a05740ac81682b7053e280a816d02b17de0a74514502b85620a641578a0ca05303742b2824ca04f291c66683f5197d409609c813d0705072e0dc81caa0473f642a28fdaa04331ec1d68996a03f015c0cb4327862e0c9a80ec1ad061d) (q (ReplayFast.packedGroup 6 0x11446065189808200c40369095064d461e0a385ef0835461622390938ca6424a860d0c10625460e09685d705b51126224864f0c0146062d58294a2ff194c28d459f8b3e0424141517d885205521f1c1070b2e0f8a8bdc4bb065945e62cc82ab0b71322e65383a7191545de1fc83f307d228c28baca35215f42bc648517382260fc28b8c423139d04960d38124992b45bc64a83f9146145be1f983f5147145b62cb85baa2d70fe48135169877a0fa28b3ca49085227228b2c1a505ea18f4157830ea2a702f42969152a2c704ec17251618a7202fc1d150b9835a42e285ec13b2179457e22784ff86da0e2227ec4fd091e13fa8aec3bd07d9456e3468120a2b303ac0cd8152a2af07441158294a26b042489a513b82260fba89ac45d05fe167c11682810dc21d5a898c3bd0c42106a895c3230642106288fc01b020143961b690e4a2071a540a950e58c2e186c836c41d205b062435a4c2b8bae17546154be5a24205525f0c33b07d52f761de90529777196c37e40a38146027c5dd46278c4e18025ecc1b122692f1e8958312953b00ec836802a92ef41b403740a39776025c0514863836611ea051c0a3153a25dc5e38be10c9a218c2398bdc978f0eb45ee8bad8c9e11ca5cfc5e322052a760518977177611245ee83ad17c2193443140a397ca2eec4bb8bad01462f7454e8be1171f19542394a9d975a028c5ee8a9d173e067c88a86f50d2a1bac1d58bc7171e109c5ec8bd186da11d4239817d0c2e10725c7c2f7033e447c0aa913b025e44c48728b8e975b028c5ee84431775028e54e8b9f033e445437a86eb0e920bf422c83ad075210a486e8be1175a2f1c5dd902d0a5a447c051839d06762f448aa8bd9086e0e228aac6eb025e17540bd83d9081121967cd81ef1ea5218e432886307522eb45e38bbb0a5a153c27584f10bbe455223bc64f08ed45562278600a2a70cfc1d1515186760d62838c1b10caa41c28a7c311229b05548a5c6950de9444e3279112a29344bc196444d8c9e1132845c08f211544de0969136827304dc09c802aa26f0bc489b5131824e04bc8985147826e03e40b251458c32188430051438b4a18d22b3c5670c694506273913f8cb61a9a89ec5ed05c944ee09682e902a9445617b9114a27318a411051378bae0b7289ac65508f144ce3ac86eea26310745ec50f3a1e60492897c6af0e0944b6187912ba1060492894d0310525449e2f7841ea24b0244044802aa24700f405051218d2e1e4288fc36506da40ac5ec511d809e079a88dc52f0a9d446626981e6a22f041c09251158c7a0c42889c44908e511360d8844d08f1444632a90fe8897112c887c1b108e94436221910b836611d2884c12f084e441e2ea840aa20b06c42238474a2070db420e510186da40ea87fc44308e543f619d83a30c520fba87dc647062143c60d9851aa18319f437a50b98c920c42851c5e3083942762108472a12f0ae41854477836611da849c1b108f1420e34786f4a0f7149c10d507389a6430281ac6610e011d162ea84088bf711c42fd87590e8940b6296902d206a1ad2836c04b009a065a834c17b0ea5414629683a2a09314b42a7504586760fba81acbd906ca40ae2ea876ca03f18ec80ec42908e12c36072856d049d1e7e34681248f3b00f480f479b88b24142390c3170e411e660e090f08f2f0c5c84b4795805e41a23c9c3f720911e2e155904488ef118423b4789806240aa2f0c5e120e51e1603e90348f070c0c85c42e186120b823bed0d116191dd617e90a28ee70c5c849476f8a0e42723b6c45b21051d6e18c875a8e9706e483647418c9241ea11dc1bf0475071e0dc81c686270bf4189421986060862103c1bd040d082e0de820a841b06f41064209837a0822199c31906650ce618c833885070c0414141db8376076a0ecc1bb03b1086e181821a842f0c0c10b436986360da213fc30104fd0b6617f82d8839b06e40e641cf8372073a120c1bf048108f60df823c8e770bf480e430f85fa0c3a186c2fd06190c2e17e830a8df300d419343b9863a0ee219ac31906690cde18c8336876f0c741db440788b6101a205c45b0815101622d84048cef1be433b407f8df201fa37bc6f90ded1ba637c86e88dc31be437046c78df21b1a0bdc74b02f51a563a586948dd71d2c39d467d8e9619f2347c74b0d1d0036375800c8d5f1bac35746758dd619d2367c6eb0d9d198e3a0866280931dbc024476b8ede1db238bc76f0e2d1b163b786c48dab1df436a47298efa1ca23acc78b0f111cd63c587348dcb1e2c37246d38f161b4a3a7c7950e9d199e3ca86668e671e5439947258f2a1c92371c7950dc51b5e3ca86d68e7f1dac39f47318ed61cc238ec7750e391c4e3ba87128e371e1438d46a18f061a8232bc7830cad1c7e3c1871e8c2b1e6c30a47578f3e18523aac7970c291d4e3ce86148ea31e6430a474f8f2618522aec7730ab9132e3ac84ca891b1d4c24646a38ea21232350c74f09191a7e3ab848c8d3b1d54246417b8d4205ea34cc69f02f519de351817a8cd71a740bd46678d3205ea03fc67700fd01263358048801b199c00646638cc6003232ec65d0019195e32b800c85b70bfc16d42dd85fe0b72206c45b0819102622d840887c711741f143e588ba0f921cac45f07290dae18d836a87770c741dd447188b211c286ec1ad21b9436618290d880ef) (ReplayFast.packedGroup 6 0x1b3e3678d6a97c3190c2dd87810dee0c4a5c8c64306251b3e06882530d9e12242408d971a4e35ca367cd7304a603446b382cf006a090436787050652365a2aacbe11ad62e446a0855503d609e41e68d8501ae0f346c2855b047e431c1924b919ad6034401a8259172243b4079406780ce34446bb919104a609c46998d411ae6359c6cb85051a4f00d4182832d0e0a1bfc343865901ea14640a682f705e21db46c64d1180ce35dc5f0c4b71b2d2e4608e8d8880cf08ac0f58067097608dc129826f04e237b46ab81ed006634cc5f086ad0d0a03cc08e8e2a80cf2e440338037065a1c143578d27006e34446bd81cc9b57004c01080a09af70c141838253231d344601b81eb061207b41148e010a7a36f428282c5865a1ae428a422fa06a0ee2033cb91212a07ac11781ed1a2208bc5c88d3303d600dc06081ed04ca0734356867300ce1a1416280f29a67033c6bd42c581920474699422f972236ac1628037060a0c1c2b2824b04a608ba688c0c103d603246888d39808234f2693c305060e349a162c1eb03de03241624d278aca09bc12542c5860e347c69c85c904de0b125c8d0950456355c7358b91018208ac735803303d608dc1378ded03da0734356867300ce03246934067808204640334b919c7238140198b911c4a0c1418381cf0d4a1ab435490390d0a19642b282510026008482a814b029a028471783871c4236fc282851905e242aa84ac3072051418611384f89b5736ac01b81eb03e230426d5c22b1b5639ae12982369b5707ac0f88dab0391394601c8e13819201c26d5ce3903d607c426286a70cb6384a035c4c30086139403583ab066d07ae318861f236e153c6d581ea9c8f0724719d0610a2934ae0218d2a9c37130c709c54509c9379e18482289bc70b3c0004dcb898613926d5c3091b03025c1144b7f81a603ca0f5cb7f1b5607aa6bdc305060e15941284d3d80620cb484a806a8ccb199419641eb83d634f425a84b31aed34f671984bb1b2134be36d866a83d707ac5bf4d2b871a0cda68dd19915f53416021806c97d312842c7455984b638122aac2551ae50bee01b822fa29207320f5c305060e0c240f5822f05f6155400d8251093607922aac3070612078a17dc307061237546b58de703c600dc0278d1b03fa08e68de81ca846f0c14183918f1ba908be18283071c6636446f180370aca092c129919e83d707ac7198d911cd6463469c91ad1c8e010c01b8307061208bc72881e5097e08dc6e5422fa35a391c0218037235a391c183830903ca08bc38786af039e096c709422f893212fc843838b066d07ae11c82fb03d6463469341eb83d6463469e41eb83d600dc11783818e0e1bec196422fa35a0c1c18481e303ca463401f8019093234ac697838107161d6a0f5c037062e07ac0df8503234208bc118d1a90d3907ae8d68307061212fc26181eb009e34aa117c305060e08c41178be885f708e48c68d14847346b4183830905f607f40f181e51aee35ec6cb803f0032126425f80311ace08dc6c0838107161d6c38386fb0ee508de2828317037e0c14183807d065a1bec3508657047208dc5f442fba35a0bec70d8c131af50bee8dd8d771b2e00c468284c300860c640df82fb1ace14148df875f0d3a1394273855b0ab2155431f853f0ea61cac19686fb0e0a1c1c33a833907c601b28dfc031235146f601886ad0e060ca28ddc4c3008600bc8dd81cb0d4a1ab435387070ce6196c19c806d09ce0fdc71551bb805e0c646078788a27f44fc27251b9a04e32ec8b58a3ea36f36ac5bf51b58a0e0da28d9ca47236346c45fd502787a6409c1f983f7148546c615182ab18954506330870c8e9712d48a0874aa35f117c058817a8cdf01b433786a70395466e068825f233546b6183830909ba016c0f54dab860e0c2485d4d63803202825bfcd6316fe094c6d591ab897646828d4c7030659469e0fc91a5823e01b28d1c4b5234300dc8cfd149039d0d4e028835286d701f4283836aa33b0e1c0504b91860a0c1c54fc0e50ada0942000c0010006082c3658240951f0ba45c84a8d951e2a341758a9ea33703cc826874aa32b00cc8c9c0f3209a07326d3c4c32165368e01b917a9b3f156c06b83b89b3b04740794b7f860a0c1c5bf918f1b3d2dfe6b183072326368c6d38307060a2dfc1678d9c9b470c1c16191951b4646668cc82a1054e27ba8ccc9d105462bf28cbc307058546566b191911b3e0c1c8c9c2570586368a8c8c305060e463e2b2824aa31b0c1c184804f03c50f8e1fb83e2a3170bd43ba512f85fe175c3a74c8999122e4c1758b8a99130bbc17a8c0a933b1b5c37649999912266464383ab133926661d683a7133132264cf8c8907523282868ca91175e0bc45c54c13806e30461928c0fa25e072a2b3c56b0acd2f8601981c68edb1db460a844318192e1e28d8b7383021ad23b6d18b154a4634210918f12fe1db41d68c168edb10841e583cf23162a948c68c0d086e113c60d82f9171215e42c6918f12fe304c2ea812f0342306443c887b21aa08945b98be10eda0d94046809d0752303c3c286b50312063405e802b01ce09bc12290d1141e01bc5c34be1814a0c0c32084590e7a1ccc33b8743020611c41d483f31816303c5f08c10a31f089c60c81a1182e2c3c2708a0f0c820fe415f847121a617028c6c57d0b0a306c17c8b88a317))) (q (ReplayFast.packedGroup 6 0x11f623e81fd15d911f6576802f090e11f43c488d888fb11f46074e5988ca119c72c505d83fa073282ac04f1b1939be01980f29ccb03240374e5f91b2468c5764e599bb22fbc6d04e5388ca119c6d98bef1c81392623284671a5a2fbc68c4e3788ca119c6f88bef1b49385e0f881fd1a312bb6232846715d937fe312818b05ca07626b0c46108ca27de4fb90c713f527de1f983f913ed351e06490cc8ecb35846a387649bcb118c23380850709351e2828d468ecb350c08b8d59096a00dc3b24dcd87fe37ca5ddcbbb2165365601081008f2b01043ca47658eca0cb26bdd13f0395357e06e81009a770e348c64bbb97760cb211ec6c90479343e25a905c99f312cc1964cf7871a0f545254aed898a130c575cd6517de35fa574c1ad0c920c4c241d07d21b900262448483001123662328467098a130c468cdad17de387a3c6c46508ce36d45f78e42891707f4682442d8076100e0278072876736a45f78e08871f0ffc68841d98aca0374138824e822f045c72f41bf8b6e1dec3a84117885a39940df8451071e462c233846306fe394c2298e37079e357c01a83cb1cb20764687846508ae365465c8cc111a232b437d8403022d0e3e2338463085a39940df845106fe394c0ec83cf1abe046c69d8e37006a0f2c72c831708c20fd41ea8e491cde014484f84b70a0612fc19688d919861bec1d986a0837f10b473281d908c206fc2be844f204e35ea0dfc1d9085a39941e78d5f023a37fc71b8aeb0df61c7c0df826f1cde12dc1e58e59062e18bc30e846108ca118c2338455070e394c2a78503071e0fd41ea878d1c9212fc5f78db903761a841d98aed01d62f521c7c46308c2115471b8aeb0df61c7c1e78d5f07963964069803503b2343c23283b722d6122c1c78ae901d62f32245c46508ce2b7c0758bbe871f034c38f83b909160edc2328457022e0e9c67c41bf885a39941e78d5f079639640698de5037e0e3a575ce37079e1be46af41bf885a39941e58e591bca156c0df83cf03b2357c08d8d3b1c6e00d418b83d51c9239bc02884b7213e0cb425f86fb0d4214146e6442d88c6119c6ca86fb0e3e2bac2168e17079a00f472c83d519ee39248d481009c2f36543828687084238dc23284631abe0f4401a8323213237940688e17029a4252216c1d915d60fd46ca87010e7e052c8dd842c99ef0644315827104e6161482a8dfe95d739bc21086250c3a11842328e170c0217cc6608cf7013e2baa6cace37064e00dc6ca5191870e0dfa8c6c04709920cda1c7c55b0771045e2ea863b07ea069c38f831d01a6045c1dc80af0aa619dc1c78756a2e70fe466d4d7b88c211946bd516b880646f287ac1a70c8211c486985be9af745ac65d4d41820e069c1fa863b21ea11c2645c2bf0f2529c6320879a94c7014484f4a5b976e2a4c2128bb494ab35ec382478d88ca119c72f8d412321131e2b2824e87fb322c65141d99cbe38dc8b98a550842296c687846108ca115c2318467079e0f2c6af8e59006a034c1ea83d71c922fbc6dc918d0df21bec38287010d621a1c39880f305f2298c5278a6107fa175431b90b50f1a1e1c3bd874f0b72149c26382b5053e0762531ca7122e6298c8dec3871ca5298e233846517de36e40dd8e37062e296c317861d08c6153c6a08e6f097e12dc28186a1076629341d38a62a31b00d407786830e021be2538ca550be245cc230846308aa052c1e783cb1c6e357c72c80350df2034c8c64a5594aa18bc30e84610a9e29c4521919f874e2912538c467147929568b9844f08c229b42338a550c5e18741d3854f14e102be05580af0cad45ce8de919f1cca11848b98a6ca37b39948ddce170be639ba899d1330bed46de07e89caa35b11942319034a353008400d80dd213e379424c8d11070a0ffc72951a18afa0b2a8cfc6250c3a1802533c1ef2311272e4e5919f14c210a4533519f884a109c536519981fa05928c8c3d51c91463e23284631972108c6604aeba31e11942318cf5084a2baa8c7c46508c6108c2148ae6a31b429c077518b88c2119465d517388d6397a8b8c6470619296e232862f0c3a45c42a78a5aa2e311942308a5908ce0e9c525514f835a19242ea842305ea462c8a4d1330bf142be2d8846108ca0fe485750ed850a0b0a863c3f71799425612e80f4a0ab0a443be503586464262735c5ef028e0b9271cc2f705e2283a717c503058b12dc16249cb939645c44e64e2b8ca21732272cbbb09c9389625985b503ea139a710c4d31b19380637282da9ba313441a84dbd8c46105a6cbc6290a9d00261dc8009067134ae2a285148eb7130c69543bb877645043ad4d8d850a07a26c2c285049935ee34380f29aa316b48b94d41869a0d5402883628d9b050c16f424181ae096c1208d41039d0006000848103921a9481c86c91aa1000611e80010d9a1aac0e346bd80660b3c068820b0d7a40e436686a5048212040e74d57a06a0cb26a8c23d04761224005820a9a9315540338d571a9246ac12d825f1aa1352625d80371a923744133919e9acf12ec01b81ce9aaf15540338dd503d6355c6b382791ae737b46b5c307058616141644d6781a2097c0198e39097238146df81cf059e1a94364823a9a831b243524d33a22a199c3764d27833e453a688c0d70ab60eea367c6f70f0115560338d770aaa1b3c8cb8d6e8d9f35bc36782731a81) (q (ReplayFast.packedGroup 6 0xa0a863c19f05ee1dd2857c7350ddd3026075812082af055c0b38158978b0f2c8294a0b82e2054a4becbc512ea0ea45ed492592fa282c491829f1249282e15582b712c925f64be80a3053a24da4afc95f01462e1415589fc92bf257c15b829f1415257e604829d14dd255e4af8957213f0e9c4ae5099857e289a02bc05703d12c2e4f18b2505462c2a84bc1a5225942561e0802aa10f016c0f34c5598aa0ea46345081834a0c3c36785bea0fb0fe465345bb8c6e16ea82ec04f009a0a5282ac3f7222d413e0168e8aa09b048c0b8814e8e77437483e873aa04f16642df4dd186ae01446e84e5f82760b8a72cc387210d1396272832c8f3b07043ce4bbb89662eea723c4b91c8d09062ad82408d7b097435e4721896e1c82729c1a122f91fc60d087f087fb10941fe4e2f896a41722ecc0330bb1389625990ee9c3709cc8cb4e13898a3892701c4b7208137fe18191ae9bfb068c84b4dbb860642023c5c6410f1517961789182889317942244db9888611d26d4c19f22292e7e21e8b9e8edf06f43b7473b8c921cea004c0091b71369e6d38da911220ba44184da985d60bdc4084da790f222d417888129b3b2cec1d48b409b0b16b489d4d3f899a133c31a4c8588763212692c59905012f6621a8bd8990b0ef468c499b9932266c1d48c849a3304f420d434f80b20d3a02ac055032d343e1d68c7c9a1702c429383949a0f07ac0f881ed1bf92f462b3824e95d7069409147f1884a11c23f7c7ef0fe212b2518c19f0352069448e4a2f8b62409c65d83f9147d23fe47f83f5122522f67478ead04b63b12135c22d04d5138e29884ac891710c45e8442d8c461ad21fec12f063b06840aa423188c2118c64c8ac90852327a034c4231491011618e831908fa137c57584b300d21d941e6804507fa362c7318e571bc206e401b855b046214042818de51c990ff602284df00d21d941e6831d15d60cbc1ac84df0eca0ff418e8009063210b42458d6d1b0e138c117c3d50ab6035c11747898e3e0ee2245c4b3006e0cb437d87050e3e19d42458d311a3a130e1ea8d9e87fb12cc18e80090632130c857842d07fa1d7c38184e30c5f00dc19644e38f12345a1fec4b308fa369c27185451179011618e832f09be2bac0348765079a00248148285090e18ac26f861d0b9a12cc1fe8d8b1cc637e401b81fb008a0ca21fec62f0c3a118423384df0a9e28bc2da83fc945f18bc30e84df0a9e11946fa8e0307aa151464947e384de0932203c0d301a23772198c46508c601ae2b183c880d3341c57584b3006a0cb438286af0d0e03a4034806b08420f442328463064642641988d351bc2362c12f905c8663118c2b184650792033c19190990236347468b825f01ea0534692406b80d201ac1e58e5d023634da035c069063a0cbc26f835f15d612cc01a832d0dfa196c38286750df61c1c230846500d6046c69883d506623242035c707006a12cc18e8d3500d607f46c54331865e11f4315917707ea138c1d3833280d30c7419784df06be2bac2598035065a1c1433a86870df6002430e846108ca18ac2318467146228cc5178a350fc60cc46878d1900d2033c06980d11cae37748b785650b9a16146c2406986620c6407780af0cae06840978367080e01a469a440788ae0f741ea8d0b0d36101a68cc461146a119c5178035065a1c1433a83cb1a6e01a61d480689a1f03a42328463084210941e880ef0ac6033c1e44aeb863a0cbc230846508c6137c7168aeb1a0e34a41af811b146228cc51a83d522de38a42be83cb1476108c7184d078012013c01c84c31c252bae716831d00120cbc26f8765079a38a41ea83cf1c622bac038835e95d71184232846b19212b1e2b2858e91b300cc82781cc917b366c0fe8d3e8e63429c07a47258e4a1dda2ecc265039901c601c80708b671a842808de48aa7363c0a68d7480e701cc6b682671ba501ce12f825d1ae901c60278e64808b1bf432d8e1a801336d46d6831d08fa137c25988d9008a1d946b281b900120f346d9400986320f5419686fb0e0e1c7c00486a10ab637fc6d0404591b212cc261831d1a0e0c6423e846108ca115c233832d0df61c1438086fd0e0e1c7c34387310cb601c46db8ac7079636cc1ea83b9076e22f46418c910672154c2ec80af008a01cc07783fb0b6604bc0d0817b07221d4a563c46508c6034c0688db3206a3682039c4c3063a11f4230846508ce42bc271807319060e9c648407387aa0f2c6d9407191b20c74259832d0df61c1c261847d08c211942318073191e324419c8425007e010c63b8ac71a32026c04a807080e7236418e84b3065a1c1434384c308ca118c1ea8db3064642646d085630792004c00d8073029a36a2039c0d101de046c0398d1891b300dc6b244c3863a0cbc243431d863a0ece232846715d50c7626f83b30eca0c741e68e52863b0c7446884c31c9200bc3c488d90e092346232846711a10ece1d9878c981f00bc68743b38986392401781fd096a1194233811b233639648d68e5301a6464c13383b295db413473748d98d5e343a261c4c308ce11945f78dad11b212646b28dbb1bca00dc2a28e2f1b61298e0698d9c91b3298c261c4871b5e013c728448789be0d6223ec4df097e1314261847d1c92298c6d784870eca0d642164487898a130c23e8e491cbe12fc6d78aed04be099472c90551c6d) (ReplayFast.packedGroup 6 0x420a92fc32f22c149762cb83f70b7d496e2228472a4b3168492bc33b208a06341d14e2b89ea38aa841c125210641e21f2c10707ee0f9292ac4ed09e6177a929c33b22c1494615e9078a49f008c1c1524d8b420fba925c2f71a4d44d614c9134a493194c239524789b218d2920cc89248149160e08220a27344e414a406b80d60f42921c1a90621490661f82e7184148a60d4920a9c030aec914416985ea18f48a4916482cf05a40b38e00a4231bc437686db0dc64844140505b89d613c42ef4b0d961a416a91fc4bd0a9d03de27784e90bbd0116022811681e303dc00180f0982b13441ab84f894ef0bac53b4b0f94f22ca41788b0e95ef0bac57b4aab9556305291ec6450c7631c2917c4bb245d47fe0d191fe877f16941df516b855645aa717c02f1c5d48ee32990f09cbf17a472f512d8b5a44b2843c4dd210d455622d91549e53328464d8425159923fe794923b11fe312a91dc2bb057e287a91cc64108e11ae635c832491ff0ae452347f78fee23fc40047f7a4721fdc1fb88f8a4730fe41f987eea46f1adc3784f979fe23e5c7c78f4c96af2d9c5ab83f713c148d619d8d849f2f40247cb81f11e9948ce841830aa463013c26b4fab830e106a7c7c4bb05f53da67b48b429d433a847c781fd03de3eaa8c1cb19166e0af44eb49dda30627941f989dca3070fe48c15227a44e2c927d9c5030a0a3eca7c8c26f05292c264ec8b1b05462c22752cea51e8a48c474a4ea59f2248c40f68ea49f233afc0f78f90a46307e40f98f2a9f5f3b6474f81f11d1d3da65a083a716753b769188faf1ed207bc76e5231a4623a540f88ea4a46307f4751522d835a068453c51efa3de31f28dac07d23693a867508e9103e23b6a7c7cf6703ee3c9a7afc1dd05913ca64ec8b45057a2c6a75ecf5f03ee3c8a751cf2b03ee3da2740cf291d463a4c74081f51d0d3a8e75e81fb03da3a8a75ed22d1d793ca67c781ff03e607e47944f8f9f1e3c740fb8f429f1f07f40f78f8ea45f12dc2598f68a02f12d425c84bb202d135e26b81e6a45b07c474c474b83e21d2a755c2930ef93a2e7ab8f2103ee3a2a74bceab03e23a5a915d22b1d923a240f88e9aa45748ac7a881f71e3d48ae0f781fd1f3148a6270920aa44f2c541748a84a44b3ae479f81ef1f15488e174921ea42f485c63f4f77966e2ccc1fc89d69e633cc40fb81fd1e313cc679881ef1eed488625884b7202939ee0198e7aa3b312e40e649cd939a476290fc12d1a4d477e0d282bd243947668ef91d8a417190c9058312a39b06943fb4c31a39a30c245dc38d117548763238312a43712ec60951ef874e31d2152c2a5057a28128e6d1ef057a473290cc11b1df9485e1fc8a2c985b0c7c1ad49cda3be06940cf89cc955730b417582f7155530b661682e915e947b62ea812f084e1022618d1ed10052abe61882eb05ee2aba618caf905d230c290ac97f132938067008d248dd30bfc2cc829f045a1d5c37086e924273494908c17105b5483e1778c0ca41b0ea461a520b8d9e16f2904c99505f2259a8adc05f22b5076e02381daa03b18dc1fc901c92ff24fc4a082f112fd380670086d895830bb41778ac096fb029c0528b7ca40f170464a5205807202820acc0eb02b1480e097914c927f0bac17b893ea4031b3c8b651ff834a066c4a04ab988462ae22c4cefd1f7e097c79c45778aee162486a51fda3fa47fc4c982b7125147fe15782b1126d47f60518967057a248a8e9c24323a60b8a88ad1150a3547ee1d68c48a3f347e417a82f7127947e64a682f312f147de221838880bb0d1c02e504d833603ac8264b0d961a414a8d1c6292346138a8fac015004602826b1c00f1ac547ce1778aa6a3e31414390519b8c4618a48cd51efa39a0a943ec51ed91660a8c43a51eb85da302a462c3f911890c3e321830e982b2aec60a82f118d947a61758aa8a3cf0bac55351e58aca09328f1c0b5073d419e021802f20cd42063219080a3c30f041f651df835a06840d389c4a3bb2ebc5d48423174d476e6c28c94816702cc087805c982f31c455e82f1182d45d607591d498cf2b042128c66992b32548ba45c18c0a1702558c2e705e60bd455851d9944a066c55d415985e647248a58158a3af12dc69e51d5833e0bcc8e4914b029d45360cf82f3229a472240dc89510360bcc42d4d9d9b3a25528e9c187052142561919094a3a346f443451cf88462ed23cdc425025e1e6a395c72b0de9281e1f98a069cbf091c72f51cd8fc20aac43551cb899a13e28e4c19f05e60c3a29dc49b094214ea505c0eb05e6066c18786f10dea1a3434a8a0aa38f0abc05151c582fe0fb28e1c291051e043c0f343bf877e0fb203bc18700ed47061d883e2a37f00f408051bd8382070c1474a0b9416048a8ddc7350ea946be26684f6a3470cec8d144e38a6a138a3c9c05f0f2546a61f683e902220d42302c323063e0fa22b6c1c3064615b425645c1a0660fba2dec5c10c0a16f28d1c3bf07d1466e20f818707e1417e82f8124a243175409785f92242054a84bc107212d464e121905aa317044c14a4d9d88d236728c1c3f516b545f60418148a2ef05f420d507da0fa328239dc42905ee1cea8b7c187052945ae0828d2487cb165c1f250cda19a1a2289fc599055616fa89dc0d3077141960178c0f00864192896c113052544560bf83eea1df05fc28d50cd8dae)))) (q (q (ReplayFast.packedGroup 6 0x117466b845b22d2337a1d7c2a716990dd604f845f08b20e5c658433588b20e5c22d84af085a0cd47338e3b1b32368c38287010d5e1cfc1ba814b08550dd671d803708be1164571845f08b6116466f81cf1cd60ebc70c4335872e117c22d845919be12f425783350a8a364c71a80371b461c14357837515c6073c7358e15075f0bb46134375813e32c219ac3e7072e117c22d845919be10b46588375073223b4475845d19ae339c1d787190e361c1c38f86fd0ec610fc04d855f1a320f1c015803f06860cd470e871d1af9157e30b8623247d10fe22f845918a6116422f8ae3095e145c22e845908be335c22d8cdf02ea05bc17b8da90dea1a54192814f077a49ec713442d872e117c22c845b254e337a1f3c39708be116c22c8cdf0c1e05d40b7860919620e2421f8421087a2b8c675839f05e239ac613439f97ca17e21ccc39708be11646434397872e10b492b839f08b231ec1cb83e7073110b61cc839707ce117422c839f19750f9e21b90e4873f0e6424583970c9e195422e839f07ce32f46218cc1085e183c0b7860908ba443c51f8ad308330af417b83f1883244cc18743e7873e0e6424583970ca6117465f439f87324abc1cb4399872e116c1cf8399256e495c51982bd186d0e661cb845b08ba11641cc8cef24ae32621ccc45b08ba0f9c647839f08ba0e5c32a845b07ce33c462d8419073212f473684e116a90e6622e845b11ea23dc1cb83990c3632e46dc844319aa4a4c93843e7872e116c0ba860924ae30dc1f383f118f11066309816f0c12151495943f18b1a110c5d3910f159245d451943e7872e495c22d88c10c3218141cc861b07ce110c938847506de060429a84ac87cf0e5c22d925718f10e7e1cb839f08b6117422c8cef0ca633ca1cfc39f072e186c22d845919f6496464c439f872e116c329925719390e661cb839f0c9e194c1cc83e708ba116c6798c5b19ea184c0b7860914ae4adc1f8841909be16e43c086f722ca1dd45e582f705d62b9c72f8c288833117422d8cf502de05dc2bc910517962b9c8b2836301d6456c37843f188ba116c64743e7872e0e7c1cc85630c3618641cd833b07da05fc94b439f8732158c1cb861b0c32116c22e845919de10641cd43998ac60e5c30d861707320db41cf841b02fa061c23a845d08b20efc65d439f872e185c30d856307320db422c842f2516495c63d4399873a0e6435a439ba05a0e8a1cbd29525220e6c2b1855f072e0e7c19d929d085a0fb21cbc39b0ac64a4422b92b1072e4a7a1cdc3f107364a4494a845907ce12f48a8843718f50f9e94883f122620e6c94a845708b20f9c21b88daa2630c8c190831f23350f9e27192ad254a179c25683790d6a064c1f3863487e30e6c948929508b611641e58419253d0e6e948929508b611641cd841925220fc42b1929e87e34a54948839b08b6116489883f1120e242427183a3031a330c1b792a2a263116c22c84bd06b232621f8d29507360fc220cc33b19310fc622d84590712330a1cdd29107360ef420c439ba5224a541b6928903120e6c89883f0a5130db494892952512188c95083a2a5130db4948929508b20ef420d818725120e8c19d8c7aa5234a4494a845908ba116c67784ff252a4a2a94dc5e7095a0de420e5291a52a117422c845b252233ba94ac473252a10bc94d529588e6146c0bf818121fa10bc94a52b788b6117462d82bd14ad17be2f782e2a56b1e4437b831082b30abc0ac52b386261b3e36785b887cf18841f3839887e3064c0c684570c6a0fc4950c33b25410fc61f88413073914d629a834507454ac693085630abe063c1f652af8c3210bc8ae817f08e9495e30d861924ad4ab624d849f068a4a920d9c1b3255710bc23a52a9828200aa953c43719614a96271839d07460de40c692a3a4d212b2216c187031a10b420f52a188b231ea1ccc1890732107a94fc3eb07d2063431483a2a53b116c22c8c989973117422d8cb8a38b45fc2d091c4a49f493c256529b88ba116c2218cb8a4b7193c92d4cd588be116c22e817f0302432c66a9299867a14d41d1529788ea4a56221845b18f14a4e1b784ac873f0e741cf8629205b06341f84419882e1064311902ca24f051c8935291886e32ea8cdd19b0739179e2f385eb09594a3e29686b4a51b02d41d1528b88ba116465d52898c520e5c1f845a5899e169425652878446421a66dc45f08ba116466d924919ad4a16328854ea0831d848205283802201ba940c33b06b549fe0288358a4fb0214015472f8e3e1cba93dc45b08ba034c1db52798caa412293bc25323551c7622f84590e3949d60f7921a9a7307bc69c407ba07201ec10581310cad08f62ad823e838f07b413c81c700021a94244823c98eb0eb41d58bc2932f265c63d83a918e949ce18385a30c69322e0d18065191549ae02d926aa4e32dcc23a526f89de13a4256526d8c360e8a935c4dd06a149a62d483eea4cf126424884fa8e3b368c38e83aea4cb134c0f45263945a265c0328b2a8e3b1c7437f52618ac2157c31a52018352420e3219201062541ee89e907e9bf313d42a74df781f203ec05b4aeb816241ea2abcdf91bee065a200c52703a61e0a1ddc649035a0c4c378877b0b2e16fc0839083057a165c32481ad08b20bf41d3854315d20c4c37886ed0d1a1ca43a78aeb07ca0f8c2ab840101a6010c1dd5083857a) (q (ReplayFast.packedGroup 6 0x23c43c388e8921f0c7c19183ea91870c84191887f224e230a47acedd1d4217cc91547eb894e125419187eb07a12306460891891cf00a400b832307a2161408048c1884a243a456c63f09c2322a444c90911120bc48904827904e109c2148908904f20ac211882691530c7c19185990b2e21ac6a888a08ef308943bc4815894e12548c287eb81fa163a3c3c5a10c091de63ba889d115e0eac3de4237863e08dc1ac47758a721dd23bbc87b0baa449c4524775863e0c8405f83a48ec7061c0bf81648e7f14b41ce4731827a44aa391c24300cd1c7617b84328e3710cc5588a8e8e330b048c9470984860b2a380c2af053a2c1a092c3f9020a0aac09246e9856e2bf2373cac10ed91b8613982ca8c97192c2e646dd982e1b7455682f7185d1b761748af68daf109490146d189222fa2360cb4f07522d92351c55901ca414a34fc5a123c11a3e314861b0b990df605c837c8963405c9178f5909623d5a340cb6b056e2c12177ca2b05de283a32fc2f91835193e4ee8b568c272d044ec83f91689183e08683ec8c131ae428b45bb9dce097479b437d86fa1ad22b8c0d10e61158e1d48a508abf0fcc15f810720be0f922aec5a107d915662d6918a8a7f0cec94644c1823e3412257c04103e64692208c50b08220e0a23fc1051a5e45aa21fc12d05e2055221ac1fd20c910ce5468ab115822a92216c0011cc20c14183842d1bbe15946c49277049510b66c48dc5096e00dc6a48e0d059e0f341208e54885711948a1441f843a079a20ec301020a19da20cd19f14790fc60c382e287cf18f409784271a4d0f1e02084b31a790036177800c877f0aec83c43b78b4617321d7c4990942093c8e143999132225c01543978fd61fa4015437589c2080211ec0d704790cd625d84b51fc10cce15d909885b329bc15c8c6e848b126424884f6846f127424a84f683933614843912c80cf168c1484003848a0a32000ce051b7e0004167800280030004001c0671ba9000611b82531aee07ac00182d91bda07b413c81c908fe00020e3c5c90591000e11b82531aee07ac35286c91ae609e40e3800304750b6611b82731a9108de11b8d770ab208dc6bb81eb060e465c6f681ed04f22bea14fc2f1181909a60d281a9126503be28285188093363c71884bb01de34dc024853d0ee61bfc32c8e691e0a3722024c0ef1a6e12ec609804903de07e46db8dfb02eb134c84240ef897600dc0778049182103be06484671ba2391425d80371a1a1184232845708c603bc7278de506fe37242808e690e420cb437d87050dfe1c1c35786591ace3c142a385411cba05d413483a7136a26dc1ea83db0baa46ec202426988ce3744722918d00e236da0bac46108ce0eb41d5809f1c220be457140ef88ce37440778e4482cf00649414133875a2d32098c38d07aa320a077c38d1b461bec38891b51b91012608b81f10089003614f822d0b32175c31b9211066a059c36887770f0e1dd413582690b7616e42fb8033037212c41ba86e70bca41dc16d82d902e605c40ba81310266141469286e90dba1b8429f84c1072e07f40f8800d01de197c340400d87f20fdc199800d0e1a1c2433080490d450cce1cc88a8801b0034391869f00930edc2ae400d8d82003410480490a4e0cca1ccc81520e222b21cbc0331af50dd62eb8637045a0a7c19a85990eee16e436882692422059c3ba86db04fe45ac0f889d482cf0a7c1168166866b1b5c371921282df04f40d8843502c905160bf847a828316042b884ac824313441a640ff81fe0e5c22f845b024205042218cae8283117c1cb845b01fe3144307816f0c12443c2398a4d15c2194c32a864f19c6338420c8ce4824303fc0a0814502fa0dd419a812086eb10bc07f4145a55603fa0a0c0ff255603fc0be814108ba03fc1cc839708be2b7c1e3814508622b420a2c145097a0e5c22f80ff07322b141ac836300a2125c24a84730c2e05dc20e414581fe0e641cb845f08ba0dd4955814502fe0cd456f90cb15890cd61de80ff066a0e5c307845f02de182422e8c4f19ba292c17b842f08e6336c32a82bd07e233621bac0ff06ea15842b1842f22ee11d21ccc435221d0dd607f839708be11740a28375077a239a1bac45d08be0e5c07f814506464aac0be85e7095a10bc1de841d06e632b219ac64f086611ca0a2d2ab02fa050621781218836185c23940ff872e117c22e845919ae0cd41ba8ae302420e641a183410282137c22f845b08b2337c22e8cd702ea05bc30483bd20a62ff452780ff0af215d42b883bf178633ac674818701d60be48bc83c30efe108488140ff88b2117c47588ed095a117466b845b19be0ef48298bfd09be179c3078609075e0f9c67491790eee1de436b875922d608ac20f8147028a309c1168bc30b1603fc67583d105e210842fc441f91da23ac2f3841b084210e41718ceb184e0bc42fc43e7877a115c2d085c922ba34240c3904b0a12107a0a2c1452551050622e845908be0e5c66b839908b6337c1de8121068623b4475836307ce05140a0802b007610aa1f3c45d08b2117c1cb8cd70732116c66f83bd066a23b447581210682179c953841a82ef00e493e412188be11641cb8c87072e117c22d845919be0d641ad805f08ba335c6c28bfd09be05bc0bb8609149e0ebc1f385a119d245e43bf868f02420ef4074842ba54e0f421f3c45f08b2) (ReplayFast.packedGroup 6 0x17741168d250db21b6c369875104d6149c17387790fa5042618f8323004a0fac0bf801f0c0a186423c86210212180448c4109803e0c8c012831f07d605fc302861908f21fec3c389151aa20f4481480e90642188420b81870be218dc3f588271056066c1718888804b007c012816911f6042422690930fd5042600f802502d20424251849d092a129c3f78029002e0c84191882307a2239c08089010b1609cc13882bd120a0bdc7e68fd11f7e3f5c79c838f1fa505a600f816911ce21b41cc83f7046e232a1ccc7e7046f20e411b4169803e05a4436844d0fd505a600f8321230a0e2446e4025803e11a401283f50772239c2be85850e62201c3ea87e10212453c15687ce804b007c2538495094612743f783f91202239c2be85850e62241442f88f7084605a4084401f87fe0fec0128895004a007c4634025804a007c3df884907321b941ff83fb07ea0e9c3fe47bf9092007c04b88dc804b007c1ff83fb004a21b41dcc3f307711b9647688f10fd9009618f86e4803f007c2238443004a005c91d80a0803f218c1ff801f07f51cbe17b83e687ff1cbc223872f0f7e0c7c1ff835a8e5f0c7c19183eb02fe181430c872f0a361efc1ad809721891cbe18f8025002e028440d872f0f7f1e1c43f87e68e5f03241ad43fb90d60c7c3df88fb0f8a22fc42d88e887730fd440140d787f60f5406b855b0e5e0ee2435c4a7092a128c24e886a90db21b448a489587ea1f9a41cc31f1071218e22188e29073218c41c487f918e0fe4465486b90d6240243dc5c906b1007e1fb8029003e009400b8443072d21b61f983f70ff521ae3df88fb07f21fba42dc3a706b213d447e47c5863e0c8442d91e30f89216e1d688c111f9212618f8839a18a0d6a419c6f51b51206e3028619063e0c8c87783ea82a7067c0978152902f175440ac63d0bf11f863f983f5121105a62538495094612743f788f7120a17540b447bf888623523ded0a7064d0e3e01b84bb1aae0e3a3d5c5a3051d1dde1d590568e3b04ec16f471b84c2359a255c71d0e350ffe04990c4862b0c5406490c4876b090c147828d0c420fc218acc2d062a12ac1da83ff092a30b424e83b50f5620e21ffc3ff10721dd67d481ef1ec90ffe41c83e183fa07dc79243b5985a20e41da8fae862b30b441c83ff062a0ed476c81fb1d1d0ed61908ed3063e3b446168495093a0ed218ac31f1da230b41918d51117e3b541f083151d720b0408487e7119606943218bc687ff30b418f83231aa222fc18a83ff0eea0b0408487e7119606948414775985a0ffc41c831f06423f9c7f2922521be1dd445d43ff9072125424e831f064207e40ff8f5d1eb63d941dac4f9118222ea18acc2d062a3b347aa883903fa1ef480a4315985a0c5442d83b5185a1f9c1598838876b0c8c7b083211eba216c7a6810905ce0ed41ff88c2876b216c17a8ae91036233422688c6862b30b418a885b076a1ddc12d883903fa1ef480443b5985a0c541da921b03fa07e40f787bd1fd60a147d447bd892a12743d5d0610f7e01943f34777892a127490d81fd03de3f2c7c084f9044a437a1dac4a7005209341da883903de12ac7c043b590b6096c12f8f1310da216c116887f1186097c12b84a7092a0ed4466858f0f0e22fc3bb88150fce231c2118d408eef00a400b8100876b129c014824d002e42f40804315985a216c253802906420c8c76a8ed31d1e0c54436824d1d5a097c11687bd1cf90c5674787e11d7212ec3bb8c2d10b622f4616831f0646354445f83211da63b5476887ab094e00a418a8285049e3a7c166804711860ed419686fb0e0e195c1b3918c8fc30c8476983231daa30b442d84a70052099412b8e7d1d5a093c16687bd91860ffc1e78ed68eef00c401b8e8e8d3712ec0e541db8992076a1ccc31f0642478a084c109116e007c00b8029004a0e6419083df889e0e22084c8990d3622bc1ef88ab0212205c460889d075202543de46e589ea0d6234dc3df11561a6c18f8321074e20ca34dc3ad0f790f7e084881708962262084c8990212067404b87bc821321ec1ef88b30c6e1ddc44c87e10ef2212418188a90d3622ac48787550dca17941158757025a283c19083230cee040c44a88a1021221ac4da88a50862105c31090df052926d63bc884906060f7c45988a90c6e1ddc44c87e10d3622ac487875710f604b45078677112a22843a986eb063e109c204915507c2110c80c490f88b6117c452848b113921ee43d819911321a6c6dc88aa90f71ddc191832110f6449c452812f07be22cc31b88a90ef2212418187e108b61d5c5078677112a292c45048958206243a3bbc3210646175c3bb469b8fc20f7c459863711521de4424830306420c8c22c81a108521a6c23887430e921d4c89787768fc31de4424831f06421474293839d11391a6e1fc87e087bf283c3bc8849060626d445584590c760684214878711422774452812f0baa29348aa889514a22274293875307ae0f7c34d840894a30c7c19091e306b21ef427a83ad115d29363c388a10ef22124181879b1497041c3f04a0f8ef2212418f8321014a02c441987bc93bb26d44558899063e0c841919127086e105c895862303120e9444e887b05e210a418f83211ff60e3480049b59132052c22188e691830c7c190873e9067478c44e4827904e2304419477984461de2478c3f907ea))) (q (q (ReplayFast.packedGroup 6 0x12e47a343a1828e04ec0a58da707421074205883a883b1024205c115041e3602204c4970382127c8fa80c9245648ec27b43a18296369c1d0865521fe22021d0c655048243fc44b42418caa42740a8c63d243d051e09d814b1b4e22440a3814b0482089c0968151116909063e588430e4a0904186c065100909067618ec7070e47d20a8c91b0c8e349a0a3c421028e21dc0a88917084a2434472824111e60ea41d387cb044e246a120c36d08d63ffa0a8c1c3038211d40bf82950c3211ca0a3c12d116a067c42181150386070413b81d305423dbc7bd8f951f0e0c2c16a86f10dea1bb436d86eb0d86167c575890311e6051c0a8890d084a103448b83b1238a0b220a8c17f077a15741644147828e24341b688e4828f10842128475122d04ee0e1814721c20b7c3b685cf0c2e049c0be813b02a222d44218877121a20c4150819f04820c341d0840a861b1cf437b9079243a245c23d891a848304540a888430eda21dc0e988b503860b7c09d8831028e24340be90e10c2e0b340e08365061a0bcc1d0877904821f0c81c87611c063c82120c779059a090434b43a18842109423c8916861b07047b78f1f1f36090685584b9207241020a8c1c305be04ec0be812721c2185c3b68115061a1e1c3df81d302a2204c15082410386438431182df0276204c31e836507420bd44068147104a1db43df818702fa049c30b85cf0c420b343d9841d0d2e10241d886bd08aa20a404b878507521ec235ec6bd06261bc436d859f07da208235ec1a921e21ec21d0c1150e721cf436286f715d641e4189881f105206a41d087b0883b070c0e08f831eea3c9c7c687790a0a01f435e82731dd9090617a8115028e20940e98241083a1f12120c2cd038607047d38f231ee63dfc2f984b90a0a3e9412083cb1f451f1623c882908461d0485791068f671ecc41247c383823c648558f2282a304540e182df02760c343c3876d0f7e074c0a382f705f2228c21381510ef3051c16681c11e563de47d6841d1f4e42ac81c86a51ace3e820a8c14705ee228c21382f90eda070c16f813b0f7e1a5c3bc81508eef025c44b469783823c648d58f7082a3051c16681c102a23c9c79084b7083a3c8c85588970f0a40e404b87610eee1ee220ec0170952125c252849f0839054600b8505028e0b3425481c3092e12940e0849f097205447c18f7d1ace1a9481c90ab1efe10761c3924e82a3051c451845b03860b7c09390e10b9e0b3408a824108121cf434b81510d7a00cc06880a9039e107457642418ab6378c12047bf90d20bdc4074787906e0bdc404430d822a1efc18681d30f0d1efe0e182df02761db40a3886910e20f9c407430d861a1e1e0e182df0276051c41b883d07ce2022186c2cd028e070c87082df027607047b7817d024e185c08a87871026209431e82a1061a1bd437686eb0d862bac3d98785220d1ece210842308f220a23c3c1c305be05f48708617028e1e1c2108429084e11e44834787828e070c16f81270f0e228c31e924a8f0f070c87082df0312188c08a83e70f0e1a44361873315d640ac44d83650d691e1e09381550ef3066c3ef476d8386070487082df0c4245ba3a8c09f10751cc60e08f6f03de3cba392c01d002a01ba373c1f31e491b6625481c3092e12940e0849f0ab20c5416087f6862b070c0e085590952125c252849f0f561fda13ec7ab100109ee16a827b04fa41a208ac115044a0c52369c6511bf117be41482e9110d117e3dc87b505d21ec218ac5ef08be045418a86d90da623ac1d587c68db3117c08a83150f9223bc1d489108da70eb41d387c28a5f06a490e445f8a5e070408a861b044206046dc845e8a5f43fc22fc11504461f0408a81c108be237c2978221030211ea22fc115062a0eac4674315817e14e492241158dce21544238315101636a437a867d0d2a1b6411387b305ee1b4c428819f05fa47d41f3884f028e122c422884d025a117c053814f02f6031408a87d08dcf1b643698851062a089c372d11323e91b4e18a880b0db2211c32486e510aa1b4c32688452446108421286010bc6213a372c8470c920c5440582f708521b9c42281470dc91b9e42383152446202a372c3e7109d1b7e21388168db317bc1144315813e212a0a3c14706291b4e0e190d88c0b0db483645ef812e088c42544a78a66088207bc01701ee42a2251c641204d127600b865109ea436a24ad25d0e4a0f9220bc163010a448a1ffcca51596109c64c43fb898a12d40f884e6877318f48a4830c87330bd456e4323802e17a42f6926e86431db4373831f85e22e8218ac1c30bdd0a060cf819d0f7109c617e812f1a6509ae2d18292846f18ec2384109834a4872014c71f1b3d009615982bf0145007e21490c8802f0c540148017063e0c84191801f004a354430283eb0f0e1864310817f08f2105c1e880e902120404129858b04e6209c61881699fbe46ac7a041098646007c01283d10f0e03f43f580250f0e0c7c1918d51094e00a412690bd13fe042418f8323004a0fac0bf801f0c0a186423c8629064206341d286e50c42105c08185910f0e35440b4880310ea242c051888f034e04d411682810dbe1b646ff86d310a609ac173877882d3042418f8323004a0fac0bf801f0c0a186423c8629064206341d286e508be188420b81030b2235441fc86410fb21fcc3ea87dd0602) (ReplayFast.packedGroup 6 0x8c86c8887040608143d785f1003a070400a883f03a63dec78f8f9b046a08cc116820b1cca3a6a105c4b9022a074c0db81fd005e073c35286a90cae1a8432c80ad008614942ce85131b761b1c2654027804e229c41488db038607042ac88f908ba067c01190d9110e04b408a80970f8e029410586f524860c2c32182970f56244a105c023022a0c0c0e181c10d2a05ec0aa81030415009e0e1802321b2009c0938215012e090440887b1026a0ea44128b9f103d090609381c300464364096812f0f6a22141d48b9f110508560e1802321b22204096881c82d721e40968812804f045414080a5004e1ddc3dc4027822a0a0405280270f62089c1204027822a04ec14090b90dea1a543768649042202a405680a502d611640a781c10276045410881c31ef608542ac802321b20c0c1078027093e005444088d305aa1d3c2c885972386238416081010fd221740758eea829f070478f81c31ef6008c2f881b71f36025c28284b9029e1e8428c80d100660b4632c865c8503070c01190d90502204443c8649062a349a140c45903860704011811506060a0418691f5062a0b4418d81a10cce040c14a844f22890c6e0e181c10ab2204c41090c907ea1f32168c6910dda0c7416843158046045410781c3093e10848a291c30b164682186c2270386125c0e0849f019248ac27b90850f550b4685c8812850320dc324922d1012116401181150606070c0e090b90dea05ec081922304170a542109144828f162c011413b8276051c453820b0433102c44b420b8046193411387b90752226c296820b116237e4449420b844e008c08a87b9014a14f422c87a9106e17c418181c3036e0704320820b10d2074c2cc8f6f1ed63de478c821705a208d428b84b90d8a18543b085230a4a1a82105c6410046089c3dc83a9113614b4326854f09be20dc0e181c10ab2227c64587de828f04ec0e1802321b204540a382e705d2203441488090c920a04326822708be02941d4881f0a5a153c26f88191bf220bc1df82bb0de21bb43bd86c30432085c30881d3041616fa140c13b028e0ba4120c40b1039082e36c880e828f3cbc0e08f6f093e051c205883b03da07c47d890851f71051e01185f10a7a3eec28b87670e063cbc6d18fb68277070c01190d9110e070c01190d9027621e408a820f0452070c01190d9106a04543da80a51022068432683a9110614b40a3821703a6219c0a881c58dea19f406280650fb505460e181c120f20efc14b87ab1119051e41a86c30dda0efc43e8df9111904ee0e1802321b2089c20588808253109c8ac40eda172490c3e3407d8e2646d2011c07d012e008a03ec023027604541078229013e369c094807d102620c43d8863d074101f608a807d0f96029409d88b50502083c1148023013e04a46d380ed018a19ec3798dfd100903b609d807d0f96045410782290046027c186812880fb04ec08a820f0452008c04f81291b4e01f43dc80ed022a1ee40528879025a0a041078229018a19e4349843f0aba10845c740ed80ca1f7a03ec2810276045410782290046027c0948da701da36a41f386f50cfa051c3da80a5018a1cc4283807d06d61c5410541479b521bb437186f50cfa1a541f38281063604540db8151025a09042f291370852053c03e836b0f8e034438980a5018a018c030865c8253369c41b8843106a20240a88241085220fa011c83b004603b409d8147044e04a444b414791ca051c18a8896828f0454107822906ca220444b87c111ae04d40a388db20e247d20a3c115014a03fc0d483030c7a490c37a817b0dd60ea421188b9119e4324296839d0e8a0cec1ec88d28047225c09d8023107604a608a820f0452024c6d384091b4e239444088db103a10a40a8402391ca04ec113883b0c7a47d40a58bd902560bac0e286f50cfa008a076c13b022a083c0768129028e12944094147828e369c20ec093022a083c20e4147828e04541078831094b024c20ed0710451051e0a38093044e20248868408828f18f408a820f0452051c40487b1074302940d492430dea19f406280650f99051e00b87250952125c25281c1093e027c5ec924f1f2a3d2c76181ef107504a609d8129028d0c561d088e482530c546d3809f02510e861758880825323941758128862b07546d3414781da051c40981d5813e225a0a3c0ed028e20c404f88e4828f03b431e81c50dea1bbc33e8759028e075418a809f0126008e01188da872f07044324023822a009c00e8023002a06b43e080a5018a01941cb4315884220a42118825103a025c3d883a909fe207a136c2b905421f5a0eac7511011071618890b92399051e31e80ed027617e42eb812b902204a604f888081db04ec08a81b70296369c0a383a1083a05cc096812b025221e441a87a7110e36a421490c90de21bb437786d50d861d6440a860d0ba6086c10c81d303aa082c43386bf062a1b64331829710ae0714076826c883b04ec0a58da7028e0e8420e86f50f1e36a443c88a70bae18ec21485f8883b04ec0a58da7028e0e8434a841d0dc61bb46d4855c883b1a5409d814b1b4e051c1d0841d0abb394c453441d8d2a10747298886883b36a437787590bca44dc08a8203040a175c0cf863d0cfa1a540db8151085220fc3d788db0bee102c04b853d029e1f1c06880a5018a018403186630cae1d9c37d85150652)) (q (ReplayFast.packedGroup 6 0x13560f8921a895310846a18d791b0e154c06980350f7a03d2241c42108ca118c254806b019e13546a18d79006a1be438286870906094c2a980f489ab12a424184650842118c03580cf04a646ac6ac8e070066053407a86830d56073c25c8e3c89970f5483544a984e6120e2e484210c4a18742418de50c021b42118c46108c60ffc118842508462b3a241c0b108420e2222bc5051ad1103e4a6894708462522185d03507a10bfe2418ace8233155c69a81191ab9086e08d811d1a4107de0e88e1703ee345a0bdc0330e95048e6ee83d51bb102c605886250c3a108430040b18162138c21081850316118c23384a9231e103c049816501d201a41fa81a7020e05ec091868d0de213548b28cb7075226c20bdc463016201a4271840f055e1352058c62508c202c4611817b22c6132a0bdc18b216d02c623084e3176e02c40bd89aa816311842318cc30bba119c65884651976064431582270446332c5bd8c471682147c05882e70c8e0ab489a917117f21bb436186e30436455c83b417b88c2119c65880a708c6330c09a82ff09c62edc2328cbb08ae311c5a082e703520ab418586f502f6041c52144f399620eac66544e3884206140c5858b2332132a26acc4508463132034c0691481132e2308463095b12a46678cc3084e2b5a254c4a915ba108c56a44a9884a10a4664440f88c2118c2078bbc893f053470541b79a0e06da241d1e71565117e71c89c305d6271222ec03912ed11662c18573042110fe8438d8488730fd48b9441d897a1724563440fa39e2eda205c5d5084e0ee2094c12f025110261fb9096863b109c18e43e78ca62e1a1ecc1810a350f161de83ea877f0f1407c83d080ab016402a43a189e613b410843838706142c300439783a242fc269804486fb02f4015436b8132022c1094077877a457421c8076863b04bc3a290af218d0c6e1d5909e862b10bc23c817f22b9050626a9246802f005c0a04177802e05da186c01725350b7600b85e685af005c2d242d5802e37da169c017211504e600b813885a3005c92a4281802e44a213fc01720b509f600b857684f7005c8d1426d802e138a134c0172161090600b8a9c846b005c8924233802e4352116c0170f39086600b90a0842f005c2ef4215802e40c2109c017206500ae00b802a8423005c256420b8ad2103c1e442058a5a1b4a101c4f506c5075e25b879683ab3cc474b8e82838b074c3c541b783d636440fa8d6e82d70bdc36f41598ca643fa0a8c0370d35051e1608722825706b413440038216000a076c64924790356298837c816f005c1078115016d02b62139120815306940ac4063857a4202030c2af1415009e0cd901c80470b9c560401581da02a4056812b0046009c32680150882089c46b85dd026a116429e85f1022a0c0c0db87c1112e1eb441d80a5035642e437a86ed0cfa05ec37180c520ee0b740318061072e035410182d10a2d009e00a8093004d02b60a380ac829f02d435a414781260052056c0150ea2005405681d48277114c8a240ad83860704056829705720aec13e826c815b02a4056811501da41e437886ed0db61dec361813b0c9211a405482e7015a008c013864d038607041d4812b10de22e446785592092234c0a384f50b2e23820a3c4df10de217445c86d909ea16fc470413b814a074c10b8783059e184413f40ed81da04ae04f801481db236c20e8014815b005404f87c0815300540a581c30046436409540158152008c23b80148153008c3728014804f04541078228802b009c10c81c30046436400a85ef0152009e01380150276070c01190d9022a089c22f80ad0bde03b44088809059e074c15087410de21bb436d86c304fe18443c140ed8352045405282e9106a07143a040ad804614f401380150276070c86c85f1022a07044098879106e0b3c17681d31f0a3c6c28b87690d5e359c7be4027802a070c01190d9022a0c0c0e0802701da02b41138869102621e40b587b90ab20bb4052889f10b20c5436c814705821f7c458810714e1051e01181c323a209d41e7914481db00540e1802321b2221c41482ed028e2182056c219004f00540e1802321b2009c2f740a9815220b41d6881d012e117a054c1c30046436400a82e905e6162c42b4027804600540e190d90382009c408880f10120b9c18a880d0db22ba414b82bb0f5620ba013c023002a070c86c82e905e6219c41a8857062a054436c8482802b070c01190d9004e00540548867101e21a432480ad0c9a488c21084250c02178c43840ad881621ba054c015041604ec0e1802321b2075c40880ed10f2070c01190d9022a02a40e988348153070c01190d9022a42e410886f5110205cc05280ad01521a540a740ed8386008c86c8811002a04ec08a81c10c0e148429382131116220c113887901da47d437a86950f0a0ff47ca836d1109075e0e181c103ae3dec116813b022a08140e08f1f004617c47cd84b90a321da43578d671f25084685c90890435075e09d8115040a00541058459004617c418181c3036e084c0eb82111e6a085432490b90dda08cc09682d70f461d3c7e4859b09724162119d0b90dda1b8c08a81d703a60b6c2ed81c31e6a008c2f881b71f9212e43d29058842b04540e98836842304540e982110426116418182d304f6192441b420b835a06844094015804e21cc09d81150386) (ReplayFast.packedGroup 6 0x118c716806b032a389401a80cf04b21c1434380f480f3002403c8185000a045c02281f103b612d40198c111bdd076e03c80090c560644002804503a20a4c08b8185096a06e423e8765079a40a46f78df51b9e0c5c317838f0ab61bec2d98df280f300243158191000a01140e88293022e06140f8847d00f21d940799029080616d40ed80a304ae375c01b8bba83b71184231858b236d01e60028045022e06140f884b50bb209948ca86ad019e1a141988078830b35e4002811709660614192419588420f448d68de0830b00246b886fd0cb6001408b81851c26362a0c2c005008903ce00280090c3a18ac2e640f181e200d40188d1281e335640168d28816302c40788d4d04c23552078c26504ce37aa058cd711a86098c6ba40799cde03c4069849e80e7361c5bf8d42800b00240c884650c56119c058800501e601cc5f78dd100f20a4c01f9029079a06140ed820d006e368c37d86c9043634c468e81951c91086e0fc91a509cd083671688d11a5207b408f802f00d9076e33686750d921c146d188d11bae38a40cac27904ae08f20c2cd8b1af20ecc68b8123823e07cc8c4407381e600140588009032218ac7218e1f00e600fc09190291afe0a4c01b8da3009e1c146968675234d048e0028e1f016200240c8862b05220612039c073000a02c46bf82611c1101ce0028e1f032a03cc05884bd0012064431581231bb2070c81481d90aca35fc14982cd1b463e3c26986fb03f2084481c81e71a5a1404107803b1b8601cc1064123800a387c0588009032218ac1158291024635fa0cac0f3000a02c400481910c56006c06e80790522387c0c2cdd91afe095c091cf8f03da07e46d790731a5903ce00280b108421194231806b07a2033c00d91ad00f2387c6ad8dd904b20614721407988ca119c090400581620024210819108ca18ac2318005235a0a4403c806b003603cc0918d591bae047412c819504f249946d6412381e61194210846300f201ac0678005235a02c40918d4b030a098c6e9412380f202c4091825904ae350a091c0f308ca1084231807900d6033c0588123030a350a0cac46108ca27ac5048585140e28320c2c11d006a295437c412381e61194210846300f201ac0678191001218ac00291ad052202c425d8f8f03da07e408c8d4520e6344a08cc11d065503ce232842108c601e4035801b019e004c0048005235a02c47168de11aba096401a83270e0a1a1c0798e65023101e61e68005816200146c58e2d1b461c143578e2d1b161c6c707400580f210841e880b1000a048c197807106b5048e00481910c560a4c6d98d651b5a40a46d1822f1b41001621083d1065e00240c8862b03a20a4c814800520d6065426581231c5209e40c281db0d661c0c6d18d86832b10841e880090c5606440e88293205238b46f08279032a0c9437d86b103b607b46c541959c5a12ec6c5400588420f4438386fb000a38b46d18d8a800b1c1c37d870d0cc20024315819103a20a4c814832f032a048c6eb8ddd064a0c9c2408004832b1c34330870f0cd209e426181db030b07b46c340b1801206540c881850316155c10d80b11b9e0c2c6d28377095237d21bbc3cd01350c2e00480b1032218ac148821b065e01e4839835a8163086c197809b001201e40c58195032206142ab84bd08ca18ac23181c3206a03746fa90290aca0f5414984d3042200240c58195032206142ab80b108c21194231835b009e00ec235802b19de0ddc6e6421b801237bc71b8df108ce3744690800924ea35c2090c4d106a9026e0048def1a9a1be4382868708420f448d68dcf08ca118c035801b019e004c01a8e650012062c0ca8191030a155c10d80f304be35c203cc00908ca11840c581950322061403c8557013632542c2857d1a9a108423191dd1ae2097c1858dce8137002409080791be2062c0ca8191030a155c04d8da50c560a4c1e690291bea373c254c3d5099645046cf4079813601e4254846108ca141c2be8c948a0f11842318a33146a108c51d44a9801218ac0c8829308c2119464a857d0b0a1184232846323ba0a745fa83f517e501e604d81211c8636d42548d8b1cc63574132803303da119423184b923b21a9435881db04f2378481a8e5701a601e446c44a9813636d4004862b03220a4c6c581ed0951139e0048195032206140c585571b1612a681484039c5a378425d825705f508c611882b3055a2872118c9d7055e2c6208cc195032206140c58118813712f486b857d046202c404d84bd21ae100c004818b032a06440c2812103a212a4273855708c2118c2be858523ba362c1308e0e89cf0024230846508c632542be858523ba11ac51a8c911666086c1ea82b31a9a0f346fa44a9801211846f8878d1c9211ac08f8a348013002431286330c3a0e5c0e8804508ca119c5f784a9097a1724867835b044a4472254c00903a2011425e85c921ad120e26984f883ef46ac6ac412188ca119c09040f581ea01e60a68e0e80e701e401540098a0e16c4241811708fa00241fd8d791b1612cc19286fb0dfa1c1c32d84e703ee01cc3b283cd0076361c06484cb00de01446bf4073884203a425483d1235a01ca1fdc117096a0fec3af875d0e0619646d18e071c7a17cc0778dc0895312a48d684211af235b42a984b3064a00d42b84507832218ac165826f052a0b22271c2210451))))) (q (q (q (ReplayFast.packedGroup 6 0x9e41558bea87f716ac2d3821087ab14dc29980168777142c01641e99d5e48647ea413983d204e410a8028876706240c08164873f05840ae8028871f12cc272437781ba00aa1b4c0cb018e00a21b3c12f0baa0e7a195c2dd06550d462e484fb05960b242678f90866330d41d58c3a865b152c8e5432b8a160e12194c95307522cb2120c2a103a60902193d20d13090c8e182832300590c2e5d58ba5074e2ea217dc42908462b220a1c143053b04fc015427985460af45fd4241840248dc83c423f816e088211ec189211a409429883a2845b0e9c499421987f2190489f9047024901560cf82af181100160028054841b001422e4141800a050207bc00501ed07de0028bd083b7001493041cd800a49ca0cbc0051a7d061600290a882f700142b34135800a090208cc0050bc1045e002822c81eb00142e540f1800a086204dc005209501fe0029074809300148214045800a40f2016c0050c6900a60028196801700e47324009800a01541a84005826a00b400284b71b350016004800501e9002623380091ba203c40168d7f1b060c941c6807e800b03c4016800508ce00240148dd1006a026c19386fb0e0a1c1c38f86870016393471f8a630996130c6f98db1030a376a005c09b005a00d419387050d5e119c00480291ba2002c0228d671afd01160168005006a0c9c37d871f0e221c1c1ea838d008a44ea005c02d006a0c9c37d87110052119c0048dd11c860e348da8dc6800b119c00480291ba200b401a809b000a01240e684b706521bec383871101e20f2c7208e4b071a34ec281804506d236cc08b800b20e63774142817b023237d20e6c00500920f2c72d404589121214022411781a2119c00480291ba2390404d87070d9234ec11f8db304ee41ca022c369000e0cda014c029005a00d408b8cf90dfe196402281f1005a12cc6b48d9b0a8a3c12014c0290df200b20bdc00500920f2c72b402982f616c4014418b857a0eea0bdc6fd0cb600b40bd811708fa42ca0bdc46108ce062c5b38b5107520e9c4b0822716d500a6014817a83171c143438029005a00d404d800500920f2c2e48d871b16298c6b8417b88c211943278d8a805300a40164135841a00b2027c04f2231048e65a89af07523332069c227132d01e6113896880e7041c879923880db1324350402d81e2388c0028049079638a4004846108ca119c716802d00da37440398e1f07aa0e3421c8cd680db1194230806d1c5a35e40028049079e356401983cb1c52034c04d8117008a11f425a81f102f607348ca89f70d4a0fdc137871f1b3e375a016c005009201b41e78d590b9200b2036ce2d1bde0014024846108ca01b41e78d59023a01cc08b804503ea193a039c0f11c46001402483cb1c52002423284671ba233dc70f406d8b0a03c4711800500920f2c714800901361874232862b08ce358405185cd1ba2387c1ea838d177d00b608b847d008a026c2d8817b1af10026004806c8053026c7c74009805200b40fc809b1f1e38b40028049079600a401681f9005e026c0048f8f013638a40398d590ce21a0c5314073895e1304468402d800a012401683cf1a8500b600280490796345c0148d8b023e35e401680e90136361c03980d321d6048c33f848100f21e22078c0050092118c233919080ff1bec38891b51ad100a6014807e815f1a9c32d8dca80ff362c03f86ad1c5a026c6b3407f9b1634d4017870322f638b2014c02900db34a41068d168053076c036823d005209cc036809b08ca01fc52e811b03ed01fe036823d01360014024862508c2062c231846701e209e46a18d790796162c137811b080e0c5c03c807314e635d41718d6d14a6299453587ff0656010433f863b1856286416784b70cae02bc09a85f506ce01fc3c8402983b601b411e802907ee09cc23083f30fea118c5308467149e1fe42cb809b000a0124312818b01e209e46a18d790796162c137840700f201cc5368d7505c635b419580410cfe18dc50b82cf0966195c05781350b720d9c03f878084f3026c002804908c211941e5864f03de46ac13c402980da08f423084650052296408d8273013607de0fb8d4280530fe4036823d01360014024827301e20a741e5826f1b0e01cc6b680290cfd0a7600280490c4a11940c583cb0b1609bc52f82e3142a0a741758a22853b026c7038e0b1aaa12ec875423d813608f213cce2907aa234211ecd61014508be1ad84d109ed086e24984f680db172407a811b000a01241e58117013601b46bc8d8701ea12cc875420d813646aa036c09b022e01140368e2e83b735c404d91ab1bdd072e8678294832b261449f89a281e707bc0e5406da0c601b204dc0050092026c0ca81db04ce03ca0edc09b008a045c0ca81f12436381a0cacd9b0136045c6bc84b301ea00d419686ff0cb2115c695409b813617240c8c253059506160278e2080db00bc02081ef00d903d6002804901e70f3c3b240cf8b920b2a058c00f223d026e00480b080f3361c1ea83b2801300141e78048800b064423084650c5600240028079013603cc02281d10526033c07a829d05660adc6008c0507ea139a07ac009000a011408b8d7109aa37ba067c005008a045c00480cf1ae237bc25a81f105f5033e004862b0322001402281d10526026c08b81f509ce16d41fd81848137026c00281170eca01e408e842108ca) (q (ReplayFast.packedGroup 6 0xfac26d805683c707240f1908703ca0444934469f8d3e2cda373c6e71d1d1b96136839c8dbf2d9c1d689608d7b179c36e86bd09c21aa236cd20f18991b5617382f518491aa63548c1905e231ca359c6b3187e0be4559406b9ad601aa12fc25f1f8910266408c7f145a30cc63b84090da7320461982f715851b4661e84e118751b266128c4d05d22b72363cc7b15d230ca360cb3916320bac588406b80d61afe06480748d670bd41798ace8c7731c42118c64882b32249208bae80d71a9c359887b059609bc37082c9044e19b400a8297007201c4037855922a6417430c86290a4a48fc26f83fb08c618ec5c783d100d610541b9820d033246e4091920b0cb51af62f386dd09c22aba359c0c90d4e00540b3866d045221ec165826f059200e403885230d651ae601c8071047d18ee01c81670c764672359c0b722711ac64c383ab188109f613e854e8d4b1a9435889bb075633aa358c3a7075a26ca1ccc399172a2a4c17b8bbc87330e6462682f915690e6617983988d5717a47a846a9955e2afa353c0c900a21a9a1f8c24307e21312353c03900dd0cf619e836f0421158e11683ad0ac514ee24790e6849f093c29d81f68d4b26f467f83a919d90ede32983b68533274c14c89d48d3f2bfc15b89d685670acc38045098d3e27cc15c8b9485370acc156829b140503d6284850b01ea091234fc2b3055a287a1ddc509077518964a78b05075a2c0a279c4f3134a26b41d48cb28c3b2cec5a183ab12a914c64be8c7512da0e9c4b942318c3a08c43128b92895314c4254869f057a471a34fc6e9164d13962728c7a845b24d4116892c8d37181c1d683a723f2262233fc92b148a0eb452145ab977225ac1d68bb686672c4c58d82eb168d0b6616c89e30cfe2c9216cc33305b10d562d585ad07f60dbc1aa44f389e626aa1c2c2450709102631b84088d2f47bc63d421b8936086a348c2f7181517d62fa8b088d0f404c8d58f6286372b944a583a915e104ce4ab86c112ae0c6c099468584da0e8a341cb4312aa0eb45a0468195b22b441d38ad68cff0af45b5467d87fe460a33dcad909c22b6a33cc621098919d65a289d907ee2cf2338c92b135e0fdc4d3466d8026430a2f4c5e904ce096c77d45e99f8e097c78a43238ca20c8a204c2bd081109c60cf827081df12e407743bf88760efa123c5e9048d19a60d0901e8cc715943f1441d84de107220bc387082d17ee086869e88ff0054108445b8bf6481a138c45b04e106f6180847e80f706f403d4661804a1a020c5c3f70315197e81d90868cbb19741d48cb507f228f232ec92b07f226ba32dc987080e311a32bcd9d168118ee0b0815d041918d615f8992827f04fc17246339f623f6c317c5050a29121600a84848c1b391c79d432189560c8421945f5a0de17d2303c6070c1a0bd417b8a988c5718ac5128b9b05662c8a315c62b055e0ab44f0462b93f60ae45814625857227c230ec23115fd18365cd82f91575181e57a8c6d05e62f7a140d1bd050117ee46488c50fc900360068a468bef193c2e083ed06864252123c24721c117d650f82a1140917be2148c808bcf179c58782f705d22c5a2f3ca8914ee29e218fc31f1711008e011865e8bcb084c1f645e185d23082242c2330909177e0d38a1e8bbb2a445c982f7175d13962728a2c8bb73f7490d8f3e885710ac01645d98c9a18022e9c4f10421173e7a691ab1fe117360cf83128b97074c7c545b5865e0f922d9c6230c010f867d783e10ee9159e74491ab1d8107d60fa85671ea207e4764456783f607fc74441f59fb23ce40fe8eae83db07b479c8f1f03ea3d420f6c56703f607b47cc459b9cf23bac0f78ee285af188416b41f383d6166c0f981ed1a29145625b86b90a29169e7f191ab1e8916963b387030ee616766d18e868b3707ac68f81ef1add15ee84d8eb08aef3cfc7f581fd1d7115ce79f91ab1fb914ae0fc81ed1d3d1166294852b08b115c62c38570872f07440f281eb072d15c62ba8232893b15ec24e443f887e1562281c6170c46153a22ec54f0a5611721ffc503143a0aec51c42fb87fe0bec5678425193d15a60f380190655159e7c381f11fb1157663d8c3319021cec561455b9d763fbc0fe8f408aaf18ec2fd45538c86488a29bc36123b514ce00c835489cf2cac2738b768a63009429882ad056a28a2298c0a3057e0aec4f74527937e279c4ea872f13bd149630c8d96898b0a4c3848294871f00dc26281f1071d148e10a82c88a333af474644bb897634e2249c213042a124a289c3430055141e1fc90f48a070afc15c8c3c808301040f791d689cf074c5f844e587ea31da261c01500551306183821107f605ec8e1434f9666275c1fa8b2e869b49ac1a6834f230112ce2ac926b1b0912a64e889d50562279224fcf6503fe3a3a0e2cbf1165631ec63f8b77038a28b2249c4cf0b5d122622f89ce801b2924509800d14090a9651d8a1d138e1cbc5194279a36609e41528a1e84f309e48d844858a1a0842240c5ed0bd20e8223ec63f0b7d119e25e81db0b1d10e6268926887df0c14016807f80fe10e20c7c62d031e0fba16bc50d05ad118e310846288cb10a455c42d3810e0b4a231c50d07f5118683e8a3688bb14a400b437186e21ad222bc1b505920a1c01444398bd20842215c42b0b520842155c9fb05562e0a203c3a91881100e0d3892884f3) (ReplayFast.packedGroup 6 0x18d666883ab196d18ce3588c488c5f0ecc050426d817209b435a462d92862b341d58ac48c270ec418e43eb87d20fac30c90ee8c1f028c5d983f713e5183605c83a286e300ac05c83708b5f16bc4c845eb848619e4870419582be06522d7c5af131d17861f98bce8bbb000490d85548abf01942af45db953224f41d68a9a826304c468044c196de2d9c2148a868957109c61b4031806200d473844338116026401542ff83fa486a06dc03d237e357c06d82de85e32e2c5c982e915210bb686882ed23e62b3a176c2f905da3082166c2ff09821a4416682f105fd0c7e61d8ca905ee2b32177c2ef05ce0bd450d41f183e239ca011c31f086612ac01145af874e0eb44c445a7995232941d38c8c863f12ac18f84328b4b254c59983ad16690df61d58c52845b08b452783ab14d102e605c837c8af72e5455a82ed181915ae1738aa68ad330cc1798ac28a77408463e45339d3a07c476745178ad6458a285c215052913be6578cc5075626a2274c72b07c9139e7a7921b1fe513062f08c3e83970fec0e5446793da280417589ee88c7005412382df04d21b9a22dcecd1f3a07bc7aa443997562ea41d6896888571884314862d085510268b0902f093d0c6e35285310d360be418d41ff83f207fc7b3439795960ea456243819b522c721a7c99508522502195c6410b6d00260028029001202e401543278aca1eaa06ac0d50a650c8619085ae8647005422e40bd8ca2005419181f680bb044405e805c858b47e49048940854f1acc2ee42a592a224ec17b896284fb14141624239864e30e2105c0150c9a09f20e6c37b0055065607c815b000a00aa0bdc1ab03422472098c42719f5019e098806702f608940e681948263019c0988eb91fda3f740189221054e08e479f41e39fc23ac40fe8f3a8263019c0bd8225039a078c0988c950caa43e4888822724b60caa0e6c6510d1e42b40e6839683d3089484341d99b5646fa0e4c5750b0e08420e2c251153e183a0bdc17b00ce1944347854e82f705ec888806706c63a04595417b82f60656098867c82f7019c0988e8108b504c61b1806780ce072407bc4f508c5019e0e484e909de13d40bd8655044e0054112854b0a3611cc87c817f0302060c0e281e3210e079c85d83a30036168c0e68067098203dc19185eb0ad2082c0ec813124c616941528065032a07a20e2c1c902f6195428d817f04d6089427a822702b207120e7c4b91c66073a0e4c17b0caa146c0c1854b24b6119c0bd865508e6110c92d90f9044a089c0e481e3210e0d6c19541c982f61954239844311fe0722190c321057218d2190c929057624da0e4c32102f6195428d817f0526133c129854b044a005429e84bd03921302190c4bd04a605ec3be865508e6110c92d851b030605fc87c854b044e076c19084fb08720cae93184088643005429e84eb0422072628086fd0b4d0716931834e82f7089c112832b02f607140e4846306410726112832b02f60e0427281c90be90e06112832b02f60e040f184e48703089411384e524c607241a7c4e71d3107160e288ff0643498c75c41c589be32540e481c482f700541c084e9002e0c84195851702f60d3c23185da82f7118c00a84ef09d2153400b85010a96089429e817b0dfa142c38045178b420f3c1e6838906de46a21c0c32b0a7a12f433e838108b73ddc2ed438189f6134486b8517070217c4129853a870315cc1c083d319290c86195845b08c60c8214dc58505330a6c14c8d1a88c716141184321802a116c27784e90a9a005c2a5817b0a16352404d417b8a7a0e2404f844f02f61614190863288b70cac33e832b044e116c7bb8fdd019a3fb425b832509f6435c59989530df613447c583a90e0e46347f2445b8656027404684bd09f6435c26784d108b614aa1aacb6716460ac4581432b89ea0cac47f832b09ea0d5430985da86ab08941ad90870a7a15ea195c22506b6421c27584f509e2152c2a68227002a118c1c4809d013e02340da832b0efa12a418384c10502000c1da83730d3e0d52195c463011a027c04e8389044a0d6c84384eb09ea13c42a680150a7a15ec2ed864f25020d0c195802b0c66180409f85e68af73a9438d862f0af5118e112835b210e13d4278854b002a18343be809d011a0e1c23182808c1b113c38a84eb09e2152c2a685a48b4f169c28a860c8b4b027c1c3817b0bce0fbe7e6921b1e7105ee00a830507de1884242817b21c1145e752857b0a2e12dc2d24715844a0d6c843853d0e291226555845f07f21aa222fc45f091228ac1748a1a8c6718cc7e6471b9e5a3db40f78ea68d532abc3544715870e3a942bd8fb30a2904c675c8eb51d6604c475b4713948a24ac1d58a3c8e1f195488d432986522cca386d1ab1d1d1c261d180bd22311c060e690ba87033a942bd91ab096e3a1c78e8f3d00620e0483546fd9d4a14542bd4577832e0842295c52b2449127e29c86fc854f15dc24f81fb054d1bf605f82208b5f247c4b082bd12a1050690b8c7a805b00b40a085ae8df3470c85d46f3806200d473b46e9897a13da373c18904411a7e0a480048cbf421c1ad42b38cbe2fba153c1f91db10a66159829885370a6c15389ef054227aa153c2b9054e2e02295c52b0dcd136e136814e875f446400d83ae80af40bc02b924c856b109c4db40258d3e009451c82b513e10796829902f07d2))) (q (q (ReplayFast.packedGroup 6 0x19943b7404784c639e40388eeb1dc6011c26a8f14808f3bac1c18f0d0992011c771803703763c5c25b831702ea353c6a98da30df61bfc3838659067246341c5839107263c4c07284cb07b60f747888ef30a0a3c1407786a100f614f42a385d120d213cc0cc8177879611d2072c0011dc60e0c7868eeb0992011c6d186fb0e0e0ce41e982631cf234ec7878f1309963c440ba8015097a095c072903502ee0dcc209804b0ada133c266818509c5095e77182631cf23bdc8d5825700d63bf21c1cee31dd63c5c1c18f150a8a0e3a1c1c2631cf205d41c142639dc6098c02f86b32435098e02f921b03f2166c77e84d3210a07a425e85c906b613ea0bacf170182089c78584b71dc6032473c82631e1a10d48338f1503f2166c0ba8efc84c7032473c82231dc63c2c060908709763baa12ac26104aa098c76f442b94020bdc4e0431b884e175437787592169053e0a7836d1b790b961cc80970046188c172817d0c36146c18d429d802a027414e411f8972047a0c9c19323fe1b3220fc22700ce13d403a400180023522201c4d30df10f1e32385cc875f270453a806512790cfe11389e286330d6c27e430b833e2e42036c31900d90c262be8454860f021c0ad821506d10c16301856a828700540a142ef834a1d720f5c0130b5d007600e81ea85a70324940405380a6107a15ac70108d2100a0f9c3af217506be0d782d283d7003c19f41c78daa1a6a0a7c36d029d01e65d48ba506160ea403c41b7860218dc2cc86148327066c0ce819f1251063e640842318f101560d282f3246601520c4c1890c82190c61c41899946192461e418398720eb461d40f58e2a03d208fc11f03f206220a8c2ef08cd01be21482b4807716bc31086290a1a10aa000c0011c3606dc2ee4001860e071c01d80c9018210b40f581f3012600042aa803702a21ab433984bb1a3e1cc40f58305060e0a64257857f0bce348a01dc30900de172401d8067045100ee03785c9007501be03786e1007501be37081eb03a218c40c9806709c500ee0c18309045200ec87b847b0bbd00ee064803b00ea01bc028816302be056c04f820d0c3e18c46f384790a9e13d40c791b908590dc625b9036866b0054341837102650ba61748e871e863cec1e38f1c85d30cd490d8eb10f2a3e22173c0c906c5050e0a190b6800f001c01f8209041e079a14fc2e7053e162c36442e78af60ba455482e715250ba617482f317190a7e14f91e915690a7e17b829e8883048c32d82bb0cad0e0e1ab8074815f12d40fe80af181d06562a5860c82770e0c09a85f102763fb47ee8feb096e1514304413b826a04ec04580990126005422991450b66189c2e085e50ebe06541e083b300b6138a09dc13b013e04d4226864b23710e0e2c5857d09510b462e0821b8b5e144a095c12b062504d604580930706005425e8de70436057c0ad857d09fa03e409a822e84370e0c0498de7097a027c00a844d043615bc168826904510b4600a809b05a214ea10dc3830126379c25e8015048a086c8d784f7219e110426784d10132005404585c10aee04de09b83d08aef024c0c084e2888317fc2fe81db0aed0e0e04f8382874b190c2dc43838eca1d9c229852d0c9a110400a8601097a085c1c184d107660e923b3c64d0882005425e84530b66180410b84d10eca02641c183a501f202e23b2c453013e089c00a864d0c0209fc22689968ec3089c03a80668ebf19342a7474b82e605521ecc74b07b10cc619889848ebb0ae41894751834a0fdc2cb82bd17c10f6619d925707b20e8a3a5c33b0c3618a488a474599422ba461d46e78dce0d8a3a0c58511fd1cee8de828f0aca0842398c3070ef914262848b1b13b20abc58045df885a0c14183858b0b0a1df42448de8835b06b462381a5148506b60d685de8cdf1bdc87d45b38c3616ca18ac42f077a0c5423c862122ed0626017866e81cf0624073472b964a2ba45b246ab98762b3464d872f195115ae30585b885e30bc42b4c6ab05e615aa2adc1fb03f23b3a0e0c5691745016e0e0805b0055054e8a5815283ff07fc2ad40e38aca038a355d1eb1565091e81f82468c4f187c313425f84be3d1a2f0c5e1014516ee2f485bb0d551c967a98ff71d96299c7cd4723980e2a8c2138c02848f091c10844038256100a380c12b0e02068c4c740e7831a039c05c471b844a10fa32fc04f0cbd1b6613f85028dab1b5436c47158a9a0eea380c12b08062892232c46518cd1bf60f4835a8b5f00841e085e486fb16bc62a83ad06f9100e0d584028d9b28c44e243f387e6028a16fc3cb01cd03160d490c101890a7616f86cd05390fce4b983f312dd045e07c81168dcf04841ad46b39cf23c540fe8ee28d1f117c032868e8d6301ac1b141ff83fe3b6c0fd8e908b5307d41f743e984ae3f321bbc5a907d1070e0e183768bef17dc7bb45b78c6e16da09cc1c102710d4625e835085af18a416b4367884e0d9a1c1c08507050dc619f8370826304c45798af908462bba19fc33f0c191a9630d8b7282f705ec91c469f802236520b2c0fb01f200aa098c1310852109467e413782ca04dc09e83c8849747ec4c3417b834e05ea071c24d0496038c85b43e38e560f8a08bc1d103d6045a34dcbbd172a0bac5c6442b8c3210aa117c22f06c51a4605b822887d30d041f4468fa42a25fc4c182e9129919e68488bef0441) (ReplayFast.packedGroup 6 0xf3c1f681eb20a6061c07982c900460b8c2b291e50b1a44f41084023804615e40e2827481e711d41e59053220a08346dc847b24b6069c1ec80cd04f2074c0dc863302d603ca106c177068211ec06486e906c505de0bb83ea83a7287c524840b148106ee50f8a49063a29020b5c2bd06161bbc3ac816b034e31e41ec84ef034e331417b82bd06161bc43bd910b08420ee418284e1167d06e66258cd31b521bbc3ac816b198d069e217831482eb190c31e8d02828b0324106412d8492145c1264081818e0204317407f80fe291a079c635136101d616b85c080db194422e404f9dfe3c240a2853d0a8a12dc783804f1cee1bcc3b987050d5e3b848d580f3002a3bf412d8ee9097a3bd424190cf0aca170c2e383a11de2197c1c8820f00f63c0a027cee1028a1514783853d2356013c7748ef11dc2368c37f86590df61c1c12981b9028a151478380c9002a12dc29e850501de12f42f88c1521d23c042e185c71a7601b4781855107220e8403a404f9dc200dc00a812d09a6013c1078ef100f63c0c37485c700b505167788ee1006e09f4784412d843e48c203ec75b071a01f4385412583a61e0c308828280b7170c1c88338808b00f4022805a81ef00542bc858d0465000e2a68297024a03dc87c812d0efa000c11381450d7e0d5c0dd809f0881051614b8066825b03dc33e8225009e1bf2092c0f70951040e5179235028101fe03f9071019901fe11289e905de089c11289e9125606a42d888ff17221bb436186f50dd61bc43bd8643024a01fc509812d02960a7c26f8227125606a42d888ff17221bb437186c30de21dec4ec864305fa029423c8103028a074c50281750b22182c14a822b05b505d626f8227125606a45c886f10ef60e920a2c7830c2216e2092c9e903a2421c0ba8aeb147901fe26f85b111fe01fc50285990b7101fe32a801509d613c403f85b1028a13142c886290b5a0fec0d381250a1a496c21783651492442452042ef844e24ac0a581a90b6223fc5c886ed0d86276432a854f0a4a412428e8a3d0f0610040e88a05028a1314149829f00d648aa101c42f171d069e26f88ff0b7d04965c791b882131ca42da40cd819a049456981a714fa0424113894513920fdc03281a3222e1a343788b91156904260928ad3019a04241fb89c882132b640d380cd024a2b4c2cb85b114fa19ec23e87810dee2ad40d381091391069e4e484cb0199049656180cd034e25141018ad7156a272415e83f924a20eb437883a915b21dec56882ef1542128c26f812485df0cec828818d05dd04960d3894504062b5c55a80cd13920ea4568833b24a21bc4346812500be0d82177c5ad20890afe15f8599024a04140e990cc84070f640d3894515a2029c55a80cd13920af432180c5034e27244a2806514f9069e06685b1044e2b644e481a70c3614fc1018680834f29f411390f1019a272456b83f9034e2b647008ab4840711dc56e84cd156903361778945019a2b0c0648adb0b920d8a100c48f0922005a066c20315b2080418383ad019a2512183c9c904060804561846915b620741fa8ad30b021a0413d9258819b2ad44e480cd15420a8c56180c914fa0d8c11190bb0b962a2a177c20104060d2a066cab505de2b6c2d189c904062b641008469103a1a041d68ac3128a032453e82b9019a088c1b184ed23860c1c843852a860f02d42b2868485df080423489c904060fd45698ac3246a1a02101c20315a22b6c1028ac28407089c4a283a904032b6c56b8201158629f455a84f51392089c4a281a3103a0ae41028ad1044a2a2c1ee8add0c7a0c4c37686c308022a841db806b0405080656d8ad713922b6455a82fd0c8e069453e82b905de1bc437a86ed0d1a1adc375923b128a0194561830707b249245698421222e11142178add15aa1754114903b093e0d940e8840504020f5c2a18434899b2b0c53e81a515b60af490e86f10ef61bb417e86390a7a19ec92e8ad307b22b4428f83ab128a442c2178ad50baa10d42cc8bc51541132e15f8a7c86970eb456c402b89b20d2c0f5802a838b414c0e2440f805e39ea037c40f00de26e421289ba899309bc8d042e99d020ba21cbc397128509a6165813a835f031c0d741b7841e045413440ff81fe06da0dec0ff037906fe07f81be896b03fc89744af81fe19aa24ec0ff0d3111e607f866688cf03fc33b445781fe1d5a22ac0ff0ea9113607f8752886b03fc3a74415882a1c741534339897a076c10840f3805e03ca18ac3150c32185c19c428b8516019a216c29711fe17d42d18e2a882728ec15c8c3e8823188c20886b487bb15bc24e43db8c861b3c18543d38b9213f216dc12d05b50eee07580e4873f14b43024307928a2b441d58ad88003000418340f5800203d21c9c001073d00260008008805b000401641af800206ba127c001049d0e4600083ba871f000422b4139800204e21b4c00106d100160008004841b00041064049800201220fbc00103ed076e00081da832f00040cb41858002061208cc001023103c600080f08137000404d404580020112014c00100510e0e000864d0bc6065a19cd15d077a3eaa18bc6d1163101fe310807e861f287c0328b1a81a7034c34b40bd8002152c05e41a7834e066c56b4263857a0c3a006c00d13e5095e2d0915c8377005401c819482eb14b48b0870881cb011c785407b896e)) (q (ReplayFast.packedGroup 6 0x5aa01dc09f0a7a03a449d89510076191c92d858b0afa04cc4ae894f00d2057c15886d712b503a604f83ad01d20d948fb838916462a0c21b816316bd03a61d6809f0a7a0054084813316462a0c32381a902be2d7c0978163033e2da4227858b0afa0d5458180690626475437886f501d21dec37583d1076215d42c3840d060a0cf4243419f9b5242bc88441638712113c3978b6882bf10dc27f41098756027c29e80151b7243fc92d815923ee05f40c086190c2e186c034808d013a057c0848163065e086c293819f07ca2d74540872f163d067e393872d0e6a1bdc8ef8a7922122ca20b1c3a3070a0d62084c9df16422d2c8ef83d907461bc40848b5482bf056403484430756122c0d3841b13b6057c5a483b107c500ee04f893b12a2258c152816306ca067c2218db921fe056448f817d0c2e01a401d86f10dea1ca4375910912b6069c20d91c112b1067e1b289511276067c29e813306da256c4a8893b12c60a94884866f0e79058e4a8809f12760e24227843712c61cbc4ad415f96a60e0453f40fd8efa0b240b540d589320352014c2450395000600a816302b6057c01e80fd228e000404982cb0586072434881c1005107263288322817b0d6c4cc400181fa0b2c2e282c3007a057c0b19147002a056c000808b022e08542858029017a0b5411441c1811608520ddc01508b24a120cec5ed0a1904a617c8128832f125c100418f89723c120bac64702e9059601b840e80770694131401d80360072009c013007504f63b084fc80ab0abc02a4135833a1d2a086c015048d03ee254877d04860a3207cc4ff133102e604b8077817228b46198077055e01fe2c58ba280ef01dc05c807f158630cc516846b0b16089c63e83c70dea1a54378868d1746070482640b980fe17bc561407f812601de03b846901a6108429d807f0bc614b48368379002a07241c1829480ff11a4069853b002a01dc236846f08d610846408429019a01fc63b80b9052e30cc18986f10d1a0a5c0069263222d02e606980150a7601fc29680b901f2043407d40f981a6005429d807f017214b407c80fb87660e8a07cc48f002a0d2403383bf027a0f0c01c81cd04d902e629680f901f602e4306928f021a0d241bd8164821b0d4c033407f8a5a0ef464286210c2e0e6c1a2923f05b901de0c78c7908d2109406680930a76034c3268135209101a603f807716ce065c92d806880ff2d140868077832e11a403f84c116de2a1c5a28b2700d21cbc03b8b6280ff11a403f8b6b0dbe025c5a2407f88d201fc5a24197813e2d12086d11116cd01fe5b3864d044e258442083a9166e2d4436c852d2092065c19c836f0a1901de5b3822712c201dc5b782f721920ea459b8b510a5a0db41ce833b0c9d01de1138961087a178c1cf83a916a101a659b806916d62dbc5438b271b521bd434a89e505ee067c03b896107562d145a883d909162d6c5b18107084e1d2c1384077a21a2d12034cb6b16de2c9c54382f716ce13041d6896121923ddc32783a705a62d42006c00d148a01dc521806900fe459c50f8a49019a0bdc6d486ef0eb218e40868a130bae17e2086c10d00ee290c3f4800d148a0eb44958419145a040c51f822313d214242908e6b00ee290c034807f22ce287c52480cd05ee43246d486f705fa00345228639148206ec2ea83d708ad043603b8a4300d201fc8b38a1f1492033417b90c90fd2003452283ad1256106451681030b0a46e2081c0b521fa0434088823480ff01dc00680930cfd01de0348a49220a033450f8da90dde1d6417b807f125601dc0068a450c7207ac2fc8a410bae39ac509407fa47601fc5234077820623fc03b41038842492203bd105019a040c03b842f2491040e0348a49143e0bdc0e94077948e44140668a2d001a291403f8077147a0f6408184e113b1040e50f8a47147e165c1ed407fa20a03340348a49143e0bdc6d4910b063610bc520407787160034389406d8b4201da034ca1f001a29144ec857d148e23fc270858b0596496c09d8a43035a03341d38e0107b628f42cc810314090036006842d1459003603f8a430482089c49583a9147a14b43af807f1486287c83c82271256192403483a9147a2ba4378877b145a0814523800d22da28fa034c07f148628b4120822700da46e48a8865c801b1fa4210806917ba0ef41bb918703ee1634006407f945a01b403f8a1e80db09043f4806c8483090416d82d684830b6c5218227125628b412083a9147907de03481f722cd090650f82271256291c47f84df2452291c52189d909be287c8dc810324a60b2450289e900ce017c12042db89ea28b216bca1f00fe28b214ac5710ebd0a0e069928d0a7509e61c484f284cb099413080e4808f0994130804684eb13ac2e942598a960ce2126cca515d230fa124c0d3044e137c27a84412416048a119d11909ae153a0f5c1a903d508b62d18243076a474c11184032159084664a816a841b14ec39f899683ef0b7464241eb8c7a4ad440b41c5830249b20dcc36f0dc905de072858904ca096479a407d9ea23cbc7a48f4b00fa3a220b7c6190c4218a48b181f682d73ed47f685051faa3cfc7ee816b006e3cfa0b5c5730e42099c2f9804f079e3fa2079c563045900d60b7837e804745fc0114031806e00c2019c0350066413a011c01502ee0d0492d91050a3611d430c86170796) (ReplayFast.packedGroup 6 0x120409f90e10b0a479200bc0130b86171c00284bd237a005c27691c30aca0e841c885850452032491d84db005212040ce913d22c639ac0c3826b03ce00fc04b83090afa0b9425680228053093c0f9810b0525008e0148ec6802f170c00284bd09060a4c085810f237a004c11a82288027170c00284bd0026008c00b8483052606341104017897a00140098017004706dc10f8326802f004c00285c3001e083c08a84ed002e008c2c2809b000a074c0058b0d0dcd008e05f86b4802f083c08a85c30b8e001425e805b0722087c39d4013841e0454019801309020f5404d40138026088c336820f022a0f5435c4013897a170c1078115006613b400985c7002e087c93280570136076c00d82dd04a20f24932902f000a16c42c2829902d60804011804f023605447e98fcf01ae3efa011c1170161005e01985c3041e045427682230b8e005c1ea849f094e0e440c0818d004619e41ad40238b86008c1f683cb04f100ce35f84bd09f213441118483065a127c110818122fe02f2017cbff0542315a016c27f0bb100a67eb9007201e047c7a740138ade06dc0784005805a00a4017806b06b61724165825308f605f4275822700260054002813303d244f42c585cf0bce116c347870c805f00b42e484bd09ee13440314029802a172425e802f044e032410a90cf09ee134416480290166042c11a402f89be12f414b85c9000a00b400980cf04de00cc27580150266039c07a85010a7a094c81f806b01aa402c7a68ec5005e073a06ac4210b161aa406a8aaa81eb094c08c838906e6043434385cf00de04c491484651555039e0028013006600b427580150266033c1378253026e173a06ac5bd21a605ea019c0cf04de00542e484bd219e46bc1648029031a138a009c5c9002609140734013819e09bc009802d09d6005481f81328027033c06a802d002a00142e484bd0066134c03590cf044e0b24144857922220d6c13a8053030a03d41c782dd0566004c8be403381ce00cc06780d5000a172424c858b01ee122488886e881ef01ac067827304a6039408d85668067033c073806b04e6094c002858b08be039439280330a0203dc29e8515039e3d1a07bc4992109039e067802d002a172425e806b0af209d411740d5805a03542688357001a005400285c901ce107409191b90dd219d416582270caa03dc1298671067201942b38137a07e0a7a091c5c901ce107416484bd0b920354268871b09ed039e06a84d1002a172425e82170b16496c8dc84f70b9217645e282c681ab00b4031c06b06b500b62e484bd21ae00b41e9865521de0d42016c5c909fa00b42e484bd09f6134486b801506a2089c0318523010a02341064063813a034a016c5c9097a13ec268849b21ae0054342818d06a1001606785c9097a001493384fb09a200b411380d500c6111c21d907f0419018e00285c9097a435c139806281ab00142e484bd21ae09cc22880638ec60d42016c5c909fa001604f85c9097a0014031822e800b162c00285c904de1c6c16440058b9241c4113809f000a06640be818102c201ac016905103ed00b62e484bd09d6005409984a10a96094c14b84df005a46e4113829704220814091402d844e005418686b520f607a48dc85cf066606b4386845a800b172427580150266128404f827304de04dc0ae83cb028a0d6c06a80050dce00b404c80e6805b152c2a6841107260614145802c826f13ac00a8133094209cc09b41f7a37207da10dc0331dc90856264841c835b00340d6821100ca0c3c9058068842326bc90589868233451408c4205852e089c914865a84033ac475f859d0dfe196474391ab1d5e3a9c1338505009e0dc41e78eba83ef092432d41eb895208420e9c481215906ee07c82fa80fb07f403e41338a9a0962074c2f9077502de27a81ba80c700e403180c90cda059c7328229016e02840268393221d018e064853b09e60d5c8b0822880c3190c158914c803f2c94074806316da007c0308b650266027c0af8a8516c20bdc0e6c83302071a541fe40638afa018a074c06101d1018e03189e281d3007c341406380c6162c330406380c22d9403483f901d101860308421175a040c0318b5882072db40308421034e2d8488784271509018e4f18b4302b20b640348b2516da0fdc2cb8b3508962a140b582f700d6018c26f836280c32d0c030844b1509018622184e7164a052c91382f708922db200fcb2500c2442c0e68a8516ca040c0e98b6d05ee007a0e9cb650afa0b6408180e98b1603a2030c1cd150a0cfc21081d316ca1924081872b2192018414b82d91616489c17b8b05076a168c121822316da100c32541d388862d0a0e6c0951685040e19f83f900d248ec19f8b65039a15f45b6810308522d0c04f8a8482072cd400a81d307ea2d642348103012e3da20e9c16b21920abc58582eb160a08b458a41cd966a1724173418b834a13a45c8400f801e00640ee8280829f074c4d18ca5044e32a46408c3f057a0fe4126818b0842325c0e682fb077a053a0e9cca5075a32a464081d3039a2b3a0e9cca507f219040e98c9f0fe21d3437b9251187d074e652822713460ea4646852d22020db45bc839d065e2ce4032855f057e325c5ee8bf6829f089c0a785a6839b329461f83f9057a2ba404f80768397089c23041c1886249220b1c2ab014504261fb80e98596)))) (q (q (ReplayFast.packedGroup 6 0x65612d8ef883270d8c0a9403380660cc202dc03300b500ee019803a805700cc1064015802a00aa0c7c015086506360198192831300cc1d7418780660cd20c2c03309c504ae019812a82f700cc1f9417780661a3a0b9c03306f9059e019824a82b700cc2ed4157806610e20a9c0330a75054600a860c829f00cc316414b806616aa079c03301e5052601985a4828b00cc0ec414180660d3a004c015001104fe01982c4827b00cc931413780662682099c033064104c6019861c824f00cc29841238066189208fc0150bed04760198682823700542914119802a0daa08bc03323f904560198d628223005413d40fd802a170207dc0331249028601980a081f300cc11440f7806624d207ac0330f7503c601987b681df00cc4bc40eb8066259a074c03312c9039e019896e81c300cc4b940df8066248a06bc03312a903560198980819f00cc49340cb806624b2064c0331311031e0198938818b00cc4c240c18066268a05fc03312a502f60198990817300cc4ba40b580662482059c03312d502b6019893c815300cc499409b806624ba04bc033126d0256019897a812700cc4a0409180662472047c03312510226019898a810f00cc4c7407f8066264a03cc033130d01de019899480eb00cc4b84057806624c2023c98d0067011c00280c906c6089c00b8057221a00ca02bc057036600ca02bc057190230cc63c80930e5e033202bc4770067015c019405d887e325202bc015008e0a5c03c8057012a023c04380770d8e050403a84e480af015c04b8c3280af01e432280b5008e0a5c0648097001a01dc06686c7244602a40a084e5183a2e8c2fd85350e32015c02e823480f3025c63d4075835e16841a385c080df000c1b14047808e000c1734047808e089c00b8097012628b45618c330c8e01bc63d8077015201fa037c047012e024c61988b9158628b4044809116560ae42ae8c8102821394397821304ae31e2023c04701924a1c111806f0cbe0d82037d23b044e13f40498097002e19f481184770da5014e30983ec808f014c91d877d21e218648de804680a7014c06480c105d1014e91d8053044e025c00a8091011213f4878816b0c320b4433a405381920102023c28f0526043c0708234806f3a2400180071d523b0401b8ecb0a8a09f2022c003008a113c0298039008e089c6b18e6480a70d8c022844500a501b653d80691632154c5884053808e089c0368d631ca2014a036c047008a10843268227087a4124105899b072e01e4097857d047219f40c4914c80a719341128047044e082c824806f04660ca404e814305e248aa023c453008b16cc001875e808732ac0a78a3a804f0adc0b54017804e010c29d8017008a027c3554045813e01142be8ca6808b010c61d801719362b34794812f00c2162c5d54027987628dc00b8c9b0126009c65480431e522b3465086490b162eac11880eb05e6054c8e44043808e30ec8828044802f005c0218047a4b632a2021c043187601160138a368087441400bc043002e3282021c99f187601146548477008501164cf8a370126009a021cca1008615f433e80b90e89010e51b8ca103960fd40368c92802f030400b8d0e804f069431e85f1063e0c4437a86950e922b3400a86ab0086328401386690852394c65383f502ae05cc649811d023617ec12b80c5022208d44cf40438be21aac0d3842f192649243a88ca68083000c740403d8a8a001e7a880071fea486c8d58041007a3f62020c06b000d00f604d8046800f40447a884b91d923fd43b980750df61c1437f81f5245640e438387110e3e1abc32c8d6724ee3ee4282818f01de151c2f8800700820eac01e81d6808348ac0fa91b5200602140228ffd06ba0cdc25f80410b760a146c6801b0cc5010604281f5016601040009123082e403402181ba808b48ac0fa8041211e13742dd80530002448c02281b50087056416540078086001c26e8ffc807b00f487680410b7600041b18942807b052c075819b01d21a7c05891bf007a070c06f8fc7200a02b468840b39ea23b2429e901109723fd43b986ff0cb23c147dc404982360392020c0b31fea017c06090111ea201047cc807503ea49dc8d582c3018e032c14282870b760da401e815b009102ce0648ec88137351c0f64075a4363d42017c02f05520aec5f6406fa092034a031c00306b1016e4bc8973084625c2026c2a30b3d00fe0bb8255009e099c12e8f328067025c06940118042004411f402d8b321132014c473038a11d2009c001237d000e0018013097a46bc01480c90cda1ae411440298052000c00983188053000c00984d10dd1000e113854d0a96076c0098029000643fc15a8005044a197c00a8275097a13ac033803306e60e441ab81b90cda059c1c38039013e00b424981b50b1e05141298127029204341da80fb045603f40b4813108d6272c037872316fa06f2019c2270cda059c00a854b0712002c026804b0726067424281b505ba05240a24003805200140338357044e19b40b38015002612f490280390016000c8388195009a05ac8dc83c506fe01d2014c0130047001409e40138026001420f4017886e03e2009c0170026360200bc57d0026005c85d8229004600a42c280050192080406081c71f0e3f3425d8f388053005c14d4023802608a425e8023065a13e4268809724760a0a011c015002e) (q (ReplayFast.packedGroup 6 0x18640bf805280b700a408c80e301c2016c19d923506b20d6c07484df00be0864060405b80520054071815f00ea038402d8425013e047202dc01500b6113c01480e70b2e16c40bd80e12036151409a87470ef60caa09ad0dd01d5016e01485b102f604d400a80e302be016c03a815308a2406a0a9c0ef0baa038408e81a1027e155a09ac029002a038c0af807501de175402d80e70b2e16c40bd80e10c7e15142a0832b037e1dfc0b68749046d00a601480e3023204d4031c33b00c505461c483df0842181c693413580520eb45e680c100520eb44568b02805300a409a80ea8053056c0ab925b075618fc24580eb035244142218029065e05440a9818b152e1cbc5e94153885627041b38a0082a305440a992011795056e0ab83ab177e03ac3a889f482af496c1d5815717922ec4075844b152a1cbc0d38bc082af0f645d1848b174e03ac92d8055220a1cbc5484153974e2f044fc83d907ee2f2a09ac00707562e8c5d883d90c1e2e8c00380a324b62ef488280cd07320eac5d883d9176636a4378877b0b2e402c2a285b6800f44141d5925b02a649242108159001a2ef45d880cd000e0f646d48bb30dea041c34a813504e210bc5da415382b22e8a0a8c2b1057a27e20a7c3ab18ad0146005805100c5049601d801e818327ec06f83ad00d9015651d81510182005c61f852f0de21adc59c819d0756323402a8cab06ea074424f80b080ab06740a9812505822ebc0a78ca50ca6030400b8c3f0a5e1bd434a90f924922b3c153842100aa05c48ac41258182005c61f852f0756323459c86ed0d861bc436d8bf7020a04942048b7882a71afc0ce820082a3104c59c414f81820eb400b414d9d26151474a4001800205920a5c0010305052600081b481f7000407d4033800200ca00bc001002d007e000801e828700040ba413b80021ba2098c0010bc1049e0008316824700040b9411f8002059a08ec00102b504660008156820300040a740f3800203ca07cc0010d7903de000813081db000431d40e38002049a06cc00105b102f6000811c8173000407640b780021b72058c00101f102be00080f68143000454d408580022e12041c00116e1020600080bc80fb000405c407180022af2036c00113f9019e0008bce80bb0004637404b80022f6a022c00118d1010e0008c64808300045f1403f8002289a01cc00118bd00ae0008bb880430004638401b80022f5a00cc4750d4a11ca008c011013a496c00c800102a500662c38001002200e42be822e802b00040a54011802a113c92d8011000600040c940158afa162c1658001002204ec92d80030b16005400c802101060214046869f0286428c263803f14b607fc09140158afa004492d91450b16000c09d8015003617c425480310402013c2d4802b04ce3cb479d91f11e8900ae0b4814d0311006e1e68d5f020202c406c81e505221e640f540158b1645142d9857d00820a0407189ff002a130c00d803f01b2047c0b5401b8002048a00ac00100360522008c011001601c402580148023004422981151cc9004600080f90b6601c4008823f030a02840c09146802b000422785b30309002614b8eaa800f15f41cc400180021afc001800124fe002a000c067000a0724033800903460a142818363008a4384000865524f21c3c5c784a50a9e02dc21082cd0a5201b401b80071cb201f2000c0670012068c1428363050e00540008225210e027c04c80d30056058c1d1823d02a20b7c04040158a06019c00481a3050a0d8c87080450a7a0b3401b8007044a421c02e8ff9015e3d32004c0670596068c281852506c601141f8822500122e3c2528421059a48ac0364009808a0d8c03381a30a06149416583f104a6010c0d2922b07c223d41668c950a6e057408c81610132022c3518015001106967bb86c11f2d068e1648066816f12cc1a640a7806e07f4003409b834e026a052c1fd1f3d01e600680a5188601e458d81c7014e02dc62588ad20e2312205bd185038d029e0e280cd00f2069462080a7014a310c08381a3038e0eac624822516ea0c0c05b868908f204bc1018c44816f30cc0528c43020e01e458d8065034641540cd8c4b016e03aa0d2cc33034a070c0e38079014a310c58d8c33034a31244568c4b230a0334924810700ca0f9c1b281c50afa10bc6268c4522121cdc346819b0b0a03aa052cc33014a071c82983d9188201e41d58c4907962e3a052c00d163617d403c8beb020a071c0d381a3188a02945ba8079081231041d582251891029618080a5220a0334097849d095e1b1436d8124838f30cc03c8c47080e06940b341c58e8214220e1c53901f103ae0e280eb03860eac5ce41c583862e740e380a301d60eb45cd8b9717260f645cc81c513dd071e0e18b9d01d60eb45cd81591729070e0e386550385071e5cd8b9301d60ea41d68b97034a2e720e2c8ad15f9070e87f8b94837b024c55d83a9075a2acc55b81a5157906ee09e803683170af40c541b9800a08020a2c0010289061e17b831a8293061c0a44147828e17aa0cdc19b1811058e296809f01a500b6180802c81f7257c07d83ad02c506de31f8548836b077c07c41838306031207ec5a101f906ce081878e835f15842f6847e835b0c0c0528466834b0694296801d0016019a0d2c0030d61067651d8b3900ca03020b2c21f01f100c601881650435) (ReplayFast.packedGroup 6 0x840f780a4804300a4299401f804207f40f840198052001c132804f04ce16a2005c00d24ee00a40054015802a099c12f4015832a0392006c027001a4614013800d02b200545a38009001a02c401380cd01ee40ec1b29249033e10bc59f400d801a02fc006812501ad00360068027088e009c887800d80322cac00c80f7001201a4013800d07b22cf4058925f0315006600c812514f5006600f8015003200ec02a4019804e110c004801f024a0eac596848b00322cc2013c01f017a009c01d8b32804f007c1d6801f007602fa00ac58b001a15f403482cb002a0fe40134015801a001c00482af0afa0b2c92d801515060bcc1f740158afa09a2006c01f002a00bc92d800d0896149c00f801509160eac4ed402f875a278200cc19f06ca0062016c2a3009a26742974027804e001a010cee71dde07bc73f401d89c204da007c18f025a05bc007400b8ab6078a004c02f0042002401f801d004200bc1fa83ad0071002600580090082016c0a54021803a00bc00580090296048c02d808907ea005200ec00b0afa00bc05c8009005a2734019846508e21d0c3998123037a00841d68077003a011a010c009024600b40de802f01722734019846508e21d0c3998021008600768848365003900fe1d6803e808300240914033801200bc091815f023d00be004814b0012048c0178009010e01040198007144a18ac0328051058601146368079246a3174083819b0d161a4c094815f18c501162be800a80671614005402f80122aec016c09f00f100ae085810f031d007681d80b080170024091801d008a017408f802d00e2002c004804502be010c212802b00220082005c01d00120174022811f010206ac091800b0082001c017803f07f2019402882c9246a057c2c5803901da01ca017c01d01b100b6004801d008a027c08f401d803a0eb403f802d023e0024091815f013e011c04984250056004403b402d805a010400e83ad00fe138408f80090246002c0038015013e162c0a085070b22165c2cc8089012a044c822402d803a0eb4099401d8012021c63580410246002c51288ad00c63172005c14b0013002c0048041018a019450e400b801200bc011800b024e496c03c844b0162007476d8033220201542558ab2803b110c03c400b8d7e0026004808100f201040ac803f01b20194028806b03720d8a004c079001200bc87f8db90c36060400e9299001604ec1b14009805a01e402080090192313c0ac8a21115a315a004c02d0756022400480790896012c31c804102b2063400a807f02660d6c2708792801300b41d58089009618e403c832f17de015c26f812100b243fc0ac80150c3201fc004849480af1a9c1b1402d805a00bc0a7807e805f056403c402d805a069c02383ab18a100b603c844b009600b455b805700c22fb42cc85b1008200bc270804b0c721cdc3bd85b880af01e46c2905306860f0404e808d098500b628f804b0baa01042708079089618e41d580f5012603c42138057036e144428780670e721bac39a8717005a02546c2832f00be164c2ca869d091a1c0c35d91f706ca0e5468580ab0412110c1928fbc80bf147c22a817900be0e52033c0790896024c0258061a212017e1b291f680af17543b8876b0dd603fc8f680750129012e020807924b6012c0ac8c728097496c02583d9004201dc1d58c58809728ac03b88ad18c1010658d81251631006e2c28006802b0034047801b00ae005404880410b161cbc06340418082012c0ac80a880970054048808f000e0bcc00d805700960734063404b8afa01060478041002a024400d8057025e025c0258061000d012e025858b018d012e04b808f002a006c02b8091030e36a2020c01b00ae00540488425084e02a492d80c68057175417c81b32169006e00d802b0095006e00d80f28057017c0638015012200ac0478da9015e02d42908041012e0704006405f801a496c8af80f28057003401580c7015e496c0549101074e032a015c00d002a02440478da9005602a42189249012e02bc88080cb0a3e0104025ce6b019d010637680af0c7212d42cb809a805711a4006910101e5006e0af800c802b027c006400781d6001c00a801b0055005600a925b0082012c05082f70c7a490c02f401b802a012c050925b008201b402f81a90de21ca403e801b0862492405190ff1b72069c30b817d00ce470420d407d8dea1a5417b8427025e0552036c00700d901d61d8905280bf001c03e404ba20a00560038075010a0c04025805f0c8216c4071801500fa06ac03680fb07f204140af809f003602843f8879b0e8e030c3cf40758096017c32085b101c6046400a807d0356057c04f9235003602840338131025e1fc43a3874d0e5201b403e810707ca06b419791610105017e07580a30afa010400a807505ee017a03ac0e3002a012c85c86f502be027c05081030035017e04f80a08097001c025405180a20802029c2010053014435f4007800e005404f800700a60eb400a80e302be2f5401480a30afa2f7c0758647023a067c097836502a1001e02980290146001c07540538052028c02980290146005407180e10afa057c077807501d6027c08e813f0399016e92c81970221014e0ac80b2805300a402980e70b62037c08b810880a700a4059802900b6496c07785b1034e110c0758117089601d42398475015a))) (q (q (ReplayFast.packedGroup 4 0x9c00c80090afa0b04007802903a240bc01b809901161c7407e8005003e0d7c00b805505d62f9c50880d5005a307a01bc029022a49943cc86d3003d009e00a800d003200a400a8037000e001400680010b16022c04c81d1052e00240588033059208740a481390332009c37886b7005f0d8c0174037800a00a400a8007001a007c000858b06c61b4a00cc005003100ce7af80b0805f31fc09e8375002d00560068001002a094c0a2402181761b9a00ac00f005e00140fe85e880030004008c02900dd000600080030017002c0078029000e00dc01980388003027c00a8253001a00442be82c1016246ac02a80050012007c01082f70002087481783a30201004600a825323560034011801f013e003c05882c90042077414e80110599005604f8007001a00ec2be8003003e0bb406d80148077003404f800f0046007c003841521b215a2019d21b03ea00ec0fc8032807700a40fd81fd0401005600780150bd20bfc01740398072096c1f44039801e3f141308fc0806f00a401b8261040100ce12d8fc2805f003c014803704ce096c73a402782860c4a009c049006d003e0018027001e004c006401f8052029a009c00700520b0c142922b04ce007c06e8012803f00a400f402784de003a00cd1ab0041003e058800b0032037400791be8043) (ReplayFast.packedGroup 3 0x9cc000800704de12c400280b10016027c007857d0b06004c0bb814d016d004e14e810d03c2118a007c09f04de003c2c5800102ee03e4749400f813a023408d82c9053a00cc0a3400b800e1614000800704de02c410784b1000a0b2413b800b1d2a3a147388e8301a20b3c28282070d9608ea005c26f0b160b24058800b0132022c015800f0026127c89c85590042034a009c00902860a5c09586f10d6e0744017400f800202c410780310362003c7458ea303aa127c03d80350a31003e16480b1043a00cc0a48138801705dc17090a50b1a06ba002c0011e8e3d340728f350026438a000c00300160054003800d0002)) (q (ReplayFast.packedGroup 2 0x2c17a8054800b0034008800300360ffc000c01700460034029801d0001000e0018004801f094c012400180023d0a005c0011e71001e00482ad0019001603580050d62001c005857d00aa002417a809f0375001e000800b0afa001a005c1910009001e3588017000a094c153803d1ea50016006806b000e) (ReplayFast.packedGroup 0 0x600440028007001e0002003c0050006004400480070afa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24162 : (runProg 6 (evenMask 217) (s24162,get4 s24162 0) p24162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h36 h38 h40 h70 h76 h84 h86 h88 h94 h96 h98 h104 h106 h108 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u82 := (R u88 (R u86 (R u70 Z1114 70) 86) 88)
  have u118 := (R u88 (R u86 (R u70 Z1118 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24162 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4114 u76 76),(R Z7708 u94 94),(R u1 Z4 1)⟩,⟨(R Z995 u24 24),(R Z4978 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2301,Z5641,Z2301,Z2301⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6486 u118 118),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4478 u38 38),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1364,(R Z5067 u84 84),Z1364,Z1364⟩,⟨(R u49 Z2511 49),(R (R Z5760 u36 36) u38 38),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3415,(R Z6748 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R Z506 u76 76),Z4688,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5226 u38 38) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2700,Z5871,Z2700,Z2700⟩,⟨Z3637,Z7109,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z744 79),(R Z4839 u36 36),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1920,(R Z5510 u96 96),Z1920,Z1920⟩,⟨(R u122 (R u106 Z3005 106) 122),(R Z6202 u82 82),(R u122 (R u106 Z3005 106) 122),(R u122 (R u106 Z3005 106) 122)⟩,⟨Z3864,(R Z7327 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4166,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1181 u85 85),(R (R Z5004 u76 76) u96 96),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2348,(R Z5671 u36 36),Z2348,Z2348⟩,⟨(R u127 Z3253 127),(R Z6538 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u70 Z295 70),(R Z4532 u96 96),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1399,(R Z5118 u38 38),Z1399,Z1399⟩,⟨(R u113 Z2534 113),(R Z5783 u36 36),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,Z6775,Z3465,Z3465⟩⟩,⟨⟨Z586,(R Z4736 u76 76),Z586,Z586⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5263 u84 84) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2815 63),Z5984,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3703,(R (R Z7178 u82 82) u98 98),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z762 15),(R Z4866 u36 36),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2027 u104 104),(R Z5541 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3050 127),Z6244,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3895,(R (R Z7360 u98 98) u118 118),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4246 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1260,(R (R Z5024 u38 38) u76 76),Z1260,Z1260⟩,⟨Z2384,(R (R Z5717 u38 38) u96 96),Z2384,Z2384⟩,⟨(R u63 Z3270 63),Z6580,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z353,(R Z4570 u36 36),Z353,Z353⟩,⟨Z1424,(R Z5147 u96 96),Z1424,Z1424⟩,⟨(R u49 Z2595 49),(R Z5806 u38 38),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3525,(R (R Z6829 u94 94) u98 98),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z657 79),(R Z4757 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1799,(R (R Z5281 u38 38) u84 84),Z1799,Z1799⟩,⟨(R u40 Z2862 40),(R Z6102 u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3756,(R Z7234 u82 82),Z3756,Z3756⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4907 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2113 106),Z5561,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3097 u58 58),(R (R Z6312 u85 85) u98 98),(R Z3097 u58 58),(R Z3097 u58 58)⟩,⟨(R Z4014 u38 38),(R Z7568 u98 98),(R Z4014 u38 38),(R Z4014 u38 38)⟩⟩⟩,⟨⟨⟨Z147,Z4406,Z147,Z147⟩,⟨Z1299,(R Z5047 u76 76),Z1299,Z1299⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5742 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3324,(R (R Z6682 u108 108) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z446 65),(R Z4614 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5167,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2665,Z5829,Z2665,Z2665⟩,⟨Z3579,(R Z7041 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u70 Z712 70),(R Z4782 u84 84),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5304 u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6164 u118 118),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,⟨Z3810,(R (R Z7278 u82 82) u108 108),Z3810,Z3810⟩⟩,⟨⟨Z962,(R (R Z4933 u76 76) u84 84),Z962,Z962⟩,⟨Z2204,Z5584,Z2204,Z2204⟩,⟨(R u127 Z3152 127),(R Z6432 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R (R Z4080 u76 76) u96 96),(R Z7649 u98 98),(R (R Z4080 u76 76) u96 96),(R (R Z4080 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4122 u84 84),(R (R Z7724 u94 94) u108 108),(R u1 Z9 1)⟩,⟨(R Z1046 u22 22),(R Z4987 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2318,Z5650,Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R Z6500 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),Z4500,(R u86 (R u70 Z276 70) 86),(R u86 (R u70 Z276 70) 86)⟩,⟨Z1376,(R Z5072 u84 84),Z1376,Z1376⟩,⟨(R u49 Z2518 49),(R Z5765 u36 36),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3432,(R (R Z6753 u82 82) u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z531 15),Z4696,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5238 u38 38) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2738 113),Z5907,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3644,(R Z7116 u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z748 79),(R Z4851 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z5521 u96 96),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u122 Z3009 122),(R (R Z6214 u82 82) u108 108),(R u122 Z3009 122),(R u122 Z3009 122)⟩,⟨Z3874,(R Z7333 u98 98),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4174,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5010 u76 76) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2364,Z5693,Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R Z6548 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4539 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1403,(R Z5129 u38 38),Z1403,Z1403⟩,⟨(R u113 Z2538 113),(R Z5787 u36 36),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,(R (R Z6782 u85 85) u94 94),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4740 u76 76) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5267 u84 84) u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2834 127),(R Z5992 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,(R Z7185 u82 82),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z766 15),(R Z4871 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z2039 40),(R Z5547 u36 36),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3061 127),(R Z6252 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z3931 u96 96),(R Z7389 u108 108),(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩,⟨⟨⟨Z113,(R Z4328 u96 96),Z113,Z113⟩,⟨Z1282,(R (R Z5028 u38 38) u76 76),Z1282,Z1282⟩,⟨Z2388,(R (R Z5722 u38 38) u96 96),Z2388,Z2388⟩,⟨(R u63 Z3274 63),Z6592,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4582 u36 36),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5152 u36 36),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2610 49),(R Z5810 u38 38),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R Z6836 u94 94),Z3553,Z3553⟩⟩,⟨⟨Z669,Z4764,Z669,Z669⟩,⟨Z1810,(R Z5286 u84 84),Z1810,Z1810⟩,⟨(R Z2881 u24 24),Z6118,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3762,(R (R Z7239 u82 82) u94 94),Z3762,Z3762⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z4912 u38 38) u76 76),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2135,Z5565,Z2135,Z2135⟩,⟨(R u122 Z3112 122),(R Z6336 u85 85),(R u122 Z3112 122),(R u122 Z3112 122)⟩,⟨Z4038,(R (R Z7586 u94 94) u118 118),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4426 u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1310 u58 58),(R Z5051 u76 76),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2454,(R Z5747 u96 96),Z2454,Z2454⟩,⟨Z3328,(R Z6696 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z459,Z4628,Z459,Z459⟩,⟨Z1503,Z5179,Z1503,Z1503⟩,⟨Z2678,Z5833,Z2678,Z2678⟩,⟨Z3596,Z7056,Z3596,Z3596⟩⟩,⟨⟨(R u15 Z727 15),(R Z4816 u36 36),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1894 u38 38),(R Z5309 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2955 113),(R (R Z6176 u82 82) u85 85),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3817,(R (R Z7290 u82 82) u118 118),Z3817,Z3817⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4957 u38 38) u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2236 u108 108),(R Z5589 u38 38),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),(R Z6450 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨(R (R Z4086 u38 38) u76 76),(R Z7678 u108 108),(R (R Z4086 u38 38) u76 76),(R (R Z4086 u38 38) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4142,(R (R Z7730 u94 94) u118 118),(R u65 Z20 65)⟩,⟨Z1141,(R (R Z4992 u36 36) u76 76),Z1141,Z1141⟩,⟨Z2329,(R Z5657 u96 96),Z2329,Z2329⟩,⟨(R u63 Z3241 63),(R Z6520 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),Z4510,(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨Z1390,(R Z5105 u36 36),Z1390,Z1390⟩,⟨(R u113 Z2526 113),(R Z5775 u36 36),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R Z6760 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z556 79),Z4710,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),(R (R Z5248 u36 36) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2764,Z5958,Z2764,Z2764⟩,⟨Z3661,(R Z7122 u94 94),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z753 79),(R Z4856 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1983 40),Z5531,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z3018,(R Z6222 u82 82),Z3018,Z3018⟩,⟨Z3879,(R Z7341 u118 118),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4186,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1242,(R (R Z5015 u36 36) u76 76),Z1242,Z1242⟩,⟨Z2376,Z5707,Z2376,Z2376⟩,⟨(R u127 Z3261 127),(R Z6556 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4546 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1407,Z5137,Z1407,Z1407⟩,⟨(R u49 Z2542 49),(R Z5792 u38 38),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3498,(R Z6819 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z630 15),(R Z4746 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1783,(R (R Z5272 u36 36) u84 84),Z1783,Z1783⟩,⟨(R u127 Z2846 127),Z6008,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3729,(R (R Z7199 u82 82) u85 85),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z788 79),(R Z4875 u38 38),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2083,(R Z5551 u38 38),Z2083,Z2083⟩,⟨Z3071,Z6264,Z3071,Z3071⟩,⟨Z3978,(R (R Z7423 u85 85) u94 94),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4354,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1287,(R Z5033 u76 76),Z1287,Z1287⟩,⟨(R u106 Z2392 106),(R Z5727 u96 96),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3295 127),Z6618,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4597 u38 38),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1454,(R Z5157 u38 38),Z1454,Z1454⟩,⟨(R u113 Z2623 113),(R Z5815 u38 38),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3563,(R Z6851 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4773 u84 84) u96 96),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1814,(R Z5290 u84 84),Z1814,Z1814⟩,⟨Z2912,(R Z6126 u94 94),Z2912,Z2912⟩,⟨Z3767,(R (R Z7245 u82 82) u94 94),Z3767,Z3767⟩⟩,⟨⟨Z917,(R (R Z4923 u76 76) u84 84),Z917,Z917⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5575,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R u63 Z3125 63),(R Z6406 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨(R Z4062 u76 76),(R Z7635 u94 94),(R Z4062 u76 76),(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4450,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u122 Z1324 122),(R Z5055 u76 76),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2477,(R Z5751 u96 96),Z2477,Z2477⟩,⟨Z3355,(R Z6731 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R Z482 u42 42),Z4644,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1510,Z5187,Z1510,Z1510⟩,⟨Z2685,Z5854,Z2685,Z2685⟩,⟨Z3616,(R Z7070 u85 85),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z731 15),Z4821,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1901,Z5428,Z1901,Z1901⟩,⟨(R u122 (R u106 Z2994 106) 122),(R Z6188 u82 82),(R u122 (R u106 Z2994 106) 122),(R u122 (R u106 Z2994 106) 122)⟩,⟨Z3831,(R (R Z7297 u85 85) u98 98),Z3831,Z3831⟩⟩,⟨⟨Z974,(R (R Z4969 u36 36) u76 76),Z974,Z974⟩,⟨Z2241,(R (R Z5608 u36 36) u38 38),Z2241,Z2241⟩,⟨Z3177,Z6460,Z3177,Z3177⟩,⟨(R Z4100 u76 76),(R (R (R Z7692 u94 94) u98 98) u108 108),(R Z4100 u76 76),(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4150 u36 36),(R Z7787 u108 108),(R u65 Z24 65)⟩,⟨(R Z1153 u24 24),(R Z5000 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2343,(R Z5661 u96 96),Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R (R Z6527 u94 94) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),(R (R Z4520 u38 38) u96 96),(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨Z1395,Z5111,Z1395,Z1395⟩,⟨(R u113 Z2530 113),(R Z5779 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,Z6767,Z3460,Z3460⟩⟩,⟨⟨Z579,Z4720,Z579,Z579⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),Z5968,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3689,(R (R Z7173 u82 82) u85 85),Z3689,Z3689⟩⟩,⟨⟨Z758,(R Z4860 u36 36),Z758,Z758⟩,⟨Z2016,(R Z5536 u96 96),Z2016,Z2016⟩,⟨(R u63 Z3025 63),(R (R Z6227 u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3883,(R Z7350 u94 94),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4216 u36 36) u84 84),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1254,(R (R Z5019 u36 36) u76 76),Z1254,Z1254⟩,⟨(R u106 Z2380 106),(R (R Z5713 u36 36) u96 96),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3266 63),(R (R Z6562 u98 98) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4554 u36 36) u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1411,(R Z5143 u96 96),Z1411,Z1411⟩,⟨(R u49 Z2548 49),(R Z5802 u38 38),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,(R Z6824 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z646 79),(R Z4750 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1789 u36 36),(R (R Z5276 u36 36) u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2852 127),Z6018,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3738,(R (R Z7227 u82 82) u94 94),Z3738,Z3738⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4897,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2107 u42 42),(R Z5556 u38 38),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3093 u58 58),Z6284,(R Z3093 u58 58),(R Z3093 u58 58)⟩,⟨(R Z4006 u96 96),(R (R Z7441 u85 85) u94 94),(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4378 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1291,(R Z5043 u76 76),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5731 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3318,Z6664,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z434 65),(R Z4605 u38 38),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1469,(R Z5162 u38 38),Z1469,Z1469⟩,⟨(R u113 Z2634 113),Z5825,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3574,(R Z6875 u108 108),Z3574,Z3574⟩⟩,⟨⟨(R Z697 u6 6),(R Z4778 u84 84),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5300 u84 84),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2930 49),(R Z6132 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3792,(R (R (R Z7255 u82 82) u98 98) u118 118),Z3792,Z3792⟩⟩,⟨⟨Z939,(R (R (R Z4928 u38 38) u76 76) u84 84),Z939,Z939⟩,⟨Z2193,Z5579,Z2193,Z2193⟩,⟨(R u63 Z3136 63),Z6416,(R u63 Z3136 63),(R u63 Z3136 63)⟩,⟨(R Z4072 u76 76),(R Z7640 u94 94),(R Z4072 u76 76),(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨Z194,(R Z4470 u96 96),Z194,Z194⟩,⟨Z1343,(R (R Z5062 u84 84) u96 96),Z1343,Z1343⟩,⟨(R Z2504 u104 104),(R (R Z5756 u36 36) u38 38),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3393,(R Z6737 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u106 Z492 106),Z4678,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1519,Z5192,Z1519,Z1519⟩,⟨(R Z2696 u84 84),Z5861,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3620,(R Z7097 u98 98),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z738 15),Z4825,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1911,(R Z5472 u36 36),Z1911,Z1911⟩,⟨(R u122 (R u106 Z3001 106) 122),(R (R Z6196 u82 82) u98 98),(R u122 (R u106 Z3001 106) 122),(R u122 (R u106 Z3001 106) 122)⟩,⟨Z3859,(R (R Z7305 u85 85) u118 118),Z3859,Z3859⟩⟩,⟨⟨Z984,(R Z4974 u76 76),Z984,Z984⟩,⟨Z2261,(R Z5621 u38 38),Z2261,Z2261⟩,⟨(R Z3200 u58 58),(R Z6476 u108 108),(R Z3200 u58 58),(R Z3200 u58 58)⟩,⟨(R Z4107 u76 76),(R (R Z7700 u94 94) u108 108),(R Z4107 u76 76),(R Z4107 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4116 u76 76),(R Z7709 u94 94),(R u1 Z5 1)⟩,⟨Z1037,(R (R Z4980 u76 76) u96 96),Z1037,Z1037⟩,⟨Z2313,Z5643,Z2313,Z2313⟩,⟨(R u63 Z3232 63),(R Z6488 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4482,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1366,(R Z5069 u84 84),Z1366,Z1366⟩,⟨(R u49 Z2514 49),(R Z5762 u36 36),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,(R (R Z6749 u82 82) u85 85),Z3417,Z3417⟩⟩,⟨⟨Z512,Z4690,Z512,Z512⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5231 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),Z5872,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,Z7110,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z745 79),Z4848,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1922,Z5517,Z1922,Z1922⟩,⟨(R u122 Z3006 122),(R Z6204 u82 82),(R u122 Z3006 122),(R u122 Z3006 122)⟩,⟨Z3866,Z7328,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4168,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5006 u76 76) u96 96),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2351,(R Z5676 u38 38),Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R Z6540 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z300,(R Z4534 u96 96),Z300,Z300⟩,⟨Z1400,Z5123,Z1400,Z1400⟩,⟨(R u113 Z2535 113),(R Z5784 u36 36),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,Z6776,Z3467,Z3467⟩⟩,⟨⟨Z588,(R Z4737 u76 76),Z588,Z588⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5264 u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2821 63),(R Z5986 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3706,(R Z7180 u82 82),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z763 15),(R Z4867 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2028 u104 104),(R (R Z5542 u36 36) u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3051 127),Z6246,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3903,Z7371,Z3903,Z3903⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4250 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1262,(R (R Z5025 u38 38) u76 76),Z1262,Z1262⟩,⟨(R u106 Z2385 106),(R (R Z5719 u38 38) u96 96),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3271 63),(R Z6584 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4572 u36 36),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5148 u36 36) u38 38),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2597 49),(R Z5807 u38 38),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3536,(R Z6831 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z658 79),(R Z4758 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1800,(R (R Z5282 u38 38) u84 84),Z1800,Z1800⟩,⟨(R u40 Z2865 40),(R Z6104 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3758,(R Z7235 u82 82),Z3758,Z3758⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4909 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2115 106),Z5562,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u122 Z3099 122),(R Z6316 u85 85),(R u122 Z3099 122),(R u122 Z3099 122)⟩,⟨Z4018,Z7575,Z4018,Z4018⟩⟩⟩,⟨⟨⟨Z153,Z4414,Z153,Z153⟩,⟨Z1300,(R Z5048 u76 76),Z1300,Z1300⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5743 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3325,(R (R Z6684 u108 108) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z449 65),(R Z4616 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1496 u94 94),Z5168,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2668 u36 36),Z5830,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3589,(R (R Z7042 u82 82) u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u70 Z715 70),(R Z4783 u84 84),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5305 u84 84),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6170 u82 82),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,⟨Z3811,(R (R Z7283 u82 82) u108 108),Z3811,Z3811⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4934 u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2212,Z5585,Z2212,Z2212⟩,⟨(R u127 Z3153 127),Z6438,(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R (R Z4081 u36 36) u76 76),(R (R Z7650 u98 98) u118 118),(R (R Z4081 u36 36) u76 76),(R (R Z4081 u36 36) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4130,(R (R (R Z7725 u94 94) u108 108) u118 118),(R u1 Z12 1)⟩,⟨(R Z1048 u22 22),(R Z4988 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2319,(R (R Z5653 u36 36) u96 96),Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R Z6512 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),Z4502,(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨Z1377,(R Z5093 u38 38),Z1377,Z1377⟩,⟨(R u49 Z2522 49),(R Z5766 u36 36),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3433,(R (R Z6754 u82 82) u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z550 79),Z4704,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1627 u24 24),(R Z5244 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2743 113),Z5930,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3645,(R (R Z7118 u94 94) u98 98),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z750 79),(R Z4853 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1977,(R Z5522 u36 36),Z1977,Z1977⟩,⟨(R u122 (R u106 Z3010 106) 122),(R (R Z6216 u82 82) u108 108),(R u122 (R u106 Z3010 106) 122),(R u122 (R u106 Z3010 106) 122)⟩,⟨Z3875,(R Z7338 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4176,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1235,(R (R Z5011 u76 76) u96 96),Z1235,Z1235⟩,⟨(R (R Z2370 u38 38) u42 42),Z5700,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3258 127),(R (R Z6550 u98 98) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4540 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1404,Z5134,Z1404,Z1404⟩,⟨(R u113 Z2539 113),(R Z5788 u36 36),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3493,(R Z6790 u85 85),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4742 u38 38) u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5268 u36 36) u38 38) u84 84),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2837 127),Z5994,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3722,(R (R Z7186 u82 82) u118 118),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z767 15),(R Z4872 u38 38),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z2040 40),(R Z5548 u36 36),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3062 127),(R Z6254 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R Z3934 u36 36),Z7392,(R Z3934 u36 36),(R Z3934 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4334 u38 38),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1283,(R Z5030 u76 76),Z1283,Z1283⟩,⟨Z2389,(R (R Z5723 u38 38) u96 96),Z2389,Z2389⟩,⟨(R u127 Z3291 127),Z6608,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4584 u36 36),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5153 u36 36),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2619,(R Z5811 u38 38),Z2619,Z2619⟩,⟨Z3557,(R (R Z6837 u94 94) u118 118),Z3557,Z3557⟩⟩,⟨⟨Z671,Z4765,Z671,Z671⟩,⟨Z1811,(R Z5287 u84 84),Z1811,Z1811⟩,⟨(R u88 Z2892 88),Z6120,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3763,(R (R Z7240 u82 82) u94 94),Z3763,Z3763⟩⟩,⟨⟨(R Z887 u22 22),(R Z4916 u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u122 (R u106 Z2168 106) 122),Z5572,(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,⟨Z3115,(R Z6338 u85 85),Z3115,Z3115⟩,⟨Z4046,(R Z7624 u108 108),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4428 u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1311 u58 58),(R Z5052 u76 76),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u40 Z2465 40),(R Z5748 u96 96),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3345,(R Z6702 u118 118),Z3345,Z3345⟩⟩,⟨⟨Z471,Z4634,Z471,Z471⟩,⟨Z1504,Z5182,Z1504,Z1504⟩,⟨Z2679,Z5834,Z2679,Z2679⟩,⟨Z3613,(R Z7057 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z728 15),(R Z4817 u38 38),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1896 u38 38),(R Z5310 u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2956 113),(R Z6182 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3823,(R Z7294 u85 85),Z3823,Z3823⟩⟩,⟨⟨Z969,(R Z4966 u76 76),Z969,Z969⟩,⟨(R Z2237 u108 108),(R (R Z5599 u38 38) u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),(R Z6452 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩,⟨(R (R Z4088 u38 38) u76 76),(R Z7679 u108 108),(R (R Z4088 u38 38) u76 76),(R (R Z4088 u38 38) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4146 u96 96),(R (R Z7759 u98 98) u108 108),(R u65 Z21 65)⟩,⟨Z1142,(R (R Z4993 u38 38) u76 76),Z1142,Z1142⟩,⟨Z2338,(R Z5658 u96 96),Z2338,Z2338⟩,⟨(R u63 Z3242 63),(R Z6522 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),(R (R Z4514 u36 36) u96 96),(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨Z1392,(R Z5106 u38 38),Z1392,Z1392⟩,⟨(R u113 Z2527 113),(R Z5776 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,(R Z6761 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z557 79),Z4714,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),(R (R Z5249 u38 38) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2775 u22 22),Z5960,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3665,(R (R Z7123 u94 94) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z754 79),(R Z4857 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1984 40),(R (R Z5532 u36 36) u96 96),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z3019 63),(R Z6223 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3880,(R (R Z7343 u94 94) u98 98),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4188,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1247,(R (R Z5016 u36 36) u76 76),Z1247,Z1247⟩,⟨Z2377,(R (R (R Z5708 u36 36) u38 38) u96 96),Z2377,Z2377⟩,⟨(R u127 Z3262 127),(R Z6558 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4548 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1408,(R (R Z5138 u36 36) u96 96),Z1408,Z1408⟩,⟨(R u49 Z2544 49),(R Z5793 u38 38),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,Z6820,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z632 15),(R Z4747 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1786 u36 36),(R (R Z5273 u36 36) u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2847 127),(R Z6010 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3733,(R Z7215 u82 82),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z793 79),Z4882,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2095,(R Z5553 u38 38),Z2095,Z2095⟩,⟨Z3088,Z6272,Z3088,Z3088⟩,⟨Z3990,(R Z7426 u85 85),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4364,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1288,(R Z5034 u76 76),Z1288,Z1288⟩,⟨(R u106 Z2393 106),(R Z5728 u96 96),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3296 127),Z6620,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4598 u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1464,(R Z5159 u38 38),Z1464,Z1464⟩,⟨(R u113 Z2624 113),(R Z5816 u38 38),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3564,(R Z6858 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z694,(R (R Z4774 u36 36) u84 84),Z694,Z694⟩,⟨Z1815,(R Z5291 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2926 49),(R Z6127 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3769,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3769,Z3769⟩⟩,⟨⟨Z922,(R (R Z4924 u76 76) u84 84),Z922,Z922⟩,⟨Z2189,Z5576,Z2189,Z2189⟩,⟨(R u63 Z3126 63),(R Z6408 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨(R Z4064 u76 76),(R Z7637 u94 94),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4454,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u122 Z1330 122),(R Z5056 u76 76),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5752 u96 96),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3357,Z6732,Z3357,Z3357⟩⟩,⟨⟨(R Z483 u42 42),Z4646,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1512,Z5188,Z1512,Z1512⟩,⟨Z2687,Z5855,Z2687,Z2687⟩,⟨Z3617,(R (R Z7071 u85 85) u94 94),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z732 15),Z4822,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1905,(R Z5443 u96 96),Z1905,Z1905⟩,⟨(R u122 Z2995 122),(R (R Z6190 u82 82) u94 94),(R u122 Z2995 122),(R u122 Z2995 122)⟩,⟨Z3841,(R Z7299 u85 85),Z3841,Z3841⟩⟩,⟨⟨Z978,(R (R Z4970 u38 38) u76 76),Z978,Z978⟩,⟨Z2248,(R Z5611 u36 36),Z2248,Z2248⟩,⟨Z3197,Z6464,Z3197,Z3197⟩,⟨(R Z4104 u76 76),(R (R Z7693 u94 94) u98 98),(R Z4104 u76 76),(R Z4104 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4152 u36 36),(R (R Z7844 u108 108) u118 118),(R u65 Z25 65)⟩,⟨(R Z1154 u24 24),(R Z5001 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2344,(R Z5662 u96 96),Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R Z6534 u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u70 Z291 70),(R Z4522 u96 96),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1396,Z5112,Z1396,Z1396⟩,⟨(R u113 Z2531 113),(R Z5780 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,(R Z6768 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z580,Z4726,Z580,Z580⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2779 u22 22) u38 38),Z5978,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3690,(R Z7175 u82 82),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z759 15),(R Z4863 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2019,(R Z5538 u96 96),Z2019,Z2019⟩,⟨(R u63 Z3031 63),(R (R Z6228 u82 82) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3884,(R (R Z7351 u94 94) u118 118),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4218 u38 38) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1256,(R (R Z5020 u36 36) u76 76),Z1256,Z1256⟩,⟨(R u106 Z2381 106),(R (R Z5714 u36 36) u96 96),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3267 63),(R (R Z6563 u98 98) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4560 u36 36),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1412,(R Z5144 u96 96),Z1412,Z1412⟩,⟨(R u49 Z2551 49),(R Z5803 u38 38),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3521,Z6825,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z647 79),(R Z4751 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1796,(R (R Z5277 u38 38) u84 84),Z1796,Z1796⟩,⟨Z2855,Z6020,Z2855,Z2855⟩,⟨Z3739,(R (R Z7228 u82 82) u98 98),Z3739,Z3739⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4900,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2108 u42 42),(R Z5557 u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3094 u58 58),(R Z6288 u118 118),(R Z3094 u58 58),(R Z3094 u58 58)⟩,⟨(R Z4007 u96 96),(R (R (R Z7442 u85 85) u94 94) u118 118),(R Z4007 u96 96),(R Z4007 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4384 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1293,(R Z5044 u76 76),Z1293,Z1293⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5738 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z6668 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z437 65),(R Z4606 u38 38),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,(R Z5163 u38 38),Z1470,Z1470⟩,⟨(R u113 Z2635 113),Z5826,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,Z6878,Z3575,Z3575⟩⟩,⟨⟨(R u70 Z702 70),(R Z4779 u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5301 u84 84),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2932 49),Z6136,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3794,(R (R Z7260 u82 82) u108 108),Z3794,Z3794⟩⟩,⟨⟨Z941,(R (R Z4929 u76 76) u84 84),Z941,Z941⟩,⟨Z2197,Z5581,Z2197,Z2197⟩,⟨(R u63 Z3137 63),Z6420,(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨(R Z4074 u76 76),(R (R Z7641 u94 94) u118 118),(R Z4074 u76 76),(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4472 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1355,(R (R Z5063 u36 36) u84 84),Z1355,Z1355⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z5757 u36 36) u38 38),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3395,(R Z6738 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R u106 Z503 106),Z4680,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1553,(R Z5222 u84 84),Z1553,Z1553⟩,⟨(R Z2697 u84 84),Z5864,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3632,Z7104,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z741 15),(R Z4827 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1912,(R Z5477 u38 38),Z1912,Z1912⟩,⟨(R u122 Z3002 122),(R Z6198 u82 82),(R u122 Z3002 122),(R u122 Z3002 122)⟩,⟨Z3860,(R Z7321 u94 94),Z3860,Z3860⟩⟩,⟨⟨Z985,(R Z4975 u76 76),Z985,Z985⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5623 u38 38),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3201,Z6480,Z3201,Z3201⟩,⟨(R Z4108 u76 76),(R Z7701 u94 94),(R Z4108 u76 76),(R Z4108 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4118 u76 76),(R Z7720 u94 94),(R u1 Z7 1)⟩,⟨Z1038,(R (R Z4982 u38 38) u76 76),Z1038,Z1038⟩,⟨Z2316,Z5648,Z2316,Z2316⟩,⟨(R u63 Z3233 63),(R (R Z6494 u94 94) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4494,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1369,(R Z5070 u84 84),Z1369,Z1369⟩,⟨(R u49 Z2515 49),(R Z5763 u36 36),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,(R Z6751 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z518 15),Z4692,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5232 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2707 49),(R Z5887 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,(R Z7113 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4849 u36 36) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1923,Z5518,Z1923,Z1923⟩,⟨(R u122 (R u106 Z3007 106) 122),(R Z6210 u82 82),(R u122 (R u106 Z3007 106) 122),(R u122 (R u106 Z3007 106) 122)⟩,⟨Z3868,(R Z7330 u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4170,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5008 u76 76) u96 96),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2352,(R Z5679 u38 38),Z2352,Z2352⟩,⟨(R u127 Z3255 127),(R Z6546 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4536 u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1401,(R Z5127 u96 96),Z1401,Z1401⟩,⟨(R u113 Z2536 113),(R Z5785 u36 36),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R Z6777 u118 118),Z3488,Z3488⟩⟩,⟨⟨Z590,(R Z4738 u76 76),Z590,Z590⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5265 u84 84) u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2824 63),(R Z5988 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3716,(R (R Z7183 u82 82) u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z764 15),(R Z4868 u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2029,(R Z5543 u36 36),Z2029,Z2029⟩,⟨(R u127 Z3056 127),Z6248,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R Z3907 u84 84),Z7373,(R Z3907 u84 84),(R Z3907 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4322,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1264,(R (R Z5026 u38 38) u76 76),Z1264,Z1264⟩,⟨(R u106 Z2386 106),(R (R Z5720 u38 38) u96 96),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3272 63),Z6588,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4574 u36 36),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5149 u36 36),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2598 49),(R Z5808 u38 38),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3540,(R (R Z6834 u94 94) u108 108),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z659 79),(R Z4759 u38 38),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1808,(R (R Z5283 u38 38) u84 84),Z1808,Z1808⟩,⟨(R u40 Z2871 40),Z6108,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3759,(R (R Z7236 u82 82) u118 118),Z3759,Z3759⟩⟩,⟨⟨Z878,(R (R Z4910 u76 76) u96 96),Z878,Z878⟩,⟨(R u106 Z2116 106),Z5563,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3106,(R (R Z6330 u85 85) u108 108),Z3106,Z3106⟩,⟨Z4028,(R (R Z7578 u94 94) u98 98),Z4028,Z4028⟩⟩⟩,⟨⟨⟨Z158,Z4416,Z158,Z158⟩,⟨Z1302,(R Z5049 u76 76),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5744 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3326,Z6692,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z452 65),(R Z4618 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1497 u85 85) u94 94),Z5169,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R Z2670 u36 36),Z5831,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3591,(R (R Z7043 u82 82) u98 98),Z3591,Z3591⟩⟩,⟨⟨(R Z720 u94 94),Z4813,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1871,(R Z5307 u84 84),Z1871,Z1871⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6172 u82 82),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,⟨Z3813,(R (R Z7284 u82 82) u108 108),Z3813,Z3813⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4935 u76 76) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2214,Z5586,Z2214,Z2214⟩,⟨(R u127 Z3154 127),Z6440,(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R (R Z4082 u36 36) u76 76),(R Z7655 u108 108),(R (R Z4082 u36 36) u76 76),(R (R Z4082 u36 36) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4134,(R Z7727 u94 94),(R u1 Z18 1)⟩,⟨Z1049,(R Z4989 u76 76),Z1049,Z1049⟩,⟨Z2321,(R (R Z5654 u38 38) u96 96),Z2321,Z2321⟩,⟨(R u63 Z3238 63),(R (R Z6514 u94 94) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u86 (R u70 Z283 70) 86),Z4506,(R u86 (R u70 Z283 70) 86),(R u86 (R u70 Z283 70) 86)⟩,⟨Z1388,Z5103,Z1388,Z1388⟩,⟨(R u49 Z2524 49),(R Z5767 u36 36),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R Z6756 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z551 79),Z4706,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1628 u24 24),(R Z5245 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2750 u85 85) u118 118),Z5938,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3647,(R Z7119 u94 94),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z751 79),(R Z4854 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1978 40),(R Z5523 u38 38),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u122 (R u106 Z3011 106) 122),(R Z6218 u82 82),(R u122 (R u106 Z3011 106) 122),(R u122 (R u106 Z3011 106) 122)⟩,⟨Z3876,Z7339,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4178,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1236,(R (R (R Z5012 u36 36) u38 38) u76 76),Z1236,Z1236⟩,⟨(R (R Z2374 u38 38) u42 42),Z5704,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3259 127),(R (R Z6552 u98 98) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4543 u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1405,Z5135,Z1405,Z1405⟩,⟨(R u113 Z2540 113),(R Z5790 u38 38),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,(R Z6813 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z621 15),(R Z4743 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5269 u36 36) u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2840 127),Z5996,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3724,(R (R Z7190 u82 82) u85 85),Z3724,Z3724⟩⟩,⟨⟨(R u15 Z768 15),(R Z4873 u38 38),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 Z2050 40),(R Z5549 u36 36),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3063 127),(R Z6256 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z3939 u38 38),(R Z7393 u118 118),(R Z3939 u38 38),(R Z3939 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4338,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1285,(R Z5031 u76 76),Z1285,Z1285⟩,⟨Z2390,(R (R Z5724 u38 38) u96 96),Z2390,Z2390⟩,⟨(R u127 Z3292 127),(R Z6612 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4588 u36 36),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1447,(R Z5154 u36 36),Z1447,Z1447⟩,⟨(R u113 Z2621 113),(R Z5812 u38 38),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3559,(R (R Z6843 u98 98) u108 108),Z3559,Z3559⟩⟩,⟨⟨Z690,Z4767,Z690,Z690⟩,⟨Z1812,(R Z5288 u84 84),Z1812,Z1812⟩,⟨(R u88 Z2903 88),Z6124,(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3764,(R (R (R Z7243 u82 82) u94 94) u108 108),Z3764,Z3764⟩⟩,⟨⟨Z888,(R Z4917 u76 76),Z888,Z888⟩,⟨(R u122 (R u106 Z2172 106) 122),Z5573,(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨(R Z3122 u108 108),(R Z6340 u85 85),(R Z3122 u108 108),(R Z3122 u108 108)⟩,⟨(R Z4050 u76 76),(R (R Z7633 u94 94) u98 98),(R Z4050 u76 76),(R Z4050 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4432 u36 36),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1314 u58 58),(R Z5053 u76 76),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u40 Z2468 40),(R Z5749 u96 96),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3351,(R Z6703 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z476,Z4636,Z476,Z476⟩,⟨Z1506,Z5183,Z1506,Z1506⟩,⟨Z2681,Z5836,Z2681,Z2681⟩,⟨Z3614,Z7064,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z729 15),Z4818,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1899,(R Z5311 u84 84),Z1899,Z1899⟩,⟨(R u113 Z2958 113),(R Z6184 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3829,(R Z7295 u85 85),Z3829,Z3829⟩⟩,⟨⟨Z972,(R Z4967 u76 76),Z972,Z972⟩,⟨(R Z2238 u108 108),(R Z5600 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6454 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩,⟨(R Z4092 u76 76),(R (R Z7680 u108 108) u118 118),(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4147 u96 96),(R (R Z7760 u98 98) u108 108),(R u65 Z22 65)⟩,⟨Z1145,(R Z4996 u76 76),Z1145,Z1145⟩,⟨Z2339,(R Z5659 u96 96),Z2339,Z2339⟩,⟨(R u63 Z3247 63),(R Z6523 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u70 Z288 70),(R (R Z4516 u36 36) u96 96),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1393,Z5107,Z1393,Z1393⟩,⟨(R u113 Z2528 113),(R Z5777 u36 36),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R (R Z6762 u82 82) u118 118),Z3456,Z3456⟩⟩,⟨⟨Z567,Z4716,Z567,Z567⟩,⟨Z1659,(R Z5255 u84 84),Z1659,Z1659⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z5962 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3668,(R Z7125 u94 94),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z755 79),(R Z4858 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2003,(R (R Z5533 u38 38) u96 96),Z2003,Z2003⟩,⟨(R u63 Z3023 63),(R Z6224 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3881,(R Z7345 u94 94),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4206 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1248,(R (R Z5017 u36 36) u76 76),Z1248,Z1248⟩,⟨Z2378,(R (R Z5709 u36 36) u96 96),Z2378,Z2378⟩,⟨(R u127 Z3263 127),(R Z6559 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4550 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1409,(R (R Z5139 u38 38) u96 96),Z1409,Z1409⟩,⟨(R u49 Z2545 49),(R Z5794 u38 38),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,Z6821,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z634 15),(R Z4748 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1787 u36 36),(R (R Z5274 u36 36) u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2849 127),(R Z6012 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3735,(R (R Z7216 u82 82) u94 94),Z3735,Z3735⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4890,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2096,(R Z5554 u38 38),Z2096,Z2096⟩,⟨Z3091,(R Z6276 u108 108),Z3091,Z3091⟩,⟨Z4002,(R (R Z7429 u85 85) u108 108),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4366,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1289,(R Z5035 u76 76),Z1289,Z1289⟩,⟨Z2398,(R Z5729 u96 96),Z2398,Z2398⟩,⟨(R u127 Z3298 127),(R Z6654 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4600 u38 38),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1465,(R Z5160 u38 38),Z1465,Z1465⟩,⟨(R u113 Z2632 113),Z5823,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3566,(R Z6869 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4775 u38 38) u84 84),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1817,(R Z5298 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2927 49),(R Z6128 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3773,(R (R (R Z7252 u82 82) u98 98) u108 108),Z3773,Z3773⟩⟩,⟨⟨Z923,(R (R (R Z4926 u76 76) u84 84) u96 96),Z923,Z923⟩,⟨Z2191,Z5577,Z2191,Z2191⟩,⟨(R u63 Z3127 63),(R Z6410 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R Z4068 u76 76),(R (R Z7638 u94 94) u108 108),(R Z4068 u76 76),(R Z4068 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4464,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5059 u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z5753 u36 36) u38 38),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3359,Z6735,Z3359,Z3359⟩⟩,⟨⟨(R Z484 u42 42),Z4674,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1513,Z5189,Z1513,Z1513⟩,⟨Z2690,Z5856,Z2690,Z2690⟩,⟨Z3618,Z7095,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z734 15),Z4823,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1906,(R (R Z5455 u38 38) u96 96),Z1906,Z1906⟩,⟨(R u122 (R u106 Z2997 106) 122),(R (R Z6192 u82 82) u94 94),(R u122 (R u106 Z2997 106) 122),(R u122 (R u106 Z2997 106) 122)⟩,⟨Z3854,(R Z7303 u85 85),Z3854,Z3854⟩⟩,⟨⟨Z979,(R Z4971 u76 76),Z979,Z979⟩,⟨Z2249,(R Z5613 u36 36),Z2249,Z2249⟩,⟨(R Z3198 u58 58),Z6472,(R Z3198 u58 58),(R Z3198 u58 58)⟩,⟨(R Z4105 u76 76),(R (R Z7694 u94 94) u98 98),(R Z4105 u76 76),(R Z4105 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4154 u38 38),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1161 88),(R (R (R Z5002 u36 36) u76 76) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2345,(R (R Z5663 u36 36) u38 38),Z2345,Z2345⟩,⟨(R u127 Z3251 127),(R Z6535 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u86 (R u70 Z292 70) 86),(R Z4524 u96 96),(R u86 (R u70 Z292 70) 86),(R u86 (R u70 Z292 70) 86)⟩,⟨Z1397,Z5113,Z1397,Z1397⟩,⟨(R u113 Z2532 113),(R Z5781 u36 36),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,(R Z6769 u98 98),Z3463,Z3463⟩⟩,⟨⟨Z581,(R Z4733 u76 76),Z581,Z581⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5260 u84 84) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,Z5980,Z2806,Z2806⟩,⟨Z3691,(R Z7176 u82 82),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z760 15),(R Z4864 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2024 u104 104),(R Z5539 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3036 63),(R Z6234 u85 85),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3885,(R (R Z7357 u98 98) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4234 u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1257,(R (R Z5021 u38 38) u76 76),Z1257,Z1257⟩,⟨Z2382,(R (R Z5715 u36 36) u96 96),Z2382,Z2382⟩,⟨(R u63 Z3268 63),(R (R Z6564 u98 98) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4565 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1413,(R Z5145 u96 96),Z1413,Z1413⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z5804 u38 38),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3522,Z6826,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z648 79),Z4754,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1797,(R (R Z5279 u38 38) u84 84),Z1797,Z1797⟩,⟨Z2859,(R Z6022 u118 118),Z2859,Z2859⟩,⟨Z3741,(R Z7229 u82 82),Z3741,Z3741⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4902,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2110 106),(R Z5558 u38 38),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3095 u58 58),(R Z6302 u85 85),(R Z3095 u58 58),(R Z3095 u58 58)⟩,⟨(R Z4008 u96 96),(R (R Z7449 u85 85) u98 98),(R Z4008 u96 96),(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨Z139,(R Z4386 u38 38),Z139,Z139⟩,⟨Z1294,(R Z5045 u76 76),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5739 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z6676 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z440 65),(R Z4608 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,(R Z5164 u38 38),Z1471,Z1471⟩,⟨(R u113 Z2636 113),Z5827,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3577,(R Z6881 u118 118),Z3577,Z3577⟩⟩,⟨⟨(R u70 Z706 70),(R Z4780 u84 84),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5302 u84 84),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2935 u58 58),(R Z6152 u108 108),(R Z2935 u58 58),(R Z2935 u58 58)⟩,⟨Z3795,(R (R Z7267 u82 82) u108 108),Z3795,Z3795⟩⟩,⟨⟨Z960,(R (R Z4931 u76 76) u84 84),Z960,Z960⟩,⟨Z2198,Z5582,Z2198,Z2198⟩,⟨(R u63 Z3140 63),Z6428,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4076 u76 76),(R (R Z7647 u98 98) u108 108),(R Z4076 u76 76),(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4474 u36 36),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1356,(R (R Z5064 u38 38) u84 84),Z1356,Z1356⟩,⟨(R u49 Z2509 49),(R (R Z5758 u36 36) u38 38),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R Z6743 u108 108),Z3397,Z3397⟩⟩,⟨⟨(R u106 Z504 106),Z4684,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5224 u84 84) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2698 u84 84),Z5868,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3633,(R Z7107 u94 94),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z742 79),Z4836,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1913,Z5484,Z1913,Z1913⟩,⟨(R u122 (R u106 Z3003 106) 122),(R Z6199 u82 82),(R u122 (R u106 Z3003 106) 122),(R u122 (R u106 Z3003 106) 122)⟩,⟨Z3861,(R Z7322 u98 98),Z3861,Z3861⟩⟩,⟨⟨Z986,(R Z4976 u76 76),Z986,Z986⟩,⟨(R (R Z2268 u36 36) u42 42),Z5628,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u122 Z3209 122),Z6482,(R u122 Z3209 122),(R u122 Z3209 122)⟩,⟨(R Z4112 u76 76),(R Z7702 u94 94),(R Z4112 u76 76),(R Z4112 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4120 u76 76),(R (R Z7723 u94 94) u108 108),(R u1 Z8 1)⟩,⟨(R Z1045 u22 22),(R Z4985 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2317,Z5649,Z2317,Z2317⟩,⟨(R u63 Z3234 63),(R (R Z6496 u94 94) u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u70 Z275 70),Z4498,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1375,(R Z5071 u84 84),Z1375,Z1375⟩,⟨(R u49 Z2516 49),(R Z5764 u36 36),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3420,(R Z6752 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z519 15),Z4694,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5236 u84 84) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),Z5890,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,Z7115,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4850 u38 38) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u70 Z1959 70),Z5519,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u122 (R u106 Z3008 106) 122),(R Z6212 u82 82),(R u122 (R u106 Z3008 106) 122),(R u122 (R u106 Z3008 106) 122)⟩,⟨Z3873,(R Z7332 u94 94),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4172,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5009 u76 76) u96 96),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2358,Z5683,Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R Z6547 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4538 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1402,(R Z5128 u36 36),Z1402,Z1402⟩,⟨(R u113 Z2537 113),(R Z5786 u36 36),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R Z6781 u85 85),Z3489,Z3489⟩⟩,⟨⟨Z618,(R Z4739 u76 76),Z618,Z618⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5266 u84 84) u96 96),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u63 Z2826 63),(R Z5990 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3718,(R Z7184 u82 82),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z765 15),(R Z4870 u38 38),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z2038 40),(R Z5546 u36 36),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3057 127),(R Z6250 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3927,(R Z7375 u118 118),Z3927,Z3927⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4326 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1268,(R (R Z5027 u38 38) u76 76),Z1268,Z1268⟩,⟨(R u106 Z2387 106),(R (R Z5721 u38 38) u96 96),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3273 63),Z6590,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4576 u36 36),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5151 u36 36),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2607 49),(R Z5809 u38 38),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3543,(R Z6835 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z660 79),Z4763,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1809,(R (R Z5284 u38 38) u84 84),Z1809,Z1809⟩,⟨(R u40 Z2873 40),(R Z6112 u85 85),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3760,(R (R (R Z7238 u82 82) u94 94) u98 98),Z3760,Z3760⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4911 u36 36) u76 76),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2122,Z5564,Z2122,Z2122⟩,⟨(R u122 Z3108 122),(R (R Z6332 u85 85) u108 108),(R u122 Z3108 122),(R u122 Z3108 122)⟩,⟨Z4034,(R Z7585 u94 94),Z4034,Z4034⟩⟩⟩,⟨⟨⟨Z162,Z4422,Z162,Z162⟩,⟨Z1305,(R Z5050 u76 76),Z1305,Z1305⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5746 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3327,(R Z6695 u118 118),Z3327,Z3327⟩⟩,⟨⟨Z455,Z4626,Z455,Z455⟩,⟨Z1501,Z5178,Z1501,Z1501⟩,⟨(R Z2671 u36 36),Z5832,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3593,(R Z7050 u82 82),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z726 15),(R Z4815 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1886,(R Z5308 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2953 113),(R (R Z6174 u82 82) u85 85),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3816,(R Z7287 u82 82),Z3816,Z3816⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4936 u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2229,(R Z5588 u36 36),Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R Z6442 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨(R (R Z4084 u36 36) u76 76),(R Z7662 u108 108),(R (R Z4084 u36 36) u76 76),(R (R Z4084 u36 36) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4138,(R (R Z7728 u94 94) u118 118),(R u65 Z19 65)⟩,⟨Z1129,(R (R Z4991 u76 76) u96 96),Z1129,Z1129⟩,⟨Z2327,(R Z5655 u96 96),Z2327,Z2327⟩,⟨(R u63 Z3239 63),(R (R Z6516 u94 94) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u70 Z284 70),Z4508,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1389,(R Z5104 u96 96),Z1389,Z1389⟩,⟨(R u113 Z2525 113),(R Z5774 u36 36),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,(R (R Z6759 u82 82) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z555 79),Z4708,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,(R (R Z5247 u84 84) u96 96),Z1629,Z1629⟩,⟨Z2755,Z5942,Z2755,Z2755⟩,⟨Z3651,(R Z7120 u94 94),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z752 79),(R Z4855 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1980 40),Z5530,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u122 Z3013 122),(R Z6220 u82 82),(R u122 Z3013 122),(R u122 Z3013 122)⟩,⟨Z3878,Z7340,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4182,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1239,(R (R Z5013 u36 36) u76 76),Z1239,Z1239⟩,⟨(R u106 Z2375 106),Z5706,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3260 127),(R Z6554 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4544 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1406,Z5136,Z1406,Z1406⟩,⟨Z2541,(R Z5791 u38 38),Z2541,Z2541⟩,⟨Z3496,(R Z6818 u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z622 15),(R Z4745 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1765,(R (R Z5271 u36 36) u84 84),Z1765,Z1765⟩,⟨(R u127 Z2841 127),Z5998,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3725,(R (R (R Z7191 u82 82) u85 85) u94 94),Z3725,Z3725⟩⟩,⟨⟨(R u79 Z786 79),(R Z4874 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R Z5550 u36 36),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z3068,Z6260,Z3068,Z3068⟩,⟨Z3959,(R Z7395 u118 118),Z3959,Z3959⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4350,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1286,(R Z5032 u76 76),Z1286,Z1286⟩,⟨(R u106 Z2391 106),(R Z5726 u96 96),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3293 127),Z6616,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z406,(R Z4590 u38 38),Z406,Z406⟩,⟨Z1452,(R Z5156 u36 36),Z1452,Z1452⟩,⟨(R u113 Z2622 113),(R Z5813 u38 38),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3561,(R Z6845 u98 98),Z3561,Z3561⟩⟩,⟨⟨(R Z692 u6 6),(R Z4770 u84 84),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1813,(R Z5289 u84 84),Z1813,Z1813⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6125 u94 94),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3765,(R (R Z7244 u82 82) u94 94),Z3765,Z3765⟩⟩,⟨⟨(R Z889 u22 22),(R Z4920 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u122 (R u106 Z2181 106) 122),Z5574,(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,⟨Z3124,Z6404,Z3124,Z3124⟩,⟨(R (R Z4056 u76 76) u84 84),(R Z7634 u94 94),(R (R Z4056 u76 76) u84 84),(R (R Z4056 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4434 u38 38),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u122 Z1318 122),(R Z5054 u76 76),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R u40 Z2469 40),(R Z5750 u96 96),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3352,(R Z6704 u118 118),Z3352,Z3352⟩⟩,⟨⟨(R Z481 u42 42),Z4638,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1507,Z5185,Z1507,Z1507⟩,⟨Z2684,Z5853,Z2684,Z2684⟩,⟨Z3615,Z7065,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z730 15),Z4820,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1900,(R Z5312 u84 84),Z1900,Z1900⟩,⟨(R u122 Z2992 122),(R Z6186 u82 82),(R u122 Z2992 122),(R u122 Z2992 122)⟩,⟨Z3830,(R (R Z7296 u85 85) u94 94),Z3830,Z3830⟩⟩,⟨⟨Z973,(R (R Z4968 u76 76) u96 96),Z973,Z973⟩,⟨(R Z2240 u108 108),(R Z5606 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6456 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩,⟨(R Z4098 u76 76),Z7682,(R Z4098 u76 76),(R Z4098 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4148 u96 96),(R (R Z7766 u98 98) u118 118),(R u65 Z23 65)⟩,⟨(R Z1150 u24 24),(R Z4998 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2342,(R Z5660 u96 96),Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R Z6524 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u86 (R u70 Z289 70) 86),(R (R Z4518 u38 38) u96 96),(R u86 (R u70 Z289 70) 86),(R u86 (R u70 Z289 70) 86)⟩,⟨Z1394,Z5109,Z1394,Z1394⟩,⟨(R u113 Z2529 113),(R Z5778 u36 36),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R Z6764 u85 85),Z3458,Z3458⟩⟩,⟨⟨Z569,Z4718,Z569,Z569⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5257 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z5964 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3684,(R (R Z7126 u94 94) u118 118),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4859 u36 36) u38 38),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2015,(R Z5534 u96 96),Z2015,Z2015⟩,⟨(R u63 Z3024 63),(R (R Z6226 u82 82) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3882,(R (R Z7348 u94 94) u108 108),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4210 u84 84) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1251,(R (R Z5018 u36 36) u76 76),Z1251,Z1251⟩,⟨(R u106 Z2379 106),(R (R Z5712 u36 36) u96 96),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3265 63),(R Z6560 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4552 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1410,(R Z5140 u96 96),Z1410,Z1410⟩,⟨(R u49 Z2547 49),(R Z5795 u38 38),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3510,Z6823,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z645 79),(R Z4749 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1788 u36 36),(R (R Z5275 u36 36) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2850 127),Z6016,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3737,(R Z7224 u82 82),Z3737,Z3737⟩⟩,⟨⟨Z811,Z4894,Z811,Z811⟩,⟨(R Z2105 u42 42),(R Z5555 u38 38),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3092 u58 58),Z6280,(R Z3092 u58 58),(R Z3092 u58 58)⟩,⟨(R Z4005 u96 96),(R (R (R Z7434 u85 85) u94 94) u98 98),(R Z4005 u96 96),(R Z4005 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4374,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1290,(R Z5042 u76 76),Z1290,Z1290⟩,⟨Z2401,(R Z5730 u96 96),Z2401,Z2401⟩,⟨Z3317,(R Z6656 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z426 1),(R Z4602 u38 38),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1467,(R Z5161 u38 38),Z1467,Z1467⟩,⟨(R u113 Z2633 113),Z5824,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3572,(R Z6874 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R Z696 u6 6),(R Z4776 u84 84),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1854,(R Z5299 u84 84),Z1854,Z1854⟩,⟨(R u49 Z2929 49),(R Z6130 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3774,(R (R Z7254 u82 82) u98 98),Z3774,Z3774⟩⟩,⟨⟨Z935,(R (R (R Z4927 u36 36) u76 76) u84 84),Z935,Z935⟩,⟨Z2192,Z5578,Z2192,Z2192⟩,⟨(R u63 Z3128 63),(R Z6412 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4070 u76 76),(R Z7639 u94 94),(R Z4070 u76 76),(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4466,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1341,(R Z5061 u84 84),Z1341,Z1341⟩,⟨(R Z2503 u108 108),(R (R Z5755 u36 36) u38 38),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3370,Z6736,Z3370,Z3370⟩⟩,⟨⟨(R Z485 u42 42),Z4676,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1516,Z5191,Z1516,Z1516⟩,⟨(R Z2695 u84 84),Z5859,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3619,(R Z7096 u94 94),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z737 15),Z4824,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1907,(R (R Z5464 u36 36) u38 38),Z1907,Z1907⟩,⟨(R u122 Z2998 122),(R (R Z6194 u82 82) u98 98),(R u122 Z2998 122),(R u122 Z2998 122)⟩,⟨Z3858,(R Z7304 u85 85),Z3858,Z3858⟩⟩,⟨⟨Z980,(R Z4973 u76 76),Z980,Z980⟩,⟨Z2252,(R Z5616 u36 36),Z2252,Z2252⟩,⟨(R Z3199 u58 58),(R Z6474 u108 108),(R Z3199 u58 58),(R Z3199 u58 58)⟩,⟨(R Z4106 u76 76),(R (R (R Z7695 u94 94) u98 98) u118 118),(R Z4106 u76 76),(R Z4106 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1162 88),(R (R (R Z5003 u38 38) u76 76) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2347,(R Z5666 u36 36),Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R Z6536 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u86 (R u70 Z293 70) 86),(R Z4530 u96 96),(R u86 (R u70 Z293 70) 86),(R u86 (R u70 Z293 70) 86)⟩,⟨Z1398,Z5114,Z1398,Z1398⟩,⟨(R u113 Z2533 113),(R Z5782 u36 36),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,(R Z6774 u108 108),Z3464,Z3464⟩⟩,⟨⟨Z585,(R (R Z4734 u76 76) u84 84),Z585,Z585⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5262 u84 84) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2814 63),Z5982,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3697,(R (R Z7177 u82 82) u94 94),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z761 15),(R Z4865 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2025 u104 104),(R Z5540 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3037 63),Z6242,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3886,(R Z7359 u98 98),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z88,(R Z4238 u84 84),Z88,Z88⟩,⟨Z1259,(R (R Z5023 u38 38) u76 76),Z1259,Z1259⟩,⟨Z2383,(R (R Z5716 u36 36) u96 96),Z2383,Z2383⟩,⟨(R u63 Z3269 63),Z6572,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4568 u36 36),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1414,(R Z5146 u96 96),Z1414,Z1414⟩,⟨Z2594,(R Z5805 u38 38),Z2594,Z2594⟩,⟨Z3524,(R Z6827 u118 118),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z656 79),Z4756,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1798,(R (R Z5280 u38 38) u84 84),Z1798,Z1798⟩,⟨Z2860,(R Z6024 u118 118),Z2860,Z2860⟩,⟨Z3746,(R (R Z7233 u82 82) u108 108),Z3746,Z3746⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4904 u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2112 106),Z5560,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3096,(R (R Z6310 u85 85) u98 98),Z3096,Z3096⟩,⟨(R Z4012 u36 36),(R Z7567 u94 94),(R Z4012 u36 36),(R Z4012 u36 36)⟩⟩⟩,⟨⟨⟨Z141,Z4400,Z141,Z141⟩,⟨Z1296,(R Z5046 u76 76),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5740 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,(R Z6680 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z441 65),(R Z4610 u38 38),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5166,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2647,Z5828,Z2647,Z2647⟩,⟨Z3578,(R Z7040 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u70 Z708 70),(R Z4781 u84 84),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5303 u84 84),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6160,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,⟨Z3799,(R Z7269 u82 82),Z3799,Z3799⟩⟩,⟨⟨Z961,(R (R Z4932 u76 76) u84 84),Z961,Z961⟩,⟨Z2199,Z5583,Z2199,Z2199⟩,⟨(R u127 Z3151 127),(R Z6430 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R (R Z4078 u76 76) u96 96),(R Z7648 u98 98),(R (R Z4078 u76 76) u96 96),(R (R Z4078 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨(R Z218 u6 6),(R Z4476 u36 36),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1363,(R Z5065 u84 84),Z1363,Z1363⟩,⟨(R u49 Z2510 49),(R (R Z5759 u36 36) u38 38),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,Z6745,Z3412,Z3412⟩⟩,⟨⟨(R u106 Z505 106),Z4686,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5225 u36 36) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2699 u84 84),Z5870,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3635,(R Z7108 u98 98),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z743 79),(R Z4838 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1919,Z5509,Z1919,Z1919⟩,⟨(R u122 Z3004 122),(R Z6200 u82 82),(R u122 Z3004 122),(R u122 Z3004 122)⟩,⟨Z3863,Z7324,Z3863,Z3863⟩⟩,⟨⟨Z990,(R Z4977 u76 76),Z990,Z990⟩,⟨Z2300,Z5630,Z2300,Z2300⟩,⟨(R u122 Z3215 122),Z6484,(R u122 Z3215 122),(R u122 Z3215 122)⟩,⟨(R Z4113 u76 76),(R (R Z7707 u94 94) u108 108),(R Z4113 u76 76),(R Z4113 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24162 ok24162)
