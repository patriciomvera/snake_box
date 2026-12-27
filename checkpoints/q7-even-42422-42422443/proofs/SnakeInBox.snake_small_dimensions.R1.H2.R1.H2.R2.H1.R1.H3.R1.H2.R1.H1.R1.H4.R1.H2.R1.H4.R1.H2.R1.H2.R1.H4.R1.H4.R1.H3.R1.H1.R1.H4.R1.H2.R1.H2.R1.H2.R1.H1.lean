import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s38950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162383) (lf 792714901499232276) (lf 57349)) (node (lf 1062946280693858444) (lf 954858787842981934) (lf 891820483057057852) (lf 1062946280693858444)) (node (lf 7315628109) (lf 8486340042399976734772) (lf 7315628109) (lf 7315628109)) (node (lf 110016824881924623227781164) (lf 1112503470458011718) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 221195) (lf 3473729) (lf 84666422214682) (lf 221195)) (node (lf 417827) (lf 1035935129564659776) (lf 140750776959046) (lf 417827)) (node (lf 12544308438262509879316) (lf 8855473106447699329120) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419347153) (lf 6493947545257412608012) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10404369013426501148682) (lf 3342701) (lf 8117360116132747804708) (lf 10404369013426501148682)) (node (lf 137451705688242) (lf 1144039662764933220) (lf 137451705688242) (lf 137451705688242)) (node (lf 15101305051) (lf 693635709898276884) (lf 15101305051) (lf 15101305051)) (node (lf 1693419988264583224) (lf 8707800028486463782924) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 8412490009117514285188) (lf 878297595452440606) (lf 1062957271447273514) (lf 8412490009117514285188)) (node (lf 97926090784102505085681668) (lf 9371756731943835041836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15772459235) (lf 12012978218) (lf 15772459235) (lf 15772459235)) (node (lf 2105473) (lf 96766553096206) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597573) (lf 3162395) (lf 8707655917696434176020) (lf 1597573)) (node (lf 131404458762415) (lf 837768496066019380) (lf 1071977664975962172) (lf 131404458762415)) (node (lf 6376005711) (lf 9298167918430513791028) (lf 6376005711) (lf 6376005711)) (node (lf 8855504637150434525356) (lf 13959618640) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783713206178758790) (lf 3195211) (lf 10335256602) (lf 783713206178758790)) (node (lf 1098979476296319140) (lf 1135017070347386952) (lf 9445804936808404729936) (lf 1098979476296319140)) (node (lf 12618104422856248573974) (lf 135803645329459) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007267) (lf 90169349013516) (lf 2007267) (lf 2007267))) (node (node (lf 120956615032972) (lf 3408249) (lf 8781532974780047196196) (lf 120956615032972)) (node (lf 11658900734477227950124) (lf 1144050657881211000) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 105785658228184424664121374) (lf 9932529684) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16980598971) (lf 9445804899425009385484) (lf 16980598971) (lf 16980598971))) (node (node (lf 1384489) (lf 1116999920575774750) (lf 999920069864292394) (lf 1384489)) (node (lf 7896134315035445444742) (lf 8855337969871575646252) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497681093) (lf 882803945067020336) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926889394241) (lf 8191237152325639897102) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 108861583835156) (lf 2483200005)) (node (lf 62125695688745) (lf 1135006071473012788) (lf 8707800059272789360708) (lf 62125695688745)) (node (lf 16040845519) (lf 9298194943326812946490) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 16577822828) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 3359063) (lf 114359544709146) (lf 10403111059)) (node (lf 1564851) (lf 1026938375871692886) (lf 1564851) (lf 1564851)) (node (lf 16711950537) (lf 936847138179645452) (lf 16711950537) (lf 16711950537)) (node (lf 8121131109) (lf 7231916387398939181068) (lf 8121131109) (lf 8121131109))) (node (node (lf 8191210140077751713934) (lf 3441023) (lf 8781641061171104284708) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 1144040757645852696) (lf 17114341567) (lf 17114341567)) (node (lf 9371950412022486253726) (lf 936833390257528858) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224768221) (lf 8117261024846317568014) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 90067113590792198824411146) (lf 1080971124227833896) (lf 1062946276330930224) (lf 90067113590792198824411146)) (node (lf 876621) (lf 9298276000423524368428) (lf 876621) (lf 876621)) (node (lf 131407143526599) (lf 16577331248) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751857) (lf 8781587005880947834894) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1368199) (lf 3359031) (lf 129752305074196) (lf 1368199)) (node (lf 132503030849709) (lf 1116994971498381370) (lf 8117504250012521594950) (lf 132503030849709)) (node (lf 1080987069898653896) (lf 9372062987713613070400) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084202577) (lf 8117206980551277395980) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10671546515) (lf 3375457) (lf 9445795899922336022554) (lf 10671546515)) (node (lf 8120705081) (lf 1117015862219309152) (lf 8120705081) (lf 8120705081)) (node (lf 16846135515) (lf 98415820488718) (lf 16846135515) (lf 16846135515)) (node (lf 16443547861) (lf 8117450174931155845132) (lf 16443547861) (lf 16443547861))) (node (node (lf 55528894341157) (lf 116561319460888) (lf 1062946276330831914) (lf 55528894341157)) (node (lf 12953575601) (lf 8265006128515753967656) (lf 12953575601) (lf 12953575601)) (node (lf 15101321425) (lf 806241101328810020) (lf 15101321425) (lf 15101321425)) (node (lf 115457138711704186634747966) (lf 78069352448014) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 33538393350181) (lf 1026927928967725100) (lf 8191291214212866113584) (lf 33538393350181)) (node (lf 1925327) (lf 8855392014166615818286) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 129754385449020) (lf 15906726115) (lf 15906726115)) (node (lf 3227907) (lf 693635709294297108) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 90119) (lf 3440913) (lf 936830091722571796) (lf 90119)) (node (lf 1433647) (lf 1008913530592428078) (lf 1062957271447273532) (lf 1433647)) (node (lf 14832771277) (lf 7822284277342989189172) (lf 14832771277) (lf 14832771277)) (node (lf 130307900350637) (lf 13289021510) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1269899) (lf 3195205) (lf 999883785980166170) (lf 1269899)) (node (lf 1466531) (lf 1116999922857476160) (lf 120960238452816) (lf 1466531)) (node (lf 14295916693) (lf 9298276029010826690656) (lf 14295916693) (lf 14295916693)) (node (lf 1153054011731837136) (lf 84671790792716) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12550660251) (lf 3309935) (lf 8781442902787499622436) (lf 12550660251)) (node (lf 35738222026797) (lf 1144040762276560998) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101305045) (lf 806234503185203220) (lf 15101305045) (lf 15101305045)) (node (lf 17249018041) (lf 120955675049996) (lf 17249018041) (lf 17249018041))) (node (node (lf 1368103) (lf 878304192522305566) (lf 990900775847247914) (lf 1368103)) (node (lf 8412670172896167502018) (lf 9297996777246626889772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15772442787) (lf 114354578415658) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841345) (lf 882783596854083598) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1597575) (lf 3293467) (lf 9932603412) (lf 1597575)) (node (lf 855780697969049742) (lf 954862086377865268) (lf 17180917820) (lf 855780697969049742)) (node (lf 7449731143) (lf 9298239976024551850036) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 1071971072536854608) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574514024582) (lf 3342667) (lf 8191237158922709663770) (lf 7600842271574514024582)) (node (lf 466983) (lf 1008922877850550356) (lf 9445732885811436437596) (lf 466983)) (node (lf 14967038103) (lf 806222408020246540) (lf 14967038103) (lf 14967038103)) (node (lf 2023651) (lf 792710503452721164) (lf 2023651) (lf 2023651))) (node (node (lf 10551960982613777367054) (lf 3506553) (lf 8191246171619522560036) (lf 10551960982613777367054)) (node (lf 4362592303) (lf 1080958476085461016) (lf 4362592303) (lf 4362592303)) (node (lf 140202833862863) (lf 1112518860265586708) (lf 140202833862863) (lf 140202833862863)) (node (lf 16846250171) (lf 666610814203101198) (lf 16846250171) (lf 16846250171))) (node (node (lf 1333096278779019300) (lf 1144021518340046878) (lf 14898937898) (lf 1333096278779019300)) (node (lf 1646665) (lf 8855446056262632734764) (lf 1646665) (lf 1646665)) (node (lf 134706081079461) (lf 1112497971423395888) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926084087873) (lf 9445615749340171108366) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1220741) (lf 3309867) (lf 8191291198819703324692) (lf 1220741)) (node (lf 35737416605737) (lf 878307492936286266) (lf 120959433146436) (lf 35737416605737)) (node (lf 1712209) (lf 8855337980866691924032) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 17180917811) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 3490139) (lf 8191345245313766752282) (lf 46732801155093)) (node (lf 1564823) (lf 1117010368419266646) (lf 1564823) (lf 1564823)) (node (lf 136354475983048) (lf 12013633548) (lf 136354475983048) (lf 136354475983048)) (node (lf 8389566549) (lf 8191147079233580695564) (lf 8389566549) (lf 8389566549))) (node (node (lf 1843393) (lf 3178881) (lf 129753378816036) (lf 1843393)) (node (lf 12819226783) (lf 8855301933377975222302) (lf 12819226783) (lf 12819226783)) (node (lf 70925010329681) (lf 990890334647713818) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224653533) (lf 9445426598155821203470) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 90068884532267569981440010) (lf 783720902490964012) (lf 8117450194722365145136) (lf 90068884532267569981440010)) (node (lf 647179) (lf 7084360467899201519662) (lf 647179) (lf 647179)) (node (lf 1108016365720846502) (lf 1112519961656279088) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304224555201) (lf 8707854072781503954958) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 9445795896623801139220) (lf 13355835527)) (node (lf 106114751766697) (lf 1144016569262653498) (lf 8781587036667273412678) (lf 106114751766697)) (node (lf 102157552558725185994768402) (lf 9298239987019668127816) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084186161) (lf 8781289767206029213708) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14429642887) (lf 3391845) (lf 882795691481841700) (lf 14429642887)) (node (lf 12953526453) (lf 1144037459983581280) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 135799215980558) (lf 14967070875) (lf 14967070875)) (node (lf 991351) (lf 8781532961585907662860) (lf 991351) (lf 991351))) (node (node (lf 88255274414894044026257412) (lf 125353654517784) (lf 114354578489386) (lf 88255274414894044026257412)) (node (lf 17248559281) (lf 6862972516317008347180) (lf 17248559281) (lf 17248559281)) (node (lf 1843421) (lf 936847139790258212) (lf 1843421) (lf 1843421)) (node (lf 141304358985919) (lf 990869989521440782) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 59927477755949) (lf 1116987274916986924) (lf 9445669811227397324848) (lf 59927477755949)) (node (lf 1925339) (lf 9150611976940543574062) (lf 1925339) (lf 1925339)) (node (lf 1941613) (lf 936856486645727300) (lf 1941613) (lf 1941613)) (node (lf 3326211) (lf 8117261028144852451348) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3293461) (lf 1062930883167993876) (lf 286739)) (node (lf 61027123601455) (lf 1080959577409585198) (lf 990900775847247932) (lf 61027123601455)) (node (lf 15906480325) (lf 9298023803242437673012) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091597) (lf 990906273405468723) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1171471) (lf 3342661) (lf 7674638252865355120666) (lf 1171471)) (node (lf 33538661720085) (lf 1144021520621748288) (lf 122059750096976) (lf 33538661720085)) (node (lf 16443416773) (lf 9372026979807314968678) (lf 16443416773) (lf 16443416773)) (node (lf 1153054011731607728) (lf 738667307521572876) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1269909) (lf 3482023) (lf 11006345252) (lf 1269909)) (node (lf 68723570860077) (lf 1135039060579942512) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826911) (lf 806241100255068180) (lf 1826911) (lf 1826911)) (node (lf 8389615723) (lf 8707863078881247084556) (lf 8389615723) (lf 8389615723))) (node (node (lf 11342766243) (lf 963857191004717086) (lf 1071965570347876394) (lf 11342766243)) (node (lf 8412670172895966150788) (lf 8412580083304722071596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930162520101) (lf 417834) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023743073) (lf 999877188910546958) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1335443) (lf 3178789) (lf 8117450179329202356244) (lf 1335443)) (node (lf 8781505959783715618958) (lf 1008913530995081268) (lf 8191246189211708604484) (lf 8781505959783715618958)) (node (lf 7449731087) (lf 8486367067296275890234) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324327) (lf 16577691740) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5436219405) (lf 3260753) (lf 7674737332057157451802) (lf 5436219405)) (node (lf 516119) (lf 1080980471888609364) (lf 8781713149551467921500) (lf 516119)) (node (lf 14430150857) (lf 98415686270988) (lf 14430150857) (lf 14430150857)) (node (lf 2056403) (lf 936825693676060684) (lf 2056403) (lf 2056403))) (node (node (lf 14966579355) (lf 3375485) (lf 8191291207615796346916) (lf 14966579355)) (node (lf 4228341791) (lf 1135009369000722456) (lf 4228341791) (lf 4228341791)) (node (lf 122609976598687) (lf 135800021139482) (lf 122609976598687) (lf 122609976598687)) (node (lf 70926889492573) (lf 8117234003248553295886) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 11342766245) (lf 878307491728326696) (lf 15972810794) (lf 11342766245)) (node (lf 14027399367) (lf 8486529189186280128556) (lf 14027399367) (lf 14027399367)) (node (lf 1099008066820260004) (lf 990888681219186736) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002353) (lf 108861181181966) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13221601413) (lf 3211569) (lf 9445669795834234535956) (lf 13221601413)) (node (lf 7583703085) (lf 963877535123947578) (lf 122058944790596) (lf 7583703085)) (node (lf 7584096337) (lf 9150593972437638709312) (lf 7584096337) (lf 7584096337)) (node (lf 8855513644349823500462) (lf 5460875833932270125068) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12147925139) (lf 3277149) (lf 122056126218266) (lf 12147925139)) (node (lf 2023575) (lf 1026943869671735392) (lf 2023575) (lf 2023575)) (node (lf 6241869851) (lf 1071955127001006092) (lf 6241869851) (lf 6241869851)) (node (lf 7852433461) (lf 882782497342455820) (lf 7852433461) (lf 7852433461))) (node (node (lf 11208532131) (lf 107213658325016) (lf 9445795905419894161444) (lf 11208532131)) (node (lf 1581121) (lf 9372026940224896368670) (lf 1581121) (lf 1581121)) (node (lf 1585337444088922192) (lf 12013748250) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 1153060609606975708) (lf 7231862345302922264590) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 26941055131661) (lf 878304193461829676) (lf 8781532981377116962864) (lf 26941055131661)) (node (lf 99740291233317385855844362) (lf 8855274920576303972398) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 1925227) (lf 108863664209980) (lf 1925227) (lf 1925227)) (node (lf 141303419248833) (lf 8707863079980758712334) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 11275387012) (lf 3244349) (lf 7305649328194964455450) (lf 11275387012)) (node (lf 864788446912544936) (lf 954868683447631936) (lf 8781641079862801956934) (lf 864788446912544936)) (node (lf 14698569875) (lf 9298185950421209350228) (lf 14698569875) (lf 14698569875)) (node (lf 111225898279995991998988336) (lf 7231790286609372577804) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1261038683667218452) (lf 3408231) (lf 11006197796) (lf 1261038683667218452)) (node (lf 16711688377) (lf 1080989264223535204) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 1112503466699915278) (lf 1810525) (lf 1810525)) (node (lf 2040055) (lf 8191246158425383026700) (lf 2040055) (lf 2040055))) (node (node (lf 125905692565667) (lf 136348770959384) (lf 129749620326442) (lf 125905692565667)) (node (lf 581699) (lf 8412499018511429255212) (lf 581699) (lf 581699)) (node (lf 17248821457) (lf 1112511164757819428) (lf 17248821457) (lf 17248821457)) (node (lf 140204578824415) (lf 1071934784022069262) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 59926403915789) (lf 1144008872681259052) (lf 8781641067768174051376) (lf 59926403915789)) (node (lf 1679437) (lf 9298239972726016966702) (lf 1679437) (lf 1679437)) (node (lf 62129722662957) (lf 999906881429028932) (lf 62129722662957) (lf 62129722662957)) (node (lf 3547567) (lf 6493992585651732906004) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 7674638249566820237332) (lf 1106053)) (node (lf 91277957943850287122137102) (lf 1116999921649516590) (lf 1071965570347876412) (lf 91277957943850287122137102)) (node (lf 15906480269) (lf 9298113875234985246772) (lf 15906480269) (lf 15906480269)) (node (lf 130307497500845) (lf 999913478498795600) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5301854223) (lf 3260743) (lf 8707655920994969059354) (lf 5301854223)) (node (lf 93091568007182266614972436) (lf 1035937878545055816) (lf 130855843250256) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 9372081032898448162936) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 7305649320498383061004) (lf 811091) (lf 811091))) (node (node (lf 1220749) (lf 3506547) (lf 7305793448880598712356) (lf 1220749)) (node (lf 68723570810925) (lf 1144046259834699888) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701855) (lf 891811142442729492) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523833403) (lf 130851279847436) (lf 8523833403) (lf 8523833403))) (node (node (lf 15503515811) (lf 1026927928028200990) (lf 13959299114) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 9371810775139363586092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 64328208785445) (lf 130853897093162) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926889590881) (lf 1152999578522845198) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1089541) (lf 3326245) (lf 9445615752638705991700) (lf 1089541)) (node (lf 35737416622125) (lf 1080962875944468532) (lf 9445624786226239815748) (lf 35737416622125)) (node (lf 14027448463) (lf 9298059835337991585850) (lf 14027448463) (lf 14027448463)) (node (lf 110621361578709332567834702) (lf 14899634270) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1812111379) (lf 3375445) (lf 8707755000186771390490) (lf 1812111379)) (node (lf 1564857) (lf 1135023667417153620) (lf 8781713150650979549278) (lf 1564857)) (node (lf 16711868617) (lf 882803942651101196) (lf 16711868617) (lf 16711868617)) (node (lf 1728691) (lf 1062926485121482764) (lf 1728691) (lf 1728691))) (node (node (lf 14966579343) (lf 3539325) (lf 9445669804630327558180) (lf 14966579343)) (node (lf 8523341855) (lf 1080987063388209176) (lf 8523341855) (lf 8523341855)) (node (lf 8265145767599913156766) (lf 98416625942554) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419804) (lf 6493947546356924235790) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416524453) (lf 1008913530189774888) (lf 882802288551755824) (lf 12416524453)) (node (lf 1646789) (lf 9371972904725949218860) (lf 1646789) (lf 1646789)) (node (lf 1099008066820014244) (lf 999897535378866224) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 141304358969569) (lf 8117504219226196017166) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1105927) (lf 3424565) (lf 8781641052375011262484) (lf 1105927)) (node (lf 7583834161) (lf 1026927929907249210) (lf 130855037943876) (lf 7583834161)) (node (lf 1008921229322191048) (lf 9150666030031676768320) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1974385) (lf 639588116927201292) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 3211615) (lf 129752707727386) (lf 1237015)) (node (lf 3825639449) (lf 1080987063388209163) (lf 3825639449) (lf 3825639449)) (node (lf 8255135771) (lf 1112470481350590478) (lf 8255135771) (lf 8255135771)) (node (lf 16712114357) (lf 1071933684510588940) (lf 16712114357) (lf 16712114357))) (node (node (lf 55528894275619) (lf 102263909990424) (lf 936845484885409834) (lf 55528894275619)) (node (lf 96718788228421268288241712) (lf 8264925063722461151272) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101321425) (lf 1071941381091909658) (lf 15101321425) (lf 15101321425)) (node (lf 2089087) (lf 8191093037137563779086) (lf 2089087) (lf 2089087))) (node (node (lf 59926403964965) (lf 963877534184423468) (lf 108863462883376) (lf 59926403964965)) (node (lf 1925325) (lf 8412580084404233699374) (lf 1925325) (lf 1925325)) (node (lf 8255299691) (lf 122057803939900) (lf 8255299691) (lf 8255299691)) (node (lf 9482770506746634698944) (lf 140747018862606) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 13423149190) (lf 3350935) (lf 90170288537626) (lf 13423149190)) (node (lf 1080969475564863656) (lf 1008911878976176192) (lf 8781650087062056714310) (lf 1080969475564863656)) (node (lf 51132995624981) (lf 9298239994716249522262) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192107185) (lf 81373255860236) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269787) (lf 3195245) (lf 792723698397610020) (lf 1269787)) (node (lf 33539064422427) (lf 1117018065000661092) (lf 33539064422427) (lf 33539064422427)) (node (lf 12839366271999406669900) (lf 12013649934) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 2039929) (lf 9445624755439914237964) (lf 2039929) (lf 2039929))) (node (node (lf 125906229502117) (lf 139647305891864) (lf 936856480001851434) (lf 125906229502117)) (node (lf 1859779) (lf 7084360466799689891884) (lf 1859779) (lf 1859779)) (node (lf 6913040483) (lf 96760446189610) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099734106302) (lf 7305703364793423233038) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 130304007577741) (lf 837765197531136046) (lf 129754184122416) (lf 130304007577741)) (node (lf 5436448781) (lf 7379535397975390371892) (lf 5436448781) (lf 5436448781)) (node (lf 110016824881924623630630956) (lf 1112518863486812228) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3244301) (lf 7674584206371291693076) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155653) (lf 3211535) (lf 81367887331348) (lf 155653)) (node (lf 129754184654988) (lf 954870335063883822) (lf 990899676335603772) (lf 129754184654988)) (node (lf 6241755149) (lf 8855274923874838855732) (lf 6241755149) (lf 6241755149)) (node (lf 132507057873125) (lf 990900781685899334) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 352267) (lf 3522881) (lf 882790193923702810) (lf 352267)) (node (lf 417811) (lf 1080969473014235200) (lf 8781713137456840015942) (lf 417811)) (node (lf 12544308434414017740820) (lf 9150666047623862812768) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419347121) (lf 7305604284502109274124) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10404369013426299748362) (lf 3211631) (lf 8191147092427720228900) (lf 10404369013426299748362)) (node (lf 1126004372998078618) (lf 1080990367493259366) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853205) (lf 806229005626982420) (lf 14832853205) (lf 14832853205)) (node (lf 1693423836756623416) (lf 8781587004781436207116) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 8412526037914533249156) (lf 810734803673841694) (lf 1071964470836232234) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 7084387488397454164012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 107764152565802) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841401) (lf 8707655914397899292686) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1138823) (lf 3195163) (lf 8781442893991406600212) (lf 1138823)) (node (lf 131403519221903) (lf 878304193998700596) (lf 14898937916) (lf 131403519221903)) (node (lf 7449747535) (lf 8855464075059188760628) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368015970476) (lf 16577593424) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 927828394254614662) (lf 3244363) (lf 7305793443383040573466) (lf 927828394254614662)) (node (lf 1098979476296319124) (lf 1144024269602144328) (lf 122060555403356) (lf 1098979476296319124)) (node (lf 14967038163) (lf 135804584968243) (lf 14967038163) (lf 14967038163)) (node (lf 2007251) (lf 8707601870102859120652) (lf 2007251) (lf 2007251))) (node (node (lf 1302559) (lf 3424633) (lf 9445615761434799013924) (lf 1302559)) (node (lf 11658900736126696718380) (lf 1144052853146370172) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 105785658228184424395685918) (lf 12013699092) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114816747) (lf 6051198666989325418510) (lf 17114816747) (lf 17114816747))) (node (node (lf 10920724719606218145828) (lf 1134993976845107230) (lf 14764703786) (lf 10920724719606218145828)) (node (lf 8486430125394151096454) (lf 9371846803936382615596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497681061) (lf 1112496871911751728) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926621089889) (lf 107761669537806) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 8707754996888236507156) (lf 4630683653)) (node (lf 4362477615) (lf 1135006070465912884) (lf 8781587035567761784900) (lf 4362477615)) (node (lf 14966972559) (lf 9150666026733141884986) (lf 14966972559) (lf 14966972559)) (node (lf 132507192058031) (lf 15972810803) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161240211) (lf 3424599) (lf 8707800036183045177370) (lf 14161240211)) (node (lf 1466535) (lf 1035945575126450262) (lf 1466535) (lf 1466535)) (node (lf 123159665344712) (lf 1112503466565697548) (lf 123159665344712) (lf 123159665344712)) (node (lf 8121131093) (lf 7305703363693911605260) (lf 8121131093) (lf 8121131093))) (node (node (lf 1581215) (lf 3473791) (lf 122056797306916) (lf 1581215)) (node (lf 12819325103) (lf 1135039055815114776) (lf 12819325103) (lf 12819325103)) (node (lf 1843297) (lf 936847139119169562) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 8191048001141289992206) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 90068884478223274941366282) (lf 1116999921246863400) (lf 1071953475719888944) (lf 90068884478223274941366282)) (node (lf 647235) (lf 9372062976718496792620) (lf 647235) (lf 647235)) (node (lf 127008828350631) (lf 1062946276330856496) (lf 127008828350631) (lf 127008828350631)) (node (lf 141304224751809) (lf 9445669792535699652622) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1630343) (lf 3408183) (lf 130851816718356) (lf 1630343)) (node (lf 106114751783081) (lf 1116999922454822970) (lf 8191291226307494019142) (lf 106114751783081)) (node (lf 1728595) (lf 9372081002112122585152) (lf 1728595) (lf 1728595)) (node (lf 70926084202545) (lf 8190993956846249820172) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14429642899) (lf 3490145) (lf 9445804907121590779930) (lf 14429642899)) (node (lf 3825541145) (lf 1117015865977405536) (lf 3825541145) (lf 3825541145)) (node (lf 14832853147) (lf 806241099852414990) (lf 14832853147) (lf 14832853147)) (node (lf 16443547829) (lf 8191237151226128269324) (lf 16443547829) (lf 16443547829))) (node (node (lf 88253503491431971867082756) (lf 117660831105048) (lf 1071953475719790634) (lf 88253503491431971867082756)) (node (lf 17248559295) (lf 8855301938875533361192) (lf 17248559295) (lf 17248559295)) (node (lf 17248821471) (lf 98417297031204) (lf 17248821471) (lf 17248821471)) (node (lf 115457138711704186634616894) (lf 882783596853936142) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 26941055082509) (lf 1035935128222482476) (lf 114361021104176) (lf 26941055082509)) (node (lf 1695883) (lf 9298113871936450363438) (lf 1695883) (lf 1695883)) (node (lf 16846266603) (lf 130853897093180) (lf 16846266603) (lf 16846266603)) (node (lf 3260675) (lf 7231817312605183361044) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 155655) (lf 3178773) (lf 990873288056324116) (lf 155655)) (node (lf 26941189349391) (lf 1026916381881040942) (lf 1071964470836232252) (lf 26941189349391)) (node (lf 15906513101) (lf 8265006135112823734324) (lf 15906513101) (lf 15906513101)) (node (lf 139104127639725) (lf 16577511494) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1155085) (lf 3227973) (lf 10335109146) (lf 1155085)) (node (lf 1466515) (lf 1135012668542779456) (lf 8707854109065387671632) (lf 1466515)) (node (lf 14832804037) (lf 9372063005305799114848) (lf 14832804037) (lf 14832804037)) (node (lf 1153054011731837104) (lf 8707556834106585333772) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14698143899) (lf 3342703) (lf 882795691481989156) (lf 14698143899)) (node (lf 68723839311931) (lf 1117024658312331376) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980386013) (lf 98416223141908) (lf 16980386013) (lf 16980386013)) (node (lf 1153058410315284664) (lf 8707854071681992327180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3154452519) (lf 864777999202385950) (lf 999907975236206634) (lf 3154452519)) (node (lf 7822338331541218279556) (lf 9371783753541599313964) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8634112179769926238370) (lf 114361222430762) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808625) (lf 891790796243042318) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1204363) (lf 3326235) (lf 1071938082557100052) (lf 1204363)) (node (lf 1071961176731410598) (lf 954870335466537012) (lf 1153052355081388092) (lf 1071961176731410598)) (node (lf 5302181903) (lf 9372026952319524274228) (lf 5302181903) (lf 5302181903)) (node (lf 69826572574823) (lf 999920069864292403) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3288457229) (lf 3178833) (lf 107762474844186) (lf 3288457229)) (node (lf 466967) (lf 1026937272601968724) (lf 129757136912476) (lf 466967)) (node (lf 14430036119) (lf 1112467182681440268) (lf 14430036119) (lf 14430036119)) (node (lf 2023635) (lf 76969840820236) (lf 2023635) (lf 2023635))) (node (node (lf 10671579287) (lf 3539321) (lf 108862657576996) (lf 10671579287)) (node (lf 4362592287) (lf 837768490630152216) (lf 4362592287) (lf 4362592287)) (node (lf 140202833862815) (lf 806234503587856410) (lf 140202833862815) (lf 140202833862815)) (node (lf 9372081034554964132026) (lf 7231790287708884205582) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1333096279248805926) (lf 878296496611885096) (lf 1062971565098647594) (lf 1333096279248805926)) (node (lf 44535120453701) (lf 9150593961442522431532) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497435301) (lf 936845484885434416) (lf 130307497435301) (lf 130307497435301)) (node (lf 116061638510497148659695680) (lf 7674737325460087685134) (lf 116061638510497148659695680) (lf 116061638510497148659695680)))) (node (node (node (lf 1351813) (lf 3326251) (lf 114359142055956) (lf 1351813)) (node (lf 3288703017) (lf 900827140340645946) (lf 8707854102468317904964) (lf 3288703017)) (node (lf 6510223439) (lf 9298059838636526469184) (lf 6510223439) (lf 6510223439)) (node (lf 140203773255855) (lf 17181335680) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10182981044251920580612) (lf 3178845) (lf 120956614574106) (lf 10182981044251920580612)) (node (lf 2023615) (lf 1135024763170685014) (lf 2023615) (lf 2023615)) (node (lf 136354475966664) (lf 9396215820) (lf 136354475966664) (lf 136354475966664)) (node (lf 8389566517) (lf 96766418878476) (lf 8389566517) (lf 8389566517))) (node (node (lf 15033958558) (lf 3211649) (lf 130852890460196) (lf 15033958558)) (node (lf 17114325167) (lf 9298059819944828796958) (lf 17114325167) (lf 17114325167)) (node (lf 70925010313297) (lf 999883785980239898) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527069) (lf 738668407033200654) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1417261) (lf 878297596391964716) (lf 8191237171017337569328) (lf 1417261)) (node (lf 745539) (lf 9150395804158429397038) (lf 745539) (lf 745539)) (node (lf 1108012517094375590) (lf 107756703416371) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141303956250849) (lf 8781641049076476379150) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 738675004102967322) (lf 13355901063)) (node (lf 132503030833321) (lf 1144021520219095098) (lf 8191345269503022563398) (lf 132503030833321)) (node (lf 14430150867) (lf 9372026963314640552008) (lf 14430150867) (lf 14430150867)) (node (lf 62129722499121) (lf 9445372553860781031436) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 963857191810515078) (lf 3457381) (lf 891802890870800420) (lf 963857191810515078)) (node (lf 12416622761) (lf 1144037463741677664) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 882803942785318926) (lf 14698569883) (lf 14698569883)) (node (lf 1040503) (lf 9445615748240659480588) (lf 1040503) (lf 1040503))) (node (node (lf 88255274414894044227608580) (lf 125357412614168) (lf 120952453562410) (lf 88255274414894044227608580)) (node (lf 1153027620231119024) (lf 7084333445201925619756) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 141302345474257) (lf 1112503468176310308) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304358887647) (lf 999877188910399502) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 59926672416781) (lf 1116999921515298860) (lf 8191345257408394657840) (lf 59926672416781)) (node (lf 1794187) (lf 9371972905825460846638) (lf 1794187) (lf 1794187)) (node (lf 68727060930667) (lf 1112503470323793988) (lf 68727060930667) (lf 68727060930667)) (node (lf 3416479) (lf 84672327663636) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548883) (lf 3326229) (lf 1071938082556952596) (lf 548883)) (node (lf 61026184060943) (lf 1080959575597277230) (lf 999907975236206652) (lf 61026184060943)) (node (lf 13758931085) (lf 9371810779537410097204) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091565) (lf 990906279244038224) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080497671) (lf 3162439) (lf 8117360110635189665818) (lf 2080497671)) (node (lf 64325524299797) (lf 954873085252239432) (lf 8707863116264642429008) (lf 64325524299797)) (node (lf 14295802005) (lf 9298276037806919712880) (lf 14295802005) (lf 14295802005)) (node (lf 1153054011597390000) (lf 6493992581253686394892) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1269901) (lf 3359091) (lf 1062939679261163556) (lf 1269901)) (node (lf 35738221977645) (lf 1144046255204073483) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701915) (lf 98416223289364) (lf 69825498701915) (lf 69825498701915)) (node (lf 8389615707) (lf 8781650055176219508748) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745435815) (lf 963877533244899358) (lf 1153030364848504874) (lf 11745435815)) (node (lf 1630279) (lf 8855301941074556616748) (lf 1630279) (lf 1630279)) (node (lf 55531981545509) (lf 1466410) (lf 55531981545509) (lf 55531981545509)) (node (lf 70927023743041) (lf 9529950222) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1597587) (lf 3227941) (lf 8191237155624174780436) (lf 1597587)) (node (lf 1071961176664227982) (lf 1026919680415924276) (lf 108864805060676) (lf 1071961176664227982)) (node (lf 14027448519) (lf 8855301948771138011194) (lf 14027448519) (lf 14027448519)) (node (lf 61030076833839) (lf 1062970470351863900) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 149536802717708) (lf 3293521) (lf 8117459189826991996954) (lf 149536802717708)) (node (lf 319511) (lf 1117009265149542484) (lf 129757271130206) (lf 319511)) (node (lf 16711868629) (lf 806241099718197260) (lf 16711868629) (lf 16711868629)) (node (lf 2056371) (lf 990868890009813004) (lf 2056371) (lf 2056371))) (node (node (lf 10671546511) (lf 3391869) (lf 114360215797796) (lf 10671546511)) (node (lf 8523341883) (lf 1035933474257109016) (lf 8523341883) (lf 8523341883)) (node (lf 140202699579551) (lf 792718200235491354) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889492541) (lf 81373390077966) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11879653543) (lf 900827139132686376) (lf 17180917802) (lf 11879653543)) (node (lf 1646791) (lf 8855464070661142249516) (lf 1646791) (lf 1646791)) (node (lf 1062975421309026468) (lf 990890336124108848) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 141304359002337) (lf 8707754993589701623822) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 8191345242015231868948) (lf 11074183301)) (node (lf 4362477609) (lf 1008908580441292858) (lf 8707863109667572662340) (lf 4362477609)) (node (lf 101553901350691461298487368) (lf 9298167925027583557696) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 9372026984762365821102) (lf 5682236762817187397644) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14295408787) (lf 3293533) (lf 8707863086577828479002) (lf 14295408787)) (node (lf 9076653869361316282518) (lf 1026943873429831776) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255168603) (lf 1112519959240359948) (lf 8255168603) (lf 8255168603)) (node (lf 16980582645) (lf 891789696731414540) (lf 16980582645) (lf 16980582645))) (node (node (lf 15235063971) (lf 107213926793240) (lf 96761050169386) (lf 15235063971)) (node (lf 70922862567473) (lf 8412490009113151242280) (lf 70922862567473) (lf 70922862567473)) (node (lf 15101321437) (lf 16577151002) (lf 15101321437) (lf 15101321437)) (node (lf 1153060609606910172) (lf 7305649321597894688782) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 59926672416811) (lf 864785695783780396) (lf 7674737344151785357360) (lf 59926672416811)) (node (lf 1695949) (lf 9150422825756193669166) (lf 1695949) (lf 1695949)) (node (lf 7449976939) (lf 120952453562419) (lf 7449976939) (lf 7449976939)) (node (lf 9482770506747171700960) (lf 8781650056275731136526) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 13422870660) (lf 3277117) (lf 7674584209669826576410) (lf 13422870660)) (node (lf 1080961229026328744) (lf 954870336271843392) (lf 9445723866517553774662) (lf 1080961229026328744)) (node (lf 8043744303020015894674) (lf 9298239993616737894484) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161132323012656) (lf 7305577262904345001996) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1261038683667218452) (lf 3424615) (lf 1062939679261016100) (lf 1261038683667218452)) (node (lf 16711622825) (lf 1080989262411497539) (lf 16711622825) (lf 16711622825)) (node (lf 53332555817045) (lf 990890333842407438) (lf 53332555817045) (lf 53332555817045)) (node (lf 2089207) (lf 108861046964236) (lf 2089207) (lf 2089207))) (node (node (lf 99517413531813) (lf 136352529055768) (lf 130849266171946) (lf 99517413531813)) (node (lf 1614019) (lf 8855220876281263800364) (lf 1614019) (lf 1614019)) (node (lf 1843409) (lf 12013830180) (lf 1843409) (lf 1843409)) (node (lf 140204578824383) (lf 1152999578522697742) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 59927477723149) (lf 1144021519279570988) (lf 9445723854422925869104) (lf 59927477723149)) (node (lf 5436448837) (lf 9372026949020989390894) (lf 5436448837) (lf 5436448837)) (node (lf 68727060930605) (lf 13154803780) (lf 68727060930605) (lf 68727060930605)) (node (lf 3383707) (lf 738671706776043540) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 3473689) (lf 8117360107336654782484) (lf 1138821)) (node (lf 97318524477583) (lf 1135002772938129454) (lf 999913472794427452) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 9298122882434240004148) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 1112511167710609488) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5301985295) (lf 3293511) (lf 8781442897289941483546) (lf 5301985295)) (node (lf 101716973625493) (lf 1080973874818842696) (lf 140751448047696) (lf 101716973625493)) (node (lf 52232641470535) (lf 135800021213210) (lf 52232641470535) (lf 52232641470535)) (node (lf 111830139851395718072385586) (lf 7674584201973245181964) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1810581) (lf 3539315) (lf 7674728330355460833316) (lf 1810581)) (node (lf 11658630518499585720364) (lf 1135043454868357240) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 69825364418591) (lf 936830091722645524) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114833147) (lf 140746884644876) (lf 17114833147) (lf 17114833147))) (node (node (lf 11745419399) (lf 1035935127282958366) (lf 1062963868517138474) (lf 11745419399)) (node (lf 98531217821735768159698950) (lf 8265042159511796252716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13134604257418382426180) (lf 135805658841130) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70926889590849) (lf 7305793436785970806798) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1409392645) (lf 3375401) (lf 7674737328758622568468) (lf 1409392645)) (node (lf 3288719405) (lf 1080971125033140276) (lf 8117504248913009967172) (lf 3288719405)) (node (lf 14966972615) (lf 9298122885732774887482) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 16577708126) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570207763) (lf 3391829) (lf 9445624763136495632410) (lf 5570207763)) (node (lf 1515687) (lf 1144030866671910996) (lf 9445795937305731367006) (lf 1515687)) (node (lf 15101239497) (lf 1112496869495832588) (lf 15101239497) (lf 15101239497)) (node (lf 9224480056518695862450) (lf 1071933684510441484) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14966841503) (lf 3359103) (lf 8191345250811324891172) (lf 14966841503)) (node (lf 12953575611) (lf 1117015860944044056) (lf 12953575611) (lf 12953575611)) (node (lf 9371954918371161194654) (lf 882803943590625306) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 114852675792889672658419772) (lf 7231817309306648477710) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12416589993) (lf 1026913083346157608) (lf 891809487940714544) (lf 12416589993)) (node (lf 1712329) (lf 9150666019036560490540) (lf 1712329) (lf 1712329)) (node (lf 1892455) (lf 1112511165563125808) (lf 1892455) (lf 1892455)) (node (lf 141304358969537) (lf 8191291195521168441358) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4764852231) (lf 3473717) (lf 122055723565076) (lf 4764852231)) (node (lf 91882494649641645491191848) (lf 1035935129162006586) (lf 140750642741316) (lf 91882494649641645491191848)) (node (lf 1080978823360118984) (lf 9298239982621621616704) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 70926084202605) (lf 7231763265011608305676) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2080579607) (lf 3277151) (lf 130852219371546) (lf 2080579607)) (node (lf 8120639541) (lf 1080987065200279648) (lf 8120639541) (lf 8120639541)) (node (lf 104576584825608357357961242) (lf 806229005224329230) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980549861) (lf 1152998479011217420) (lf 16980549861) (lf 16980549861))) (node (node (lf 29140078370853) (lf 107214866432024) (lf 990888681219162154) (lf 29140078370853)) (node (lf 11806492703664705601592) (lf 8855220874082240544808) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 17248821471) (lf 1071955127940530202) (lf 17248821471) (lf 17248821471)) (node (lf 70927023824991) (lf 90169483231246) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 33538124898317) (lf 1008900883859898412) (lf 8707755012281399296048) (lf 33538124898317)) (node (lf 1679499) (lf 8855301942174068244526) (lf 1679499) (lf 1679499)) (node (lf 7449960491) (lf 491571) (lf 7449960491) (lf 7449960491)) (node (lf 9482770504547611443392) (lf 8781713106670514438158) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 13423149188) (lf 3375425) (lf 8707601877799440515098) (lf 13423149188)) (node (lf 1466419) (lf 1008913531800387648) (lf 9445732873716808532038) (lf 1466419)) (node (lf 64327672045637) (lf 9372026971011221946454) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419363537) (lf 8781316788803793485836) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 50031738707987) (lf 3244397) (lf 7231916400593078714404) (lf 50031738707987)) (node (lf 67624059232299) (lf 1135032459752079460) (lf 67624059232299) (lf 67624059232299)) (node (lf 12839492374438441861196) (lf 9530433550) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1693423836756623476) (lf 8117504218126684389388) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 125905692565637) (lf 139651063988248) (lf 990899676335603754) (lf 125905692565637)) (node (lf 1613893) (lf 8264952087519248678956) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 98418102239274) (lf 7181475939) (lf 7181475939)) (node (lf 9445881521099733975230) (lf 7674638246268285353998) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 130303739076749) (lf 878304193596047406) (lf 130853695766576) (lf 130303739076749)) (node (lf 6241755205) (lf 7822257255745224917044) (lf 6241755205) (lf 6241755205)) (node (lf 110016382146554406048989228) (lf 1071964475467087940) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3260685) (lf 8117306064141126238228) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 286725) (lf 3244303) (lf 882786895388819476) (lf 286725)) (node (lf 129753983254668) (lf 963877534318641198) (lf 999906875724562492) (lf 129753983254668)) (node (lf 7315496973) (lf 9297996781644673400884) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091627) (lf 1112510067527876678) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155211) (lf 3547567) (lf 891797393312661530) (lf 1155211)) (node (lf 1482931) (lf 1080971125838446656) (lf 9445795924111591833670) (lf 1482931)) (node (lf 14832804051) (lf 9298240000213807661152) (lf 14832804051) (lf 14832804051)) (node (lf 132507057660081) (lf 7674539165976971395084) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 85232590957989897410068490) (lf 3260783) (lf 96768029491236) (lf 85232590957989897410068490)) (node (lf 137451504287898) (lf 1117019164512288870) (lf 137451504287898) (lf 137451504287898)) (node (lf 16980353243) (lf 693635714461679636) (lf 16980353243) (lf 16980353243)) (node (lf 17249018101) (lf 9445669791436188024844) (lf 17249018101) (lf 17249018101))) (node (node (lf 8412526040113556504708) (lf 878300893987373086) (lf 1153029265336860714) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 8264979109117012951084) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772475619) (lf 135802839924778) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841393) (lf 8781442890692871716878) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1204359) (lf 3244315) (lf 882786895388966932) (lf 1204359)) (node (lf 131403384938639) (lf 864790093830291508) (lf 15838576700) (lf 131403384938639)) (node (lf 5436465167) (lf 9298194940028278063156) (lf 5436465167) (lf 5436465167)) (node (lf 9298226494919463764140) (lf 1062963873282097232) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 927837190347636870) (lf 3260747) (lf 7674728324857902694426) (lf 927837190347636870)) (node (lf 9002839869819446395028) (lf 963886881576763476) (lf 8707863122861712195676) (lf 9002839869819446395028)) (node (lf 14430134471) (lf 135805658841139) (lf 14430134471) (lf 14430134471)) (node (lf 2007219) (lf 8781388846397831544844) (lf 2007219) (lf 2007219))) (node (node (lf 52228882915343) (lf 3449251) (lf 7674737337554715590692) (lf 52228882915343)) (node (lf 1564735) (lf 1144052856904466556) (lf 1564735) (lf 1564735)) (node (lf 140202833862875) (lf 1062930883168067604) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114816731) (lf 666610812995141646) (lf 17114816731) (lf 17114816731))) (node (node (lf 10920724719606218145828) (lf 1135014319085289502) (lf 1062970465587003434) (lf 10920724719606218145828)) (node (lf 8486466154191170060422) (lf 9371900847131911159852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 125909316706469) (lf 891809487940640816) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926621089857) (lf 8707745986390446866446) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 8781541973183208931348) (lf 4630814725)) (node (lf 62126769446959) (lf 1135014320561684532) (lf 9445669822222513602628) (lf 62126769446959)) (node (lf 16040714383) (lf 9298239979323086733370) (lf 16040714383) (lf 16040714383)) (node (lf 140203907735727) (lf 15973376110) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 8781587012478017601562) (lf 7748434236364146507923)) (node (lf 1466519) (lf 1080981571400237142) (lf 1466519) (lf 1466519)) (node (lf 136354475983060) (lf 1112511163147206668) (lf 136354475983060) (lf 136354475983060)) (node (lf 8121131061) (lf 7674638245168773726220) (lf 8121131061) (lf 8121131061))) (node (node (lf 1843359) (lf 3506559) (lf 8707863092075386617892) (lf 1843359)) (node (lf 12819325087) (lf 1144046255204073496) (lf 12819325087) (lf 12819325087)) (node (lf 53332690051153) (lf 1112503467505221658) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224719085) (lf 84671925010446) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 90068884532267570048622602) (lf 1135014319756378152) (lf 7305793455477668479024) (lf 90068884532267570048622602)) (node (lf 745551) (lf 9372080991117006307372) (lf 745551) (lf 745551)) (node (lf 131407143297191) (lf 1062947930162167856) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224686305) (lf 8191345238716696985614) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 140747421515796) (lf 10134610055)) (node (lf 132503030849705) (lf 1135009370007896122) (lf 114362497499206) (lf 132503030849705)) (node (lf 5839167571) (lf 8412724213885960978504) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 78074720927756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546503) (lf 3514795) (lf 792723697592254500) (lf 10671546503)) (node (lf 8120639529) (lf 1135030260728823904) (lf 8120639529) (lf 8120639529)) (node (lf 14967070931) (lf 1112485874513608718) (lf 14967070931) (lf 14967070931)) (node (lf 16443416757) (lf 107761535320076) (lf 16443416757) (lf 16443416757))) (node (node (lf 88255274414894044227608610) (lf 123154631229464) (lf 107756703416362) (lf 88255274414894044227608610)) (node (lf 12953526449) (lf 9298167911833444024360) (lf 12953526449) (lf 12953526449)) (node (lf 15101305041) (lf 882803944261713956) (lf 15101305041) (lf 15101305041)) (node (lf 141304358985967) (lf 891790796242894862) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 59926672416805) (lf 1080958477897957420) (lf 8707800048277673082928) (lf 59926672416805)) (node (lf 1794243) (lf 8855446057362144362542) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 135805658841148) (lf 16040943843) (lf 16040943843)) (node (lf 3293443) (lf 7305604288900155785236) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286727) (lf 3227925) (lf 999880487445282836) (lf 286727)) (node (lf 61026184060971) (lf 1026927929101942830) (lf 1153029265336860732) (lf 61026184060971)) (node (lf 14027432077) (lf 8486367063997741006900) (lf 14027432077) (lf 14027432077)) (node (lf 139104396091621) (lf 1062958375723958342) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797121270128132100) (lf 3260741) (lf 7231916395095520575514) (lf 9887797121270128132100)) (node (lf 1482805) (lf 1135014321366990912) (lf 8781641085360360095824) (lf 1482805)) (node (lf 16443482325) (lf 9372081019704308629600) (lf 16443482325) (lf 16443482325)) (node (lf 1085498367919390896) (lf 8781343810401557757964) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14698373275) (lf 3441009) (lf 891802890870947876) (lf 14698373275)) (node (lf 33539064504365) (lf 1117024662070427760) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353237) (lf 135799618486292) (lf 16980353237) (lf 16980353237)) (node (lf 2056315) (lf 8781641047976964751372) (lf 2056315) (lf 2056315))) (node (node (lf 6912548903) (lf 878307491057238046) (lf 13288128554) (lf 6912548903)) (node (lf 8412634141899923931268) (lf 7379562415175108132908) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 135803645329450) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 936826793187835918) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1335435) (lf 3359007) (lf 7305793440084505690132) (lf 1335435)) (node (lf 1071953480082833550) (lf 963877534721294388) (lf 7674737355146901635140) (lf 1071953480082833550)) (node (lf 7449862223) (lf 7896071256936496496698) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 14764703795) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 5435940877) (lf 3211601) (lf 8781532969282489057306) (lf 5435940877)) (node (lf 417831) (lf 1026937276360065108) (lf 130856648556636) (lf 417831)) (node (lf 9076798001593970114710) (lf 1112470481216372748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023603) (lf 882782497342308364) (lf 2023603) (lf 2023603))) (node (node (lf 10671579279) (lf 3187075) (lf 8707755005684329529380) (lf 10671579279)) (node (lf 8523358271) (lf 1116991671687872536) (lf 8523358271) (lf 8523358271)) (node (lf 140202699612319) (lf 84665818234906) (lf 140202699612319) (lf 140202699612319)) (node (lf 2072701) (lf 7305577264003856629774) (lf 2072701) (lf 2072701))) (node (node (lf 1333096279248805924) (lf 878297596123529256) (lf 1071978764487606314) (lf 1333096279248805924)) (node (lf 1477224663142154308) (lf 9298167914032467279916) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 134705543946405) (lf 936847140595564592) (lf 134705543946405) (lf 134705543946405)) (node (lf 116061638510497148122693696) (lf 8117459183229922230286) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1613957) (lf 3440943) (lf 8707800032884510294036) (lf 1613957)) (node (lf 4362477613) (lf 954865384912748602) (lf 8781641078763290329156) (lf 4362477613)) (node (lf 6510223433) (lf 8855401031261475225664) (lf 6510223433) (lf 6510223433)) (node (lf 9372026984762366017742) (lf 17180917879) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10182981059645083369476) (lf 3195229) (lf 8707854079378573721626) (lf 10182981059645083369476)) (node (lf 1368215) (lf 1135024766928781398) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 16577036300) (lf 1794139) (lf 1794139)) (node (lf 7852564565) (lf 8707655913298387664908) (lf 7852564565) (lf 7852564565))) (node (node (lf 1335331) (lf 3309953) (lf 140748495257636) (lf 1335331)) (node (lf 17114325151) (lf 8855446048566051340318) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 999883787658313754) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445872513900345131228) (lf 6493992582353198022670) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 26941055131685) (lf 878300894926897196) (lf 107763951239216) (lf 26941055131685)) (node (lf 876611) (lf 9297969756748374245422) (lf 876611) (lf 876611)) (node (lf 1108016365720617126) (lf 107764152565820) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 141303956250817) (lf 9445723835731228196878) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 6493992588950267789338) (lf 13356032135)) (node (lf 132504104607917) (lf 900825487919087680) (lf 120959567364166) (lf 132504104607917)) (node (lf 14295916691) (lf 9298276015816687157320) (lf 14295916691) (lf 14295916691)) (node (lf 70926083956785) (lf 6051198665889813790732) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1261038683667218452) (lf 3539301) (lf 936838887815594020) (lf 1261038683667218452)) (node (lf 16711622837) (lf 1035953267949748324) (lf 16711622837) (lf 16711622837)) (node (lf 16846119067) (lf 1112497969141694478) (lf 16846119067) (lf 16846119067)) (node (lf 974951) (lf 7674737324360576057356) (lf 974951) (lf 974951))) (node (node (lf 95119098552483) (lf 126456924258328) (lf 122052099407914) (lf 95119098552483)) (node (lf 1597507) (lf 7379481350381815316524) (lf 1597507) (lf 1597507)) (node (lf 15101305041) (lf 990890335318802468) (lf 15101305041) (lf 15101305041)) (node (lf 141304358887615) (lf 9529802766) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 33538124849165) (lf 1135001673426501676) (lf 120958090969136) (lf 33538124849165)) (node (lf 1925259) (lf 9150620984139798331438) (lf 1925259) (lf 1925259)) (node (lf 68726792478821) (lf 990899682174271556) (lf 68726792478821) (lf 68726792478821)) (node (lf 3449251) (lf 8781343814799604269076) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548899) (lf 3375385) (lf 7231916391796985692180) (lf 548899)) (node (lf 61026049810471) (lf 1080971124630487086) (lf 13288128572) (lf 61026049810471)) (node (lf 15906611405) (lf 8855337974269622157364) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590605) (lf 1112510068198965328) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154239495) (lf 3211591) (lf 8191147086930162090010) (lf 3154239495)) (node (lf 93091568025198314593337380) (lf 963880284506996808) (lf 8781650092559614853200) (lf 93091568025198314593337380)) (node (lf 16443416725) (lf 9372063014101892137072) (lf 16443416725) (lf 16443416725)) (node (lf 958547) (lf 738667308729532428) (lf 958547) (lf 958547))) (node (node (lf 1810587) (lf 3391859) (lf 1071946878650122276) (lf 1810587)) (node (lf 68723839311925) (lf 1144046256076603504) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701911) (lf 882803943187972116) (lf 69825498701911) (lf 69825498701911)) (node (lf 8389615675) (lf 9445732841830971326476) (lf 8389615675) (lf 8389615675))) (node (node (lf 11342766215) (lf 1008913529518686238) (lf 990906273405468714) (lf 11342766215)) (node (lf 56630687899719) (lf 9150449846254446313516) (lf 56630687899719) (lf 56630687899719)) (node (lf 64328745918533) (lf 2023466) (lf 64328745918533) (lf 64328745918533)) (node (lf 70927023611969) (lf 1062927584633257998) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1597603) (lf 3260709) (lf 107762072190996) (lf 1597603)) (node (lf 1450033) (lf 1026927929504596020) (lf 8707755023276515573828) (lf 1450033)) (node (lf 14966989007) (lf 9298023806540972556346) (lf 14966989007) (lf 14966989007)) (node (lf 69826438324271) (lf 1112518865097424988) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1204243) (lf 3342673) (lf 8191246166121964421146) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 1117009268907638868) (lf 130856782774366) (lf 93696104730989123072213014)) (node (lf 15101255881) (lf 1112485874379390988) (lf 15101255881) (lf 15101255881)) (node (lf 1859795) (lf 999876089398771724) (lf 1859795) (lf 1859795))) (node (node (lf 14966579351) (lf 3416479) (lf 8707800041680603316260) (lf 14966579351)) (node (lf 4228243487) (lf 1135017065582231576) (lf 4228243487) (lf 4228243487)) (node (lf 140202699514015) (lf 806241100657721370) (lf 140202699514015) (lf 140202699514015)) (node (lf 70926889361469) (lf 8781316789903305113614) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 101716705222821) (lf 954870334661230632) (lf 1071986461069115434) (lf 101716705222821)) (node (lf 14027399365) (lf 9150611975841031946284) (lf 14027399365) (lf 14027399365)) (node (lf 1099004218327990436) (lf 1112510066051481648) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 141304359002305) (lf 8781541969884674048014) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 120956211920916) (lf 13221666949)) (node (lf 62126769446953) (lf 1008913531397734458) (lf 8781650085962545086532) (lf 62126769446953)) (node (lf 132506252353737) (lf 9371954901322555981888) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372026984762097385646) (lf 6051171644292049518604) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14295670933) (lf 3342685) (lf 8781650062872800903194) (lf 14295670933)) (node (lf 1515577) (lf 1035951068926492768) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 1153057303689166860) (lf 6376087579) (lf 6376087579)) (node (lf 16712114405) (lf 9395732492) (lf 16712114405) (lf 16712114405))) (node (node (lf 1017911383462019235) (lf 107214061027352) (lf 882802288551657514) (lf 1017911383462019235)) (node (lf 70922862534705) (lf 6641611585233067819048) (lf 70922862534705) (lf 70922862534705)) (node (lf 123710025212113) (lf 1062947928685772826) (lf 123710025212113) (lf 123710025212113)) (node (lf 1139548161054703836) (lf 7674584203072756809742) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33538124898341) (lf 878307491996762156) (lf 8117459201921619902512) (lf 33538124898341)) (node (lf 1679555) (lf 9297996778346138517550) (lf 1679555) (lf 1679555)) (node (lf 7315742763) (lf 120958292295740) (lf 7315742763) (lf 7315742763)) (node (lf 9482770506747171700928) (lf 129751902421006) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 109962438164612) (lf 3309885) (lf 8117306067439661121562) (lf 109962438164612)) (node (lf 1080969475564880044) (lf 963875882702389312) (lf 122059079008326) (lf 1080969475564880044)) (node (lf 1744981) (lf 9372026969911710318676) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 7674512144379207122956) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 153935386189846) (lf 3457383) (lf 1071946878649974820) (lf 153935386189846)) (node (lf 1116998273120764072) (lf 1080989267981631588) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 68725987057749) (lf 1112510063769780238) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023655) (lf 8707754992490189996044) (lf 2023655) (lf 2023655))) (node (node (lf 125905692598437) (lf 138547794247704) (lf 140746078781482) (lf 125905692598437)) (node (lf 1630403) (lf 9371729710346070769708) (lf 1630403) (lf 1630403)) (node (lf 2105569) (lf 16577232932) (lf 2105569) (lf 2105569)) (node (lf 140203773386943) (lf 792711603769704462) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 97318390243469) (lf 810743599766863918) (lf 122057602613296) (lf 97318390243469)) (node (lf 6241787981) (lf 9298276001523035996206) (lf 6241787981) (lf 6241787981)) (node (lf 68726792429613) (lf 16577495108) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178765) (lf 7231862348601457147924) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204357) (lf 3490073) (lf 8191147083631627206676) (lf 1204357)) (node (lf 131403519221927) (lf 1135014320159031342) (lf 13959299132) (lf 131403519221927)) (node (lf 1695823) (lf 8412724202890844700724) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 13959299123) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81605370723245044522893318) (lf 3457353) (lf 882790193923850266) (lf 81605370723245044522893318)) (node (lf 134702591025301) (lf 1117002668079775816) (lf 8781713142954398154832) (lf 134702591025301)) (node (lf 12618104422856248672278) (lf 16576307242) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023669) (lf 8117306059743079727116) (lf 2023669) (lf 2023669))) (node (node (lf 1810573) (lf 3252619) (lf 8191237164420267802660) (lf 1810573)) (node (lf 95509714830349899919687724) (lf 1135043458626453624) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 105785658228184424664186958) (lf 936847138716516372) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599019) (lf 8781713105571002810380) (lf 16980599019) (lf 16980599019))) (node (node (lf 15503581351) (lf 1080971123556745246) (lf 1071971067906097194) (lf 15503581351)) (node (lf 127008023060679) (lf 8412616112101741101100) (lf 127008023060679) (lf 127008023060679)) (node (lf 13134604257418382426148) (lf 96761050193968) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926889525345) (lf 7674728318260832927758) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2483134469) (lf 3424553) (lf 8117459186528457113620) (lf 2483134469)) (node (lf 35737416622121) (lf 1116991672963498036) (lf 8191291225207982391364) (lf 35737416622121)) (node (lf 16040714439) (lf 8855446063959214129210) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332567638062) (lf 15838576691) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10134659219) (lf 3490133) (lf 8117504225823265783834) (lf 10134659219)) (node (lf 1515671) (lf 1008923977362178134) (lf 130857722298476) (lf 1515671)) (node (lf 16711950549) (lf 891789696731340812) (lf 16711950549) (lf 16711950549)) (node (lf 2007157) (lf 1152998479011069964) (lf 2007157) (lf 2007157))) (node (node (lf 122606218076303) (lf 3383707) (lf 120957285662756) (lf 122606218076303)) (node (lf 12953575599) (lf 1144037459110920216) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161129118) (lf 1112496870435356698) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658288700) (lf 7305604285601620901902) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 828759099802173604) (lf 1026927928699289640) (lf 936845484885508144) (lf 828759099802173604)) (node (lf 647245) (lf 9298239971626505338924) (lf 647245) (lf 647245)) (node (lf 61029808365639) (lf 11811577904) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358904001) (lf 114358739402766) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1171591) (lf 3506485) (lf 8781650059574266019860) (lf 1171591)) (node (lf 97318524526761) (lf 1080966174479351866) (lf 8781713136357328388164) (lf 97318524526761)) (node (lf 1080987069898670284) (lf 9372026958916594040896) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856946257) (lf 7305550241306580729868) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838675991) (lf 3318163) (lf 140747824168986) (lf 5838675991)) (node (lf 4362543145) (lf 1080987063388209219) (lf 4362543145) (lf 4362543145)) (node (lf 14967087323) (lf 806234502782550030) (lf 14967087323) (lf 14967087323)) (node (lf 16980549845) (lf 7305793435686459179020) (lf 16980549845) (lf 16980549845))) (node (node (lf 55528357437477) (lf 105562444922904) (lf 999895880608120874) (lf 55528357437477)) (node (lf 11806492703664705601584) (lf 9150368779262130241576) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1843423) (lf 1112519960179884058) (lf 1843423) (lf 1843423)) (node (lf 70927023726687) (lf 8781388847497343172622) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 59927477723179) (lf 1008913530458210348) (lf 8781541988576371720240) (lf 59927477723179)) (node (lf 1695939) (lf 9298023799943902789678) (lf 1695939) (lf 1695939)) (node (lf 8255266859) (lf 1466428) (lf 8255266859) (lf 8255266859)) (node (lf 9482761497348356702400) (lf 9445795893325266255886) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 106507) (lf 3408193) (lf 8781388854094412939290) (lf 106507)) (node (lf 434227) (lf 1026926277485690944) (lf 129755660517446) (lf 434227)) (node (lf 51132995510293) (lf 8855464099248444571744) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419363505) (lf 6051225687487578062860) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10404224882845061103626) (lf 3260781) (lf 7305703376888051138596) (lf 10404224882845061103626)) (node (lf 94905178124558541550665770) (lf 1135032463510175844) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839492372788973043788) (lf 16577052686) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 13872528070710259515448) (lf 8191291194421656813580) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6641602578041397330052) (lf 774706006654812190) (lf 999906875724562474) (lf 6641602578041397330052)) (node (lf 55531042054213) (lf 8855247897879028072492) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 135801497583658) (lf 7181492323) (lf 7181492323)) (node (lf 9445881518900173848766) (lf 8117360104038119899150) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 96768634421388) (lf 864786795295408174) (lf 140749300564016) (lf 96768634421388)) (node (lf 7315497029) (lf 7896044232040197341236) (lf 7315497029) (lf 7315497029)) (node (lf 110016824881924623630434348) (lf 936857579513495603) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3293453) (lf 90169885884436) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 548869) (lf 3326223) (lf 891794094777778196) (lf 548869)) (node (lf 1062946280693858444) (lf 1008901983371526190) (lf 13153894460) (lf 1062946280693858444)) (node (lf 14027432133) (lf 9371783757939645825076) (lf 14027432133) (lf 14027432133)) (node (lf 139104127639781) (lf 13288128563) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1171595) (lf 3178821) (lf 936833390257455130) (lf 1171595)) (node (lf 1532083) (lf 1116998270033264704) (lf 8191345275000580702288) (lf 1532083)) (node (lf 14295916741) (lf 9372026976508780085344) (lf 14295916741) (lf 14295916741)) (node (lf 141303419117745) (lf 8191048000041778364428) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671579283) (lf 3285391) (lf 8707655926492527198244) (lf 10671579283)) (node (lf 35738222026805) (lf 1135033563021803622) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218709) (lf 738671706172063764) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114361) (lf 8191345237617185357836) (lf 16712114361) (lf 16712114361))) (node (node (lf 8412526040113757855876) (lf 837756401438113822) (lf 936857579513495594) (lf 8412526040113757855876)) (node (lf 97926681115943859833552900) (lf 8855274919476792344620) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15504007331) (lf 108856349188138) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841377) (lf 9445525677347623534606) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1335431) (lf 3277083) (lf 891794094777925652) (lf 1335431)) (node (lf 131404458745999) (lf 878307492533633076) (lf 15972810812) (lf 131404458745999)) (node (lf 6375989319) (lf 9150666023434607001652) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007367613317292) (lf 1112518864292118608) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 927837191354310794) (lf 3293515) (lf 8117450182627737239578) (lf 927837191354310794)) (node (lf 1098977826827436180) (lf 1008922874092453972) (lf 8781650099156684619868) (lf 1098977826827436180)) (node (lf 14967038151) (lf 639588116323221516) (lf 14967038151) (lf 14967038151)) (node (lf 2056439) (lf 9445471633052583362572) (lf 2056439) (lf 2056439))) (node (node (lf 10551960982613777399822) (lf 3473785) (lf 8117459195324550135844) (lf 10551960982613777399822)) (node (lf 4362592315) (lf 1008900880973791256) (lf 4362592315) (lf 4362592315)) (node (lf 140202833862871) (lf 1062947928283119636) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816699) (lf 6493920524759159963662) (lf 17114816699) (lf 17114816699))) (node (node (lf 1333091880732508196) (lf 1144001176099864606) (lf 1071977664975962154) (lf 1333091880732508196)) (node (lf 8486466157489704943750) (lf 8412724198492798189612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134706081079493) (lf 891811144321777712) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926620958785) (lf 8781532962685419290638) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1155205) (lf 3260715) (lf 8117504222524730900500) (lf 1155205)) (node (lf 7583703087) (lf 1144021519816441908) (lf 8191345268403510935620) (lf 7583703087)) (node (lf 8781650092566125265038) (lf 9372026955618059157562) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485231) (lf 16577839214) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 3539287) (lf 9445669799132769419290) (lf 1220629)) (node (lf 1564839) (lf 1117010364661170262) (lf 1564839) (lf 1564839)) (node (lf 136353804878024) (lf 9395658764) (lf 136353804878024) (lf 136353804878024)) (node (lf 8389566565) (lf 8117360102938608271372) (lf 8389566565) (lf 8389566565))) (node (node (lf 15101075615) (lf 3539327) (lf 8781650068370359042084) (lf 15101075615)) (node (lf 17114325179) (lf 8855211861385427648542) (lf 17114325179) (lf 17114325179)) (node (lf 70925010329693) (lf 990876586591281178) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224719069) (lf 8781343811501069385742) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 90068884532266470469812234) (lf 1144021519011135528) (lf 7674728336952530599984) (lf 90068884532266470469812234)) (node (lf 876623) (lf 6862999539014284247086) (lf 876623) (lf 876623)) (node (lf 1108016365720846534) (lf 1071955129416925232) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 141304224686273) (lf 120955809267726) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 8781713109969049321492) (lf 11208351879)) (node (lf 132504104607919) (lf 1135014320964337722) (lf 8707800060372300988486) (lf 132504104607919)) (node (lf 6107603027) (lf 9298194951023394340936) (lf 6107603027) (lf 6107603027)) (node (lf 70926084186193) (lf 8707502790911056789516) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429708439) (lf 3539297) (lf 90163980353572) (lf 14429708439)) (node (lf 8120639513) (lf 1135030264486920288) (lf 8120639513) (lf 8120639513)) (node (lf 16846151899) (lf 98415820636174) (lf 16846151899) (lf 16846151899)) (node (lf 9298276040562678857908) (lf 8707745985290935238668) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88255274378863047984037892) (lf 123158389325848) (lf 108856349261866) (lf 88255274378863047984037892)) (node (lf 17248559289) (lf 9371954888128416448552) (lf 17248559289) (lf 17248559289)) (node (lf 17248821469) (lf 891811143516471332) (lf 17248821469) (lf 17248821469)) (node (lf 141304358985951) (lf 936826793187688462) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 33538393350157) (lf 1080971124496269356) (lf 8781587024572645507120) (lf 33538393350157)) (node (lf 1925315) (lf 9298167915131978907694) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 891820490371940420) (lf 16846282987) (lf 16846282987)) (node (lf 3318163) (lf 7674539170375017906196) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3277077) (lf 9932455956) (lf 548871)) (node (lf 61026184060967) (lf 1035935128356700206) (lf 936857579513495612) (lf 61026184060967)) (node (lf 14832738501) (lf 8855301945472603127860) (lf 14832738501) (lf 14832738501)) (node (lf 132507057823917) (lf 1112518863621029958) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 918828891447050372) (lf 3293509) (lf 7305703371390492999706) (lf 918828891447050372)) (node (lf 33538930286613) (lf 1144019867797536832) (lf 9445723872015111913552) (lf 33538930286613)) (node (lf 14832803989) (lf 9372026978707803340900) (lf 14832803989) (lf 14832803989)) (node (lf 9445818464107209818288) (lf 9445426597056309575692) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 8043618172539877081226) (lf 3457393) (lf 999889283538452516) (lf 8043618172539877081226)) (node (lf 68723570860085) (lf 1135039056821846128) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298167940976811344076) (lf 792714901700608020) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523849851) (lf 122055186694156) (lf 8523849851) (lf 8523849851))) (node (node (lf 6912598055) (lf 954870333990141982) (lf 1062958370958917674) (lf 6912598055)) (node (lf 8412670170696942895236) (lf 8265006130714777223212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162520133) (lf 120958292295722) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023808577) (lf 990869989521588238) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1597579) (lf 3440927) (lf 7674728321559367811092) (lf 1597579)) (node (lf 1071961176731410574) (lf 1008905281906409524) (lf 8117459212916736180292) (lf 1071961176731410574)) (node (lf 6375989263) (lf 8265006138411358617658) (lf 6375989263) (lf 6375989263)) (node (lf 69826572574767) (lf 14765416540) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5436219407) (lf 3244369) (lf 9445615755937240875034) (lf 5436219407)) (node (lf 516135) (lf 1035944475614822484) (lf 140752253354076) (lf 516135)) (node (lf 15101255893) (lf 806234502648332300) (lf 15101255893) (lf 15101255893)) (node (lf 2056419) (lf 891789696731267084) (lf 2056419) (lf 2056419))) (node (node (lf 12819095707) (lf 3219847) (lf 8117504231320823922724) (lf 12819095707)) (node (lf 4228341807) (lf 1135006070465789976) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579599) (lf 98416625795098) (lf 140202699579599) (lf 140202699579599)) (node (lf 70926889607277) (lf 7674512145478718750734) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 97318121824421) (lf 878300894658461736) (lf 15838576682) (lf 97318121824421)) (node (lf 13490512069) (lf 9371954890327439704108) (lf 13490512069) (lf 13490512069)) (node (lf 1099008066820260036) (lf 1112503468981616688) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304359002361) (lf 8191246159524894654478) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074117765) (lf 3178801) (lf 8781587009179482718228) (lf 11074117765)) (node (lf 62126769446957) (lf 954870335869190202) (lf 9445723865418042146884) (lf 62126769446957)) (node (lf 7583965257) (lf 8855446067257749012544) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762366017710) (lf 1153051258992459884) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182981059645284720644) (lf 3244381) (lf 8781641055673546145818) (lf 10182981059645284720644)) (node (lf 2023591) (lf 1144031966183538774) (lf 2023591) (lf 2023591)) (node (lf 6376104027) (lf 1062947927746248716) (lf 6376104027) (lf 6376104027)) (node (lf 7852564533) (lf 9445525676248111906828) (lf 7852564533) (lf 7852564533))) (node (node (lf 2885984291) (lf 107212987154456) (lf 8781713118765142343716) (lf 2885984291)) (node (lf 9371810785588751483038) (lf 9298239963929923944478) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1585337444088922204) (lf 10335182874) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1153060609606975724) (lf 738668408241160206) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33538393350187) (lf 837764098019508268) (lf 8707746005082144538672) (lf 33538393350187)) (node (lf 876635) (lf 7084387489496965791790) (lf 876635) (lf 876635)) (node (lf 9076870067985174806694) (lf 135802839924796) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303956119745) (lf 122055320911886) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13490266245) (lf 3178813) (lf 7231862351899992031258) (lf 13490266245)) (node (lf 132504104607913) (lf 900827140743299136) (lf 8707854103567829532742) (lf 132504104607913)) (node (lf 14430134419) (lf 8855464092651374805076) (lf 14430134419) (lf 14430134419)) (node (lf 13577380161132323242064) (lf 6493920523659648335884) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 153933305790484) (lf 3359079) (lf 999889283538305060) (lf 153933305790484)) (node (lf 12953526441) (lf 1035953271707844708) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029675162) (lf 936847138313863182) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974935) (lf 8117459182130410602508) (lf 974935) (lf 974935))) (node (node (lf 99517145063587) (lf 131954482479128) (lf 491562) (lf 99517145063587)) (node (lf 565315) (lf 7822203208151649861676) (lf 565315) (lf 565315)) (node (lf 17248821469) (lf 999897534573559844) (lf 17248821469) (lf 17248821469)) (node (lf 141304358756543) (lf 1062927584633110542) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 59927477723173) (lf 1135014320024813612) (lf 8707854091473201627184) (lf 59927477723173)) (node (lf 8634058124478226382986) (lf 9298194936729743179822) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 68727060930661) (lf 1112510067393658948) (lf 68727060930661) (lf 68727060930661)) (node (lf 3514795) (lf 738671705568083988) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 7305703368091958116372) (lf 77978150488493595035746308)) (node (lf 61026049810447) (lf 1116988374428614702) (lf 1062958370958917692) (lf 61026049810447)) (node (lf 14832738445) (lf 8412670159695316156468) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590573) (lf 999913472794427443) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3154370575) (lf 3227975) (lf 96767358402586) (lf 3154370575)) (node (lf 93091568025198314593337364) (lf 1026930679290298440) (lf 129756331606096) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 9372081028500401651824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958515) (lf 7231862344203410636812) (lf 958515) (lf 958515))) (node (node (lf 14832328845) (lf 3424627) (lf 1153011673150750756) (lf 14832328845)) (node (lf 68723839311917) (lf 1144046255204073539) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690001951) (lf 891794094777851924) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833435) (lf 129751768203276) (lf 8523833435) (lf 8523833435))) (node (node (lf 15503532199) (lf 1026907585788018718) (lf 999913472794427434) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 9298023798844391161900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930162274341) (lf 129754385449002) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889590897) (lf 1071934784022216718) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 8781532965983954173972) (lf 7158066364012550996100)) (node (lf 26941189365801) (lf 1035935128759353396) (lf 8781541999571487998020) (lf 26941189365801)) (node (lf 16040730831) (lf 9371810782835944980538) (lf 16040730831) (lf 16040730831)) (node (lf 69826438291503) (lf 14898937907) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1543675923) (lf 3342675) (lf 108861986488346) (lf 1543675923)) (node (lf 1515699) (lf 1135023663659057236) (lf 140752387571806) (lf 1515699)) (node (lf 16711950551) (lf 98415686418444) (lf 16711950551) (lf 16711950551)) (node (lf 1859763) (lf 9395585036) (lf 1859763) (lf 1859763))) (node (node (lf 12819095695) (lf 3441021) (lf 8781587017975575740452) (lf 12819095695)) (node (lf 8523341871) (lf 1035951066443415576) (lf 8523341871) (lf 8523341871)) (node (lf 9371954918371161194702) (lf 1112485875318915098) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68726792364093) (lf 9445399576558056931342) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11879653541) (lf 963877533915988008) (lf 1153051255569743914) (lf 11879653541)) (node (lf 14027399365) (lf 9298185928430976794668) (lf 14027399365) (lf 14027399365)) (node (lf 9003074083391570215076) (lf 999895880608145456) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304358969585) (lf 9445624756539425865742) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 8707854076080038838292) (lf 13221798021)) (node (lf 7583703081) (lf 1026922978950807610) (lf 129755526299716) (lf 7583703081)) (node (lf 8855446076609906966728) (lf 9298194946625347829824) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9372022478413690945710) (lf 639588115719241740) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087049461892) (lf 3162463) (lf 9445732849527552720922) (lf 954862087049461892)) (node (lf 4362543157) (lf 1035951072684589152) (lf 4362543157) (lf 4362543157)) (node (lf 6107586587) (lf 806225706689396750) (lf 6107586587) (lf 6107586587)) (node (lf 16712114389) (lf 1062926485121630220) (lf 16712114389) (lf 16712114389))) (node (node (lf 1351717) (lf 107214463729688) (lf 891809487940616234) (lf 1351717)) (node (lf 11806208975238779568176) (lf 7084333443002902364200) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101321437) (lf 1112518860668239898) (lf 15101321437) (lf 15101321437)) (node (lf 1153060609204256988) (lf 8117306060842591354894) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 24741897609229) (lf 954870334929666092) (lf 8191246178216592326704) (lf 24741897609229)) (node (lf 1794253) (lf 8265006131814288850990) (lf 1794253) (lf 1794253)) (node (lf 7449960547) (lf 135804450734140) (lf 7449960547) (lf 7449960547)) (node (lf 9482770506747171569856) (lf 130851414065166) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 109962438164612) (lf 3326269) (lf 8191093043734633545754) (lf 109962438164612)) (node (lf 1080969475564880040) (lf 963877535526600768) (lf 8707863110767084290118) (lf 1080969475564880040)) (node (lf 51132995625029) (lf 8855446079352376918102) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107217) (lf 8191020978444014092300) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 153935386189844) (lf 3178861) (lf 1153011673150603300) (lf 153935386189844)) (node (lf 1531963) (lf 1117018061242564708) (lf 1531963) (lf 1531963)) (node (lf 105181121531399715726983244) (lf 9529876494) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2023639) (lf 8781541968785162420236) (lf 2023639) (lf 2023639))) (node (node (lf 125906229469349) (lf 138551552344088) (lf 891820483057057834) (lf 125906229469349)) (node (lf 1728707) (lf 6862999537914772619308) (lf 1728707) (lf 1728707)) (node (lf 17248821457) (lf 1062947929356861476) (lf 17248821457) (lf 17248821457)) (node (lf 9445881521099734106334) (lf 7231916388498450808846) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 130304007577765) (lf 878300895061114926) (lf 8781650074967428808752) (lf 130304007577765)) (node (lf 7315529805) (lf 7084387492795500675124) (lf 7315529805) (lf 7315529805)) (node (lf 110016824881924623630630988) (lf 1062957276212330564) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195149) (lf 7305649324896429572116) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3522841) (lf 96766955749396) (lf 1335429)) (node (lf 105015240155279) (lf 1144021519413788718) (lf 14764703804) (lf 105015240155279)) (node (lf 5436465223) (lf 8855446060660679245876) (lf 5436465223) (lf 5436465223)) (node (lf 9298240007368016167084) (lf 13960110160) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 113811198828687) (lf 3162443) (lf 891797393312808986) (lf 113811198828687)) (node (lf 828761849185206420) (lf 1117002671837872200) (lf 9445795929609149972560) (lf 828761849185206420)) (node (lf 12618104419007622332438) (lf 16576380979) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056437) (lf 8191093036038052151308) (lf 2056437) (lf 2056437))) (node (node (lf 14832279693) (lf 3375481) (lf 107763145932836) (lf 14832279693)) (node (lf 11658900736126696767532) (lf 1144050654123114616) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 105784551419033653416149022) (lf 990890334245060628) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599003) (lf 9445795892225754628108) (lf 16980599003) (lf 16980599003))) (node (node (lf 8486285992611741450374) (lf 1116979578335592478) (lf 1153035862406725674) (lf 8486285992611741450374)) (node (lf 8486466157489772093634) (lf 8486403088396713525292) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13134604253569890156580) (lf 98418102337584) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 70926889525313) (lf 8117450176030667472910) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4630618117) (lf 3457321) (lf 8191246162823429537812) (lf 4630618117)) (node (lf 3288719401) (lf 1116999922052169780) (lf 114362363281476) (lf 3288719401)) (node (lf 13893165199) (lf 9298167921729048674362) (lf 13893165199) (lf 13893165199)) (node (lf 110621361578709332299202606) (lf 15839158380) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161191059) (lf 3539285) (lf 8191291202118238208026) (lf 14161191059)) (node (lf 2023609) (lf 1026938372113596502) (lf 140753461313646) (lf 2023609)) (node (lf 16711852233) (lf 1112497969007476748) (lf 16711852233) (lf 16711852233)) (node (lf 8389599349) (lf 792710504258076684) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365592731) (lf 3408255) (lf 8707854084876131860516) (lf 122608365592731)) (node (lf 12953575583) (lf 1117019159478976536) (lf 12953575583) (lf 12953575583)) (node (lf 9371954918370892693662) (lf 891811142845382682) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304224768237) (lf 7674539167076483022862) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 32438747504683) (lf 1035935127954047016) (lf 11811651632) (lf 32438747504683)) (node (lf 745549) (lf 9372026947921477763116) (lf 745549) (lf 745549)) (node (lf 13208400242012121219110) (lf 12013928496) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141304358772929) (lf 8707800029585975410702) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1237127) (lf 3522869) (lf 9445732846229017837588) (lf 1237127)) (node (lf 106114751783085) (lf 1080971125435793466) (lf 9445795923012080205892) (lf 106114751783085)) (node (lf 1080987069898670280) (lf 9298276011418640646208) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946225) (lf 7674485122781442850828) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838725143) (lf 3342687) (lf 8781713113267584204826) (lf 5838725143)) (node (lf 4362543129) (lf 1080987068958376032) (lf 4362543129) (lf 4362543129)) (node (lf 14832853203) (lf 1112479277443743758) (lf 14832853203) (lf 14832853203)) (node (lf 16980549813) (lf 7674728317161321299980) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528894308389) (lf 107215269134360) (lf 11811553322) (lf 55528894308389)) (node (lf 11806492703664705568816) (lf 9297942731852075089960) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 141302345490641) (lf 98417296883748) (lf 141302345490641) (lf 141302345490641)) (node (lf 115457138711704186634747998) (lf 792711602964348942) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 59926403964941) (lf 1026915282369413164) (lf 8117504237917893689392) (lf 59926403964941)) (node (lf 1794255) (lf 9298059828740921819182) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 2023484) (lf 16040960235) (lf 16040960235)) (node (lf 3162371) (lf 6051225691885624573972) (lf 3162371) (lf 3162371)))) (node (node (node (lf 122891) (lf 3440961) (lf 792718200034115610) (lf 122891)) (node (lf 483379) (lf 1026927930309902400) (lf 130855172161606) (lf 483379)) (node (lf 12544308438262509879364) (lf 9298185957018279116896) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507191877809) (lf 693631311247785996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404368998033136959498) (lf 3309933) (lf 7674638258362913259556) (lf 10404368998033136959498)) (node (lf 104466155454618) (lf 1144039659006836836) (lf 104466155454618) (lf 104466155454618)) (node (lf 12839492374438441812044) (lf 1062947927880466446) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 13872528070710259515448) (lf 114358605185036) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 8412526040113757855906) (lf 878296495940796446) (lf 13153894442) (lf 8412526040113757855906)) (node (lf 97926681115943860034904130) (lf 9297969755648862617644) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15504023779) (lf 4026949674) (lf 15504023779) (lf 15504023779)) (node (lf 9408965512754617893054) (lf 8191147080333092323342) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 129754184655012) (lf 878307492130979886) (lf 8781713125362212110384) (lf 129754184655012)) (node (lf 5167947789) (lf 8264979113515059462196) (lf 5167947789) (lf 5167947789)) (node (lf 110016824868412175078228012) (lf 936857586157355078) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3326221) (lf 8707601874500905631764) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p38950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbac36f82a315b61c6c08d875095b72b6c4ed933f050a0bac36f82a307d60f8c574826f06d60b24165833f0a7a035408d910f22d31ac43a8510f899613141d984ac95b74cfc4ed828505d61b7c150817702e60a8c1f683db0c42046c3a949dba67e276c53cc6f114730bcc9a94a118ef64ebc4f2c34b0ca1276e0449339267e0f8c1ed931f13ca0bbc51c89db15c2298451e8791163e0d041b5826904c627a450b845d061a06fc228916893b728e499f931f13ca0bbc887802d00364e7c508834106d609a40c289da94734cfc98f89e505de443c016801b16164e7c1a0836b04d2276c51c818493cb279456d8b0b0f4e2a0a4f2d34927361e8c53c49dba63e443c0449339267e0fb41f189db1472284457093490f220bbc58f86f30e362792508d33f07da0f8c9cf939b0f461bcc38d8a1114f128e699f83ed07c62b6c58587a7273e2a0c379871b14230bbc4f2c3410ef20dac1318651099613140cb839d26c1276e4ed8a110f461e9c4f28a8305de0dac1a0939e94230f6c1f6862114c228f457b89e927722c2a4f2c9db27361e8c51c8a5d15e22a0c4f2816104c60c3487381bf1421276e1ed83ed0c42294c5178adb15a2276c9dcc161061a17c4889539b8f4a1e9c56d53858db64e1298fd33f221e4c7c9d8939aa76f02149c3539ba73613129d8c2ef068209bc1b5531fa21e4cfc016801b15d20bbc137836b058e132c0de83bb0d261834309818495d32ba498f510fa67e00b400d86dd0a1a1d443a986a70e364ec48878ae905de4e7c306861304de06149dac36b058e06f29cfd39f0f461e3458a53b1a7624cfa887c08926720fac1f1802d00362b845308a3d163e4c7c3c881431616267c29e860d0c26146457b89e9030a0584186910ea7671bc49d8c2f30e154e56378870a90db1ba436192d90e0221b446052d181be4b62574d39515d1217e1a392d08fe31fc442f429784fa0a5a9d7c6f30e361dda9d6c93511754eae9cb80f2961f0a1417486df0545218615a870110c221b649e891e8fd71fac43682fc95172a2c3cd879715052a2e58787a515154ea69aa80f0a71b0b94374938c907f244441f53a7831a4d3a968c089050e4b429d2c2e906d5264606e80db13214d1e30987529597037406d8acb268e268a574ca8f0f4e2ba29d1c87f164724944914ae596462ba43c18ae496471e643c68b22a7431b6c3a8539f95b61e2c574539d812e08629cdd34702954e6607a93978fde24a2153c285054d4e563c6878f14f14e4e322822ca72302249bac28726e94e3e38d874ea71b06ac380938b907e24444935389850a0ba415153878c26080a9c2c60d0e9d4e0e38082952703215c490537fa6fe2b943cd8a78a6ff1e643d38a8aa68f0d349a3537d8dbe1d42463c8c706ae4dee3f88882a6f30d5c9aa80f4a6ef249440c537586760bfa9a3c089010e039c9a35373818e03c29b8c2b510c21fcc9b7c81501e923d648888f4a6db1bc436a936105761c2a9b5c6f10db20bb43855369819203ca9b3c935102d244e3f989130d354d9699d8814a6c7215c40b53618afe172a9afc87d10af24d442b535d8e4e1dea9adc7f310c20ad29acc87f107b249441e48ef927a23ba9abc8570fd6205c07852ef856a4bbc40a53559032249443f53538da61c2a487c911121d4d4635982d2a69f0b8c0d580f5107e244440d534d898201da9a5c71b0ea14d2654387a915c1207607582d28fdf1fbc40e53478a6605029a2c2870de61c9c35d5343850a0a82152c285054925964b289750f4225729a0c1f322a50bf613f82fca67f008c00d8070a67b10140ef85d50bf94cee49e88c0845f1c6c3bc422d845a0b1c117480f911a1d5e483880e853f0a1414f47538eae1a7c3a95339850e1c8418253378db61d5499ac6af0b614cce14382fea5d31b743aa45b986520d7c15a92ef10f516ce37a81990b0e1722004c5b30d4216e2000c00f00120004267840307a20234974889ea663315464387a519154cbe62c8c930f123252996c6e10b5d4cae3df83410ef54ca602792dea64f129c1d05325810a07ec20c804f011d4c8e47d888b923a222a966c2c706d5128637784a0909b0144966421984320ad4426892510c90e8e1ba83a2a64302140288413011d4c7e58f8ae10f2a2a1a98ec2ef02954c6e0fa808ea633065c2e65317810e029296fc08525bd4c5604181c2a62724b4420531189f64c3e3fd930d920e2342985c36f0b2e0e0a984c36f07fa165c02283828fcf1f9c42453078bbe0fba982c68508b94c0e022836f070605a4980c88f106f237441b52ff88fa13f297ec4e50d75210e4978842a5f716c433b85c8a5f3176c10681c2a5ef24d448a4893925a224a97ac65f0bf54bce2ea85faa5e30ad442a92ef927a2182976c1b700e94bae42092e9925a1fd2973c40b0cee10dc22d52d7869a1c6c96b4801925a2002972c92d10414b8e411892f10054b8647f88dd0ff94b7e206808ea5bb1fe4419c91d10654b6e21c80a488c30f641f0845888bf117c1e984608e7b13d4364873c91c7239447152d988ca127296bc6f30a561ecc3bd52d58dea065c16952d3868e4b463938302a59f111405452cd88260e32965c32b06bd19263798649259306742e752c7832e17222cec5790b394b1616b827d02c20c4c14a52c385ae0c1c1ac52c18af216fa37dc6e90df52cb616b82df1659) (ReplayFast.packedGroup 6 0x29049674a5d8e0a1aea529c7dd0c8a1f5a429c8dd10a529361b387dc948304cc09b82d2945f06349604a29880a00ec04692e10bf514fe46e88fe8a7714fc1ef853a944b1bcc1a3935c8ef71bcc3bd4a21809a0ee41c74a1b81120bfe14382fe93eb19ec22e49ed95162a1c58d879f1615272615e82b9028122a645483d09307206445642ff868a0bfa1f5c14907d51bfe04388c087d7260c37f83eb07b60224042801b004600ac03984bf26d6269e28789a381ae04824c1c9a70dfe1fb44c1897d15c9260e4d386ff0fda2c6c5708787163e25f61a0836a92b315cc9dd46ffa722256437f8a65130e15dc4ac93910dfe29944c383db010a0f8c4c189ed12fa080a4c3c089010a021c4c382f91e723a040569090930f02140438f5f1d5202b48ac4983a722256437f8a6506c6006c01180870286268c03893c11436025c0df8f5e92b30f6c04283e3010e3afc7ba9153015a46f42bb845d0d0219ec10191c1045a470c0ef89588dff050c37f497d8d02117237fc3db011202141f1808702921bfc83f8f391d0202b40ed909108ba19ec340822d2136080c4acc21713911bfe9c883eb07b60f8c4ac89f505f2294c37f8a610f9a1eec22e8a5d0a7a29a4228851923c11bfe9c889590d7e1bfa4acc0850036008c4c3830f0622260c4be81fd02e601c237fc6e927221e044fa82f912b2036c17393990dfd27d61f583db010a0f8c0438f5f1d520494056915d22b227d429e4a17845206743264a0788ea143a500c92f11f127f69af829693eb1ef422e49db8992130c3db89d38dae4eca4d3c01b0046267e1778070932321ec49dc93d127525d626a812501fd222605c80fe903324bc44447ed8fda021c7c3808510323b3a4b2c0ff12734b943fa49238702220e3ff88791121216606e85b8903315cc05691e88fe7235c49688aa8e171c2c99f47ed810a021c441470b86a2217c042808715b61fb43f9870b12ca4dfc40c893914351c2e3f9808715b6217c37982f326d61c2c36b899112ea248c16b885892eb0f6c1f5850f148228bc514897513e926461ed83eb0a1e29944fc8a4d14a625d612184f50f4247ca4b2c085010e2c6c5708a170f4224e612188839f0e3b3c05693bb23d121663f9885f010e2b6c3f686f305e64dac38586bd0d3e1b5c36a888314362adc520824306ae21fc4928859052e03244ba488384fe217c3f687151322220c5008aa704861e848fe48839106221449c8965145e1e8439e499186b60d5c3d08243140d25961a886f310fe220c492888511e6216449c8297052a03240ab81bd03120b1c0cb87790c52259439e8ad515a225e637692c092e3220c44289388fe7217c0438adb0fda2ba426084b50fe6298450b8971158e248c12182df01ba4de23f9c85f0fda0b8440c8a65143625d456587f304864de240cc79b10312576492885892470c2c3f948c781920a5a435c93d10d51fce0428307061229043f989ec90330b8437480850d7e1bfc491892510fe0d6c1858315062e28844e787f382e607f23f6c327065227e2122cae9267e276c12288c7029215742b48a79096a289411a826504d62c544e9814512ba25e44c887f30f1e269c3f647f392f20b7c0438085133e2b1c50b8b1f012e146c7318f6b03b62aca3f6c2df01121e3c4fe80f110321fb443f835706121fca4fec089010a262e063812092bb2a1c4ae898b14ea29c454789fd0dd2264419c851b14d92c569d786790ea52896463802f00560fac4ed84b508e6091499f85730aba15a4016801b0d221a4c3068613162a1bcc38d86410ef6289415c82c7030a06f258ac9db028a091499f85730d26184c25a88c7029229e44e98a11162a25e416f8ab3061229843c78a68962b2a1c4ae898b14ea29c454782e71322146c4364ab392f209344c880f510321fb443f8357065a269e19589a6953b0ae40de49f1869208a24e9c9d313e125e64b8878f12f12a0e7939019015a39ba536c09725b204a49de88c294733e8c056923e944b0fb4017802d050a1b7c9cd874c9423022499c49e9a3c647641d591cc918f231c4ed49d393a61e3c4f442a1832e172a122c9db048a052454182a1097a1b742838b0b0f1e4d2c58a42a193b615a4044808502424cfc1f683db0056006c06b8753050a0bac36f82a102e605dc31048c789762ba2460c33d27810916122814913b51fce99c8a68848b09144ed933f07b600bc015801b14f22a1c374878b151e1bcc38d92d713164f1435086bd0dba1b7c36d8a71144a0e4453e82db0e02247c3f988c1118e1dec50882c70b960e4c51c8a75096a29b44ae80d706fa28f606490349473037c232849e918f144429392d114e909164ed933f0f4a4f0c379871b10be28e45308327153a12ec25a8ab312e22b1c16f80dd0dde11942ae877b14220b1c1a58a17278a091435086df0b9628f41c98307118e127a9e2c56926952a763798a390e3615a42ae877b069a267c3a88a9d07b60224043802f00361b7436d8ab307162bdc1be90ab1f4604949284a118e361bcc1f683e314214f0e3c987a5267e29e458f53c18326098c11453538de24d4a9dfcb0b163e1e4457053bd924a20ba9ddc3e307b64ee61dd8458a7371aec306858aa70706dc0045349890a1aea98fc6db0c1a1d32887c6e905b64e0a574c023003601ca56dc34b0c8a064c11949db93b64dac99f89db050a)) (q (ReplayFast.packedGroup 6 0x10bc9e08acb081a27d439b92850abe4a0a4fac40d24e649c42afc55f13e92b2e7ba80ab15952126559811f0ad6212490b8b1f0e6e15dc9424b1fa42e15dc9394849823e15ac90b8ab310924a1477c93c1085a4f2c9414849823e15ac3ffc73724d915ae08e8e0f1566047c3ff8b1f0e6621242b58fb7085e49ea58fcfb3085e49da424c733163e2124204841d1dea10bc4fa8fb69deb02ac7d74b1f963e10bc2168fb4963f3ebc2189278909339742178ef08fff2acc2b69267156610743ff9235076e4f1a3ffd2671dea021c3ff8ab30812047c396841d07920ef401f93c70752248c27190b9011a1ff43fa88dd125a21244108b1f014e048c444811b2085248e01f83c907860ef4287847512460232933cab30ada047c5598e0f0e664a04204841d08ba19ec93f842d24e9203648e880c9c1f383c5595211881210749dc4e0f883a155420493b89c1b2084702c92d110d230e49288c29567047c5598e05023a4842702cab3023e1074212842124ce3dd49e09217010a04e4051806700ca381439b8e0f1c1a4f349424e058272380c7029273279b29c42b1814aa78349ac39b9276a6cf017498b5267823a2aca2f2c3ef0bce179435d4ab3823e2acc56580b12421485e399873524dd4846933873724c1483e04380a69eeb3ecc39b8fac95973bd439b8eee95671ffc08f841d07920f145598acb1eea498c2178fab00ba2b1c98b8123025a0824858918716172c2c17c8847104e0402565c7ff0e5a0f241e283bd09ba155c287811b022a11d45658eed207642c401d80b9241e0232565c4251df22b2a907c7f50ff224b448e8821101a040c18780cc95671ffc20e83c9077a103c5598f751dda498c916842f007e3eac02e8ac7262e04b410490b1230e3e1e04692eb16153dd62108f7495672acc9e18ef9883a3b3e09c8ac695672acc0588ef4956710945598acb81623972559c11f0e66108c1eb841d027202c477c8a871ded234e45d9269085a498a45dc423084249e20e1d3671175047e20e83c7078a0ef408f81c315663e2c90b920f085e484c0558ed3081a158408c8459204e04749088ecf09fa234c46e88ff15953b3e23e8ece95973e1c2fe4ab38386047c56593cd279e4f0408c8099085e4f4c559903f11ee24b44108113111242d29e9d3cf279a4f46206841d0ac24ee29e7d3cd023e2b2c0e183c7077a499c7d585fd013623dc4968841230e2c2c08990b0a79b070c7d880ab1de54f2e33d93c98776117a9e3c409278b15b422c53c39dda02ac7d54acb839607840f48acb0ffd4f062068119083a0f1c1e283bd1f663cb42fe88fd120e234408e8fad09f613f42a1847d08b20ed47cd4a878ac62a1a9dec7750a794eee02581b900f54d7635086af0ea94b4610192c1a6662e1a8e1c67b23271dac32950b38da61d52740c72106012b861bc86ba83873a040e1811f241e04648139217078e0ef4570840d0232409c043841d078e0f141de811d0146484400c92df039617f447e890711a213ec27e854308fa1164767c3b524013a0608f81c31d9e3a0420e83c7078a0ef408e8113217242c485985fd081a23f408c89071fca234427d84fd0a8611f422c83b521453a0608f81c31d9e107407c935d024604e409b91c3081a046496092d1023a05140a1845d0cf61d4c07c811f03863b3c99993bb048630d462982f91d0246242a39192a7772f741a993baa5a30f1c1de820925a217f447b892d104221044448b0b200d4b0696093bd11124b9447b53bd878e0ef455985fd085a4a0a9ddc3c7077a464c9428b0b259e17f29cdc2f916160c7c9bfc841125a21ba9afc30702c54d760e1841d156d4b862a384fa838710741e383bd0386485c76981eb0bfa2b1c091812d0006427a0e1c7ff07920f1c1e283bd15aa048c09681c31dea3a0c2fe88f7125a208408082f91d5d070e08f91c3083a0f241e383bd25c242e42fe805d11ee23fc98b892d11ba082484288410ffa070c002808ca5c3021c1e383bd000617f4968805d25b54b461e483c5163e21248c788dd05f220a4080400387920f141de88f711fe24b446e88210ffa03fc001808c96170f241e38b0aa59f4c4c47b4ae1824604b484f888915c220ac2fe887912014b06822842d207d47ce2bb89f491130f241e28888a3d315dc22e51c387920f1c1e283bd24ce42c42fe88f7125a208408082f9230d3e1e0e581e526524432767c1cb03c207a4565d12d2652499a3ffc1e903ce3bd2225c8790ffd047e1e383bd084a10845708acb02463b3c7d98faf0bfa23dc47e892d120e2084468844b016239740988f3d07920f141de80ff09f602e47d6811f1e593b3e5658123084204e40969213156642d447b892d10423b3a7bac0b11de13b3e1e483c502023a0617c918a919b24bc4664acb95c22b2a737ca7102952c7e1e483c704122c2c8c74b1b91fa2c5698684fa96170be40e24ae589ba14f2570cae1242e074c8b34ae183d2073c8c74acb884a0f1c1e283bd159617f447e890711a2112c0588ad51cba047427d8fac95ab10745634ab7810a2ada565c425083a3ecc563c087156f01740514ab3878e0ef493b921303d217f22a0c6f70de61502553c3d707a62a3e37b86f30a6d2a2e16186b70b91209e4838826950f1dac29e4a758a7e234a538c36306ce0b4a536c3d507b629a61458289006d299697085fc94c3) (q (ReplayFast.packedGroup 6 0x4ec28d5c6f32655451637a9318821f022408743a786ea0e9a1cfc375073d028604380a08153021c05447778de61dda596c2e116590c1614383048eff1bcc3bf47798de61de2239c37708e50e2e1b9838a8efb1bcc3be40c585160312151c2850545172e37a85caa1a71bd496445cf8dea173a2e3c6f50b8d42ce36792c4a0bf1bd496345c98dea17222e6c6f50b990e961ba83a487430dd41d0458b86f2162a1c4c37307110e461b98390871f0dcc1c7438d86e60e320aac28902a9028e04380a29517021c96d408f810a023a256c6f70959029622280a48d5b1ab45454fb588722b1a7d9c7c114f109163c08244909b0dcc42649078c7a148448288db920e236a4b2c07d017225940464f9580c601241d980729f2310f41f748d389c2234a7c3c1bb03663be6097812b05a53b3e0dd80709213086c169448b91ba2422207c40f06e6122c1c84a2980fa17540ef8a289c1f1d7431e4e05809a103c1b9848b1f69375e1b28ab29bab014c0c04ab380be2aca585c361044209da559c06105a5248e2e9863c80f74c8c2fd407980f2006403d48698e6e13ea1e4c2b50d364bdc431418787920f14585417f830e007c0bf40039df2000c4349291084e4992052c08700ce089405248ff8db61d52469c4df0d752346469842708524a52434c41f084219ac93b485189ce0f1a411c7e71051157e15a888510d10f1e3ec90b30fb50ef64978822823f00c406b4003883a047c213842b08522b5400189231f2e3e447ca92111f1e0ef472c840d0abe3e6439885610232116479483a907862aca1dec11f0856000c49192111f1e339c7ca84271f2210a47cb8ad5083a0f241e383c5077a07ac4288f990e6217f447e88ff120e237446887fd09fa023423a8039007e3b3c7c44b1f86e6101c1c54ab3876e3e22491c003023e3be421392228fef24bc3fb48f99baa375c169488986ee0fba439d2030e624832053c1d31d55000e08f80a70006109c2158fce90a3158433d855f08be2a9c559926690430a1c96947ab94f62a443c68a888787010c1e283c3077a11f427e83810aef2344483888c80072b549e880a7023e10ac7ea8577023e10ac2148ad5014e3f5c3d58131024607a411a83c9078e0f141de8143000639ac72983530e6617f447b88fd125a241c410887311a2222407f83231ca202d4146811b0ea639845cb84fd040e11d402980d6800707a42b0841d078e0ef447c845910a217f40018f4490a30ea40f48561242e13741db885091f30f241e383bd0812101c90b85fd11fe000c46e8f3b0ffa00fc04647ab83d215842158235083a0f1c1e283bd0f5639ac1a987330bfa23f4483887311a20c7c47c8e6109fa11d41dd84590996052c1eb82f1277a0daa47cc11523851eae0f48561083a0f241e383bd1246485c2fe88ff11ba1ff4046803f27720ef41e381e9242e17f447e890711a223e4497894b0ac210741e283d7080e14f47cf8fa90eb213f41a987ab08ea1be41dd84ca924707a42b0841d07920f1c1de840909ba4f1c08d83a9076e21442fe88ff11ba1ff4046803b007e3caa428c72d0e66248c7d44577823e10ac2148ad5014e3f5c2b0841d0cf6157c22f83d708122a1c0a19266814f2b54043811f0852109c20e8ef9256a3e1c42892a50aee10348a291f302264aec86983530e6a38140538123163e0be48d54e0584124e6c8d54577884e4a9411a841d1e22079c2bb875325760d4c39a8203172e050c56345778aee4f2a428c42708524ad47c3841d078e0ef40f48e05081a046408991f3250a17f447b88f9125a24bc410885100ba2adc023936702460824707807106a63eca78ac7250ef5383e86b888920bd38160f4842708524ad47c38087046a107402e8ac7014a048c09b812d040649c43a992d10c8a383c0a28e049c1f0f1c1de92a91e2a435c39b8e0ea5a3080c9688bbd02860c2c5c95271883a021c02e80a5158e04b409183c7077a15dc33d845d24e2101c9e692a3256f1cdc2fe4f87810e10741e483bd023a4f1c95b8f1103ce017456383b7014a04b4929820921a600fc7c391aaa56f10742b6840908ba19ec9e3811d010e0f1c1de81e900ba2b1c1db80a5024604b410492b706a61ccc2fe93c1279b23fc46e87fd07920ef4001808d007e42a29e0ce8727363ad2702c1e9046a0d4c3998b97178a2eb41b5878d05e22f02420ce0510814ca61018bbca28b072c0f0932922894a163998737255149ee02e9273809201c2908cad50aca484456a4303850e0d1418152719d0e089c75a82f925a1499e33d876b0fb21f6c369875509ce12e429b4b1b878e0f141de8737163548d635785e70b96195a90dc2870605485e39987371f99470e72982f91cad3e36247850e86030a1c1804ecf86e6101c1db838a9c1f000c2fe4ad5823e107c56a841d08563e342138ecf24352b5608f8ad5083e10ac7de48f3924a23ca56ac087023e109c20f841d07920f147078ad5024604e409690bf00ba02941048b0b232d383e0f48e0e96372c6c2fe4915922a1a6a58fc3c9078a2c7a7dbc373082601447dac3b907153ece0d0825a9eeb009c0c04ef5804e05f2707c1cf23352c7e18f810125ca21ba565c2f91d612ace3b5867b07ae0f6454391c30c9a04d40ce8a70823f047c90a49f589f2212646688ac8ad723e449788ac823f047c20e8ab30ad6485c4248f750862) (ReplayFast.packedGroup 6 0x10948dd4167829e059a909c0b927a146ee20f8421084648648dd8f8b24264c2e09c8a2e8bcb0dd42f24841808a21041fe930aa92f177c32941798dc605e2961d2c310cd4fae9f58102a92b1c8490d547b81021754454882b109651eaa49c41326554c06980816681a300dc0688184a84b10a4a125491804a035aa3dd47b01fd523e27384e528d152362ea81d30bf6522e29f8866a91301142cb8386a90f17544325485875201e2498c913126105e60bc9342a907175444f45e5887a1792a40c5d503a64c52a3fc5d52629281e3968a06a8fb0ecc499491580c60dd41d98914a8f7004498a547985b61bf2a3bc2cd045551d64208382a8e70ff41c05471914e232a393c727068e1de2a37c35104ed501e0219406a5a30174968546d83f2023aa35c4ed09d651a62d085a70d75519e98683d087930cd40c785bd0791519644b8824a8c7209c00b546180a2104c48845538aa6143aa2fc1a102c551761468162a5eb174c97a5457809a0dcc208920d071616849f3945727c9516e21688649213028c4849316a86b50d4046481390262352484c34912115166025805d25d9515e27683ee926324c439d54558ace143aa29c5db2629514622280a2a89f50cc1f7544d868e1c9c180544b80aa1044249838aa893009c0c1483ba6b620ec0d54f9186ea3e42a23c06d05a551162518472a887064c1154f918bbe3e42a20c80d104905660ac80cca87f0494496543d85de06f2a15c027285550ee09c8443158d50e622280a514822b1a908c445242150de306861704f150d64418382a867178ca18c5e10d7550be37182a6a85b02e448c542b82fa06042d482a2a853075c969c5db029e4b4aa13c8d30d76178c1f754258bb6227aa11c58d070550862528472a8131044a044dd59baa0a8aa0fc499072d507627586baa837105430e88898e961d0c46988890d7550661a188baa7e3177c0fb93f0a80f0feca035417888a2adaa0ac43f262d504e1dc8072a823017409b8133129a01c2a07c7450d75503620a940b8e921872a04c5ab24190ebe02683aea80f11f41c04e8183ee3a02a02c04d03ee16ac0db93dca80707e499054018aea1f72280c50509ba1384280877f0fb14ffe02b85ab07214ff63ee87db27f71c6c3bf53f9868e1c9c3bf53f78f5e1d429fac3d307c21882032c0a300ca0b4a9f9c5df27e319e431053ef808e023a9f6c75701994fae41383d0a7d316343105235809648d29e8c4d527a14f9e2f185e127cb121c24886baa7c713440814e81809619e40db8b0b1d0209e29f0c4cf09f14f7e1d48072a7bb06040138070a6570134249932aa7b71b743a853d98822015c2d583b907194ef69de93caa7af165c0a785ff259e4c5297cc04325f111b623680c4a7ab1dac29b53d381720ff41b780810baa4f461e8882701fd4f3e16993cd81c2039401b53cb817203fa9e0c4010e6219a430045ed8bda13f29dece0d08d14ec60128072a737053c98a536187161b842d8532b87720e2a993c063006d0ebe1d7931b80c601ca98cc84300fe1754105889f002a4c523f4c5d5029e1fa445452f7a5ee4c5297dcab300e14be62fd932308d14bde42588a8a5b721e44a052d987d21932969c21726294b461d78072a46b017491a52c989a20402963c3690cfa09da48ec3b900f116b601d808c8b4b16942d686ba88f313a448e446988fa0e1a05dc479093602ec23452c58ed61f62961c48b0c754aee0268063075e01d2954d2e509a2040c0098864a54b1344942c0b90205226e1cc863b0916226a938c04b2469499e0db8278a46b06dc038521786d2052a6ebc3611bad48461119316a21f13544964e819bae01c2543c43d074129862228ac6945f088c222920e82b305643ef4975887e01a40544965841607124a6c1b303760b4a49ec43f00d2028a49ac08714c124ce02e8072925f1a9c91a457f8afe4bea496c03b12c92496362910e923b1104543491b88824ef248cc08112e9245e3768a2e922b10ec9934911810a4c6a0e0c0830381071e04181c68b7f1bb42df438186de0e020e4c0830391071604181c491d7020c97c438586de0e121c3c36f070d0dfe1b7837e87070dbc1c1449d8dde1272472c6ef25b11c0e37487028dfb1ba437e47018dd21c0224fc6ef093d1d8e37587628ebf1bac3af47618dd61d821cdc37107350416040810481fb020407e41038102040a080c08102010e661b8839881ff020407f429584fa0a5214cc27d0531027603f809c872f0dc41cb48d1864e4b0a046c07d011922ee1438e8091472344442c41f1175207e442881e90f324944514863924a218a3f4c8790fd121de43c8876909721e4425483990f220e2415c8791055204e43c8812900f21e4403489f925e227a26dc8e509b5231647288c4917b239445e48e9922223aa44ec9111139237649a891491af24d449948c9926a23a2416c93d105922de46e894c90eb237443a47e1923a1f8244bc91d112d219649688648fbf24b43ef48a7925a235a34dc91b0d35229648c869a9147245c34d44db9192136a234c8b708d10f4645283d09143228c1e8489f91420f42433c8a707a1219644f83d0856b219c15a486390ca0ad23f1c8630569005e3f180168fd31fa400b47e58fca005a3f0c7e1002d1f7e3ef8016a41b01341c64a2186e62882150c6f5054108be379822ea3e71bd49b051c38f7a)))) (q (q (ReplayFast.packedGroup 6 0x3e0eaa291e5015a3e0aaa2c0b101563efa87cc1f303e243e2883d543238207b4883554383ce078c8894ed7aa5a3b5caa0c1e11d4554fe0708036aa7b3a842cb8f16aa7702bc765553981623e02a9bd5371dfe0fcc772553787fe0fe491f55358a2a2392a99c05b08560272a98c0ab1f3954be02194f6aa5b07aca95c1e503d23a52a94c6c528f1549e591890caa4b0fa41ef95238dea1bcc3265521803a0064075551f884e3f421cec4ad073a132aa8ec5d308462192a8dc321063e0b5c14c551989a203faa8bc0632a2b011c039551389a213eaa88c4cf0842227aa41c0832905543e02d8398aa1b0394039550b962a0f42a84c04728d953be0e592df808e4b7a9dec43908b129963ae8520882f176c202865b03be18f4046844b121502662028a650119000620b913301323a846ba8d73277a3d6c0559105000215841dd807908be09bc0a59149827604d44a6400181323a849de8f5b0156441420b9133077600042b98079029609bc22f412b80b60e5a000cd732286000483c812f01323a849de8f5b015644146ba812b0aff253403c4001a77a3d6c21780991d4202ac882857f009a447c1ff8417226653bc0008ffd00fa50b426a882707a20eec8a495058ae6117a8a4c6850cfe45242e9914aa77b0264750857f009a447c1ff8417226600047fe803b28763ed421c94f92286048c83c84d5125a4f2c97288cb07764f1c89e847d277a13f42fa85732292102c22c457f882e44cc1dd8417226615cc04c8ea10afe447c1ff8417226600047fe8d751ae6117c039807900ba017c7ad80ab220a5414342826f129a450c8a4814b024604bc878907903be443a2bfc417226602647508d751ae60edc203920d07161b842bf807300f2017402f8f5b01564414a8281bb0ae6121c22f84ad0d0e4e54264457f876e101c2bf54ef9aea0dbc1b8911f22560edc203804d0aff10cc031920d07460e2c03a845b0dc2065c2bf441781323a840568f5b2a16026475080b1220a02b47ad94ef22965434a1d91432a1244f42a284cf084601741fc807d00023ff41e888a1261a222c27c847d082e013488f550b86de0dc488f912b25a30134968550981323a840568f5b2876450c058910529de452c08a907922221354a8595092a1b176c878550b83b643c2a84c0b1220a53bc8a58423015a3d6c1fc80011ffa00ec03e892d011a048c3fa893d10ca0dc48955507a54a033418784fcaa031cdc27e48d589a24f2a04cc0011ffa011c08e913d0132452420c946d011e441408981cb20f2444487882f9254a20a441287e7111623547ad80af12ca44cc2ed914b29eb0eec97348d580ba105e0008ffd00e60ea41dc94f48133047489e80011ffa100404c8f5b2876450c26784172266151446a83d308262adc88f8123025a11f483c84f917ce4f2a46ac0991eb650ec8a184172266108408e913d008e023c08990792222020446a441781323d6c02e804729fd026608e913d008e105c89992df022641e404c9110830f15dc27e409b8762116204cc1cb00fe2354878809b0132061a20bc07f023a44f40238425022641e4888873711aa105c04748d589a210040008ffd039643c417c85d5254a20a441387e707a20054a79487790ee2352000c11900012f9e41588d480033a8400091331aea35cc08d95011eb602ac882804917ce450c1dd95058ac201e4039845f037609bc55995038276052a5f3c0ab220a44f48888d751ae60eec03c807303762acc1b085730296117c1a4867f0d0e1a148a5914d0ea643c410b85470e6a2f9aa80cea1000244cc024805d29ff0eec039541f8fea0232000c07d1aea35cc05883f9015a44147ad94ef009250ec02e811b2296504493d80732286028489e9111084624f40dd81b30752133c10f912b05a643c41b89425017a176c0ed889501d60004a0f54fd877601e2a7dc3810aee13e2a7cc12d1f6953de1f98380a9eb501c88f54f38baa071a2f6c5ed070d06ae0c681aa882f105c89e8413223e0fc408c81131ffa41e4888847d09a213f446592e5254a0be4878546d883251b2a78c44526cd53be0568f5b29db017490854eb876601da9abd3570531189e9b5817c8c3f187c1ec8626a9d3190c2e4c19d0b9146ae38d85272355539e0c981bca6b303d42a8881f11cd06ae0d5935906bd539606d80f48e3f1c7438f83eea9c70cdc3b054e18032009c0c24227844e04dc90754df841a0712a6ec4090ada1172a6dc6c50e01536619d921aa82b01a4a0a54d78e1e1d82a6ac6c905be0c5446354d38f620d2c322822ea9a31b0c07894cfa72e1bf2a66c78929970cb41ad54c9880e4832a63c0db26d153160848302905b02b407a8129105a20523f9c42108a61fcc28e54c38f360b8437e93a306b553062ef8622a97f1c6c3bd52e1899e4b82207c4dd08820fba02bc057081d52f633c84450ca152ee2a28452a9730d343bf54b78a96198422954b58ace4f42a59c86509fa52c62e8872d0c454f862a293e0a95f219447b85fc9223013c48854ad907e216aa55c139029552a637e93a306b150ce242848d28654f5622093d4a94f0f4498684f6a863189c310871d286152960f89170a94701f40eb814f011a1f843fc54a1888604e4051549f86d209e245ac8071169527643288aa8fd302e426887e8a93720e448054998ed614ea9e8c7490a1d103e2d5840ea377) (ReplayFast.packedGroup 6 0x214043829704ba09ac5058af11f320814b0882170bd219c214bc23505ae0d6443e88d710f624ec43f883d12ba0d4475389df13760a5c505826115e252a457b961714530f6c1f1845b0982117214bc9bb046a3dcc75389df010a08240c5827722ea1964b048217052e28a457d8613040928a636594d70e762bfc38a885f14ad0a5e2ea8a29052e0262b04c0871f3145d601e81a29ee7021c7b980851d7a02b44ac919e9e3f00b400d8a330306583c1348a7c9d4f02147538ebd1e3e1fb40f391749e3f072c7538f1f2c1243da78fcea7010e3dcc0428ebd03960fb41ed81e303e21fb48db86210d0a02b48cf4ea783960fb41ed80891e3e18947538a0b037e4ce452b55f986b21b14afc4ea79e3e0f6c1f681cb0c420214b0e8ea70fda099499f4ea783a20734753561d83960fb41ed8f1f0c4a1884016801b0302284452b81bf14161bfc1328a7d049a1fb278fc1cb010a587cb0e96231e3e0744b1056238396074cb10d6090fd9587e0eb81d91e3d5876042915121ee077c753560f860e583aa54c2dd0d8a1e94a5442978d960a5a4b8c2e10d7e0c2c38a835b12e21ceab0dca5710be2bfab02d3912bb229f41218a0aa37b21ec49d96050ec2282c314822c930f2bc4afe83db07c62b4422e8451130e46f2b0cc6c50529585eb08921cac2b0ba4b09c6df268546ae197818b04fe2bc437482e52c2648742288ad10f9258443c5866115fe46ac96b8abf132e037c9ce561395e20f6c1f1845d0f9248a43c58aff06821584a5f5611810a021c7cc80ad1db5583e18a8a5714222beaa52c0871182282c042939114ae439c1348202a1cf28cc042802d0036277c0c281bf061a439ca528eaaac1b077c7a5560b83e2077c8765609805a006cb03c1b70301581631787930e32538aaecc0892bb1580e1a5877cac031e24affc70f0ec557f6123825904ae57f2125c23b049a092cafeca0b14fa1bfc4dd55fb8da64d2aafcd3a328f157de3f794e4abeb24ec3b055f38282265a3f4c0410fd157c698992e5038a07041e780110205251e16f894726f60d7a9aad35501dd45268a48070abdf4b740b454c38d7e530a9dfc7190ec54e7e9cf93beaab319e4aac55ed85d61b8c0bb82a4abd71c6428c8762a7534ea41af55e98cea08b2af3c2ed0545579617686d92685578e33f94dcabc30fb41ed808505d605cc0fe8205268609ac37186df0c39577e999830505721a7c9a155dd841209daaedc6e501aa4e22aecc3432665575e0ef95d5880a0232ae9c14f2605228644588a092fb0bc43dd897caba3012403954ff8ede04ec29e52e3809253fa48cc12512324b8ca9955cf89a20be4ad5882329bd1eb61a987350f5957360969416ab97053c475455589ba10d42aa853cab9312ac2e282d2ab8f0f9c32b55b386a656caa6fc5db29bd57162069562ab4301a445995a109160f3c31c551187ea5442954c08105f2176c9544849909213eaae1c1ed01195276a4e8452a413460477381db24113dd600c8f74ab8318ec485c84b121556fe21983b12b7b018c1d155bb8a86052aadcc3d3011d2a2e02e8a8aab6f01740dd81b32b6b290405055b38e6a0c7aad8c3cb00260f34ad582f92b5f20a4ad6c7e7038d56ae17c8102ab530bac14f55a7836205440be55a5817a035aad1c5a90b461aea483c0a3262e048c1048906ab4310fc45988ab0916229c290851d0246126405483a7041216ec31f559f828a24f2acec42308424952acdc04d071d566639b95978ba60262acac42307e6501c4c194b685c70b8c0d1455f84fe0cc42af55938ae6052aac8c5df082a103c78a83eeab1f02042ea81dd05f20f4443388270fce040c00894f2aac71564ab155178776545aac6c4cf080221a2ac5c3ff007e0e0222bc4090aca115aac4c21b1482052a04dc4330aca026aac3c55508b15616447853f0bed560e2b8845eab0315cc22c557fa5e25352a5ac3d708b14f4620a94b4a6d310549e842ab85b24da207bc0df11c903be07b82ab01dd511e387875e80d701aca23557d88260e2aabdc433086a12b2abcd2972aef0eac93e557580a20e42ab9c429072d55c6018801f01ad047e029811f030955be0d2938ba7161c02ab6c465090155aea568298aad301a421f83a0aa3f10aca8f55678e0255964648920a8930064a245563886a1162a48c049292201c2095c42b0255558636186fcaabf14ac1a6877caabb3d6c7d185971fa9556e37482e701b6218a5bfc1f316fd55660fb94c0aaaf555c8d781f322dd555e0ef81db244955561fe83f31e01554e1ff83f91bd155360818939927202328b0c1db03ce4d048b04ed7aaa2553476b555197364d0475f954f83ba3aa25cdd1071d992e265c48ba9089e2e6a5c4c44d08a22e825c1c1f103be439a5bccb7716f22dfc75181d51d712dfe0ed81ed21e52de65bb81ef03ba07cc7484b7796ee2e5c5bf830717112dde5bb8b83061e2de25bbc30b062a2ddaa46c08329194d060ef93408c03388c1d58e0a8433063c10c45f98bf20f043004cf199e232ac0578cc299e302ac0588cf0996732a4659554d83d6441aa67c5971dc936b638287dc99c7533c07a4cb39b5a338c0568cb2995332a405580b119dd32a666080af1951552e76f80af1cb555263fe808caa8f1bdc37884c4aa8b038c01b4f83a98a53640a54e519ca202bc73a4e679f063b3473380af1e01)) (q (ReplayFast.packedGroup 6 0x4e04a94464781020be42ed93ea85c71514a8e88cb2b190a5e2548538849f191c32583ee8497063c31689788347022414b878104962bec0d1933914ae093c4ef8309061a29f451987c305c6576c57b8941155625a4591867185ce5582127c24b15f60a5c3c0824f14fa1f0c57b82e312822c8c33889bb2bc254a4519467185ca1c0a171c08904962bec99c8a57052e0da4338424f8112092c57d81a32672295c1278aff06660a5c3c08085060e28ccaf0896913760b7c38593b70c26098411a820514160d7c0ab818b10fe20f4171470b84962bec0d180892672295c1838a3312d23a3c16f95e113761b7c1a8824f15fe0ccc14b878115e209543ed870906be0d66151887f018e4ddc077424f8112092c57d81a32672295c14b87810f6a1ebc3d88a7d15ee2bc41848327060e1c5417089df146624acaf0937b137609541af421590fe2c8c38141a384962bec14b80892672295c0d1821515fe1ecc3d88986842b068c3858a7d0112092c57d933914ae0c9c14b8781010e1c6410a8af1049e46f41ac424f842a57f457842158112092c57d933914ae1c640d1870b14fa0c9c14b8781010e4edc4ef8215049e08e443d8a0b127608b43148760842b092c57d81a3276e277c044933914ae0a5c04280871d7e454c0ef81bf238257a450541a38e1629f4044824b15f64ce452b8327052e1e040428087046a0d6443f887b164620f4435893b0aea2b4438a8aff0e324efc17e87610a22146428a8997157e039c0a08349141618bc0df821515e2277c3e0861304d6081457b89bb02ae0b840d1471584962bec14b87810f5e2bdc1708702891f123c151470b852e0da414b824b15f6284452b87c90f8e261a338c29704962bec3da8aff0f8e2bc43c083330e320d8c3b086710c5e282a127c24b15f60a5c3c0824f15e21f041ad82e115ed0d66044824b15f64ce452b82970f020c9c50d835887d70cccaf5424b852e1e0412583eb14fa1eec57b86bf0e161c543f689368e170fb439683db04960a5c1f58a7d0f7a187442f8a57010a0c44385471584960a5c1f58a7d0f762bdc35f83ed0e5a0f6c3de861d15e2217c52b87150f02021439d85f30e17277c1b4820287d7092c42f8a570e2a0a5c3c0830b064e3a3c568896905be0d6ca61887f10fa2bdc9bb88d70e7a2aac2598abf06bb037407a424b87d629f43858a0b04960c2c514424b8e16282c57f83eb14fa0cb439682970f023a3c3ec87d7142e1c2475382d705ba28cc4dd819304ca092c1ae4ea79d1e285c1f58a7d299a2bfa747c575052d1c2e14b857507d629f43858a1b85be25a2385c3eb14fa090c3854a17852e0fac39687d715a22bfc53e832d10f6286c49d8aab2c0212cc28a8abe8e170a5c1f5872d0fae2b4457f8a7d065a1c3c3c0870b1556286c1ac92cb142d286e57f83eb14fa0cb438782970f0221ec43e893b11ae580439e8519142f0c2c4cb8a1b14ad1c2e5688aff14fa0cb414b878109662afc28a835f13221d8a37fc5750fad0fae14b86ff14160d9c1f546ff95fe1c3c14b87810112021c37f833d13761c2c3e6826715ee08b411486bf05ca18a416686fd123e24ec3b0875f06721444af9470b867a0a5c1b4867187da0f8c0438a1704590fae57f872d07da0f6c1f182090ce22bc4329861d0c5e1c2c74795fd07d53a3e13489df272217cc52b81bf23691c2e14b89bb04820da41f54671866e1c3c39682970f02022404387d10f9a2b4457b86bf0ce226ec17286fd123e24ec3b185110a3214544cb8abf067e039c0a04671852e1f3457b87d115a21e0413783eb0ce228cc38594e315db25043f6cb230df5092e0de81730496277a385c3ed07b60214043820d042618dc72b8aed032e06f40b989df0c4a07ac7b74671866e1bac14b87810112021c13e82db28f2247c49d87610ec6083c288851926b6265c06c833f02810a5e14b824515f64cfc1f683db010e19c452b87ed15fe3a3c53e879f0f362bc457b8adb0e164dac505826b0c4a439a747c7ed15fe0a5c1228afb267e0fb41ed91c315e218743cb94a526d62bda3f6c297048a2bec3c1878715ee2b442608ae88ce3091457d885f27222bfc3c48a7c852f02240438f73052e1fb43388e8f1416082c7a482f92c0a295a747c0851d4e277c14b867103fa1fb4016801b010e576452b8e8f14fa230419e93a503053a3eb07830b14662becaf093b7137609545784a29abb2295a338c2970fda02140438f9901563b6a14bcea713be0a5c505826114510a5e14b8f73010e3e6410b922b0ce228a614b83db07c6585c440c57308b919c614b867f2c2d0a5e75389df052e08d40448f1f02e626ec3388a5727224ccc1828a1b14fa0ae4192869f132e0b7415180c712d2036c9d446719ee60be404380891e92021474780ad12b2431a14bcf7301120a5c3388a7d2c1e28cc4408a5705f24372440c0892bbd19c675389df052e3dcc044808704be4e445058a5705f23d2404b8143132d0a5e11a8ea713be0a5c53e825f04d209b450589bb1d4e277c9c88a5707da0f6c04282052c2e187451491ab15ed0a5e14b8327065a586a14bc2351ee63a9c4ef8085010e0a5c5198f991db6445c10295e1007a053c2f489bb02d20b7441883592626220496980ad121e48ac338867915e10a5e04282971db545d606e80f0852f08d416b83591102243c7b98ea713be) (q (ReplayFast.packedGroup 6 0x1f7c0e381c1146601641e782090206028498b812d088a35620e4c1c9002f005c67b41c9901e07240588939050609fc1ff803f243a079ca1d8e17022a350426a954c927310e41dd93c683930724407828304fe0ffc01f943b1b6e045469984d51af2040a407c1c9101e02c457094f907fe00fca1d8fb51516048c1048d0f127236946964aff837201c249cc28304fe0ffc01f8dd31a8e38ac0f384d512720412570c3ff007e384490e81e7011a1fd43fc92e5101a2bfc5708d410222346a407c1c907fe00fc6d8880f1b5653e4703480f87fe00fc4078e079a66369657f8d79904e1fec6bc808c9a1f09fc14083ff007e381a407c12d127a369407c83ab101e343a703c1d1193a07026edc4ed2839367602e95d09aff0f5c1f486249a1f34cc0888d0e9af335e40f381d11afd35e66ce81db1af132962218139241d328e010803502f932861e983e10c49326e371934290231a7c35785b480cb290403240e5844611142ef8e3d2422194c1398275241e03941a682ef25a909ee37b80e705a5072600b8cf704f61a1470e827b0d0619641ff8e430846072421f84431b2220444598e371c92381c2a483ab08a50726721842300ba09fc1409317041236442ed81c91086240c31e943b1c6e1d747244909885a383a13dc27b07a60f8421c843f0c42163470e83ff007e390c6c88811111e2422408c7e71022376a484c3830756381a13dc27b1936328c48494dd1941328e64d827b194632844844ca380ba4c5c10d820901460d24a76827f05020ffc01f840b0f6611741d483b11c8617346c885db0392211444583830b1a188430f85e311764b5c65186df0ea21f2413c81b70376584a651c27f04fa301c601862b1801327e02e8087129a01bca9f4c9d8fce552264dc05d014653b4141827b07fe0dbca1d812d121232746528ca3193e326c211938189aa191a484c05d014604cc98b8349129a24241b28278a6ff1b6c2da535787761eca721d4ed1c851cee022873aa68307ccacc531b85b24d5a98cc03d29454c160238932a60307649eb52f983a64c62976c40125f14b760e795ce92e31e6c4b852cb89aa50fa961c3f72a3948ae17394d0a3d30b64a6351bd87664c6a8d5c0832849445e21194b681770dc405d464b85b6192a873c40d23d13e6626895aa9ee7158ca7f4f6f802a56c278fc6c10e013b6e0f590f89d4f07ac9a04b8383e62e0a747c2f329cd38f611194bc88d3010c234492584fa2492716c0492b4937f616d96189bab012cad34dc3865a58026dec42b2a1d362619993be9b0f0ffcaaa4d4f87fa5222692c2db29b5089e22282269a431394a224d17880616b223cc13108f101ee1fe807b0705341e028957c95f7104caba4af78daa4eca568c3e10c4529f6481863c946709fc140831d8bb6071a00bc017015636f20bfcdd502fd005e00b831d015a29f2408c5db10210c7618e81cb002e00fc1b7807f050609fc140805b015a1f844228d910382085c70e8e430d0a10dca6e431d9bb600fc1b7807f05060a0400b8415015a28cc0db8ad115ee076c18e8e430bb6204442287e100b249c218ec27f050209f433c955904e609e4396820906a207049bf831c95ef2bdc6c34ad1807e0ffc1b7807f050609fc140805b0fbe1f84443884515a2390c6c881db042e0702519c0ad082a28cc53eca7d1c0d2bde04d8d88946700fc1b7807f05060a0402d87e1108a28cc2e888111b212b469f9858d07060ea49738e1c94fb026c70e4a33815a00fc1b7807f05060a0413e805b0fbe20c40008e1d03da05a434293e894371ff42ed95ac802f005c716481184fe0a040ed81c6901702b490e463b886a158449b4095906e517a049c33d0461005e00b888d0eae2b8404a836f007e01fc1418281110e1f7c05580ad0126346a04ac017110e0dbc01f807f05060a043ef805900b657441dd8afa802f353c08880171a41024e687803f07fe016402d8d1708660ec468387b31a4a07c42cb808d25ba2b4200bc0ab15ee37f47218431007e0ffc03f940708d229f400b83a91022202c3ab805900b6024c04a848b114e1fec2d68a1b1b4a10cc51983a10b76126431d8dc30816558c22c8db70a86147e267851e8c77174c2f8863a94370ea450d83a91c0e000421981f10f6638f26a7ce8f1a9e02ac57b8dfd1c8610c401f83ff06de01fc141828109a22bfc4128827101a1f841e88a7d00b6174c6878d171a4a10cc1d887b29d1f01fc74783bb15ed3a3e01f836f05060a04ae880590fc2209457f8d4e95c311f45704dfd95ee0eec6fe480f807e501c4078a7c9a0f343c50d8d0695a307c45684dfd81562bdc50b8dbc95ff0a0c13f93e295f702b41d98dfc95ef02b470e49e593ca1932578c04b2c0d2b86141827d00760332568c28104fa00f40b44abf88224caa555c6810c45005e141828106de29f43ab801694fb0a0c13e847d0199295e1db94c8946710ccade455389ba154a4c1c98308a528a6039805f0afd026e204809a8f67102c3d94a1b80964bb250bc67f2a0928461a4822a941749ec0dc943893bf10cc1d049bb80be55ec264499788760fba4c3c833108925a621692c2926f102c982487d86ee2b8242fc371099e109c432483d8a561dea3f6c4cf09f91ece342845a8e7b10449ff473ba6020e0a38ac43508b91c2e10989188cab02e448c464f8caa0f84327464bac32) (ReplayFast.packedGroup 6 0x17e2a2dc3a926094f4e32e94cca723174caf052778a8a4086a0385771cdd3fbe091893c9fc313549e94e6f89a238c623e84f89a6315d47374d2f841221022b5c56b08a522565ac889523f234bca1d8047023a044c49983b3298e517c1f9836f297a47b48fa84cf297622b4455948329b534be69780a5044e0fcc02e943b008e0474a0b893300e2048c09983b3298e34c48f68545099e38c445688d908a6148432c945b0eb236fc6e0857514e21f6c17994389c630dbc40c9483261235f46bd94a521c934c6a0b81232b9a0474a1d91eb2c0e4252697c11d282e57348f7812321323694686c1192041225644a8d0d1a6250ec023811d022624cc1d988850cd60fcc1b78d2f24da133ca5d88ad1156520c71891909a5f462c697926a9a630fcc1b7943b008e04744999453076649dc9379283297622ac140918e9a1b57f468684212c11225644a939091d71bdc379853a912b107c6868113023a50ec335841f07e60dbc6988895099e52ec45688ab1032520ca0388eb1c630dbca7f908a91d704648094895a346432c0e985d5010619ac20f83f306de13541419483115222ac44a89031096114c95688eb041a248c0068515072d34c695191a91a5f34bc26890d09a5f1754041836f10ca23dca0e92229a1b044c08e866b07e60dbca0b81232c1234bc71894bb115a343426794831a6134361f9836f09aa3694a4181191a1934beb048113023a19ac1f9836f1fde432c26794bb115a2064a419309280e41ac6978a0b1fc13fbeb049417024653c4104805d023a011c1f9836f09aa3fbc536808f0232072ca3d8d0b1b4a363a7f7d60909aa505c099812329e2082402e8227008e01c408e866b07e60dbca5281192c1e52ec6d288ad1032520c9848feeac1f468c9d2913cac13505c0918113023a50ec95190d12c0f3694a1d96058232416ab00c20d0bb6053c97b5391a7220fcc1b7811d2bfa514c95592bd099e52ec45691ab235d57f6089811d282e048c95590d91b4a57ce08c9060a72350ec9594b5996b23c5c76583f3075619ac9c855eb89aa57a644f8902a7230ea47799415272208249d28eb6a90f020ca434b5996b23b2aaf0c8a1261152ee21094baab631ed411749839306501a57fc04b15fd2d665ac95b11e2e19aca1d83f31d423c2478793090a8a10844c155b19e2e19ac02589330766000cad883f306de04447448f091daa51e475b55b19992333402e804b00e206e40d883f3148250e405095b10a86114c45688191e12577ea038e78a5e70cf41b54b599e2e2d64103952d1e2e19ac02e83f306f60024a9e8bb30d1a111498b820925e63adaaecc27b21c71bc42644b599e2e012c49983b30006576476a81e900960dec6668b590d4a1adc2d7820321c52d6602e804b00e206e40d881a10ad219ac1f9836f148250e408a80a1029608241a8825b109e3a245ac8f18abb350ec78755cf948250e405095b1829656ae19e822aab4f0ff41c193230bfd02f605e8036ab4b174c2148864ab33174c214889eab1b07a4abec73727c555d61a0877caab31224aac44db89b62292394c7290609556605f8d20aaab1c2417a415382a6162aaa6c5d503a617f2140c083050153fe04094feaa93174c2fe48f591ea249aa9fc8dd11e2245aa8ec7550fa9544e26a958eaa1f197c94c48419082526aa7fc4d125854ede9db8452a8ef0b24a3b5481911e14fc2fc52f38baa4bcc03d88f7000a4c4ca4052138102484aa6dc28320fd534618a864aa99b165ca4454c9818200daa63c41f0842475a882c597220952f62ea85d322c552de0b995a8a7db223414880b927d952be3b5855b0fb552a614282890d4a1adc2d78182a94b06e40d882d296b3174c1414249849208e45ac54a380860e0aa4dc5d503b24e6aa44c5d300f551e6268958ea8bf19748fd545b8cce47f2a29c665257951161a1822aa87f14cc3eb53bf809606e49df5427806205f2a12c04b28f9387621f8e1c8483079429f85d504824bcaa0ec1e9256d4bce0e992f284831f9c41b816704824e6a9ffc5d502ce4faea4d85fea7c7174c32f94aea7af004406653a583ca17549d253b7a58622aa9d2d3b727494efe14d817ca76f4b3c9cd53a98a7e17fa141c08105054e962cb81e50bf5284649e8a1128294e46499930500963a82908c933260a012c100520f810e01740258a68a1c70a1414481849c870ffc01f95131c7b4c3c0464e37a25e4a3468d91949c570f5c1f486229c3b1bd437b8069074d385ea76927f1c230ecc6d54e0f970e11445c24e07a1aa15248714dd3811a220c1c04a1b87fe00fc17c8a1b011936de8c681d72255351e6a3911503b643d26d8c21f026e02826d5c5b300f13696a038e0d11a936462118421254d35e633092ae9ab30eac9364d4783da075c8b940e58446329411385df088a19e432980e504ea1acc1b4877a9a83501c4418d169a6714ac29984c49a5b02f4075473b829e1cea64fd27b0b67505410f893d087e53b402e81bb0b6601bc1d183a10d5a039c96a45b38376505410f821b127a10fc1ba94ed00ba021c534893304f60e9c37a85b3193d346e0a794529a1f1054a134ae1882a18741f4850e95a30f4c5684a33a266075c8cc480f88420a0e26a88648503133c2ed945a8393134426790be802f005c0e481cb050609fc14083ff007e0dbc03e8d91011a1ff43fa87e725ca))))) (q (q (q (ReplayFast.packedGroup 6 0x578ab1cc6671fb158de32d96338ba658b2b18c56108bd5776a4d95dd02cd52062cb9481261158b63998098a8df02343fe88752c3a0be4104946f063d552632d9548ac534cf417c94898f520c7a83cc65b29111c4e38990792c1b07c41d48079036e000283cc7132c5a58a433e86590752560c01f83ff0aea485c03c81a1036e02343fe853f106e58c448a8f9520f2165c2fd80ad2c1941e60db8d7520f158a61b483a92b0658a401f83ff00f206842ba8cfb242e02343fe88372c6658c601f9635015a58c489956358b2e4c8c895c3ab225558ce0d0803f07fe24547ca90790b2e02b4b18c167233141e66b98ffd22864b2c7c39078ac5b1c4c1d495830bd20decb14955d2c5a19f401f83ff1f7a3f5c4809622ac5b17a41bd87132c525574b1683a92b063ef42ba807904ba2e22b16c36904ee0684b14803f07fe3d6c04687fd106e059c7b65629875258260db807899f71bc437987da8e271c4c1dd95828e27582432c867d19f61c4cb16803f015a4c8cb144cfbac1219f432c871319f607cc405562980f658362e985d5233933ee056929919f64872961d2891a82412a67dc03f0ba60ffc0568e1f1c4606dc025836926824a242b7811b022a412c86092cb011a026494887f90e5a13744458f8d28e60f4c23a8f7325f6485c3848d330fad1c4e3898cf783be3db2389d6091f7a19f432c803f1fae1c4c9a08f928e273f1c01f96110b1e165421185d319f633dc3c083ff00fa0dbc04680990fea1fe43fb92c3111622b4389947308a6119c452811511c63d14407854eac1358a4b0696092c5b07c40ef80ad21d958260569608ac1b58a4b06803f07fe17a4b14837b2aba50d2b14d629015a0da4933921d036e09dc10481cb007e0ffc8cc961d218258b4b17c115251158b61ff803f24ce072c90e81b704ee08248cc961d21823504088904aac533ef41b49267039600fc1ff943506d206dc13b820924ce072c01f83ff0b1a3e4c7b6961d1e8a58a47eb865d268204547e3562986d2499c7b68f9319fa33e40e581b7009600fc1ff8b0b24e24bec0138183053658a4ae4cf331a823f1a035c43d0fba1f64384876d00d60e84ae483a2ac5704d40a555838d0e560ab06c1f12c1958a696382092c3a589e08a8f44ac4b174c32e85fcac47174c32e85fa9bb7376c0874539917651343ec44a7894e10ec29c562184421db4327561f8baa3d9a2ffc5970bfd587617c95f1283d57760d095dcac3702e49c0561987ba0f5422e45ed807e11f497685ed1a2d4d2624693488bdb0f3c3fd930d0ff2222c1fe85ec9f1b00fc28784751ba5159620485651f19585e93a83c3216d584632e9488ac1f0f0ca0f5521a09643048879290aa030be4af8496980ba2bfca1c400392d2000c8f154c7a0920f0c7f35499a32e0f0c843521188fa133ca8050f9867622ea20bc4270505000e00183ff12d250ec20b8f950766225449e8123025a43e40f58079087e01741d1819701160dec00481bd05de484434693232a1e4bd61038bb2a4230dec004893d0246505421f805d0746000c1ff8643242243e40f59323176609645c850f9a52641348619543221d105ea4c8969000643e497a8e231c3e105a97ac969293243e400181eb07fe00fc991929925ea2406a638900882f50ec451805d00962bfc03881b114820284104803f28ee34c494892992332105c94d50f992d2388c70f8003293207ac1bd89692a420024991808b040211145638133287650e4b0783a900f20bcc1778b9104b22ecc3498575099643e4264560f800607ac4b495212c134c8caf0552180ba11145638133044e012c0388e1f1c465292a4cc969252d517614280d6a647165c8994fe18ab65262269c5d909a621925acd45d01ad2846254952092d328445ac83a900060ffc1b7805d1fc24c8c21f8915074616ec5639415025a08248fc91f528be47ec84b85d312d13f8602e8a1116b20ea422291f9264624548fa84212ba22b1c80f8123025a457c7f09096a64728445ac83ab23b1441636d85b6a1f311ac2564b9d85d20b4a5acc00314222d6499183b3112a022c1bd8009220a080487c8b9cac0f1a7435586f1092e131aaf0c3ff2b9b00fca1a5323800628445ac932321f20ffc01f91052869536e44894c788960232991cb591422000c6df8dc100ba2bfc991804b00e206c4a1d94c7007e290405091f523f60824a3b915f1a6247f420bc75d082d4c8e6df8dc128712d668fc8a118162000e991945b000525a604084d512d1282e034843f074650540ce8a1091430ea444ac04b12650f0e21682828483155c26e891a8007000ca6d83fd26462254089811d212242f41e190c5243a2d6408c8fe680070f0c9918241127a536c1fe889506de4874ae684d10e6e487400191e723a64564214958e80074874040800303d2563c9f1919c87874c8ca0b8241a9b64c8c44a812d2bc2424409c812d217e0ff41b7811d217a133c12090c5085a487439b81e927c6020c8434241827204b485f811d217a133c1fe83c320e64c240228597111e090484343c3823a42f46a18d4507fa421c90e80830baa1cdc1e18a0b1fcd0f0e1b7940707862282afec2f929bd578699188952b9a048c6d281192095573608e9288a9b7225494b54cd80ba0282991c8951dfd2d6632f85d3280e4c8ca0e489596b2516c44a54bd9cde2f9c46a4a7594ea) (ReplayFast.packedGroup 6 0x37966f286830a963f62081c1030022071aa0fc2cf04652bc60fb8af0a647053c50d530187fe00fc71ece3d24eb1cd4970514b84125872877c80b035643bc056929716db0eeca7e857308be19fc1358265257a2db410b91aea1df06ac7ea480b8396202c0ed95572296014c0db8bb324ea1a146ca90eea4eb49d440581db015a466293ac80b229b076c7b6514b901607b400050ef8092378a6efc73509fd202e40581ab0092072c9128ddf1bba1a146f181b72222075c8b750799eb641ae0eb8f6c9017202c7c94de58cb219e422984231fad378e0388dd704f1299621884d5024a299248dc13f12352e761a08652843b08745ce4d5d851651725d9c285051205f25cec22105a52d4e1428b9c8aff156c9ea42fba33a174ca4c421f85f253cc00880fc83570dec17d8de5075206aca0a805d2ba22a2c6d880a1026635bc03c894d0dee1a7435586f1098e13242b48496835737941d4857f05f617a41bd821b0446087ca1d94591b5600242e68bb32b0635746f1877d2a0a08d4130826504ce2e445dc8bb116a60b7419681aa97670bec6f283a91b56087c10d8bb306d201e42ba92170376099467d809f00ca35be70f83ab1c112ece2f4837b05f637941d494590012088c2bf8d5d1bc61a2495f8d6f1766097403c4e1b8a1a1d524c3c5972936261c0b34e17809601c26f2c2fb246a58f26f1c1f12c81366e34e86a70de65472480d43b158e0194480812d2c1e34aa6ccce1f1c4601926adc12d0266356c6cc961d1bca378c5204d999b3636645204e0ba522285c9444d7189de0fba6b7c65d2a35285e140941e8bf30da42ba95888aff17e46b883a9142e0bec2fc84391ae20ea49e383ff15165164104857f229646c495685d50e624c022bfc36f07fe0bec2fc94f9087235c41d4945928762a2c1048d6f1f6a04cc02e8db11b564f1c01f807d1c36382c3988e2f0afd35c62fc82fb1ae20eeca2c4d718bf20bec545820929f253b4a1d803f07fe0dbc6b78d712c520e0c44787e72296526c8d84d6f80fa07c40ef8d6f21de41ac2e9865b1c2d220633f88809c17196c2e98e0b1c76354c48484d52b32240a726d2232c1e428270dc65b2b2d385e21695eb121135c601f963b20f117e63c082fb0bd20dec2fc8d711c2e0ea402e943b29da51646d886891c9a0024991877d1766323c94c8e1f00f21d740d981bb04ba386cada4e179ae217e417d94ed246a00fc9919079253117e63c082fb0bd20dec33385f907520eac02e943b29da3844a2c8e171b621a2493a80092c6a52222fcc6670f020bec2f4803f07fe0dec6b8805d287653b47088db10d1248d4451877d001258ec1c18c8f111e222c29f88af0bf21e1c2294d7185f607c40ef923521e13296399954880cf329410f855d027223aca508067088635c2724c2e52add35c60328365295535be0f881df21e924066b78d7100c91c4e2cb95a68bdb152422942fb85f60ea42f68a1705f60ea4b0485ed05f6240472487131aba0ea42b9845f0cb24afc2e983ff2c6617ea6aec5972299220e1ff8d17110611a2503c28111ed240617d83a92c1217b417d83a90ae6117c33f86591c9200fc1ff8a070e62357448085f89abb0ffc1be96291aba5522503c2fb075239242f6857308be19fc5038659007e0ffc04687fd0a7e4ab489e85d30b2e17ea503c45f0cb200fc1ff8409278e0f7c046962d0ffa1fe42e9853f111658a41c38a070bf158ce01f83ff120158b601f83ff011a1ff429f80990bf61ccc2cb9110ac53165c8a54d5d91f6222c6a780009ab7356c6ae82d2ac1b10bc43253ffa6d6060a2f6c2fb0752582438985ed253658342f693231c9200fc1ff9629243a1ccc0d093feac5317b489953ffa7fe4662b06d48505f517b605685e906f6002417d83ab1c920ea4389955d2c723ec47ec8063122a57447e780791e6615242f68fc70ad22e9e63e826b174d033e4468757019d578e0568fd6aa37196c94d401f804e007aa44c75d0efa323a00fc01f00e54cf603192709c93583417d48798ae64f2217dc2fb2c7a16560db94fc85f7590c17d963d0e2600fc43c933d0b2a02b494d459587fe00fc2ca8e490cb2350405695e3243a4a248cc81b728de51ce08a90c09c9302b490e929b1c92466299ecfd91f7a3e4c7b696391c931754b16487990f2392499e92bf0cba4a6a99ec0ad1c9b196c94c4e49815a487494d9633253121e67ec8fd72c6e3e4a2cac0ad2095163e2c6964485f758f438996432912055c01f9629267a48a48d985d505f6569c39b963e85f746cc7268e49245218a40638235007e0ffc2ca858f015a4a6c33f843729ba4abc04687fd0ff221d4445947308ee1cdc2ea80990ce624344ae951b05f621e299ed629015a4cf4af1c7330e624874af1921ea67b0ffc01f80ad2c52044404687fd0ff214fc445947308ea06dc938949100c2017c142829b2c8e4cf432c8b0b1566377ca378d52ac8f36548cc82d30cfe2c2ab22c1b71eea49c2b14d629036e01e405683bb253558a6b1487330e62046c90f5629807e0ffc08d8111011a1ff429f88752a92489c95690db1c8658a48d85489ac861c4c7ec8f931eda1754399803f07fe046c088808d01323f1c7a287fd05f2390c43a9488ac8717a4aab564183be43dab1fc11b255d58f601f83ff170658eca1a55dd8baa577432c807aac77165c00055e3886e)) (q (ReplayFast.packedGroup 6 0xe0423a9075082e048404687f510ca13340a5806f882a143c3a586130d0617e402e8db10f66021c037809f04ca1814010807080df0174043931700de09c25c4cb8904e1105e6a083ff06de150c2b484531156585c9518417219541d602e82671fff050c0504e0f8d4645a2480c5db0f66350491a805d1b6250ec1ff803f01160dbca76890101460284707877d29b60e0c726858d1ffe4fd42b4825f029524062ed87b31a8248d42fc805d1b6250ec1ff803f01160dbca768087028614043be94db07060e042c684751c9a3ffc2b48ae10a0a1d2c808821b013e2e840dd93b312021bdc2624ba180e209e40108ba0a0230174043931704ee01be1ee81bb036601bc9d98a6904f613127ffd0752c1e44ea726c5db07fe00fc1b7814f1c9a286c86890dd21963e0e3ae86610a923d6e2b48c868a0315d49fe81210a0212fc9b44e478a0a1892707d2170ade04826eac61d04be052c6ccc50b024136568d78d1b257935d66cb81d71aed02f61ee93f515a21b6c2da86a90b0602f41694d738ace1d243ec4605882a0ffc1f786051f19354e1ef809f021d2e8620a83ff07de182c7c64b9f8522574a5acc5b50dc61b84ab845f996b22e84a2c8a33173e0174a2c8db10f6601e40d98d7503765744a768dd50bf215a45d181d700012e8e8d8900f236656548d14ba196b201e4a2c8d752b6e2e7e6c981d71ae52e2602e80a1025a50eca768e0f171256da5c6c301021d2e266ca8e3b1aa637947234b5980ba57446d8943b0f6606aca768079037606cc5ac807904ba098c5c68dab29da45145cf8265174201746d8943b1b322e242ba877d174618ac3c992be9b3336aca768079228a09745cf8265174206cc0dd805d1b62366494c92971c46387c3158ad10bf208bc5d14b5987fe00fc1bd836f014204b45ac8e0f9b2635447228de51c712d660998b5905a609ec2b490e29aeb36540eb8d749bcb176cb074db7a5d6346a5c1c6a726a1277e1028270894f2e0c25347b381161ecc0d589df00ba36c41d4837b1b5635bc03c81bb036636dc2b48dd501425764adb4dd584c6052caec95889b6f01e40d981bb1266007402e95d11b622d6405180a107a60f7c1f0826504ba188c45d810f024133f651983ab1b6d2dfe807847d23452d66520827b2c0d277e1d48dab2af1245e95e92b325560a048d747b387520174ae8943b035651641ff8fb508721ecca7c8123278e129c959906121b24aac267892c838f0234b0e82f90ffa1fd404b87e725ca040607e810100220f3c0e34879812e4b22405cfff1a8244fa2bed0111a824692253cb7f22e2075c889432189ba129a0dac1b5035e0b4a0a6c57d029a277c1908879015a202c6a08b58901702b4405487993be0c840568879122d2db60eb81ed22dd2d6643c9288901721e4825432193be0534405857d07fe0dbc03e8f332b923f1ca03847d0396221c446930d06423ef4205863b1f9e133ca5984f9083a150c49b43218afa053467e8cf92b92202c2248b5906d23e4c19081ed1d0200025acc57d029a57240e589df24ce41e24efc14d101615f434286790d060c844ef80ad2585277e2be814d10161a1433c868313be0c82578d407111a4c346d28e6f024656ea4efc0ad122d14d626890c086433ccc7e38fbd1fae56547ec414d901615f419089df0a6a0ffc01f8de510f2105405683ff007e412c70f8e23233202343fe87f90ad21f9c445838108ea2b843a587490e8621f494d8245029a4a642ef840f25224b2ca39414d842e176c96993150002053457845358afa202c19080ad13be2d640e5853503da00040db804b24ce076c2d4827317660d849c48d951d0237541194b5983964fd4a6e891693bf0c84056880b0d0a19e494c89df015a0ffc01f9199042e4874b0e947293bf202c19080ad0d0a245e8cc81db243914d643c921c8763018c1d889de8643202c19089171f790c8667e8cf90afa3ccc40583ff007e3e4c29a856916b202343fe87f910ea222c1c183810b1a11d45708f6d0e5a2db40fb8f5b05220c8417c962696db2b843a18f93022a3d147c182f91c1d2d660e581ed000206dc0258de28a6b00fc1ff8f930a6a16341c1889108964534046453587fe15f440586791fae1a0c7ec85690846196401f8f9319fa33e420a914d011a1ff43fc87f710ea222c456838108a617b423a8fcf09ba143c396874b0e861814309824510fa0fbcb228f931e663d6c153829106460d443ca814b0a6a2e02405c1ab1faa06ac05692972aae2db22bec80b21de15f45ac4de58b1a50d22bec57d122f1a1443c48f180c60ec4ae848a580c60ecc03b85dda766132a2bec3ff007e374c7ca80ad24ca016c215811b2512388c7108e1f0092005c1ff803f06de01f423a847708f62294088929921823a042688001011a1ff43fa87f9106e224c432888b1b7a15f41c19199029e4c642ee80b511ba035c478828d122e058a452c4311c420ffc01f836f00fa11dc23d81112182134404687f51002224c4328dbd0256175c2ec8633114a54cc462812501ed2d66877880b07fe00fc1b7811b1f8e2d642058f6d07764b9cab18fd7142e3f3a5acc80b21de046c7e3804907fe00fc7de8f93011a1ff43fa87f90fee20dc972888b115a0e0423a81111e8a37948a581a1036e3d6c7b68f99029e02d45ac514b99fa33e41ff803f00e2375c7b6914b04ed) (q (ReplayFast.packedGroup 6 0xbee023805d25be2a2c12e807084370304089943b06de53b410d83fd0b2e174c9848887127215f417d921d173e531a49cc5d303de07648b683c32101086e0608113023a50ec05e836f04364874826919b25264a2c861842d12030fec26780b90c8d086e06083f31202086c023805d1b6202f403881bb04ba023c1e98a6d1c820192480c0c10226047402e8db1008e02f404393170142050c1ee8071026629a40dd81b32b6e203c71a8af11aad203e6948d2705a516ce1d5927e818302f403794ed01823c742d98a8b041224e428045b380de53b478185b3075236ac48045b3a9da01bca1d8f13017a3c741fe836f00ba4c244438501014204b47468081101e175475d45019a5e3aea060c0bd00de03041fe83fb0b66361a060c0c10a022a2c10489868a0303040378e1110150306a1d80bd00de0dbc6508a8b29f2082428080c1085a020426a93911e2d328603785f91dfe327e2be8ba183de2ca60ec8eaa930f17e449cc3a900de01e40d08eb7008a07644c345f9817a01bc78b45b392723c2a2cac8411d6d15f602293d28a033c444208eb481833a2c4208e7e817b02f4a84806f174102f62fc815700ba36c4a1d950900de0deca7680870a02327c93d88a3037606cc060811b0f6615f42ca8cd319a256dc05e80648afb0174ae8836916511406a84806f29da3c6428081b303765424037857d07e61ecc6618cc10ad256dc5208263029515f61bd81570a02030403795090b6653b4a1d88a300ba36c42ca8605026615f2060c1b3037601746d8812d0146028412e826519424fd4568828b01821b6c1698d538d5216d2280c05d1b6250eca84806f29da354c563812d1c2201e42808f1911460dec6bc4d53aa1201bca768d531e3135e6a9b85959016165477f4d5386f6055c02e8071003a3284a8495371aa532861f083df07a601746d8812d0142043c5c688110e423284130861c9aa710fc0379509101610746bc8efe8b2b16546a94d7980f201746d8943b2a1201bca7685010b2a53b4a84943b00ba36c403c850100de354e7448f0f01020dbc26a8d5310ca356e2ed8eb69aa722ac2f68f1a97470de41ea83e70c464dfc3104ba1a46a3a825c4c04b17652db602294751a352d1e64f806f101502f602483dd14d206dc0dd825d04ca02f248bc88b070d240678183ab1ded202e77f83ab1de51ece1f983fb1df516563308f1a8afb3324666894c882f208c9cd428388461084789406fa46a01bc48084a680df01bc02e92e3120201bc54582090f6606aca7684170afa0a0c48b85951015245e68d83ff007e3272480c06f0bf310e49ab4417927201be0379235094e06ac20b806f29da50ec1ff803f011a0dbc48b87f4882f48d403784a7246a01bc0d583ff007e022ca768205022a105c04687fd0fce17e41048d9521e6444cb0e907a8bf30ffc01f836f1711105e0378569246a53b41b48689082e098c10481150f6606ac1ff803f00ba050c04680a30ffa0f4c1ef87e71f1a365439690f3222651bc83d441780ba3ffa141d0671a824ac2037c41700de53b4a1d828302364a641ff803f06de382c8cc441780de17e402e92710236105c5948111013e50eca768901255a489c95a9301257d240602e927128761ecc1ff803f06de2404878913d142e450a480c90122de46cc8d49301234524061ff814f168e240445691172452286c86e490187fe00fc4804b47a196286c90f4b29a4f606cc0dd804900ba36c4a1d94ed0d0615d43028cfb27fa290425f8d5c882f49ec02e82631ffd0a0e91a8a3280df01bc91a809f96da43c40ed911080df01bc82592350f660ffc01f805d29da350404687fd0fce027c09682830142052c10485691c6d027e91a94ed07fe487494c943b1c22228c1b790c1233202e450d9381029e44c2037c09f29da50ec70888a30f660ffc01f806f025a1814141814b0a8602343fb88ad08a6418c33090648507017409680a1014636c4133825f04c62b4403888bb003a354a037c09f29da418ca76943b013e384445183ff007e01f41b7806f011a1fd42258feb0506176c807428391520a0c268905280df1ecc01f83ff287617e4a76809f011601746d8850129b60e0423a83830b1a1df491a84150ad2105c83a814b00de0f7c1f4850526ce0984312441789e23ff4726900e813f1ecc6a094ed082e027c08a92ac905b0a44981409f882e1ecc6a085f900ba36c4a1d83ff007e022ca768501011a1fe444583830b1a4ab42b4809f014602840a583e104ce2ca204fc7b31a8253b401f83ff011a1fe44458383255a15a41c084750b1a1fdc456943b1c22228c091809f0cb241d4229806f1c0e1334496409f8ad217e402e8db10f660ffc01f94ed010e2b843a5814320221414104821b013e356c0dd8ba0882f1ecca768417105a04b43028115174520b620b94ed28763844451805d0f660ffc01f808b00fa0dbc845808d0fea1fe444583830b1a20b449688650246174405180a107a62ca483a8261029636643124b2987a637549fa482d89aa46a2280c68306d2140220bc7b31a8248d4a76943b1c22228c1ff803f00ba176c20b812d0142082408a86051af22404456890308a618f42a1814b06ca097c14f826716fa2ca45a380db05b2146419c882c92031fdc04646058aea485a20bc5db29da50ec70888a30f660ffc01f808b00fa0dbc480865929b6) (ReplayFast.packedGroup 6 0x4f1c22c84071b3e50ec02e95d1095a0e8c24b86a129d1367e2b983bb00f2117c13281931b3e08a248bc03f122e02326dcc0ab1fa936ce1dd80790ae6117c13281931b3e365c44a82289b4f33e46df80ab1991367e19e83492b25365e13294e69af70ed42498b1e9ac30ed4ac04d5d895a13122c0c04d241a0e2c37085810b61265e274808906ea265a6aac8110c39352604494569a6b0edcab14d2f886a561a09ec13d0a7934562b192c488bb19dc22e458785f257c4437831a833306642c385ca9a230734b004cff80de0532679c79b29a1339e14a94ad0351338616c80c905312d8e37685792a7d11b60558f88820f041c2368c510f26322a5adc1ed03ae454a236c7910f523182083c7a50f461e2c62a40e18bc2162a069c0e1020e034c2364b578cce48a2294d3170692028a292c5290a4a0fba071c46f01c60312425c84b04b2091c5ab484b96b6090c5b141039056212c0814cdd88ea033266dc0ad19f12fee02a84931ab90a2614480ad19f2355468a8289007e02c41f9836f00de0174a1d8d2f1b7234d45fd8c1920f6371c6f28d7a9833017416182c1241e08ac604c3dd262d2fee0378289016201746978d551a2a00fc1f98445262e35ec1048bfb03b6367a5fdcd352c3a367a407c069087e0e8a144ccc91aaa345414480af023a046435986a505860b0415b86b9058a0a1c142849719b6203c6e28e331f3211f46bb8de10eaa0a4460c8bfb0e6a0c2c72783691811336e66d95091a21336e66d8043264a10640238e412a12023c6d38d610226072c02d814f1b2d336ea848d7a8513355408c80851a2a1a9435c828519fe4c9408e8497008e39040898d2319b6339c1448ce11abe33746c74cdb850a336c6958d391a92337602e829108fa28ac5344289850e339c17c82891ada337423e805d149e29a2673c04307e60b0c16082b7058a339c47c8dd1287611f426883ab1bb21514a7d428985120a1c142828b05220be45fd8a2308fa00dc02e8cf299ff355468a844921e233fa6cbc0831b3e36cc69a82f91bed355616182c1056e0b146ab8eab19fe01fc05780ad1b8a333c08e8ffd02263e6408c93211c66378402c8d551aee203c0e591171b2d3aae7558d5719f13aae7559403015a332243cd2e510f257c2755cd57089232cc7fe8eab0226046408e932100b2072c67c807f015e35ec6b08d351b3e34446d99117829e0be40208df781723dbca3192a49a2b0a1c1428df7222e368405880af197233ac0429325008e044c02e8d831aca373469d8a691a2a0be45115117aa1201bc65c8e7f815a33aa68ac1191cfe3452889c4e9050e0a2c87751118882464a879cdbf03a2364a207c5df082a103a878c06f000543be098810e9a5f0a1c1458d2ea0f741ec6b081d71af541ee0f181d11abd355e0438d56a0eb0a1c142825914760c1c52f50118c2e16da601c3150616300a755c05103f63aaa7ffc83302c539060428e409ffb02141b9805114d13ed61d5814c9f3307d45c44f91829e05a602081689c83011c7204f1183ee2e22755c289050a16ac0c24b89836e2e22750c4151f213a2e0eb81ed1b0139fe1488dcc9c9b088c22285df0cf21942720c28905160dd49934e3786ea0a241458049264d355e02e8d5693fb0c1c4fe88d09c6b01246ae4a1b807e0ffc0ed808d14361fd400892e51f31285e0ed8a169c23100c1ff923a871f100447b88cb0bf613e42c68475071d382e17c9178993f0ff464f4e0783aa4e6a6fdc73509f51ece1ff87b29bab221ca114d9587ea544445694ba8703053c0418d94819f033c1c04917922e1fe26d5c5670e92105457094330c3936661fa91169b2b02e417c87e1108a0c726c3c1d505f20c723f4c40101061fa26bcc2e5034901be91a806e97672ecc0fb94a880df01bc693c04d077224ca10fc3b9241901be10f806f1be9087e037805d29da021c10f8d271aae37ea693cd2700ba36c45cf441789aa443c9e583c1082d349e10f94ed00de496210fc21f010e01746938d5786e601345344d2f825a028c1ef810e9a4f01bc6f9421f9a4e087a694c3f707ea492a693c04900ba36c4ae8927b129a56dca0882631a5a12d40a54cd1807a570a280c3f908064a2210fc05d0a02011c038805d1b62087c4a6450180ba36c42808fb502662534a7e4ca183ae443a64fc40507ee3b7a280c05d1b6201bc7088b9f0a023b9488f953724660dc4a1d806f24a245fc2ed81d72c1e42ac08a8a1724912e7e02683b914512d1e41588de94db176cae08d1a9083210474b81df21d121060f88840930f27340af89e090830764756431d829e0c722fcc4d505f216560a785db03aa56bc9424169852205a2280c2fb1ce2010474b42fb807a00ec7fa40c1852257bc046406fa46a030408c806e82cf07640b3406f818201bc05ec3a91b3901be03794ed05f6334466980bd1e3a3a94060804900ba1404a0880a085f7030402e85f905f60ea4ae842fb85f62a2c104806f0b2a3a8217dc06f1dfe030405e8b4700de3c5c750806f193d0b468959132818348d40608000843f06cc0dd804700ba36c416282d12b6e019412e95b88437077410f40c1817a0174a768045018250ec08e811305f6516c10d89870b2e4c24447888d106e1f9c9868a6d108207641048fff2bb929b61fe901322e6469c90891ac930f4a7483392b12572437c49cc3f324ed)))) (q (q (ReplayFast.packedGroup 6 0x1e6c679922906162f1a5aacb5516ba33cc5af4d51831a339a32ad589077601ecac486ad2b7e36fc7228cf91c12084c6d38119022657146918d510caa38e2acbc0b1196d562603d8e1f051217a4346558782ae07fa6abc5971be50e7624b839c80f7355c33f807b22a6369aaa5d63b1be5355e6ab807b1b43552c6d095571c3d56060db891caaaf336c6644da180de3682aa5cca92a9602c4aab4d5780f617a433c8677051232cc660844500ba355caa98d8b262e37a4104803f26ae350cb0e921c80f701ec2f486772adf0a2470f407b80f655bc21b840d077656029e2c3bb278955be70f80af19f243c46ab8df2aaaf43c46ab8de880f736fc33f811d0d4a1adc7cc85b11c4a38bc6c98f990cb204642ea8e412ac637ccb1d8d6f2aae01ec0228d08aac70ee44265557ac764bb2993c37108564c9a6d0d0f11aae3682aa8c4371ac1552e8788d57197153ce299834d01ce1dec35884ac866b0cd406d935a81f703eca7953678b4e4d9aaa4c06100e9550e395887caa7f0dcc1ea86230b6d54c61728700aa5b247c37d42fd837e0cbc17e552b8d861beaa93c3410ef5169639585a4aa3b54acaa8551b867e0cf4a664699924e248447493ad0b3e1a6423f550f8006399a5b7cb7106fa2dbaa7ec80b1dc944ce899955096ff2dfc8bf54f9824a4582a76c40b2771536e1ea83e70c49531e208839099fb33f440554bd8a320ce4aff54bb87ba571aa59c62f29c5029e8df80a724493b36aab8f171d9607a476a4eb99d9a073c75c40a783d6029aa56ce611df552ae1e983d70a79528691492230a924872a28c22928a208aaa4dc1db2c392d4e19e819b16a5526692d8cff1e3523ce47985bea91f01bc732938b99fe3e8a0a8c151030139260c58e489af3062c6bc82e50d864e2a07bc51b01ed5226a9e8ee496af48945ab921ca8ef1bc437987d290e7492c4399224a4971cd4399924aa303076c0f99180a8eb0dcca39c60d0b5d51be76881dd1d59518e39b93faa8bf4a24784926d1f6a4922730cec7015e39829dbd3b728bb552c0589530a76f3b048e380ad1eed197e32f91d10cba471a32fc66b0cbe490a0c8c19503211fae1fb93b68fc71fac3f1545b93b614daa2cd4771a6150ce2678545286517ae17981bc89ef133c2a283fb08fa501c443888d1116217c98688af09ee17ac90b545780c60ecca8a54538c161d4aa27c645045550d639892e0a8670fe401d83ab08fa53eaa11c64d13ca52faa09c3ff07055046433949d10ca14fc44385f709ea0dfa9fdd20703563b52983c17325f106460c8803690e31b0437e431b829e0be42c3831b047e3ffc43847238e461dda555c5d52b59284624984ca85030dbc1fd828091d7102c555427b832608c20b5c087088a4c1a0b2c079037606cc0b2813b026a09ec871894c82cb01e4475814b1bae0d840398a11129900160b5800502c94fd69e99206a7db442c83782f921d14cd634f9334a7a742ac17c917ea79730841838c52a7631ad435784eea7370b9c8ba53918c6e4af258ac3fd26121c4c44683cf16291c4e02287129ae31a7c35785b6969f2fc404b8b4e8b1300d40aa86b50d5e16246b8443386ea10ca988d3110df910ce21983eea71318ac4a149fd85c21b144fe537f8c5e250e3b08673121e250a9b4d30d108d4d7e0af8000a5934b24008935ea6cf0dcca47944ea6af04b45635351820622a25a3caf7099526ee1db89bb14ad147e46a8b470a3d4cbe1dd95c497cf4a145f38e6ea64f016c3f449bb809a2c7c24385731ac201e48a58af71375208e022940708fa4fb20e0d2c91046070298cc1ff26414c5637084970d6a4cb2486c8f312194c46a9386729d1f097474752f985d6584a6e3c1931b8d123e176848ea5ef0a1417582d2a5cf0d2c9fd52e38f6e3aaa96cc31906222fda962c3df07c21caa6ecc309062e0c4c6024b2998be4cbc6ec8c5c894f48942538b291d293afe912952d1c663afa961d63b240d45861fd94bc9d4f45847534c5f8eb2317a6e2c78f1b89245e1ff891696b7078c5ad445d886e11725d1c373174539be1fd8e6ea57f0fdcb1152b18cd6543a93fc3f72c4940861fd9020a4ef19aca2952358cd6517a90bc3f5297525c61938970a3570dc48d540bb899e02ea670c1cd2b951b463688ce09a5f10246974d2987e634a217dc03f05f538461fc8e10848304ec1204d2d80be34b2234c3fb08d138961448e24920f10b4483415980820562171c3f505c5481604192f6a38310b4ad040d180a60342440c4371101464e10b8918a2e7145c91151718b7612643b593d508824b62007c20b085e049497c947b1006003c04e516d86e2569269ac4071a693a9e753917103a247028b4d32521e1454e15e8a8a83f707ec310514d87c218726bdc0551af535862038d60a2970134a0951438e621cdc914513d803a4ec2899c1eb2a8544ae14282eb1481447e9888d16a20f495c8e6866924b53ff609881209db742340558f3a9d5719141a587789c9f47240558f9e9c673b6c8834df7867a0d240a54de19bb24cbc64ccdd91931317e62f932f1bb2378262fc78b0f261e1462f4de5869208c264cc79f193137663d2878f1bb137863c5878318b537663cd8c969b8f0d2413d4dc58f061e346294db384c60bbc9794d9f9da24274812910f24090af61dd857300f2117c6d982bd05e6132c264846b2af6) (q (ReplayFast.packedGroup 6 0x2fd204dc09b1f2a125a2eec573195e0b1c16082cb0592052c698834113a6335c351846b0bb9335e256957b0a79274e26189d30991333e19d83452b2532e637b90e29963012c0de4caf87be52d2646c4d103de29d427d4c8b990632143cd8c4e8b830ecc2e095bc98e302ac79f4c6f8c821f5a62ac90312110e7e37b86f5073d305e6458c8d0f3631525fdc67929812f0617984c88c0f181c30a83ee972f2ddc8df4b9597822e5c3c18b9497831e3c3c48bc097eb2f145cc879b17852fbe17482ef030517ee2ea81d90bf501d6010802900e92fb61ea8021011d2fae39f874510f92fa62608a6e8bef2234986888f0a7e1cdc27e83cf0bed2f6636f82a297ab02e4268847d280e221c44692e50eae4c34a834bd389ae4a12388c18f0c6e25e20d2c23d03491a6e267842d294d15ee36387110af61a6a467c47d06de13e446588cf10ca222c2e893e908d1227e466889f296213ea5d8c4cf17612f2e1b783f528212f1e1fa8545099e52725dcc4010e6229d4a1a4bb5877205962ae816496db07948df4a6d8f761de24fac4e70ece4b1429e4717a54a383423444e5886a13941f745c58a5208aa1d1c2b9046101b603685c50745144e33b865289e70fd44fa845289b71634a06446787560fcc2118665008a0dbc041820d19c2176c5368d1116da21143f388430b7a166444588b3120653dc229863d08ce13cc289871709b52ece2ea81dd256d2ec603f960c97234e5ca944b8985c21b0c8f49363118d2dfe178939496e31b0c23288dc86930d249e74b5f8a2a370c46284a085db1b2c18a829482ff0bb436c817f2bc9227623280c90905206e36893630555127e226935888c71b4c30b935d0b5d0eb640a881b2676227424f83ad08c60dec24b48c5918a25125aec6d92bcd0bfe08482fe81d303a4aa24b558b3e2aae474885a9517037423280c9093e03ce9b280f283531b3c0af956b035123e639193af0c450c760ea831c905b073ca6f48238752116a38ac425084639a2389c3691a291ab630e81f70b69195604185db085222a22b0c5d3086222a2203c1dd029e165c2ea83fd26121c4c981888f061e2aaa162c287058a1ab420385611971101e1628287080e1ab48898d3b1b7e37a46c1806f19d63e647208119023a379c32a8dec858b0b141448e1f0d5b101c03d86ac858b101c03d82c50d5b0eecb1842c5880e36fc88981ab199236fc0d5806f1f32390408c811d058a33bc6c585b11ad2350c68e93271c250b1635282870d72125c35b85e90b6e36fc0378d6f058a34646b38d3f1ba2208c70142c5858a335c6858d1f1a06195602d8b54858b0ff416182c1056e0b1432a8d8f1ada23e40a781d90b2e20b232ad407111a4c34356847d00f60a142cb8c6f182e0a442288e6f1a71101e32a840689ef0eac27b44079b7e101c6648561035655ba2b0cdbf00de0a1c73f8de8880f36fc03782872a12390408e8e25080e37a46758df11bce37b46c18dcd07ee01fc21283710a8a133c39b85d52a15101e6df95091c4a1acc352811d0eaa0a1c08c86b9092e1adc2b085b71c8235bcaa5840715164c2444788371bba348c35286b9092e0a141488169182e053c5bf45b1998239046ff4561850e36fc78881b7009652a2143cdbf02b32fec037828719b60a1c32a914b00b201348de83b900f20684b048d1d1ad237fc1b88e051c26100c01d807d243a3a2c66882910ffa1fd43fc8837101a058c00280110b1a056423a8a20876b158438a42878b620a1c66083b50b620a1c660807b2a090a1e143857300f60ed422f42878d661a941438285280604747cc81191c4a487470987551ad234746c581130e6e0a446a182f918092d5635684d1083e0dc414483f70fd2563c68946ad883e0dc414483f71abe358ca3c8d2a8b63560414485e90d6e1a9466485b12ac519562b9807b27910ede62f8de118c501ee1db8dbf00f61ab471f81d30ca91ab61db807b039617a414490f31c3e4b7c664465580f607a46c043b780f60edc34286550d5a2d5466781d919612d5603d83b70d0a1ab40ab81f11ae91ab61db868500f6072c3568b891aed1ab632a807b03962e243564655876e53bc03d43b780f60edc32a85e90512362c6b481d72a12330232ac3b700f61954203c6a50d6e16c471281cb0d661ae4990811d2a96101c08c84970eaa2a2c0ec81ef1b012a2e6b18d091ada1cdc23e8c708cab0edc712807b0caa1ab665781df1abd195603d8e2503b207c465844079aca07bc6e643b780f6072c5c4407b8caa01bc03d41398886155c09c8ae480f72a2c32a807b0d6e1acc35282c1056e2d7c34286870d5a1de49ca83b7171216c452b8e3f1c96552c5d88bb9176a18dc3c78b7104ce2e421dbcb5f0caa1a1471f83b7151633e410b8d92876f1954135826d04c22d7c03d86ad05821acc34387790d0a2f1c0ab804b1766101c1db838b0d4a1acc3a782b7272a37745aa8b5c978f1adc35285b114ae552c15b86a5272a2f645f48beb0f1e392a5afce1f2aae195454586591f32047414485d30bd21adc35285b12ac604640008e2f1be6348c6ab92ec951701ec722465580f656241608655058608ac5454b5d8d661a94143828517922f3c1878e1b17b92d56143828516aa0b745ae8bcd17aa2fd45f783070d8a35425aec2dd050e0a145ae8bed17a62f2c0c6830b0d96339a5aec287050a) (ReplayFast.packedGroup 6 0x1b5c3e087cd0cf61a04ac1839b075a14cc15e800f037a0b1c03081412a2a0454084820707a20c0c76a846d2586245a007c09b0a660af41dd80790ae62f0422f84c913a6560c1d68caf07360ec433d91450f82130c36b89db024601ec230801f1972454c02594a5199e04bc39580a70b161aec242848908be19641518121030a10340e58459083a003c85b837121421c2c1b883fd21a2432c86d908b140e2eca053c3bb0ae6117c03d807901362f0426489d32b060eb465c94a5199e04bc29982bd195e0e6c3e686810cf61f0426184750762048c8a9858d02ee05d496f80a716ee3b5448b8405163e15946cf40a7814e3a9c0f4954e8a670eec2b9807908be274cac184c90f82276c5e084c300f61184657913d197225641b9804d14ae452c2438191156606f466785a4857b0eec03c857301362f0422f84c913a6560c1d683b10cf6451434087cd0f82130c36b807b08c2007c65c9225057a0c0c2c58ccf001205d40bb8b771d4e2c9a1d6c2cd196254321cdc43528b50af62b983bb08be01e404d83b113a619ec8a295830d021e0426487cd0f82130c36b89db178201ec2308caf19720af422492250606333c09d872b0d76121424482a3073614cc35a830705ae30ec6208c3916620d741ca80dd07591ad65ee8c632722315a299cc11180a30945e68c1b165e0b7c13f86ed031e090c42c439b873614cc1858c0d18264e445e4453397fa2fe45fb8bff1656301c600839501ba2d7a1cdc30f062a30dc6178c31179e30b431b851525710c0e03c94a515664d0ca8a820705fe2de204dc5730776117c2308079057a039c04d86a30d4255eca7687ff073612b415085330cae1a2c38284cb0dba0c0a1cdc3bb00f2039c2b9845f00f632e404d86a30b861a843ff874d2af653b422c840d04020e6c9e3869f2b7e3e5482f92d52b523b5c35a92250cf60bbc3a98b768fff15cc1dd845f00f601e40b2867f095a417cadf439b8ae60eec65c807908be01ec04d86a30b860e6c3a6c2c715390e6e04d869f057a15cc1dd80e70d4655eca768459081a32e403c845f00f6170c35a820107a24f1c350839b2b7e3e5482f864125aa56a433d82f305de1d4c5cb8b790e9a2e54914439b8ae6039c04d86a32af653b41dd807908be0af423086a1095a0a84299865707361a2a35acccf0601170e073804b294a46f409d84ac87a344cca8e439b877615cc073809b0d461a8422f80790cf61c1482f84cb2b7e1b7425685330607050c3eb409b81ce126409185730776117c32c8caf057a454c181867b0d02560c04d870909661f043e687b7137623c41e8808b0b8612b435894c51202080c753892f0d6a11b401f839b13fa02643ff92148737101401f808d0fea224c4008b6916ba0444ae8805907363db47c98fd71e8a286c7e3439baa6610ac055839b0c6e47ea5b4cb77172e02ac7c9446d963e04441518b7708da2e5a58fcb1f06e23b6c7278b75085210ac7d34b1fa14645dc918922f246e48047b7842d16d11ad635a92569203013458f45c3877601e4adf91bd20be170c65846b5807e0ffc1bd9225011612cc0738499095a1ac435a94c50b5e080c753892f16ee02345ae87fd0fea0444ae887e71126016448090b923b6463cafe92829203547c1cd8397257a18dc5b743d1877615cc6578303013612cc22f87c111e226ec3e687092b061a0433d80e707a224042068f16920315cc1dd845f06061a04073867b2b06026c38484b30f821f344dd8caf11e20f449128079227a116420e8b8103fe05d40b98203009e295c06b811324ae46bc1b792bd25664aac86c890120c12e0696f8f16964f072c96f8eb891e31024a2a43d18246454c1e881111af623c408c8ef31d9a0dc47448b271dc63ab4770842716d10f462b983bb08be01ec03c8cb905460f44084812f022652941018b791da90f4609185730776117c32c82bd22a6048496f9517081a3edc0e58459083a003c85b837107a24274385d08d210642a485390ad0e6e020c267840127c50f4686590a1212e436c8458feb0e6e083423e8be2801f1c2c4fe83d122ee48c49178f9b238a133c200800e87a30ff41e8926b1f5a47548c484d5001d27f62e985d523210f4626883fd06de02041e8882713f91c2e04083710e160ff45c084d11716174c8b683d111ee209c2fe88d50e6e40a25c5c4d107fa0dc48d8958f28f646fc1058f9697030ff41b8921f2546544c8d1470b86e22dd492391c9206249347cf80b90e152dd6040840109a22da48aa91652afa460a5b4c4d10802563ca3d91bf04163e22593c3fd1d963adc7848e651e1e134400749fd91aa41024ddc57306060eec22f809b0e1201ec6578cb9086a571469781311ee62accae88120925f2ebc5d28bc50e9a13d48f6409b87760c0cac1857308be1a043c080e700f632bc03c913d19720af44ac8449099611acabd8d61278e116404d849707aa103425680c7009214440988f730a660644a5292f714e21f5ca4a820725d21c3476b892f13762f0c5c08b9917161d344fe49bb8ec6362419b8b68925f25044a2937711c603bc2a88b268e9b2dd41218b988607039c2b983bb08be01ec03c913d19720af44ac89bb2766132c235957b29da026c9e3845929e612b424b83d5081a0594098813b00925744a52819115661a2c97b82ef125e1d34181820716f23b5c9148bf5972a))) (q (ReplayFast.packedGroup 6 0x30e2c685ab1dca014c73c8ed501963c241498e89199a3324ad184eb199a16342d58ee500a639e476a80cb1e120a4c74480c308d22234986888f0fce221c23e83fb1992168c2d483031dfe04fc6ed813127c23c3a09fced501963c242d58ee507f6014c73c847d0b1a11a4446930d0b52168c443888f0fce0a4c7448ccd01860c0c77f828b1e363adc66495a305ee0c04a2682c7068604fc78c85df0cea194c327843d23e504fe163858d00a639e42d58ee501963c24234888f0fce3b544168ecb0d0604fa181ceb7199a33241818b8d1bb60d0c1a382f706423c64140882d1e1e18ec76543218bbe10dc289430388160514098845d1e1e0a0478c429386fe1c5a145c54b1bbd04e6234888d261a11f41fd84cf24ea13e45958f1b0a8a1cb44758efe8197045466685a30b5233244698ed500a639e42d5858d1d1202e41bf83030d62178c3a1828b110e4b9407e812302724d14065428b9cf210542198eb706fe10547728043070e0e141df83c12a6e0ea4942856d05164ef44148ecb1cca1f9c0e7896482734b94449928509aa3c3c2ab8ae50272155429d843b1cca1264147cef329fa04aa065c3030e86178c3868ed51d120dfc0298e79017233342d185a91992234c20a85ab1dca010c6658cc70b1a1cac3ac800f2a6e3bfc21c888f110e223424592e50eae4a1407e8bd3078a0f3c26a81231e1e155c4fa87710a1e3c6c78c84750cc2032c06683210c7218f406d8293051e0f24779443980860e1c219c47507c315a428743039daa3a241bf80531cf202e466685a30b52332446984150b56163443e95a31d6e0c14181856d087210cc1f0860329b910e62b68ccd0b4616a466488d3082a185c242850e886711cc78784a308660fbc7798439086e39948c98f1889470f8c4e78937039e3b2a239c63b09ca3b2c0e789ce86073324666887d1cf202e44698303110e4b9494280fd09aa048c7878557082a4d2453a84a30aa600ac29d840f140e13121bfc2f91d6d0c0ea9b8ee500860e1c1c18475075253f42b493d108e62292145c40b03ee1a14311405380a61574007943b1dfe39946668cc9015e3b2c0fb92710606009c02f80611bee4efc16940538b563b942c6811b1e120fec14580530d7211d41bf888b115e01bc7658f0f199a33246ce800f12d20ecc77f8f191146151433284528d73014c0378ecb00ba3c3c08d8f09099e0a2c2d58ee507f60dbc6668cc91b3a003c088927b12d20ecc77f8aff1d1205dc0ba81b11e32228c2a280811c5a0b4c52086650a5234c490b83d30d22227c4564053801e3994787805302363c22029ceff0b5610bc03f80531dca0dbc6668cc9051602bc76581f7036e3a046f18f190cb2356c5e3428b8752367400796091cca54ec77f413f8b1a11a4443813f0d7215d414546b98ede1db47878f1905023ada145c2c90d721aac53887d8827f11a4446930d08fa0fec39684ff1656150c26784d11e1e3a24251813f0ede14ea061c28b0186568a2f6c4210bd92cc621b8b2f883a47cc3264b2b87f6061c234447380320074252847307be0e82593c7c316fd29d69a48d2094af295c53a8baf0f162eaa58fd1d11557026c7d34a9da7163e0253ac7910f462f0a52bcbbb177e1e345d44a078f5e4d4c15c822e8eeb0b1c2e589e48b0b172c2e685850eea110432949fd85be4d541af49dbabca035a4e9c5b503ee16ba4ddc26900f125662008d07109a11d42c68a7509f922a61b783f3115124be30987c10ea5226e214889a855b0ab44bc490d8e361b4c3d7874e9203145449d933b2bfe0ac4a9a4337866e091c9bf48ff8a1a4f6a47ac2db10e10ba63e382e904ce4bca478c7210ea9216650e879b1431110e35f94c30dfa0ac49cc42b38f6208ba14cc08900be53220d4c2e72756120a09ec4e9088604f2076c2d90d9e057c14c81a910ba0acc3f780ec89071b0c38041c388ca45d40e1848290031afc3cc86fc8fff22fc40f80ee8fd70a54555859c8f8b0374155474d8a161f149a3470b8c2e23fa35ac50d25d119ee21187ea8ce704241a294948bbb1b3c14a45bf84860ca41af45a582e64d0a2b2c2e106be4e8c438424b8c5a092c48686728a670b9c3c680dd22ea205440f933b1256127434a86fc89871b5c5bf448da7321c02244c15f1aa111b6376818f0669118647a85be88bf036c2af4459a756349220ec64d033a194a206c4110b561882204c81129710f463b5867d27aa12e43ed43bb80de3b2a1d8c41107150eb60cc85cb06f200da1cdc32903160b7441d4303836e49c46eb8270857b4734105917e814f134484a409b8416084c8c1400f81360eec03c8573001e4c7422f814b04de029c2ee868106d5026e1dd80790ae6003c98e845f029609bc65c807b014e1774559809b2a2a454c8fc8db91e2d026e2b983bb197201e4007931d08be01ec05385dd1566452c04d40a78ae60eec22f8079001e052c137931d2b7e46f40cb8cb0813717a42b9800f0776117c03c814b04de4c742ee809b0cf60daa04dc3bb00f2003c2ee9145077615cc89e845f195e003c0a58079263a09bc65c807b1566574404d807300965454230801f0242470c1b5933308121f1c3e6872b0a1e0024264846b091a162c35d409b822a2e341b586b10d3e1f3424b84ca801f15cc1dd845f00f632bc03c8cb922a6048c04d83b109862f0426489d308ea) (q (ReplayFast.packedGroup 6 0x1e8c91f92590e3629ec3ba8558857b0dcc903831f239a0dfc1f383e507ba00cc979836b0ca20cfc19d9259021e198c9e98a5e815323ac18f8373239a0dfc1f383d5057a1c5c311861d08ba19dc1638707015119de18f836a857b20a433b82bd0c8a0dcc18f91cd247e24d44b2c02918110af61b982bd105219dc91f88eb063e37cc6fa94bb1b2e25a41b991cd126b02bc7d14829863e003c348453b8696510a15ec8eb063e0dcc1bf802907ba24d42c089b1272a20a434f92e3135a0af429d493591d60c7c1b991cd01520daa15ec3731be637d401a8029135a067c49a82bd1f4502a64df837300520f7419e8341067e26b44e394bb015218dc55549378f2e270a475c37906ea0a842e5819d135a0dcc18f802907ba0af498b8fa2917719042e348a585764b32446c37906ea2a0415089b0905b00a40384829938a1e244e3477587ce0de41ee83750ee91c1e0ba81bc8d730bcc38b45598ab21dea342c6f30e3621f2176c2d705d918ee6d991c32975189e51a8aad12d62b040e1c2d9038518860648ff4838703240e1460390b227fa2c0c603138914ee98b84ec89ff0de41b980350042189c275c6d50b690c7e18f868506e60084a3685811dc90c7e11a831f058a0de41f383d5005e0f7438384eb0c42506c30e81f703f213fc0e58707046a0b141b9920724b245fc00092491dca14ec201862d1b6e334227fc3e707aa08d418f82c509d618840fc81f706fe1c1c01783dd06f2506c1ba85c706e60db4581920724b245fc00092491dca198401e8403247e285c31d925089d70f9c1ea837f063e13ac31187070d7213fa383c3731be913fe1bf831f09d62e8c27f86ad806a00849b5855395ee05f227fc37f063e0dd41bc85c709fe11cc356855316421e8c0a48aea8d5b2c143c58b088aa70dcc315925889ff0dfc5868b190f1e1e34542814915bd13ae1bc837313a6185c36a845d105213fc27584eda4b245fc10b8fa289d7285450c879714390c7e1bf83e706e60f741ba86792a461c1c6f9831f165e1ae435684f908ba1a7c2ae9526863f20b41b98df306ea481c1ee83e70cf2548c1bf83e507aa0de401780330c42506c9f8861d039607e4924961300021cb4772840319a21ff43fd8875261a13ac970829124a240d42a985cb058e22ec276831f21de4f4a2a9c3e707ba154c326482d86e61c1c6f983dd07ce19e4a91837f07aa0de41ba82bb0b96194432686ad10521ae436f862104be097417a482987ce0f54311825f08b91ab61f383d506f20dcc43e871b0d5a188a383c3dd07ce19e4a9183d506f20dcc1ba936b056e1c5c15d82f30e0e172c43e88290c9a1c6c356482987aa0de41b98377194616d4a18471787ce0f549a993950daa187215bc2b70d4a4e5235cc3e707aa0de401783dd11121c6c9d04639815a3e9a2f2c5e5160d181e1b9923f1dca02b4a47460393621e6c4e145e5960a1e6c540458180de0dcc51c455594de2a7c3cd8aa08aa70084019871b27b6035a29dc37f15ea14ec5428553161a1e3c58c871b289a4df42768a3a8aa757943698a3b10fa1c84276453b84d258544e0815f1475144e0ea8eac88bb11745888b0d0f362a1227fc02907ba097c98b44f989f22b8c573879715bd13e627c8b110f462c7227cc79d0f322c32276c37f060e297c3c987a514d657ec53144eb8e5a0dfc1918a3b0f261e9452395fb147d13965188795148d128e4f989e70f1627aa239c4730f261e94590448b8f16287a242c4850f261e7c592448596321e24588447395221e2c544445d88ba2a343cb8a8888bb1e943cf8b1c877b1e94571421b877a210c10d443b804200a40394439832e173a21bc6df030510d6513830f149110ce21981ef03aa46da219d15103ba43da188c31106120c2c4f7431193aa0c44546440b879227541868a2687930c2418389cc878b257c1848952877f0efc4e8831914cd0efe186830f13dd0e16008816286ff0e141bf91fd07aa0dcc1e28eeb12220efc89143c586fe47f41c2837300de3ea400780ad24890efe1ba8373070a48e41bf91fd00de3ea402d800f248a107c1b68021023a0464a368113249e40e492f90af0fd246121c2c3bf01160e121dfc3bf06fe47f41b9949886370be40a7831b04a6090c0b195f110610f0628884ac877f008401493de870f02ac7e1437f86fe0dcc92d8385801e0dd494d8f1b25020fcc08e811302320eac95790dd20ca0c84914437f801e02c494d434387f60c860218bd486070ffc7c6430188224d9a149c1e903ba4562147cc4f04862f920f8c6670cc247fa09fc00103e22e8209ec3d90b0104e604484e31d41032e02591bc8187014c73c8ccd0b563b9466485a90b1a3b540658f0907f611f42348887111a224c98682931d12022406186b10bc613b409f944d1d6e04f478784cf050204e427c8f190c32183c2a285e516623bfa09ecee507f604c409e85430ac613fc39a8f1a827b04f429d94ab0a7a399424c8997086a0a3a09fc58d0b563b940298e791daa032c78482931d12030c27685e3011211a4446930d08fa0fec6668cc90b4616a409f8f0f0262376c01983010e561d9c78d828b1dfe102c21a83ee86031cb4303873f09fe10d478d854b1dfd04fe75b858d0b563b940298e791daa032c78482931d12030c27685e308d22234986888707f60a0493a81391e323c6c30b87650e55) (ReplayFast.packedGroup 6 0xdcc102811727d90b960ef80a906fe1b7caf2874f15121c6c3c68a9084c302a41b9845724ae123c2ac81df06fe0dd436387330e5e17d44ea859f15121ba43c18799152229ec2848a73119226c413082e513fe062c8858dcb0b22257c380891f12420cd45b88642919309ac2478559015221ce08e82068b3f077c054837308ae495c2fa89d506fe1ccc247855907aa0f742cf89b104d64f14349459f86e6442caf2815f144d115e2ac81df01520dfc542859f151a11740ef837f150a1e7453d80a906e60f74260845713a5167e2858a7b0f221e8c548890d1511123e0ef887314fe055c2ac84f101520dfc1b98965151a1b1c92b87330bea27542478a890f3229ec2848a730b3e05cc4d886992a61167e53f815706f200d40108375144e060c6fe82a110b62a0447485790b3d123e4b288730ab20f941ea80350042232428786d7091e4ecc0c148c986e60dfc0ef8965151a02a492b87330ab20084019850914e64dac513895f01ae23224b2c8730ab213c40ef850b0a1a29ec53981df14fe055c01a802112ca2a2453c93fe92cb1b340ef80a912ca0dfa58fc6991a4925963c68a910d321c6c692874f0dbe289a439c0a906f20dcc43986db0b5d21ce0ef80a906fe2a341b992570e66481a2acc1df015215644398753151921ce1bf80a906e61c1e4b292568ab302a41bf837310e61562356c1451341188601080292699156605487530c42077c1bf8559047220b40ab8b1d06f20dd40b981750542291457e85e50d8a15e4383859e84730dfc58e878f164a02a41b981df08ba495c4f786ad147a216411c81b722aa07748dc4a3d869619144a8c26528851ab6054837906e600d4010818102fa1b8c2d7455981520dcc1ea80210ab22c7c4f7455986fe2c743c78b2512a22b9c0ef845d00520f74416826b0ab20d2c32281932abe028c118455986fe077c22e882d04d62544573837300520f7442c8145262e2694121855884c30984322868a8c432d7c356889d2bca2274522862127660dcc01080330dae2ae44bb89db1479188652280a916d22bf436789c502be0dcc1bb89770c4212cc36b8497159a031c06e931a8c4325dc1b9802100662ae44ed862096d30de41b98b68913b02a41bc8373113a2cc636a85ae913b055c01a802115fa4dac52281830d9e2cc457384bd157225dc368885d117a12dc44e8acc96630dfc3d4879516222c949d9826b0d3e1b5c9718a1d157229141b98021006625dc06b80c904864052356c03500422cc4356936b03092da636a85b696632d7c4f780a916612d7e054875296630f541b98021163f023c4204ae584d201c222cc0c908b110de01a80210db610da555c161124928e61f383dd067a2e72503c5ef13c127d6137807092cb1cc492448bb829213e2295c52b14492106420925691031304039482986f20dd445d463b86fe04740a48753133d077e0ef80a9105a0de41ba82a10c7609bc34541df86fe02a41b981df13a620a492b865b24b20f5444041df9052077c134882c83bf02a41ea83730042023c0ef89e6905302a41b9910713ea0dfc010802907ba20a45038b110ea653749db89651b6601c2503c37307ba1ccc92591cf1dce5374058924093eb02a41bf8373023a1d4c4398b1093a7495c333923e83bf4824a3781df230245924e7c9c515fa4d7c52249bf95ea17d4588499f933e26fc575878315cd26fe3c687991649267e58e8b210f0e2b8a4c3c6dd092d190e4c694f314ed0aa61bc83750c86434a0d6d21d1c1642920d3c1ad0552069a0aec98702b6057451a40a981520684416c0211059265e4cb8b250f2a2b9a4cbc7a10f122baa4a8c7a10f4e2c7249bc997163a1e9c57348eb93721ea43ca89c129a6271a464c0c9204904a604881288b371b042bc95670b351c5e5908789163908be1a6822e8d730dfc5468a890f061e64548955f14f5026e58f86b90136085c8aa46b99ec608347bb467793fe096450a4559812e3dda18fc2891bd10af62ae94be81530dfc05482bd063e19dc1a882f105de156449b89c48cef0dfc22e86b9138226c43cf89c4863f0af405488eb063e0dcc8e68df31bea0dfc1f383d506f2008401783dd0066222490383530ab2198c92c864d0e364df49ed8717144e29cc33b895e8e2f0dcc010803305de26bc4da89510cef035c51e455993820bbc54242bd863e0dcc8e6837f057a19dc30992070ab20d4c4ea4677857a19dca6d871709ff2bdc27f471786fe0c7c1b991cd01521c5c2c082eb1192289c4ea8319240d23263cd824d13d51c5e546824d13dd19de15e80a911d617a41bf860f0cee0bcc17585e511922c7457e8a450d8a15e438b48c981520af4307867705e60dfc464899715121e6453d49978f361e8457148c986fe0af4054860f0cee0bcc175831f06e64734464882891db25cc3cd895e91930de41b9837706a61cd45448a2724921e0c1878a9114921424373934490530dcc90347178b361c1e46489211a4919de05482d511d60c7c1b991cd0bd20dfc4df8581136227144de936b06a61e842bc86c7135e25444dc859b097a23b44da87f1118d0af605480210052267a054c8eb063e0dcc8e6837f0152481c1a982bd0c2615644d589d513c618ec6d991c324b2272c31b89f28ab30dcc903831f239a073c8bf42bd86fe0c7c1b991cd240e0d4c9a982bd150a2a24336866308e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc06e883a830704a4054837f15fa060c13084c115420df425e8ab8830704a45928829160e1bb49b58a4504fa0b5c11e8aa1097e2ae40c193b309721a7c566897725c6037450e82ab0652063c9774183948a2bf401a8021138a060c9af423da6d62bf4054803500420df455c86d72766060c4e7412986fe1e84094823d066a265c1308eab0d3e4ecc285439b85fa156211ec12906fe02a42c8859f097a189c11e8485098213fc310423d86fe1e7c05483e707ba0dd425b852b2abe0f8438684c1047a4db427f8650847b18a411e8a9b13662a4c54b8a9514961904364846504fe2d8c54c423d85fa19041cd837d141a26f4577896b158208f452c439b940626d45578961154a293c11ec23d0dda03741cd462781522bdc260862107c21a7c9d9462195462c041be8aba8b3f0dfc3d0837906ea265c50494f306522af4377859f26d64ecc1508a310dae2b5c13e82d71552063c4b380dd2afd167e1bf850b04c11646094837f0f420cd41308a09132a1644285c59f15a613fe28584fe873709fc1cd459f8b1a26e401a802126d6060c9af8a308b230ca41bf87a106f20dd49b593b3054228c436b8ad704fa0b5c55486ed031e259ca6a80db25e115662608a9a8a17183c2844335866a04a61bf879b0252298ca2681de82530dfc1a888ed04fe0d441bf879b126e077c2ac850b13420cac22e82df01b604a4431856d0c8219142f2818f0c0515b60c4837f08ba0de41ba85cf0bca063c0c686030b020d2c4a8455986fe11741bc83750dda1bbc2f28ac90c82173c29382c70ef904a61bf879b0a16268406d82df06160cac0ef835108ba20bc43f8357046a15643229603045a1444094455986a2090c301450b86fe051449b43e1869a20f217ecaf506fa2ac2176c99715222a343c38a7a856711fc5488791150909861308b110f522b9a130c79f0f422b7a11cc6df0d0908be31387aa83bf1c5c3cd878f1649069633482c48153167c1f0822f02ae09840ef80a906fe0de41b982b30b5e1a7c36d845d24ae08e451f8b1d0e2e0b5c399872f05da20a4755885510b6179442c886b107e06942c0817513d60bf4a268a62834b063c0d2423981520dcc1bf83e103be0acc1bc85af0db61174130869f0d7a08bc0ab879b0f1e08e459281751d56160432188588567167c1f0822f04c215640ef80a906fe00d40108183030a1644159845d126e09ac2b6869285671e943d383730a162b7c13582b3240d16462cf822f006a00840c2818307c209842ac80a906fe18842858ae30b2209ac08e82028c430de41ba822f0042167c01a818305420f845828af90af228fc367815704c22c745aa82ec8b3f20b4054837306fe0f842ac826105ca495c117817702e608e43cd8af90bea27aa1f0c22f015200d401083e10aa74ffc284c37906e62cc223fc6210f521e4c57543e1a6d60dfc1f082610342167c57b822f02ae15642788457113a1e7c3d0847e87c315641f283d51f664ecc36b83e088ff28ec56f8af50d9e0bb428484b710ba2ac456288bd08ca11fa22bc0350042154c0c242e586fe142c36f938f0c4d08be1178559105a046cad4422f8ab2077c054837f06e60b9422b822f08ba495c33f8b1d147e17d439989eb2216057c34785808cff115c172858d045e15641bf8261126e142437381df08ba02a41bc83770f361e3c5228b25268a299c18383732216057c0b089c50d1e27ba117c45704c215641bf850b045e0ef62c883bd15bd16463d487a7161908be1bf826108ae156428582e5015208bc3d38a3f0cfe057c0b0859113d61a3e13588728cff189c1b9910b060e298c08a8820845f01ec1bf86270de61c6c43e86bd29a628c45718a09045e26e40af8643847a3922117d4d3141201ec379871b10fa1af4054837324ae0dfc1bc837505422b5c0c78643045e19fc96182b386a64732117c3e506e600cc159822f068e043c9fa8a548c870de41ba82a115ae0b5c380891f124223bc42b8979216618a44ee826b0d1d189e3138aeb0f1e2b8a313c7a70f2a2c822c8c9b90f4e270a22bc2610ab202a41bf84570a161b4c2c8890d276626e43ca89c68b3f1564285826106fe29e42cf462196321e5456f459f93821ea44dc459188ae1b4c2ac850b05ca0984054837f0b221acc3a745918da61bc41b9887d121a1c84272815f22160c1c52a848f8f2a29aa22bc2e50b1a123c4e784570ab1123e172826101520dfc1b987a1091e495c399859f0b2228c22cfc1a10c4116461b9815f2215123e17286c704c20dfc3d0855909e202a41b992570e5e115c4d789b904fa142425b89b5136e1bbc232847f117222fc48987f10b220bb222bc3e507aa4ecc36b850f066b130421d42e584c21564054837f05ca0de41b9850b066a441456987a715f10cd65b48ad30f2a243458042e584c215641bf82e515fa28d43cd87a10d962be45698509096e189a172c0a906e60022130c0a906e6123c004848f0ab213c40ef80a906fe0de41ba8a7f08ae0984546850b0a1a29ec53986cd066a26c41508fb315022a243c68a9129a627fc172818f144e349448f869911de05844bc89d50c5209ac9d7868f265e081a19ac1df14fe077c2ac8261151a143453986cd0a1629ec24784f105ca289c0af8335163e2a2219ac373091e077c1308a8d0ab2142c53d82e5144e057c88580a90da61d3c3908a490816) (ReplayFast.packedGroup 6 0x173e78b806f06ea49f41b9925707aa0f747da814d10464a5a2e0c37506f20a841f383d50c3a0f7403a80eb16222a3457e8b0704d2098c4f78a1d0ca217c431692bc8b6720b41f383d506f20dcc1ee83750b661e0403a80eb01e62a34592826904c60d0431182a10b5e194434f87788b670dfc41683e707aa0dcc2d98623270516ce416817504d213aca00459f8b3e4e3406d89a08b3f4e349a789728b2318b45844581862a0c2c511456d8bde4a722afc5712c31156691d80ad1f3d13ae1bc837309d515561b9802907ba0dd4104862d262e4964133814d1e3114ae01492708a4f1af438040c180820302285c34b289d0ace2a182b289a71e1c48041f18cda07c2263c1cf2bf9130e361956c896710045d944af85ce1c02253c67d0e2512861b8865489130ee45084485862e4b62188c35106210bc63c982f0890701ec83a4481807e504a236c7872979117e21e85c088bb05d474744578da62c9a036c43d00d911561a095b081d71cb4075406b99f601aa1c0c1d507010f86216938085c7133c171439581063442067c043019d03060f680c086770feca7d43358806285a198c40124210cbe1dc8d488623317c6f042f18cb23262176c403223d0b767888c18856b160c5ac42a983b64c8a14bc6f11b3509b621684d284cf16cc94c426187fa4e9210cc4012839077e7888e8083070de41ba82a082bb1304310412982ba26f44d78161135503b625e8a73025202a2075c1df26d601d40ef80eb030629ec5138219144e0dfc3ce8a85004200cc4af80ed14e6035c27a80c920a903b627f8a7f06e60ddc36b84972766031c07689b0843301d407581df06fe060c53d879d150a13fc53f86c701e62a444148a8107ca0f5428781150dae20844af93b314920b644d8830f0911060e03a80eb03be12dc53b84bd14e6257c23286c906fe4dac51382d90f8a032440b818310ae1cd446341838ffe1202075c14903be03cc1f2837707ba0dd407582c905820d0419f833b03062bac53589a90a7a1b642568a47159e0c3c8b940eb81d6077c178836a82ff0dcc1bb86d7092d03ae010802901d62b945f640eb86fe03cc075821906c2077c0bf8a6d0d3e2dfa0cfc135052d05fe07581df07ce0f541ee837502fe097c328936d0c3a077c1ba80eb07ce0f740bf825f0ca24db401a826900424ffc102417f833e05fa10ccb190f3a2baa0cfc1df26d6115a0bfc3e707aa03ac31181df01e60f9401995e5043251340a1810f09860f941ea80210066269a075c235058a0d840ef82f10de203cc1f283d5006a0084014803309fe09b4133826f29b606045f6817f02860864414944d033e043c16980eb0966269a10cc9f3148e0c6425341df83be0dfc45d802904c2077c01089f483bf0dfc0ef879900ea29ec0a2807503be0dfc3cc8a7b12be0aa4524827f05ce03cc5488261046a1ba44c680db066208642b6833101b609fc17386e9056a1fbc16e421988ba18a432286410c06179404b8218855303cc03a82ed152109861bf81df0f3203cc03a8261152229ec15482ed8aba2892154c37f03be01d413080f3152211743748375149209fc15486b929e619143208a7712be180c2f280dd05ce0cbc0c79370855301d41308a4903be2634154895e85bb0b9c07a42a981b60b9c374936f01b60cc413f80f300ea2a441bf845d26b615b432286410c0611b42f2426186fe077c3cc83e500520f7401982610292267c27c8143132a028c087939314aa282404b82a91e723d7c17c91be855308fc8e189b884c305241bf944d133d08f611d81bf1d51077e1bf8075151203cc590814909f2008401491c300e1063616c80f481e703cc03a837f031a1e0c54487590292267a0c6c37f01e61d644cf807502922a320c1c3e707ca0b2c19d954281e70dfc0c180f3029206343c2878715bd0636588879115cd03ce0c681df098212fc4bb84b915ce4dac55c8acd148a145406e80c905b203cc47241df89fe063411e8aa0831b0dfc3c381830eb20f9401083dd006610ec26084bf12ce12e49b58aa9157a14dc51880d70192416c28d8189828626520c1c75900ea02a41bf8a8d05da1e1425e8a8514e604a627f84c114fe0df4537407581520dfc1a880750eb21e2417681df090a130425e84ff15422ae41be8afc80eb04a4592837f03060d4458e82e100ea2bf4360818904c223bc48f8700831304a4592837f030624dc1a88b1d05c201d457e82a90aaa12d4566845d08aa1b04374955f0e4e2694533832b04fe037c430837f08ba0de41ba8189031a173c2c085e5031e1a44132860285532c74054837f06fa2ae478f891f125623bc99d82612abe26943938a67055212bc56642a98dd2037c2af837f06f20dd40c485cf0bca063c1ca860309421444b01426188ba18a432286410c0617940c7897880eb0dfc1a8818302522c9449b8b1d05c2098416e8074831b11740c6818b0bca0aa430142dd86fe11741bc83750542179416e818f147a180a16ecb1d06fe1174374897705ba2ae4241892b098e0dd429394f3144a269422f8a6685bb0de41b983770dc24cb49a285b50c1e299c0ab81770622249452242618252060c58e82e106fe24dc25a84bb12ee2b3455c825581ba1b0c246418382522c941bf837906ee0dd40c18af70daa4db427f89c5268a2c1c1308b1105ba09540c68a670dda12dc13f8327159a)) (q (ReplayFast.packedGroup 6 0x1944583862d23cd0426228857515cd03d650e80f31622091c1ee8029262e092c07a87bf2c322b9c2288f7b012e110a07aca1d01e62c4412383dd04960f9c1ea837f01ea2c740c18af70ca22c1c30e877d03e218b41da91e681eb0dfc37c88ba81e703d44bb80f5077e2b340798109163a0de41ba82a1160e092c06e83c100ea2a343c082b1143a191406e82b10a762872158c2e70dda063c12185bf0b7221fc34b8b2305610f068e180f282131edc08440f381ea0efc566843b00f60de41bb8b2501e61e042368a8d065a0f0458e86f1098212fc3828ae7157225dc35d851501ba1c3447288c50ec50f065468b2501e61e0437c82e10fae12ec55c8977078219c2236c0f5164a03cc1df8acd0fa21f345738b1d12ee1454079878105ce0d7406e8815103e4cec495849d0d2a0ac21dfc43b01ea12e425a84b112ee2c7455c82e7077e267c1bf86710fae24a43f794e50887050c4d243bf81ea10ec4bb84b9163a0b9c2588ab902121e043de86710c0624a4afb89a48213470c03a40f581d603d42b8810886b30efc4e640e786ee0dd407384ac868b2b0c5678abd140a264c31b851925690b36590851515c50ac617386fc855f0b9c16f8a88821303d41ea83dd277103d6075837906ea0a8403d824b07ce0f941bb83dd08861d6407a843b055e15d43eb814b05e612fc38284b90d7614dc39583450212134c06c82cd037a055c07587810562258c53b8aa505be0cb440d8a2d06b205cc1af824d13b10ac6158846d1b8625049bb88c311ca258416f835c89a700a41ee8b830282064c98b446d81d61e0453d8a7309ea134c470854e85631c3c07587810a2a29ec56b8967065a0b7c1ae881512761954a6b8a090c52190a157c0f508861d6407586f10dfd03d621d82ef01d61f343e8802907ba0abc03d93170146371c23683e508861d6429b819301ea2b2428a8e3b148103d612582ef01d61f343e8802907ba0abc294807b262e028c6e3846d0886064c3c086bf01ea258c28a952d01d61e0449d8d89288e256c314944481eb03ac3c082e71002247c494893b0fde03d415894d70c5208aa236c0eb0f022b8c4b38abd0d7e19fa1e0c9290fde0d72157c37306ea03ac3e887cd05de110c387878106f20a8403d824b07822b5c57189670d7e0b9c37e891f11de24ec32a8a0903260cf411886290cea535c157833912f226545698dc7265a13121e0c37501d61f34221870f0f020de4150837708da2c144b682e71002247c494893b0fde03d41ae80d905622b0c1e0876288db03ac3e682ef08861c3c3c0807b0496142c2fa846d0caa268450c86271b8e18a43478ac88beb03ac3e6897305de110c3878759049625049bb80ef018e17d434c86bd0d960a9451f45f592824ddc07780c704960f9c1ea802102ae1ae451f95ed02e62be404789eb0c4a17d473346b992824ddc49f88570da20b6455a835d09622b2234cc37501d61f344b9894126ee03bc063893f11ae0bbc3c0837905420f9c1ee8d970cae1a342f4873909ea0a7c55a8a3f09620b641ae8ac88a170bbc28586bf01d61e04576870f01d61e04236894f0caa25543138dc70c52258c347c5150ebd195631b94e28a171c3c075878106ee0dd41738801123e24a449d87ef01ea0d7406c82b10ec6535c28886290c6e12b450281930125110e075878106ee0dd422187cd0fa21ef45908aeb087625ec173880112521fbc47180f506ba036456784b1095a2aec28884f50a9d110e285824b0caa2a44221819301d6092c2ba89f10295110e1b98375143e090c22189e91545110e50f80eb0f0225ec16f84430b7e2c8443f84b926ee0d74567465581d61e043db8adb0caa2a244af86bf05ce1bf449487ef06ba539453b8603131919560758781088628644b9824306520b7c1af887f26ee0d74a728ac90c062682221c0eb0f020b8435f86fd125224ac3f7937b0b7e255422180ef062e0c5406389cb296e27da285c43b04961a3c1ee8029262e064c28580eb0f022a444bd82df0d321f2c25a8b21159e1afc32a469987ba00a498b81930a5203ac03d87d70de20bcc032468f87ba00a498b80a301d61e0403d82ef0f9a1ef46e38b21159e1afc4bd867f85ce195606e8ce28c87064ca2245c58b8a08b2320c2e105be25ca313c1931bc918869d1835e8c0f3ddc1d58f7a8c0701d41bb837501ce12b42ad943e8b9f3d4c05791248b67171498b455595fa29fc57c8cf31469092e41681b7049620b413780750d061a1c33e802107aa09ac047826507ba00a498b8373000210ec1d48607029a011477f8f1929123c5c75b81d92c2101d603a80eb151913b607580f3164913ae1f383d506f20dcc27586d502ea188c2d7424b87ce0f542d9861d105a06841bc837300520f741ba82a10c06072c134825d262e194412592570b9e3f5495e8911000246bc9128045042e053c68d8a1d13fe211418a8ffe849720b430185b304962bd412e8a1506ea0de415083dd07ce1944014931706e6155427645c1a4b215560db963a84970f741f3837506f220b4150860304ba1944014931704d216cc2e0878104962bf45778a7f141a18b47eb809713320bfc913830b14b1092e1ba8379105a0a8411a83d506e617bc5838a1d049618b422492590aaa2444b1d46038b660f9c1ea861d0042023c2e785e58bca27bc50389e68bcb26fc2f985f115f9) (q (ReplayFast.packedGroup 6 0x51e23680f5032603cc12583e707ba05d40c1849d0c9a03d403a80eb0326092c24e876501e601d4084846d028e10d4075836d0bd210e41bc83770e0a368435d443581e601d4075836d08da116c08485e9087203d40c9824b07ce0f541bc837300420ddc1ee808f02ea051c0c1849d13ca1934114944d0eca000c21a8dcd14b9127601483dd0b8911b608485e901e6092c1b9849d040e11b224ec02107aa023c08485e9049607fa246c0ab198111b600485e488b7042407a819301e6092c175845b02e606f222dc3e706f217940bb86e32a7d042607a80f300ea03ac22d83e707aa042430e84eb0faa0d2c3ee8193049600a40a2945082130424912845b00ea03ac07982f305d61f54a2684348887275418a89cc821310e408480f50326092c0ff8442886b160421a444387aa0084047844288b7042407a8193049650f20c4d2251c6655045cd4109887203d40c980f304960f9c1ea8021021205d4047862303120bbc221c37308da399a0c4c3d501e60f9c08481750c460084047843900ea03ac07a819304960db473381b908850426079807501d6116c1b683e707aa18740ab843901ea064c12583dd021212340b9818903060bcc4f2844304510626075837906ea1f54324818886db1bc437987d48213055c0c98373091a05cc116800308864974920836d05e604221b6c66506d912361ea80350042023c0c28e6705d6110a22dc3e701e60f5430e843901ea064c125837305de116c049846d800637e4221445b85de0f9c07983d50c3a10e407a819307ba548c46084439c4a00a41ee8a41014510e603a80eb01e6157a0c4c5550d8e03ac3c0818915022a24513859d2aca23d20c4c6c7165a06245828a3f062a1faa0c4c6c701d61e0437e8cf3124e28dc474859c828f055c2f28173021217bc2aa4109950a2c346798a3a80eb03cc58880f5028e092c0c4807504b22a3421d897d163a25dc0848285148a1b141738143134a036c2464109963a25dc1738379067a0bbc1ee83e72a46064c1bb82d3021203643b286bb0d7a12320a3c0f501e60f741f38189032610e43264075831203cc07a819307ce0de41ee837500ea172c326410986960dfc27c84b5028d01d607a834b0886092c16280f307ba0f9c0c495231622064c084807505de019411441098212478a221c2c501e60f741f381892a4603d40c983d52c32116c21c89e5096a157c0a3443986f20dd42e54147832600a4019807505de051c40e436d8006197c8e74211800649020c4c24b01ea0de41ba90d3160e03cc58881890c5614ec592418981e62c4407a81930496062412c95ab1519062612591fa81eb03cc12583e707ba03d432981891622287459282470c5e47ea0c4c3e701e60f5410884eb0c3a0f7407a8653077e092c0c481f106da2c645848a1f08862c021b6c0f301ea0f741f38653077e0844275818903e20f5430e84ed0f02092c387836d08722c0c57a818f0c6e19542bc88f3128110e612580f307ba0f9c07a8653077e084427583d50c3a06240f8836d09da18bc8ff92350abe479a1b6ca15141e2834315836c83130f9c1ea861d09da0f743298029262e092c3e796190872062450a8a09141e283431584510ad90626b0c83dd00524c5c125818916062b7c31b846c88730f741f3865316322bac21c8a1e842303d410884ec888718b41b6c5ef23fd084607985750fa505fe04b8f8481eb03d41a0807502fe1ee42a1876f0eda0d1c01983e5069a043c1ee8029262e03cc12581f104220db44ff8a15143a28644fd923512e10db61ba8885077e00cc1f2810f06e60db404d83f30886025c7bf8f851ebe3de479c80830bb60eac26a949d0c5a19745838a81160a25c452d4443877e26744cd862d23f508460f883dd00524c5c2af909123ce3dec8f08125076a26020bfc6f301ea0b041bc8377068201d43b486bb01e636b207ac0f307ce0de41ee837501ea049e150865081eb03cc07a80eb02fe1efc093877f27f21a7c1088443142a1144504444381e60efcb0c83dd00524c5c125818915be11b424e84431f01127611d80b1015e083426989e684230efc079961907ba00a498b824b0422062456f83b508d908460798a1513f6084417782511396487418785a513ed049e07980f501d605fc3df87bb2c321d9c0938a15141211441ee8029262e3ef40798a150422094405589cb1dfe487408c8113296e53644fb830f13f5084612591e2824f0efc079961907ba00a498b824b03122c3456f846d088603cc1259619160612740c783dd00524c5c7c0851107ba00a498b823b0162084410689e709a6486c098812689a70f74014931714be395c7b0830f023252dc51d4127933a03e40898127194e20bcaad896e893b0f740149317076b0ed47bd820d1ecd0ed610983b488db11b42218fc088db0dcc22684431f0a3e9c0588e69023a044c08c8f971f963d1c1a18f348887025c0a1899c83130f7401493170496091c21c8ad70c5a3e1404b81888873091c22883c1a3ce0ed47bd43bf86f20dd421c417f81e607c40bf43b5842e45620f8c6770486091c542417f81ea03ac2ba824b01e60f74014931701ea03ac2af91e307ce060c32880f301d61f7412583e707aa13ac30e8f81015a3b2c8fc811d023248d48f6817f156213d456f40f581e6092c58880f500ea04242af8a1d1622091c1f383dd0306) (ReplayFast.packedGroup 6 0xf248df424ba70e01d206ac0d5049508f603a9387075a0dfc03a837906e61074a39807b075a0dfc03a8021005208f45f586750d020b2c1ac82dd00e108f61d6837f083a03cc4ea8075006a0084478875514921a9c76b8ea70302061411e89ff029637dc0c9912b0451107607989d500ea00d401086db0dbe1d1453f8a27030a062475f8e3302c207a474943ad81e601d401a80210f020eb4117871b26fa0ef49a394d3263e06141f28a7f13aa289c4ff816104763a4c22d90e487cb01d4079822f077a534c1f287a7147e27ac12683be87cb277421c8a31077f0c4c8df43bd877a29ec54487a315090eb63c080f300ea1b4c4168fb326960aca129c24304a623ac4d642b3856611fc53d434581ce2b22149c24d04b2279a084c0f306e62a144ea845104a248741498108867f434c54042e981ce2942167c51101ce062a137c6f901e601d411782cf0d0a1e8c3d3826e859f03cc53d8075045e2b8c34287a500f62b7a137c07b1509095e37886f3045d08ae03d96191b4106360018ede831729dc28a8a9082ff03cc03a837906ee1d443aa86bb02fe19d467d417f97d60b3c115415b8da61a1207ac4bb2ba103ce03a80f507aa00840a4814301e6023c08c811d0226056c554896102fe2aec0c587b5268d05fe5878a2b05b2263c06d8aa907ca0dcc1ee87590a7a1464911817f0f021f1c873849f1562114491e9287217e0d0c824417f86fe4d1c3c88ab082b71b7412540f380ea050c0a480f502b603cc56f8aa912ce2654aed86dd0a1a092c06d8a31018e0b64078881f125606343a8871b02fe2baa0c6c7810f8654a4571417f81ea2aa41bf878b15c612fc21a40f382b60524b0c83dd0052050c051807501ea0f940c587590a7a063436e824b01e60dfc3c8878d08ae2c32079c0c701ea0f7401480a32c320f943ac853d031a01d41bc802106ea1f0c1b4836306ce10d403884b1054203cc13d834502fe095c1d685150a6625ba0c6cab1131e11443c8851906fe3bf47dd8369015647820c5c0f500ea062c14295db0dbe1a1455d418b80ea050c07a818b0f021ed43e18a4704de2e44590418b80ea03d40c58a2b031a291a0c5c07501ea062c5588b19031b1c6c47f418b86fe050c03a80f508a21e8c0c5881f04de1c6c47f8961131e036c0c6426f957626a44bd86dd0496036c16c9372831703d403a88e70316115c590418b8e360d04a5f88ff0a222ad42a686d309e21d420adc0750f8e0dfc0a1814901ea056c35e86dd0da62aa44b08ab50f1a2aeca6991c3140626d411f818b0b3d056e03a87c706fe01ec0a480f50d0a056c1258aa915761e3455a82639f6620b2125c37306ee143424b415b80f601d434287c707ba00a40a180a3029203d401a802102364d1c3a9860d02b6061403880750f8e0bbc13793b482b70f941ee853d006a008406a961505d22aa44c78abb13ae0604501851904de08ec1254129834200d4010817d06f20dcc09486db0b6e183451d815b13cd069e368885b107e069a0dfc15706f20dcc51f815f02b62be44f586db2021049e1bc837501e6171a07ac3e706f20f741ba80f50f0220b420e81bf067e098c093433f94720bbc1b541bf8f0201d422a83bf037e122c236833f09ea1e040df848b07ba00a41049317029258648fd8fd7015e4a62245c6f9077e01d422a83d5004209a4131808f09460cfc27a84d3036e13aa19fc48b142906fe03a83d500420cfc134808f09da43e413181bf14f228620dfc3bf08aa06fc27ac4f50b222c6227ac62f0c6e2c0a276ca7913d513ae6a38ea503aa3aea0dfc1b708ae351c53181bf1d75134e76c81b71a8d11b619e9442867f0efc03a845505de00a41ee92f306d64c5c19f8a7902ff2c345828b2114322684315824702fd116e0ed91be8887039c262441d81ea20b420e847500f601d43428fb304de0bbc3c083e506ee0f741ba836b05920cfc0a4853d1ab910e6504823b13b910d601495d0883b01d47d9826f0f0200d401086db0dbe470c20e81850c2618ec101441d84de1e041b6c2ef276903d61bf836900ea0dfc3e387c90f861ed4010802906ce0d8c038837506f203cc2e3961906fe01d41b983dd01ea095c1b683ad16322c345818af52a56247c4778711142a09ec0c98065000637d21d6c3ad23c64ac494b43ada4ee48d48fc436d8d4a1acc3aa811d1b41095e03a85e904ae55bc5f54257859e370471181bd01624c9466640f580ea0de41b986db0b5e03d42da825717d60b741acccf119ca32d40568dae85bb00a41ee9443262d095e16e8cb28497025c7bf4147828a57943ee4109aa1e473a07ac37906e616d499285ae81e70f9c010802f00520f740198375083a0eb432640eb81d627041298a8481d7095c12c89b080eb20b412583e707ba03cc07a819300ea03ac084845b08da055c0a3833d06b205d421a836d03061eec326822a886b00a421c85ef14760c3c21a8a5e887300a451a830f14b210d617f945086db03ac3c084350bde2be43258a3486b3051c236845b021210e403a80eb01e61794275835902921f4a1acc15701d61efc1b68737088617cc4ee835908a258bc410444393ce0c6451d436d81d61e041b685f3086b28ec3258b0c86db273432589ea828f11b40ab845b021201d4075878101e6051c2f284eb06da17cc5428a3b29a22c321b6c0eb0f0227344f584430c95)))) (q (q (ReplayFast.packedGroup 6 0xc1c4688295046a561a06ac12706fe0b3416b80752c322b7c12c821514aa0c9c18395f915c61b4c3d7875501aa2baa10ac12706fe0b3403a80f30e4208541e3412780ea00841ea8033011e1e049a3815b15be096416240e780ea00841ea8033011e039c3c087950f4e1ea49a38b192bf62c32073c07506fe0b34073871b0f5e1ec435a87552c32049c16b821504ca0c9c183835b243a21fc2288b23083a2c32132c07500420f54019808f06fe0b3438d87550d7a1c2c35a87b10f5e0c245318a5f149e296422895610aca24a4988832911c618a44fd85510a224b9a10ac0750f6203cc1a38538824f01d416e832b064e26143398a2281cf01d4196870d0e4210d410a8b2d024e1c0c48f892b12764dec1ad8265060e291c3b183eb0a2214544c280e71459099653587630a22146428a82e91311085610a8075065a1c8421a870d06fe0b3401083d50066023c07983e707ba24bcb0c833704ca08d407581830326193424e426585ae01d401083d5011e24bc21a837906ea0eb41af830710f6297c535893b04ca1d8219bca3b12ae0cfc12c8946842b01d41968721086a1c341bf82cd00420f54019808f01e60854497961903e20eb419b895713ee0cfc16f89910b7d0cde21a82d7060e0cdc4c88344875b01d401083d5011e24bc1b99225243a46fc228891108c64b0c57a434594be29aca5989fa867f110c51d421580ea0cb43908435165a049c10a833786b616fc4fb830713f50cb61bf82cd00ea1ad43aa86bd0da60cdc596832d283210d41af887f16461bf4093432d965a0cb419f887e865b0d7c2df832d143d0cfe5968b2326ee1bf455a8a3f12e603240774127947e049c5314337846a0dfc166807500661ad43aa86d30d4a1a742628021005201c41ea808f01e60ddc0a585c303fd0b3603a802107aa00cc04785e90c260424b0c82c50512120c90e42658c5218ac8698a5a824f0b5c5908307299621ec49d8d8907d6144416683451341035638683ac8067049c06a8021005200cc038823d80f601d434280f306f20dcc01483dd06ea09ac1328fb305424c5c11794bb06fe1a1c34185af036e08f44f089cb13c627cc31b85c1257908f6a5d837306ea210467e814d2a7a2c045778a0d0c6e3c62019c021005201c409380d5005201d436f80210dba00cc06b869d00f603cc0908ecf03663be40a5418981e629ec16b807b046a01d41bc83770d0a2bac19681890d761c8452a830706ae21fc4ae8337047a0dfc1178fb309fe26e4569815f0bb90cde309860d13ba42cc569423d80f61a14575832d046a0de41b987810f8216bc571856515a5062653d823506f20dcc378825715c60dfc170868306be16bc43f8ad3164621c2093c07501aa08d4162815b06fe03cc084837903120f1c390870d06ea0f140938a85152229242288333066e250c9c489ff0c520cfa093c0d5031208d4162815b06fe03cc0848075078e1c3439083c5086a08f452f8a6b08a2049c9c48a5a847b035411a8373058a056c1bf8109047a4fec912423d81aa062411a82c502b60dfc079810900ea0f1c39084350fb60c1c11e80d5031208d4162815b06fe03cc0848075078e1c3439084350872255c16f835f10f624ec221ca4706f20dd4a59876113ee18a431590d3146d10e606a8235058a056c1bf80f303121f6c29595e4878b08d4b0c82c502b60dfc07987db021229ec56f8aeb14aa10d41d68a3116ba031c4fe8966875b0c1c468921d244a21ec32e95f4863f2954a0c85bf141106260c480d5046a0b140ad860506fd062603a80d5046a0b140ad837f02121c6c97487af088601d406a8235058a1a1436f815b06fe042438d92e9004200cc09889a282b703cc03a82b302b60ef2084c0f300ea33ec5f540d581e601d41b9802907ba0dd41d6837f01aa586467d818914f62a1422881090bd22fac162831f198232a412883ff007e0234051812d0ff2048471a888b08ea35bcac5410981e603540c4961914f6080c084418981e60eb41bf80d519f6586403a8189077f48748df8373016202bc65b8ed11cb22fac001430981e601d40f882592832297a0c4c0f3075a0dfc06a8cfb00ea06245f5848305890b7603a86db0da61b7c51a8a3f147609642b2423d94762d744b780c713f9062610180f3075a0dfc06a8cfb2c3201d414982c517d646fc0c486df0d0a23c43ed8b5d022208f44f389dd13a21144125d09105f2456211ed1bf2c320c247538a5514be1144762418981aa0a4c07983ad06fe33ec03a82c5237e2fac01a8021079208f4369850911e206140c489d0847b0a4c079837f19f601d416291bf07922fac01a80210fb61a1436d818502fe06244f0823d065615920c4c313031228ec2f88a34847b2744339897e82ff28fc18989ea81ab0eb41bf807500f61f043d8823d049620b406a817f078a10d416e8a3f077e27aa16ec2e106be21fc591952905b91076a9486fd0d8628aa1e2c0f3078a01d20bfc0f300ea05fc1e2c673029505fe21a824d048627ac4f989d113960f2438c819305c20d6c24e887b0c5257d206ac0f300ea1b7c17592f901aa052c5ec81770ce6031c21a83c5083a093412182cb0d4e05fc4e543c5a37e0f14531856514b10f1618483c513d6275c16f86210ce110d6196832714d51076126824313d6275c4a989cb2456064c6fb80d905a50b764e68a23049a) (q (ReplayFast.packedGroup 6 0x1a1454880d514fe036407980a3006600bc0768a890d821ba41bf8021005212ec53984b514ee257c038846501ba0abc25781a110da247c446875d0eb623bc2bc82ad1225036607980d514fe00cc054802f00ea0dcc1bb802914de0df453985072ba2125a06ac0a300ea0de4a3a40a3806602a401780f301d6028c53f80d5097a29cc1be8be881ab03cc06a80a3144e03ac53f80d9006602a41bf802f00ea11cc544871b25ae0b6c073898d14e60df453784b514ee037c4368511275e1dd43bd40a381d6036406a803301520dfc01780750f4a096416281090e364b5c34280e70da62ad451f8af913420df413e82d706562a7c25a8ac90dde037c0938183160a057450c834b0252028c0b089eb283209745318307237d04a60c980350042061412e802928a1028e03a803301520b1434286d315f20df41ee8029005e4b5c0518129029a056a0aec18f0c5a4e720adcaf900ea1c6c01983d500420d2c12e8779011e27ac9f985f11d4504a603a802f25ae00cc16286850da626841ee802901463d3404b8a1906960af2093c0d900660dfc3d2807501aa03ac0848259058a1a143698af9147e10dc9af89c2821300cc1bf8793015200bc0798473097a0572075c0d900660dfc0798075004200a436d80eb058a1a142398af700e103ae03a86db01e60de41b980eb04b2094409389d481b300cc1bf80f300ea0de41b98a8501b22c343c78b1902121b6c34282c501d60a4c093c175202104260798a8500ea00bc019837f01b22c343c78b1925ae2674195871b01aa28ec16b80a901ce2ac417e8a9b096a2b1406f886d1a4a14444958a250ef64dec52f834b060e07c41ab40e7806600bc03a86dd0a0e1d4206cc033015200bc25e839b00ea00bc4b78033097a2ac436986f101aa28ec079837906e60ddc57b80eb13820b140d386bb02ae04a430b8d7081ab00cc1bf80f300ea0a1436f868501aa2a1458c878f26d62c3206ac0750dbe0a14342803306fe00bc07980210052220423940338aea00be06a8075006603641bf87410e8e00bc079837906ee33ec07386ba81ab03641bf807500661d043a3837906ee01ec06a86ba81b300bc07980d900ea1e04093807b021208bc544871b0d0a534c9c286dd0dbe27fc53f8a73144e056c0bf89b102be35e20bfc0d901e61e0403a812700f60424117868506f200cc38d938514fe1b7c5138a8929a627fc0178a7b09e20dd41508a81031e349448f892911de238c4bc8629275e1a2428884490a99056e53f8a8906f20dd411a823f13620a84540868b0af2063c31484611a4904260848127805e03640799619150a056c0d28e248213098c03a402f81b200cc079807507ce0f541bc802f07ba1d243a5837f04de095c54482b711110366019811d005e0de41f3803301e6036412b83dd07aa01d40848353058a22240ad8781006a0084093817f03120b94117871b270a080c0c2418980ea00d40108fb30aa505fe093802f06f20f9c01980f301b2095c1ee83d500ea04241a982c511121e041bb820703160f9420586d3121a1aec272872106262742093c02f06f20f9c01980f301b2095c1ee83d500ea04241a982c51112056c3c0812703160624117821504d605fc205944d0f4e295210ac07529a603cc4ef4189805e0de41f3803301e6036412b83dd07aa01d40848353058a22240ad83770da6243435d84e50e420c1c2478188831757941724127805e0de41f3803301e6036412b83dd07aa01d40848353058a22243c080350042049c21b86850aa608ba093c02f06f20f9c01980f301b2095c1ee83d500ea04241a982c51112056c3c08035004209ac7d9823d05ca1b6c0c2410981b203cc12b803300ea0f9c1ea8379005e0f74084815b1112049c8df92250f0202a40d58033023a3b52093c0d901e601d412982431f6608bca698a090f4e2862084c03300f60b14b0c811d2b2e4872073c11d045503661bf80d901ab0354aa340d980ea00cc3a0874706f20ddc1ee86bb00f60b14a6e8235090604741df40d58066143403a403380ea03541ea80210066023c983882c81ab01d401083d50066023c07980d501ce2a44379812701b20424a368613077a0dfc5f5876b05860b1424e81f08213036428880f301aa01d40738a91024e2a245138a7b0ea61e043d89529150a24a422888e30aa1036607980d500ea039c548812715121c6c513837706ea04243a986b50f0229cc0c59529095a24a406c87ef0556257a0c5c0f301aa01d40738a910e36042435a8a73144e29dc13289290fde1f144af410981e60354513807500420f54019808f01ce2a440938a8905b61c6c3858a7f14f617a43098a8508a20ef41bf88710212249c160890f0efe18a433741278e361b4c9fb40e781e603540738a4914f600841ea8033011e01d43ac82150c260acc1bf81270fb625044a28b2311c60b340c58294842b1d6407980d501ce29245138a7b00ea1d4c3c081271282251459188e3059a062c14a8214859b1e0407980d5144e00840149529151212e4039429581e629ec03a802107aa00cc047892f150a11443c080f30aa229ea132c0750ea61e0407987550da60856a948a88824f1c64199875907d61d8c167898c81cf01d4019872102260c1206ac07500420f54019808f01ce28c416b812706fe0b3406a892f15c61b1437e89211256215c9bd831f05ae) (ReplayFast.packedGroup 6 0x130c2738f810232044c27244ef9eae3da40c28f4089cf044c1b8807f00b6139c8df832909db000484b82fd22bd0ca608c901e864f406c19380410651139e08c8113015e138e271921c86470c8c7bb44e580023d147b68f33030a3e4a271c001209646640c290c089b7465489791df208e061485e44c38972130c269d53b1cc9130e056953889733bfc7de84b18156478a257c61b04c24df2254d15b06864552251c3ab0685128604182fc830b07340c2449f882a138c0b5449d88fa0e16148838501990f7605883dc86473ce47be8f27068646fa17ec041029e0be40ea82fd01720c8a193d09306520c9c8ad449181563a6a247ca33243a48ec88d8e11214a06b48bc8cd110f21fd2245c2f910f1120e1a9873525c211fe43b829888e7100c3f642cd807a00ec7fc42658cf2021c11184451c9a0294113949723e60b34132447183da0ffc96542d7a4ea21dcad942a585ae0a92236c5471e09089620c822502d511960f181d121d9014e2c68053070601140004461a762095a22dc65113ca08a222cc4391e290576130815d0ea11156044946b04ad110ea2088d4844b1114043805d29e22adc0238225021650ec0998589006e11c4062443b839e07848764439858e47cc4f244379d8e073c75944358bc64d2220ed1cd00063e02159c2b31f8d103e23c8fd881470ea41d580a2881707dc0db804b03be01c415f942a87df01bca4783ab1f450fae02e85b287cf25a43538969088a05aca1d86ab26ae13ba1f2ca752b450f763368e6a87ab177c33a864c87931bac37787f2878f502425d873c878b07dc33c85df03be06dc34e86a72a46527c3a88ad0859b105433a82cc877f50ec73243bd9cc633144b443ad88920e4ca7e439b89a221a21c7c3f307ea3b820a9c5e102a50e0623a952e86ff51a41c4421f8822087a1bcc12d14c10dde3b9864e86eb15d478d4373817203321afc3f707ea3c2a1aec06f1eb10d6e11a8287173d0d5e7ec86611fad0d2e7d2943b24a50d2609b94cc868b048c563433f9a4e398a167c5bb059d028e4998fa280eb01d4051433989a207c219bcf51280e3c8a199d50920cd0cb62ef8e4702d50ca68f7932522010c9e05c82f9029e0bf4191c7e5079e56b218fd321077224740ba884c861301bc7e342fd817202040a782f90fc2209494240679e92019c86b42eb86862bc41b4922885d307747c742e5880e468a16bc44105ad0b7692691412442101c8d34237846e2f5a16dc02700be2d4c0be42d789ce179c12b42cf8eb2193a166c5df28150b0e3a494771b550b061068586857b01041c042b792162422159ce051f450abe7b6806f22bd0ab62548d2c85573d4403790fa854b1104a9192fd04ad0a660f082910e6a0c8a0bbc3b9009a05da129c05b04a505de2498a2100f244f40bb80d68043008414c42a180424f3214ac021069103a601080e8832300840c8416b804205aa149c0210a490a16010840e84fb0084907426f8042343a127c021049d0996010959084c70084534426180421c7a068c02101a1095e01083ee806f008401b420184022ea2129c2170bb6226a11ec1d525a508e6ad4807881e7011407941838baa07540c140cfa5a64b3c93f40b7819e223c443883711261f7c0b18dbd016e4e9a117c73703de2c5422894808207040c454422b919a063a10ac20b04c1080e1d5902083e319ac0f4873712b1070644f8802837f13447b780112409069e17c814f0381069601094170832042c0b54197877225620c7c4cf0a8a13ea0c5cf6f28f106261d4838e830b0104148831a83074fac7c841818bb6134417c817f820612820b0c1d51f21057e39b83f70bfa2c6c2b5415d8d4613ba0adc73f281d04a637282eb0549049e0cb91f2821320349eb40fb87d2136a07bd361241903ce1fe85d5029e4c2444788870fce219407d87de81e31cdc64640ed85d605dc64d4093914a024a075c6d50922566a073c7091565036663787dc81ab018c21e83b3074103260568f78815302b47c040a383d2442a03ac1ef16d900d60f7857c80670afc165836a805f133c1ca40298672146caff40218052028c03d803306fe00bc03a80210876130425d8ab50f1e2aec34286db0dbe2ab4515855d144a1d3452789d707922aaa010c02f0ae610ec014802f098212d43208075004200d436d80a915f225ac06c8ac0806b00a4051803306fe01d41bc8373006a1e3ca398af881531b6c36f8a34806b028c03d80750d0a035458040218d9a00a4051802f00ea02a401080c912e61d3438089531242215c85940218152031c366858d014600bc03a80350042039c51f86df0e9a2f6415382eb0301039e01480a300f600cc1bf80750f1e1c0449487ef01ce0d7456782391459039e051807b00ea255c11c897a81531b34051807b00ea02a4073870112521fbc07586850dbe28b49cd895681d700cc1bf80290f1e2b3c9cd897a81cf028c03d802f00ea28fc56489730dbe037434280f11642205499d80f70d5902a6051803300ea0a340548ac912e6037440d8161037e27ac4e1861304d61a4a054c6cd0052028c01780750e0224844948857275a1fbc85980a90e9a2762054c0a3006601d426187c509e24d1c4a94029814600cc054802f01e601d40768a8900521b7436d86df14e629fc513837d05b629bc25a8a7712be036606e8458805303cc051807b00ea))) (q (ReplayFast.packedGroup 6 0x177c17a9523075e02da17ec421084a3eba17ac43d016e32fc0568cec8447088c87f42db836e012c16d9270859f01341dc848707610ab617c822a852b183c10f425f84420d8413a406580ca4c9412f8295055a11141bc827d00ba25a498b8deb1a8a330c6c6820907fe00fca4d921c855b0a547de82cf05ea0ab417e42cf852a019499283111cea397c17a82ad1d8a0b3c025921d065a3a1456580b912323bf4142824100464ccc03889f9036208a2196c11505e90c4608d82f5852a3ef403283c505ea0bf614a84b085f7133c13242f5852a0bd20cec56303390bd603293251dfd0b3e1058eb0852b097c03293250bbe17a4144829501221114037943b12d21bd4379952307aa196416782f50162370217ac04b014617a4144841f077a32ec66a854907e6114c45688190ad2046caa3838119590b3e22285e9051225a402e931704120de4037932507ce0fc466680b11b4634dc6be803f0597526c8df429584be01940258295016202b40518a9c852b0a54032932505190a560329325052a3b2c156c065053b046c205429580ca4c941468065264a0f14765419d8882177c33a91110ed60f540ce8df704510a360578e6484cb11f4021833a84bf4f64032422b839e56cca80886e844f133c2794225a2f2429491e8417205d088e8e38ec522b242448f0901907fe32820ccc3ab075a02c48e640e581623b9204ac4a920fd019604a806501b3047408c822480cb0254222805d262e08241bc80d900ca039490e81c11dfe138c08d8e11044643b488d819920e5088e8cc803d293643020e0d1c71d8a4564848803f07fe526a072c065012a07f4222805d262e08245638123044e0de4999943b01b20244072811b038202c478482231d2a39f47488e9f05f2073c2a281451709088e76a81451d6e07847448f0f05f215145c241c1a37e3b2c1fc8223055600fc0e04223a2be00f4a4d909681cb07f4222805d262e082407280b1075a39e41118e971d2a39f474883f31b4a010c17c81cf1d3a57c420a8dd50659088e0588ed501623adc05881c7830a3a22072d1bf1d960bec1fc901f0382334407287fd079e1f9c703915e83834394a4d906c81cb0fe40f6892d212d0366693809480cb02540528227088a0e4c2ef82350cf2088c72680e5261628bc13282c52a46525c2e5812d00ca1abc9d883650ef605ac13b861b05e615d406c4109862a31a204fc12511a9025626186792a120254084809f046a0b141c9921d023604440e083a92ba201e402f81bb1f7a388c6eb821d04ea072c1158e11091e00fc8cc81c7218108ae4058ede8383044408d8eff1f7a33fc2474109813e130ca848109015a0fba0ccc03f2935042604f84c32a120fbc04a811b0bbe130c33c95090726025404f83ad009208d416281992ab211042ae952303820424585927325f6008c0138dd704ee09e40a58209024654cc40288971b7a16ec32687710a5a095c30c858b0d760a7424a949082131104a9181b3021225320e0c13505590426220822102110666a848f0f2a123c240cc927300be19e45858111038254241c785df04560f4ca918dd704ee09e410481cb1daa3adc7448f1b24ea5404465422b8cf20664a84838f0bbe097c9f9861d03961cb4088822a84bf54241d68679161649cc02f81c10002018403c838f00920e4c2c6881123e64e843bd8bfb0c9e072c12f8209052a4bec08881410296130417a828d05960c4476a8eb70b0e3a22165ceeb2ba63af214ac69d1aa50706302811102810666a84838f075a0444784819903820f4c2ef83930cf20a541d682cb0396187c396818f1196224c6de85bb28450b2e20f83ad0a8a133c33c85df04561cb430f825d0ca2525c2dd87591b7a226446d82b58a4204947444295902210e43bd8b2e838354241c78f09022219e42ef81c127e618740e5872d0457063c4658ed51d6e122c74441c1871e06842c6881127422fec0e58001075a3b9439d8eb6833306ec0d980490cf20e4c2ef83690c0a15d40918cfb03820f4c1ed82950332082412e95330c3e200c396822a8333177c328949703321db415092d4852b0ad414a82ca8383048c20f86790726177c2a284cf03820b2c30e872d031e232c44988a71b7a0b3c29042cb856a049c16541c180fe0dc4104825d038254ca165c6510c9e0f8c3b682a105a504262c289e4813f2afc04ac095009a10442618235058a54241c9809f02120b2c70283b9043e02dc1c5858d19be33d46558ce908ea01041fa80c085970e4c66c80b68213027c04a84c3046a0b141c986790212452c1dc80b7004a0b2c3539525197205145c640b7809a104433c83b9123a087c1ad838b024e168405b4109815a016c03f950906e20bf204fcfbd012a027c26140b7816e4f92060c29119a2030408487f8816f08841bb409f80b601fc90e950906e23bfc000904b233213940a783b9009a10441c6858d018204542804095812a130ca8483ef1f79025626184e72a1202540568ed5012a542411a80ad1cf20eb402d807f06e20004a9b8ee51d6e010414881d5029e0454784847d016e501a04ad5092096487477f8001233248fca9b809f19fe0b34148814f011a521404a87fc89cf016c03f84c32a120dc427380ad05fb13e40008e891daa0bf475b44f9815a39e227ac0970201139e02d807f06e2487482584e58002466417e90c08987) (q (ReplayFast.packedGroup 6 0xe1e9b58b7f03590c668fe8319070e3c1221ccbef04820daa0e8c439059607448cb854723291216025847180c653aa1decc83077a3212236caf704f110f691d8547247910e62a58549234207447834417882e151c2a591e0882f47ac2a491de8817321c6428789189d0f8e84491a1201a0d0c8be43db819600e21eac01d284d0ef63c18c86861f30cc607830f18b50ede0718036874f152c2a48f07015a3f121cfc34f29490e4e1788c5a871f322c1c78c890f4a314a1c7c79f0f3a1e5c62843798f521e44631432d807e374a18cd1fd015e02c47354259982e3714644878918a1094618c921c849b0e0477f423b84b20944126823b17b5096612c8b7304862e4a12cc259048e2daa18cd1bf015e02c472c4317815e0c560588e6486170c2c9e58c3e86170c2c18a830f185d0c2e5ff830b18150bce77f8393247d0bc66018c29060e3112165cefb08da3bf2145c1f70cf209e2115c3f9071d0896083933119061e3c62741ad835a2ddc2428c11061a30d2111cc5f076e2ca4178879718c1082e105822318420c4c629422386320c5c605420b96f62eb418a8b8e835b0d446ec8b76834f01a440784b5074d04160828b60834b0be416b419da4b6481c8e69035090649420c7c3f5031d04165b2878916cd002e082800b0139036605891d88073019401c80d9033a10640d28047023a4fbc0e5921d034e51f489241a7a9e20824a0b8123008e51f48589261034e461a0cec20b035a00e40438e05050a127c06c806f088a0194563819d024616c4aa9907b1a8638dc70c910f1a39082e0d680d9007201bc222820b21fe3a6c897837928762b1c201907322621194091910f1f2a3fe2105c1ad01b200e410582230f663bfc0f1844506f250ec56381231f2a5482111c03901b206b4105822303c60174222837928762b1c9689317024608247ca822484474b4476f420b80de11141bc943b158e4b440918f95044506b606c806524c906760438ea109c23874105943881b3000401c80d9035a245411580b1045600e40d6819d088a0fe40378ac71f2a048c8fa915f212e328480f422b835a24540d6819d007208ac70e85e9051201740378445010e177c98b8f09082a0ecc22f95bd111207f4a7494c0845701742228ac702460ecc7ca8a8709323c3c7448e790842151428f420b8766117c2b4807926920bcc26541ad833a00e40328ef3007a0fe4058805d088a4c5c104806f211e0b2c8ab419d86f200e20adc3fb02b5058e03280c88273020c88b40398072515c20c8047011e072c08c811d02265424032813902c606741159118833b0cb48ec839f1f62485485b918d25020a4410583530b0d058e09c803928ae1064023808f0396046408e81132a1201947db821f123a452c23a858d034201640ce91251f56487485892612076058c8c3419d833a173c87e419d835a06741cf828b015e3e2a145c04107ea0a4400288350eae4c34066828b017242ea1cfc0af1e5906767bc91bf211e405c8ab816380fe445a09cc03928ae046408e81132a1201942ba819d016e04e41158163065b48748e990b1207606148c3422ba24e44348388ff705a20d0a0d6cfad015e47520b1d1d9015e3ec209cd119240245dc851902d030a471205bc3b9059e24748a5806100be06f42568bc080d748747ce81ad22f2471c922923b214a082c1154039816e0c4401c891500d604e408d8163243a4edc1968eff07fe079c1bb434781563cba196d0ff1ef63b148f0901908e242420b1c235058a0cb20adc4690aee38c2035c31100c60ecc54384a50956117c48a8039016e48740ad93b70f66387c0358163068e44bc89c90ff2262079c9804347922a07b41c941bb9f72220c7974163922a3a6c7628efb1e0a3bf42418f951ce9056e90e806307662a1c25284ab087a0e7c22f8915046a19e403c82c52ba244f40dd806b02c6253410e836104be04bca4b81cb02960d1c2a1810f099a056c77f8393a5124a6c9809290871b11f4595415b9dbe48ec922815b205d0e060558fbc86ef3ef419dd29121820494a90403986760c4401c85e905123994196953886770cec056953a867700e42f4828906220cb621e80630bbe19e4a9185690766117c03c8a8715d212ac2528ea1283601ac2818b4680730c4401c81639f2a048201cc0390622058c056953900c60ecc54384ab087a0e7c7ca803f07f217a414485df0cf201e489e81bb129a08741b0825f025e194c0e5814b068e150c087808d099a1fec9868f331c623f1a0b1c0390bd20a241888063016e24541d9845f1f2a2a1c25584a500d602b47cf8f511f123e847958fa903da1514267815b8e6a0bb201cc03909a501ae21e839f00da19d42ba8a7102b601aa01cc039062210f42ef86792a4602dc1c785e90512018c48a91bd1f2a0ecc00e8079150e06ec24c84ab043a253432983610eb20d1c1a6814b1e1e150c0908421021e133428e88d9119a3c247188e7880730c4405b8e5b084a3b8474b843d0bbe19e4a9185e90512018c768832d122a46f47ca83b31dc600e47388079150e15142678291034206ec24c84ab043a194c7568759029e14740b1883911bd0cb62898ed08623019493280651de602b47d842f5a3e6193a05bc065016e0ebc064c0c92786474a064c0c91cba02bc76140c98162032205bc3af05ea05640328e01016d0bd60ac867900ca) (ReplayFast.packedGroup 6 0x9148de8447095212bc0824231804a012c00d8245237a08ae223817a844b089453c8340844b012c30b8af726a64dac11841c197761e3c5c94107820e08940e087a70f2a32520e0c225020e31743c68c58833706b425c417b8c2a09849d041758cc64a6203bc1f70096006c03b823682e71c843a8407786c206dc03b941f04e505c68d681db1e2501de1b0836500ed03162a58549248d00ce70887b304563b7a012c025023a009420a801b018a05c445280cb088e17340a9803302f605cc0cd8175086a18720bac04b02ea1824038802304ad066e0628025082a05c4019817b02e6229400d80cb0b9a054c21a862282f710541f484e109be568c30e41738292143a0b8c01b018a07dc0b940c5846e0c6401284150036066c11189ed0de61df4391877711f20b2430e81150d621a7c357817b02ea05c4137844700c600dc93980c4833708dc012841500361bc40cd8447045a070411f861d0bc617842b4934915c108fe37884150b4616a40ba860911a64cfc12b41c180360f9420a861f0c4616a40e08569070d066e00d802507ce1054568861f1c56188c2d185a907da178c0cd423783ee499a0e0c1150e51066e378936b276609bc1ea934928410096992801b004a032c0cd88a50b9a054c0e085ab08221cf430e85e306b24f920e0c19b04a2070411b81cb05e508de30f80c305e6079c8f141c1803600940cd81c1063255d40d683a702920ef2118cef515fd07065bf83dd0b52187c0e593b704a20c640e082f284173c0c0558fc083830c5c0cc419b804a07dc00d817386c206dc9388273033608ca03bc1b725f5009699280cb003601dc0fb802502e616ac208861d0e46088c18c417383ee006c11681cb276e094418c822327f207040b982f303320d4c42583d1047e2f6a0e0d3b705e606641e8830e833347d48f693011d9500960fb81cb00364dac1ee80c9004a094408293b30d3e0c643bb936b046e0664260814b05fe0c2a0ccc2f3033204240d6c66d0cc247ea084cc4902123052082c04b067900969b5801b088e186430485a902ea05ec9ca80712776009401184bf0982035c247825680ef006c30f8e2b24ce01dc3be93f9069a580c128823b020a03b40d641058b56012c00d8071004a043c08283c10381041605480c280ef499c03b822323fa006c116823a80ef187c2d4846d0036187c2d4939505721df415d8af726d608c4025817d004e01dc26083db046e041410591be870f2bdc1c39229237e528408243e787ce0d7c24293b307661a8482f95bc87cf012c0ba847087cb1df43bb82b90d3e4e521eec48b28110d7e1e9914c846f0d7c11b841687b708ec8fe43d1815e0f721e2c3fb1c6101d611a8074873701bc1f542c38ace0b0a0c5c40103150de62009478819f0764067401d803a11ba1afc79d06f10cb61ff832c8637100c93a431188020e6a13ec27d12d1069e21f81a685fb19f4b1042f5883e0bf216cc3f906bd03ae1dc80ea82a7168c0a942a587f6233a150c1cd08cd0a760e7831a8517105444442858ab60f42078c40101e108a620085f683f7197433d41df8dd22dc20b1c2d91515036603f856080cb100cae6403985fa498c2178faa805b0a840a0402b8aba58aa00dc02d0072006c33a85df00ca0f6c0fd802b01b100b601c932507b6006c2f480650962077c30a80390e920f9c1ed8310805700e4992829c803700e499285e900ca0f6c25881df02c600e4152801b010e111414283c50056184c02e84a91b664c5a015c3db0bd20194258801b051600e200dc2a5082a058c01c8229050a006c016802b27e210e2015c285005611042f4806507b612c40ef87430072177c2d1860d2a460f92114c06507b60a9420a803904524fc406442298bd201941ed84b103be0a943a181632a4e183417a829d114a47cc114864e853b0a9414e8038854b00e42f4806507b612c40ef82a508b60a2e222828a878b183430a8458854b01941ed80c9078a00e20b5c6a10d5e1d420b1c039264a0a940b1806507b617a425881df082a14140b542a582c600e42f4806507b612c40ef82a508b718441f342a5888a17a403283db096200e4145c5df0515058e03283db0192058c0db803882c700e415285e900ca0f6c25881df02c6184c25441d183a2105a0b1c2a50072177c0fd81628683012c9b5833da89201c20fdc41903f5058e2f4806507b612c401c85df02c61114145d52312d1058e0b1828b00710a962f4806507b612c40ef80390bbe168c2d4860d0c2a0cf422082a5010e0d040938651032606dc22d43418bbe17a403283db0962077c30686150072168c2d4833d054a021c1a084c301910cf601c83db0bd2019425881df0c1a134c30a833d08b3177c222816b08b22cba269c5e900ca0f6c25881df0c1a00e430b926689870f6c2f48065096250dc0ef44b1851237fa06cd26501b23bca1a0c5df010a1064152433da64a032217ac2c706820cf417a449f8e124bea11bd4a106a60c3c62d8a250f0e31720efc039264a077a082c4b1046e04120efc03903be0f6c032849f12d232fc6d480b11c0112c65d78b8f0f122eb2254c04b27b909267788eed1dde133c3f94237849208da24fc1df02c70f6c0b1430f86a60c3a237c46f01d1125605891fc891f052c0858120891712fc39e41df8072177c33c81f715a2548c0ef446d96fe11b2074c0e90959))))) (q (q (q (ReplayFast.packedGroup 6 0x24c0488b45237e0664059880916464ddc07780c7052230acaf2829f054e325416a8526833346fc0458b5b033106b60a2814916a2317419580db03590a061d98a0a833b029c33085490eba024c3c0801b033a08dc7ad419d834a024c3c0806f23920fd41408ec102320672140c175237d09be8e085bb034d069605385490eba024c3c0801b034a08dc3308f5a846323e45df41a9846e3e0a0d2c1a50002047c05380930f02006c11b86610a921d746438231112a130425d84b5168a325463a8c7b01bb03740d442378efa580c1a44231912a0ea4aca91ec834b024c0cdc06f2399029e053823082f7345c98783c4814f029c049801b02f602c411b81a5023a066a0d2c3f30036066c0898119244e07841378fed20b20694809426f87e6120c9564237a4163ba40898119215a40dc0c2918282f705ec058823704de0474752426f8cda152411a8781264a3b641a9805d15fe08fc2b48c4e847f546c1b5423781620fcc11b9141222a3a94089907d21ea0be40e782d6846f4c9478c417ba2424c940bd419b81623c620bdc0b11dd1047e0378092814f024c00d806f23f5024e08f80a701263eec8f080ab1dfa04748f0922300364a547dd9287232e084c1568113217d024e053811f033605ec331875d076a1e0400d921d06a606e4b01809318b906e65f9957517b505ee0cd817b014e047c8e3811d0f020b1401090ff06de3dec8ef83fb099e46fc0b69158833705ec053811f0f02006c714924323ce008489b811d00364a341fd921d09060464827417b814e047c0dc875d085a05ec331819b046e0ed40ae8f66846f029c0dc817b0336198c216875d042602ac758815d8bb605746704225872a3d9a0cdc781033633bc0108f5483371244246802082f706e4053811f0f020b1401090ff1d8a3dec216875d003645640cd817a8373029c08f801b0416479a053c1b9023a08940dc811f003608dc053823f1f8a488c7b58113041a0ab47a1423f815e029e00d811f0f0217a414480210372089411b91cb220647ac7bf836f07e6488c8ae8113014e05b211bd1f7015e3f4a112c1b9023a089433084210a9206e43c085e90512008411b80af023208fc1b783f304c209bc1408f31022613ba140c4cf09060e54792426f8eba3d5c7a587ad05022522130cf4f1f1e00bc7b0423f9f3e3d447c48f2b07ea120a11bc2250a9206e408f823f1eee3df41b783f3237e1cd408c8f5f1e4e020c11b423f844a19842a481b90f0217a41448021023e006c11f8119237e09bc145915b04c253e4800428b8bb6085c15b823c84df08b48e4915501360fd42678a1302d90986089907e847f01fc2a4910121f60fd41b78119237e43947f88735046f176c23e869a844b06e408e854903721e042f482890042047c00d8225046e3f2c7ae83f502323e5c2418f34846f15240578225a3a247c47c281130232426ca7c902283730c5c0dc41d1990e55d462741b9823e3b2c08f80a8835b0b7c9bc41539dc23b443d68ec0823f54240d68eff035a006c08f8781046a0b1401084150f02054c787854903723c620d6c1ad1f7a047c0d681d1044a0ffc08d921d03da045419d423180364a62112c781046a0b14010800083a348fc0d6c01b023e10543c08235058a00840a981d1035a02b47e741ad8a92053422781ad2bc507460e880ad1f4107463c0841502a6152431c81b98cc206b63ae8f5a82a71c8c3bb93af1aa9047e08f8781046a0b14010921d0f02054a0bdc5db042e50a40aec90b0c79047e0ae8f0f02ba3c2408f836f00361e0411a82c5004200cc0ae8f19099e00047328ed502da3ada08fc01b0f0208d416280210066057478c875d0cc2047c7708e5b099e3b4439a817b0efa0d349d79603169d05ee7688b1702da3ab20b9cbbf04f205cc62e415d815a3f3c0568781046a0b14010817b1f8e00040ae8f9282f702b4019811f0ab23e240bac03d03da38f20b9c31325f230aa0b7d51114f905b6218814f0bb6085c0ea920482bb07b4980415385e600040f68efe823f0aac0568e96821b03ac5bf40b7a37a02da083c04d003603d408282230efa0b1c15c81bd1239041600d83e5081612f426083b081eb06b40ba91e281a302ac77f40778f062ef2010d3250041009639e840d0e3a4f6a010c0770632008408d8021004a089403b804b01a243e470780f5053605241b582c92bb646f46ae40f5844a012c00d8111020a09148de844701e9041600d93af04a24e7c0cd810514ae514c30d810d1f2a111a082c1d102d903460108025044a01dc00d822d00964ebc0838359048a46f4223817b020a06e407a86df02e612bc0b780d1028a0d3c55940f582f6044407a94530c3604360ae825681eb047ca7080f4804300940108225009601dc00d93af237a15a4083819b04a243e458788a50b9a054c086860b14ae05b4118830d18561e34613423198861e34623416d987a0c3460f410d803609148de844706b20a2a010c025046204140dc8225009601dc9ec91bd00420524707836b130e0b246ae4021804a08c408281b917b2006c01293af044a041c2a193d900ee4edc1ac8231020a012c8de84471146066c0198245045a05141288121046e514c30d816d04ae0084086839e846f012ca70823b00e62a0c1d4823f046e066211fd1df05f6478211bc453115a2064a038437015a3df2082c04b0036) (ReplayFast.packedGroup 6 0x37e30b821e80af006420887810036015a059c0190a92031401280b304d22472059c7810036006406284110166015e4f68223012601bc02b40b38f02152400c804d020901de3c080772aea04341de40778f02040a012c11f0f02006400d940300ee009406f821f08221e042d3846d029202ca08fc7810032006ca018077004a037c5d44057875e111a012c057004901de20887810c3e16ac2d3846d01be2eec03b82308207102c080c3e5071d031600c94030f02006c06240df89d6351c76c40c59e3202b40378356817b06b45a240b38f02070411840938e461ddc392825680d3072c311401980d24a4400c8115003201a4049801b016602f4911866d018a0d4c02e811d1d0e3ad40e7820d098e4c4c427825b034249ec73b81851c2e3a7a062cf1321aa0464992905d228e06148d640bd80d20064059811f023a3b22059c069012602c491183f901be00fc037909522ba029e0ed82f92936023410487fd0fea53343f392e50246040200cc069012600640898033014e48f49438efd007e488c03791e106a6079c04687fd10ea04448248d4105320ea444a9130814f024c00c811300d2006c05380b31e0e3c4c05e9595022239da05ec12d02260eac49e8ef08167024c0348019014e02cc03780bc816702c409680b3127a01bc8eb83ab2b2a044480e40bd816247aa053c1131dc602c406f401980d2006c00c923d252a4a1c85f83fb0392488c39a80a71dfa046499290492262465c23e8d8726d213f2053d2872446006c94a8a1b232d006603480930036488c0b8801906a6029c1f980c5017a3c1c8648119264a414c89d91a10522073416040bda44605c405383f3018a08d42a580bd02324c94081900d07c6422410183a91416462a081d22306a619b411a878102a6083437582ad1a9641dc1508281216902f691187350a96108c1f9866d1d0e134427d930d033222c473b80bd08a503161a98f13254e435408c93250a961cd4268905d228e11fc27d40a79dc642a408c9325206644740c2917c8033006c049806902e2488c0538661018a47ac78390c9264a07e4a3691a12276006417c81d51b624b02062c01b012601a49118171018a029c21186610a961cd40819089010213440bc8419023240348ae81f90549040e00d9223014e108c04880830bb605e408c932502ba07540d2909509a20be408141a5a64a07e45d48bbd02924ce45c98279170e56a41838b7c82f301bc76440c5ab3a4954062924721520fd439a84d122fa13ec95488ca82e302c491180df02e205e40cec19d00de47aa0ceca1b00de42520b8c08b254e43542a5873502e2390a0ccc20322c23fbc778417980de45720aec35d2205037e03791ca8167006c053c06f23ed01a63c0801b014e1d7405981990cc601a490e835302a6057400d8781014e1d740cc8663016605e406f921d06a6054c1ff917882f3045403440df80d2029c0cc866301661d743c0801b01be48741a9815302bb047475840df81be0dbc03480a70332198c059842d0eba024c3c0801b007e48741a9815300361e0420a921d03ce08c41a9808b00fa08d40fe908709aa02343fa88650ba205743be93f92aea4ebc15c830f02f218720aec23518ba017457f823e82a708d410681b92c06317445281a881bf01a408a80b3214a135405381990cc61d740498781003648741a980df245a06748bc4069814e066433180b3085a1d740348033264a05741fd919502a644ba0aed11b22f2054e106815c80d30664059921d034a029c331875d0f0201a41b7815302263bec16581a682a7198c3ae816302a6465490e8547034f1eb44a588cd24e9054e0418152834b029c0cc866301661d743c0801b1c22069490e835303ce4c040d381d10efa4fe4aba8777275e0ae4088869f05460c3a0e8c235003631744529195035308d410695ab17e5069e90e81e726020dbc03e816302a6465206fc0df18ba050c49e41538cc610b42ed820d02a506967088069816648ec21e80b30126029c0cc84cf22f201a4916819d8cc6176c10691ab18a901a621f80690cc61d742ed89068333047c05991e282ff0cd48ac41638392135485e4153abd224220a2c1db0bb6424412584d502fd037e3be9603026e25d2059c0a70eba024c3c0801b0a921984059814502a61df49fc87772c060b2419281370d621c344ba84ad0ad2037a0a9c153028b024c3c0801b046e051206fc78103a230f45f28b4d18ee0d4c1aa827f041a083c37780df0fc505160a280b3014e19842a4875d0126321c02e8b45033a066420c8119260a011c9f784bb096a01c4a5b8c7518f6058c615419d8cc215243ae8c87075631ac26084bb096a325463a8c7b05ce09520ccc6610eba02c42a48c87168a0fcc0cc8b1306de10b465e8eef099e067463582492b2a365426084bb01de175c2ec8c9518ea077c40b419d86de0ea444a8e99072a3aba0ccc42d00d210fc0d3826f262e16ec2298209075218fc49e83a1120a048c24c88db0a4505160498781003608dc0a281539f06029a0a2c0930f02006c11b80b3014e19842a4875d0126321c058805d168a054c20c8119260a011c9f784c1097601c40a28149296e325463a8b5118ba30ac1a98b8882a71984643959f046a3b840a98edd116e22cc1d68d988167029c0498781003606a40498781003608dc08f81a5033a055c05386610eba)) (q (ReplayFast.packedGroup 6 0x233440c88a7103e399493d9145190218c466380530a3a063c63e849b0af5022693c8267208a021e2a282fa803b005494d801d247e487408a801b010e479c76291e123a60ffc0a24087a43a3bfc2ba84150e92045408d947703ce021c1d48d6f1b5602242c6805d122e521423a850f09960f7c715845d262d02261ff8376810f1d2420a830301f6578200ec08702424a44043921d003600749218edf245a48ec817837100760cd48bc401d8aea12e4096805d26ae052c05083670166478c90e8eff07be02240f3832d2bc211d42c6835f0f865064262801d021d02ce1d49485112a539a043c5750166021c94840b3998637ac6d79547197211d41d4921d03ce0cb2043c111009215d400d80b3010e49ec499805d228a098c070814b026e04cc9fe94a50e1212fc0de80bf03262044a5c87d908c608ec8f140e186c6050ca2180a0817f0124043805d04c649ec2ba814b026e04cc9fe94a52bca1c1438481bd01ae55c40c980bf01c24c5c35d873f06bd02ce01993b701923bfc90e80b323ce05160a29158816748740558fb91e7e3f0450d8f66802b02cc00a91fd034a05cc08e81a923ca47bc8e781ad28ae476a0d6c545022642641018d0c834b05cc00a91fd034a06a618f8178834b02cc00a817323c606940d3c11d23d9069620e807f28ae47648e684f7065105e61d78047010a15d448e83b92296007c03085eb01d105ce00a91fd02e605e470291cc83331bd41d2417983320694760804d237a32d40bc41a58152349c8e64199a38e01348de8daf02f30b140bac04d0aea0ee448e8ae92296007c030805f01d234c43848ab3037a04bc0bb812082e700540b9801523c505ce001810581523b2a06fc1e903a6459200ac015023a05cc08280df01c905ce08280df247d05ae0539178820b041408e8014820b05ac0828003062905ae0578105802a000c7de811d01a1005606f8015020a495a0aecdf7288504160828003002a047e0578fd4820b4a5c00ac0df02ba49240828015023e02bc02780b302ba037c694816b022650940b8c4cf0a8a19ac21088a1242e22b45008171079a0dc410c920082e3520c8bb8d852106028c13e808103f6460a0b5c66b1ec63e2439b84b311fa4c340c74015823e02bc0ae80df0166041402384cf0cd634a4210816b02e2505449982090752485c4568843002a45fa0b8c0091ec655740b8416b8cd605ac919417195e652320b5c4cf08420dc40519217115a520c8bf415d82ba000c08f80af1f8d057608f80b3020a02bca2b81538006054c0018f6c82a70dbc33580830baa36541d58fb081d3132c07484c882930cc42bb9406823f037c08f923e82530e548bc411fa5120414a2b80b3000604147de842f099e0ff41b78129048e499408f95331006520c8cc4129899e10bc1fe836f243a01fc0789198823f049408990c081d311ac0744105823e19ac08280df016604a40588eeb1dc232ec76e8545099e0dc49db857502922b6413e83ad03f63ba20a4ce9703ca19ac2ba82008253047c33580b30842041406f8c9f06de000c05880af019252b41d584cf242e22b4a418e56823f3bfc08f80030701047e08280df193e02cc76f923b245a01f40f584cf084e4edc08f911b007a04a43fa95d48253217c2ea9178823f48b41b8807d1bd609f4921958d2439041606f80b3020a19ac0588129000639842a291bd0096047a094c0b10cd64edca128e9703ca0024a6792f4823f0024b1d837518f9041606f80630196031491f80031dfe02ac7aa8597037657441d495e081bf037c08280af1a4e3f52086c05d00e1041e4569216820b041408e8105075e02cc06f831f00a2104c042866b07723edc243884d01ee160c074805108260ee407b86b70d52213499a8d2726563edc0428113123a452c89e812903224cdc02f81bd05720bbc4e4921b1a6248a43bd82f118ba2d2428d8c4c820b037c6938316802b074ca41801528fd037e06f92968203349c73340f18baa522c25940df81e2037c080831f1dfd04069588e230201037e98c80de82074984858818b230d0406055827d1f7903c602683b91c0a037c042811328ae0c7c7db884d2a2a247400f84870b1a018490e80e90bd613242a1857522724a3c07890c681bf349c126403180623bea066d1f3024e5522018c0ab1f710076018801c818b07940f58e9a816702cc8fa40bd88fa08a4a0340b3a52202bc05980b79f9e000c92840b3a52202bc0598d271fa102ce94880af0166047408992231a4e3f147a184d1077207c2059c0af01620cfa049c0cd102613f202bc40302e90096012805700320ebc2b487810036091410f8d2704550096012801900ef01349ec80b680af152401280570032006c05980768043006420887810036088c4f6877d012608dc16382b9088e00840de92ba816700643c083c7020e0db448e4057804a006c07a4025804a19843ae8549003602cc2b480250eba198400d87810a9202cc02b93af003205ac1e381490eba19843c080c5192a0dec00d85e918ba0b8405e8c8f0b3632442e4905f04ed02f6330875d046a185c0b980bc818b104453c845704f2185c08140578f02006c062957507ca015a062cc9700321e040628149044503161bd936b097a12dc6158b4518ea31ec36581c281671e046439575275e0402012c0c50032152401280df0165040e25e84c10711) (q (ReplayFast.packedGroup 6 0x5ac08e866d0f0201d4383875302b905ae87880af02f2515c3368047014605aa0bcc1e903ca3d3a0b5d63b023a3f1c39893c111f6520408c888b066d05160b58ecb028a03420b5c17902d63b920c6c753177905e605880d082d70344878831682070ff4ac2846881a3478c068929681ff08548ca40d1a47e034408e800d0cd248740f4945715aa43c4944811301fe040a0aec1ff17790346068815d04223efa0aec0d102ba063472f415d801a487439981e90cd2327c068815d023604540bc8f9d205e429401d816a82f343c401f961f01310576006921d02ba50ec7de415d8f020bca03bd48711ee5532008c8032a650036006801102ba05e403b91fd02260474042943b063e15747db83b9123a452c243884d197206542f584c9035a17a414481bd060214c498e41ada45202bc7e68f4906723f7203bc00d02ba01dc0bc418fa03e476403f837100b613b203bc563063e063c03b4179801a057408e8047002250eca2b811302f2006c20c8119011e072c0d680a3033a3e6c7cf8f3b1f123e9c7b181b987ea06020cec3f3033906b605789e9239a06961f9819082f30034a1d801102ba011ca2b811d023205e40518d29022614440ce834b1f363cec7c48371083e3e7c1bc8f62833b3f1c7a28f3306423e4a051c0a31f6105e60ae81190022044ca2b8179239a27a408e8d290321064e6de9171025506468f69097203e0c848df4179815e00420aec15d1d960034a1d8011015a05747c0417787562454064415d801a0044a1d8316809301241dc8493091205dc89e89da828b02b420e40118022478a03bc11d008e02141dc891d227a21340c8815c8023004408e800d028a006c0898119243a05e494792a1218e467c03b905082f34c94089801b0ac605e40c7c0470832023c9928085043e0ee448e913d0c2e06442f58a4d037905e60bc921c82ff3f9c797902f209e40241fd843100a505e621d811d28ae00720a2c01102c605120b9d03b1fce3cbc804842b0315058e18f931882bb17ac0de933714990516008811d001a4a240899457243a50ec91f926501ff0dbc94b8fbd218210ac1bc9198817f10c42148faa812b31c408883468023478c77f800d28760e02006c00d28ae0042017cd91005e4162029c5db041a06fc96e4011817e00540068419008e023c0e58119264a044c00d801123fa46fc451811d02f227a40298371012a47ac8e491f12036424c8ad83f32c3502560298145203e03fc04a405380a6471207fc3f50302425407f908c828b474481191f701fe4772044c545044d004600a800d264a004405f81791a4e02bc7ec4011802a006c45180bf001a047408c9325022600440444133a04e3fcc1b88394821b459c840900304064592070c3f50265004620c8047011e047408c93250226004491192290aea487c33283f50a8a2b74057826100ba0434070815d051d004608e8011005e468c0a1c11d21960614000402fa062414c7fd8fe920160dbc1f984d5072900460e5811d008e0fd409b802f231a050c008836f1ede428a008c5db041a0e54902912920e200441f0414389a2133c85a402f87ea19940e58371028606040a2906f005e42a20a2c0ff1a9a352c1509076828702bc0a190e922fa46147b182910a8a15d408694b7183d050e1d580ff07c504de1fa8137207e401c7f28ff7099e3dbc1ca413787ea403c099c1811a0234147f182a11fbd0226044812da446482c910921901fe40aa044c089249a450482c90cf234e010c0964089a0c604cc0449236826704cc1d580ff06864352099d12123060614856412d85220a7207fc545099e0eac13240bf801a515c05f40fb85f22f9a072d1e723c243fc8ac90912032092c0b18594817f0054034800c814343148ce8185226d01de05c92dc80d3006c20c8047011e072c089806903524a6a034d21d023a00768cc9265247e4a6494490c107f60602006c015001a349c18c857500ed0036006801500d23b2c00e801b05020a32034c015001a01a400e801b050202a2034c015001a02c400ec01d238e006c8f391e1085a3b141ff836f243a01a408d81152032424426a80b90c8e4562034d21d1d8a00fc1b791e702fe477a00eceff00360a041c0400d801a007424a8f1a801b0054006801c80a7475c80b91d51272423a006c00d239a0394006c01b00a600344f48ecb0bd20a24161858d082a1d2408a811b07e60dbc01f8481015a221c448844b014247d484b901f078616b42e88068801b006c2f482890586163408a811b07e60dbc45180b1101602fc0068ef11ce63b4c74180b907c23aba006cf0f0cca16341f98e891daa39e406184d50172010c000838303c20a44443888b26064b9444988af001a03fc22985172ae502fe73d8ed91e263a3402184d50706221c972928505f23aea029c0531d96014c05f91d913d2006c8f691bf01f604b480e8d4103b64572096c03f06de50cc19a900081f7408ca1991f6817f014c8df801b015a03ec05f91f71efe04440ce915c81f702b401f83f31efa044484980a722b502fe1f98111017e46fc1b7803f066a457a05fc03f014346fc7c2909b014e458a029c0b10036202c02980a10cca3c24059cf0f242e22b440c95de814339ec78980871e19014e779880b0aea006c45180af1e3219947848f0f018e0fcc1b78545099e485c59c8ad9079222b445580ef1b2a) (ReplayFast.packedGroup 6 0xa8485a4069a8ae221409b906280630074a2b8017126a007402380170226046401880af014500c6057819c803b00740348ee4803b005c00e80b11e11007600e8003003600c4034880b001a006400e943b0006006c00b80330cb202cc2ba943b018e49ec088914500e901de93d81b100ba2bfcae7407585063c647878659242e22ac2a284cf07921e041b78cc71d1202041e184f304da175c23b847b11ba205c49080ef0df62cdc59d86310f6e2cf2034c0b1002d007618b8017801a00643c0923f002e0074a1d800328ae01a200ec075002e006c0899325243a515c21d801c80eb01d491f4029a5b600a203ac075001a006400b807b0cb20464089928928ae2b5490e809503d201da04ac3fb2af2413419090c280ef0feca2b921d00ee05cc19090c080ef487439b83fb28ae0dbc1d494850c024eeca8a81b100be2acc698812f0276072403b919880e701cc03c8061037901d600680170cb2487408c8113000201d494580ff1f7101d629a904b252e58ec39b838c802f003400b8781003101ae9758d1680331a4c00d8690802f00cc006807b0032006c00b92451bd648eca2e805d006201ac00d9243245a0dc4a1d923d099e228c094911a802f006400d824d0062005c77f406b80962bfc03881b1004100c6a1d800d07665094a0a9569101e3e5403c8d9729d2129425586910e121a842ba839c802f093402e8019002e012c03881b10062079c90e40658d3a1aac24b95468063006c0068691112a0ea402e8aff0aea006c006807b065a11d4aa3802194825164a6640178032006c0068691002e09342f480330cb21194a1d92992512008401882d11a823fe2018c03f00fa0dbc94892651c42412c23e88831a82345c2cc8593290a1ff43fa87f90ff6112c0d0883704da203498680bb093a24c42394021a5324a242ba943b114600fc03e836f018e367493d8111075206848a281c9243a02343fa8865000217642eb803f011a1fd497287fd106e214c196847700ca1b3471090c11226205448f80ef0df6008412d83510296048c96495188043090c319863516662cfc3dd8b4080330934001923e801b00341d78020801b0084018800d122a0062010c031012a026c9ec806b00620254010801b00ea04740899493264246fc0e580ab1ef247748ea908f202e455c21283f509a202e47b78646815702ac0c78f7d1e7206e47af40ab86e244247c2909b22c6408c050c05b094101d603a806a8137349c04ac031001a0064010806b012a50ec08e8104812b01ac018800d003250ec010801b0bd2157404a80470832044c08c808f237e072c04d91c523aa423c8ab90170a96134407d409ba37e026c3038322813702843308371045a01fc02d83270a962f9404d821701ba4002050d1d123e2426c2519022812b00c4006801900d650ec03ac021020901ae8f1802180d6349c018806b27b200c42f480750512006c006878100d6104402683b9043e0b3c1d885a715d2452c48e8061276650f40de82bf05724f9c13d823b0c2e088c0108293060214bc264407580ea01ac6938fbc80eb01ac03a93d9006101d6018806b012201d4109801b001a03d490e835322962474030943d037a0e8c5ed40758036082c0899493209e028490e406b8062006c0068019287601ac08e80950cda02c40578251022a39a41a98e53045a395c10682f900e90256018806b023a003400c943b003648749db820b022a025479f8e5f07fe079c01f808d0ffa1f9c2638f66812b0034018801900d6045400d943b023a082c331921d06a602ac1098e85159608b403acbd126ea2f6a035c031001a0064a1d801b00d602c40578075264a00cc9db80c91cc239a40bb80dd0a96366472888ad0222233472984d11bf6094203ac06b015e00c400680192876006c03a80470832044c08c808f0396025421180e107ea02fc79e8f8b00a63d92070cf411ed23d5c7c781851e6102fe1fa80bf01ba3cec7b181811f1103761d59594817f3c940708f28812b3d747cb8f351e8e06147b8407580d602bc058800d00620efc00c406b8062003400c943b00d64c9425c406b80ea00c400680192876006c3c0811302324874035843b045a025426d817f0e6a11f405082130cc62fc45f08e0f130d02567e08fb91e7e3d9c05f83fb00a501d677f8031001a0064a1d93b70066006c0558f551f823ee40f180751e5e345c3fe87e719c23d9a03ad43b00363f0405f8fb906de031c04a84d1044900c603a81630062040403a403180ea00c418f80751c0a01d469380dd020a478c06ec0751a4e0c5c00686690f021d4c90e81e90e664ca2018c075263200c2068c3f702be2c6c1e7884908a500c606880311d95034603a8d2701a200c405440d18062478a05bc4250842398a018c0b700ea00c4693828c818b109472e40b7816200c603a8e051a4e00c400687810cd2031403a8e050e62081c0c6407580ea47e403a91cd001a01d40a291bf0e6604743c0875301a2199ca2b8b4313d2069c3338c690a96321426084bb096a324c6398c7908fa037203ac07524ae01d406890f1023d01d6068800d028a0474336807502a602bc38387810ea634a40239457126a044c02e943b15fe02dc11f8c5b06a605c49014153a1e2051408e80d1015e3f1c068800d028a0474a2b80af0f021d4c336854b0e6232142ae8153016d01d60a2800d01a2)))) (q (q (ReplayFast.packedGroup 6 0xc740b4829105ee163404a810e81073e4c6688000806f00842248005009200da03ad40528060fd47c58e5d1ea633443fe88370772512c10f8f2d0b1a05847b24049804202b42248005280a500c21183f51daa000475b823d00f6211441981111cf205842c6821e806f54247324021875e11240028021006e4a0c7ed837100b602b478e81132926518486f8333244a453c25091b4806f00847eb80ad084a3c6408993210396489c86d818b236100860108fd50846112400283f5015a3c5c0899461006e4892010c3af089200140ac804d00420214089841328c20ee409e816501ee111c230402180920ebc224800500ea3994ac0807d06e205641dc81651f260084171803d06b901d672e8f8b0e6e00840f98007007649fc79688f7022253fc79e40498cba11240028159009201d4089932128c2072c0418545089a51849909493077201e44dd884d0472059413593370212488a041c37100fe013404d80012142020c8454075815a1124002958100e903061d4816480eb3adc00080831da90126056865d08460ebc22480050192044c99094610396012406080cf0e6e01d484f40c9815a0ebc77940c1a2ce421439b84d1032d02069368075216d002e17c84d5084202042ed82171152201c415800a817f3294a8088f6817707bca4040b5a34a006c8d340b38a9631fa015c67d06d252bc14b82750e1200ac10e406780ce0bac79b40af835e0542055cdf7046502a60ec81ef22d5029e0008e791d6e3a2415e8ed4814b1bdc0cc40258cb2112478780251e35028e20885e327ce0dfa00ac4490cb2199c00a409b8ba6197426894ff031207ea044c4d100fa022204ac0b519ba531a044c5db03b60be47b7935081071cdc0674037a1b246bc01b800080f73b5400080371d11012674c93210226072c024907080a742e49128053208501de77b9403250501d68c6802f242901ce39b81ef01a101a679981111e89017633e8f1a80a744b409c918e809344340c590ea806f13442ed80831b0e07543f38f6f10cd00c67b1802f83ba062a010c65d2681006639b83fb0b2e353c00c888f079e4ea200cc3fb030e353a00bc547099e1cc4176400da90e1fd4aeb400580060ebc0028003001a1a3400b8295264100160018e05001a006400d8003009a01ec1dc857500421dac2208005063e213403980cd027a4cdc1b3870914a6195a010c00d003215d400183b9197201ec0d48174803f00ec0604017801a000c00c807b000b0ee42ba8cb91c0a01348a58ae9003e0124030805f1a620484098812f01ce03a2001c003239a00bc00d80172876000c002811d02264c9408c91bf01ca0fcc08e930507520642002c005002e00c4017400580063b2c0068019000600144f48017237e0fcc017801b00ba01ec01f8037022a014c0258aff00e206c40108d37014e35f2029c003002e50ec8fa8003237e003400c8575005e1d2420a81150236407c01f801700a641b405390e480a704540f68303212e0f7c1a2910e806f003400c8003000a27a48df802f0036005c02e807b006e012c57f80710362014c6da802080a70174025807103622bfc01f857506de50ec02980691b760082034c4cf0a8a099480f4053a37e50ec03b8dbb1b920cd46be4037801a000c00289e9002e50ec32c800123da07b401f83f3011a47d43fb8106805f005c878800323990076212809d116a114a00bc003005e471c00b8ec1023a47241fa80471eee46fc00e801b0832044c99291d1011e423487d9155039613447b7816c803b000c01791c7002e3b0400e811d23923ddc00680190cb21a3401b88f70a7e4b9444988b3242e472ca2b811908f2471480a908d0256235424c81231fc100de8df91cf0cb212cc8aa402f802e000c01b8005000600bc00e81130232069201bc11d1d9500be00180171d950076001945713d1005e0028003015100168f18003802e04740018ee50162001400e805d009601c40d8800d00322bfc001807b1bd609f4010401d803a000e00b8037000a0174017804b00e206c4001800d0032006c02e8aff023a01ec6668020806f00bc00b811d051a00bc00b811d1dfd002e26a8125001500be0588017000a00bc001841500360174025800d003201c42b78749036248741cd81e707be2284181403180360a02002c017023a00147728005016248fa002c017023a001408a8ed5000200c408d8e788063071c75b4005802e04740fe800d003215bc01780030e9202c4232921d082a00141d483032bc216346bf402f81620e02002c11b00f20684000803f07fe045404687f9101a1ff441b943b000a0c0c1ef83452a41001601f904b05220e141be8004803b005c08e945c802f00bc924802f003a00c4089805d001a01ec32c8017264a509457f925715aa037c01b94390d1900de6c28d3d0316373a00bc017003a00c4089802f006e006c0238119083201a404781cb2876567490383f52156014c8bf4069a306482c8569121030a40da01bc01d0062044c02e8047010a003403880190d1a15d4052941729e206f4a1e87090232294c9ae8155006e038c06984c4805f007401881132876011c00b800d0cb2000c8b4801b0832046404781cb00d200bc8d18143243d01a61f981132876515c9828885075201a409692230a8a133c0868265026501a6a2b888500d211f41a180891a9a352c86a90772112) (q (ReplayFast.packedGroup 6 0x440188119006a07d448881b7008e08d4162806f0a220fdc010811302ca157403883a9154e009c02c80611eea375c0be93150296499c13886e316ba048c6998659041202ac2d7802b26ba0074033854b04b100761fb8425003a152c0534035823224546ac81f5122206dc0238235058a01bc1fb80210aba01c4553802700b201847ba8dd702fa163498a814b04e21b8c5ae8123041202ac2d78d33098a00ac9ae8499006a3f347b482e917e900d6212809d1006201440c889707060e5c021903c8063004404c80290062245401080092c76011c11a82c502ca15741d48113000200d4020808f07a60f5c553805322861d4c059922880a7157411a82c500de0da4302802b1ee604d48a4894d00c202ac1384041846a46ec1b7806f039648547c990a122de016c03f80f2806b4c244438893046a1cdc20380350176196433382af236246340c991b2806324540294011813200a4020806f122a028400881f5036e011c11a82c507ee0084089811902ca1574038807d00ca0ea402c80611bae052c1388123041202ac04080311f1248a42a5801c8063008403980311e7501ce1fb8021003a02742a58803215e01dc8c2401180de00847cf8def03ea06dc0238235058a245491781130aba01c490190a71bae45ec0a5827100ee048c104801080a708d40294041813200a404d811900fa044c0378915014208d41628165075200840208073240d01f62ae8235058a059401086590cba199c92c925b00fa1dac1b4885080e70fdc010845300e622b483788cd06210106089806f122a02840108041204a3f8c01790048083044c03789150142008402080011f12480484e837100b61fa48b240418a9615740898235058a05941d4891500de008402084750146579414f82a70dbe13141b284990296048c69987d724723ea4857812b28ca2352051c0210aba019411a82c5008e496c1b48605027604d48a48ab3129a5552020c73700420fdc00090ab00820a4426880b901250286010841f084a3e6a04dc0210052492204cc91501320214014802100de026c05093fb28c6028c93880a902223adc0178e888153157411a82c5004201946eb8ffd0295028e2ae8235058a0084102953d001200ac3a98bb718fe152c21940a1883e031204dc0291e1102660378715010a08d41628029004205942ae83a927f63c2475b8ccd006e00bc9388e891bae04c40a5408580423b92041c1310c0900a648a8028806f00dc0004029805209042ab84dd08822a3c0108449000608d41628083009628a408e943b00fa04549fd80971e361ccc04c83f71cca3adc0428e888133077475b408585f2175404285fc805300842248003023a50ec7328f19023639e408a8e890cba332c6638449004253f477983f727f63adc10b81dd017e00a2041c0210892000c11a84f100a70084029865d08a2113c041809924920004172921e8133155c08e84dd0042112400194890012025c03e8c648107008416e811d1e31014e0298083000200842248003249202a490f8d5929021ccc39684a7255d020e08e8001004211241fb94891dca53f4984888f0a7e17ec75b407d86d20a12029c2c500a600040109249255a487c6ac803480a70084224800302ca00041d4811d00423b9401bcf19027e15f2010c449000a01bc01b84490042006c0298fd4806f0ebc037803700a63ec201bc09b006e01bc010841f015a33dc7b68f930baa062c7a29581015a3e4c39b83f900fa0004041803d0fea026442f8667081e3f3a04dc06f06f6014c15940818cfa527a029c0ad006f01348de80211c0a11240ac806f003600dc04d94932642044ca3081cb0772452c0b2805905ea0204029926e81373bcc01bc0211c0a11240ac806f0036013404d949308264c84089946103960ee48a5807913760594426823901ee017c135825d0b1a4cd499b81270d522534182864f05fa0d340518037244a02d40508735019e042463687a5189500de2248037019a1cdc06480cf889e0e4a066d22916ae2ee491140c98e6e04246368c4b166a2f7c6338b4b0cce036c15840a186e246dc8a88fdd20d2028487040b586e2006c31480b51f92415c89f80a12199029e91491b3005e437201bc3710612000402d803681375604010844900363c5c010844902b2006c10283b92296017c04d81651c0a0b6420f837100de025c7848ed51cca3adc78784cf00fe03c2051c0eb2765026e0b2807900de19f42ba860504be32e47c38140812f199c78d4085810a23da04ac44900090216972931309ea57c203bc2f903ba1754421821b012e0712010ce05004101d602d8069822a029a014c2530b7a085c05c85d306e2108c0ee958f05f2540426b84d9038a23dc422884710864afc93f8897104e240c363812b01fa00a4491402188920084024c06f000900860108fc7015a00842248005009201a4a30800080d3112400295811d3901261d7802124da016c1b88f090226524c01bd21f2346432c2509054804300dc7eb8021075e00dc22480052806501402480ad1d4a3b64669805b06e217a4144841108923aec1dc944b043e0b3c05181651cf6111c25084551d1901262f480ad00ed00de1d78021089200140248075280a108c1fa804d006e41e403e83711f2600047b68083007a176c0c0814f066a1ff43fa87f910ca3d147e788370fce203426680690262) (ReplayFast.packedGroup 6 0x40600181c881ff000c51940fd8006582a07dc003253903de001929881eb000c6a240f38006389a078c0031c2903be001921c81d7000c78040e9800638a2073c0031d610396001904a81c7000c94b40e1800644d206fc00323350376001929281b7000c94f40d380064132068c00323cd033e0018efa819b000c94540c980064a22062c003251d030e0019286817f000c77e40bb8006490205bc003247502d6001923c8167000c91f40b1800640ba056c003201102a60019048814f000c82740a380064062050c0032485027600192948137000c94640998006430204bc0031b19025600190a4811f000c7f340878006421a042c0032185020e00190c48103000c839407d800642fa03dc003218d01de001929080eb000c94d407380064652034c00322f1019e001919680cb000c8cc405d8006467a02dc0032339014e00192688093000c93240418006446a01bc003226100d600191388063000c8764029800644ba012c0031ff1008e0018e9a8043000c89b401d800635aa00ac0031dfd00467de800380061124008801b002a01247eb4015802a02c42248049003a005400180211f022a741d496090002000c00a808b00420fbc7d889151f9e008c18484cf0a8a018cae88f3320d605ea011d6090002000c00a8f93022a3db41548f44803b000c010819b1f45005622480290892004400a9509000900561dd8e65000702b4224800500060044992804b036e07dc03880c31ee9002e341949e800702b400584490022006c01080032a123c6432c80150022008422480032a1200942ba836919f6008c784808507e60dbc78780011d6e133c0b68ed4802b0044010844900065424212801b002a3c64010844900060044a848f09010a0fcc3308eb71e361814098807a802b112401080030022542448a8034801700c4212807f0022008422480032a120074031800b07663e540528079002a0dbc01b804100a63c2478d8eb70eba176c10b816e80a71124008801b1e310106010844900060044a8485e9051218147c38120806f0084224800300225424787401580421124001801d076601e40d9800b00225424048801b1d2e3b847748ee30a8a3ab410b80151dd60a2c768401580421124001801100361a0c2ba80ab17c9002e00880210892000ca84801b1e3200740318011004211240019509002a0ecc052811500163c3c0118f1b1d6e0a2c76a40238042112400180110bd20a2400d803680173a7c7488e95001639f200ec44900420044001950900363c6422480210022000ca848023010a202c779836f0892008400880032a12109403f805b1e1e3c246ca8545099e485c00e88ab1cf2224c45383990c62044415a4035803600d478c40378d0636ac1b48605081235ca01ac449002a004401080032a120dbc08d80751de500c648a80110042112400195091de6004401084490006542400d8f1900620444011801507e600440108449000654242128f0900f63ada018c023002a0fcc00885e905120084224800302ca0ea4a848425003600c47868e7b1db20074190854b1d1a020c79040318022008422480032a1239e41f980110bd20a240108449000605941d495091e123b5406e83211e36020c74440238022008422480032a123bcc00880210892000ca84801b1e32016c008811b002a0dbc01084490006542403440158022008422480032a123b92008c015089243c40118011015a3f52015c55d2a05008e0118011244a00ac01880112be500c600a801128ae55dc1f9832102264362015c011023a4aaa011c0111e2d00761f98982802b004401092568023004400a8021089206ac0014015889201240108fa3015a0046008801d002a02541fb811d004610840158113023258241d4802d243e021c814402d86de00b482a8feb06f2403a016c36f02920c248d190cb0baa0494909402b884204741fb963b0056487c267802d023240a2016c36f08d2221ca43916e805704640008047237a00ac00c9041075608ba015c11d005500660f7847d003100ae6ac82e4804704741fb92232546008c08981192c12434482d83a90641008e911811d25461cdc1fb963b000246a40c19604802b11240148449058a001400a81b70096112400e90f1002200849388023004e00ac32c865d012e3c6466685750c0a0da49638221005a127c08a810b0fb6106c127402b802a58241d4804b237a112400e90f106de008401580311cca517c03f8d950baa3ada018c02b002a49c4224801d21e2004405b836f07ee15a408d8eb7199a39e42ea8dd70296045409192131d11005600a80311e12000400e844f045e3b52018c011003a1124a9e80151e1e00c44058f091f2a133c2a2815b1cf100c6008801d089243c4a9e80151e1e02dc1fb80312612223c445853f115e17ec90b8eb280633a7472a84cf00fe2f2c2ea8e90802b0074a9e844921e200440188015012e159c00080210012046c3028ed51cf204544e48291053e114460e403188920014015801d2a7a0084004856900620ea42268079027e2e9a018c02127f6046c1fb80310e6617b405d88ad1cda2064a5140318236000405d872d006e017478d8e790c0a0da41488147184500ae0088f0e805308d4002401d8022021408e80210892000ca2b806f05ea481c919924906e2007408990aa803b00841bc917e8023112400280290132))) (q (ReplayFast.packedGroup 6 0x8d40018013280603bc089800b0145004e00480070006034c00d80dd0226037c07785f9010900260038005023200240099461264a02ea009c0e128060102004c3fb06de001c077800300124c9408980d30036021406e80b907c2037a004c3fb06de03bc0018025003600dc089808101720f84018400781de002c00380130006174c218807f0032046439b8401015200942678020800f004c00384010006000400b9493008203bc004800b02da133c05a401781de044c0098007080217a4001843100da002c080801701b205b44158087013e02b2009c00528c2044c077801300160252009c0030862174c08c80ef0e6e001c200807f002613440178865015a232c97f401381de044c08c8003086201fc047801d001601f2003c00308620014003836f01de002c0898094800f044ca30949301de02c403680070046023a003c0ef0e6e0f2c0098007080217a427882910126290c23a80508033006401b801d899e0fec1b785d3003900861b7948b00410076a3383308007000c07b401b8016003600780010029002e05e8119003a044c007800b2a120212005c00f001a002c162801b003a1574089808f01de03d42e98737003202040fa8911009e0f4c1eb819f004e0d941b0836905a601ec057865b0085009e2ae800f0006044c00e800d00160b1400d808f01de0064040891107a60f5c0cf804f03ea174c07a8091010e07740a5813b036a09c413c80ab0cb202bc2c692ec803b003c077801d09a2006c218800d001e0fec1b78119003e034c011c02f015900860f785fe803f4c94012816d01590076006800b058a003c01a80ee8037003400582c5001e000c0688119014e03040898047010500360168d3500e200b2005c2350179002608c8eac8003000c00780f7001e019400081d7007a022c00f800f001600cc64e942880030024000400b80aa0072004c00f001a0394007800902220262004c00f0862007c00482170116012c01980ef2936022401f80b6801303e405e81b7003e003c11a82c5001a02b404b80730806012c938810900d203bc013805f00c2375c0fb800b007e4efc169827100ba00ac104801b0011007e08d801d801e0034072401b8636151c085400d801e003400d8023003a0284208804b043e38141dc804d071600842c6809b01de11d4201801e803b001411a82c5001a006c063808b012200a41d7804b00e23814223801d065e0482014c02301650076078801d00d6025a006c00d001e008c0598e05019201c403b83af0076133c024400d801e003401180bb0096381407080cd00d6037a006c00f001a000c07d400d801e008c01d8003080a001407480a1176a0ebc702809d00a600e404d84cf06e2003402d4023817a008c0458029131500d606083428053008c00780ef046a0b141ff803b00ae0ecc0318915267a01e405281a11f0e181407f808d0ffa1fe441b880d005204340644029805200dc980803480af008c00780ef19fe003c11a82c50752180403c960902ca3e1c168860500ea032402b80768047008c1d48cfe8047003c0778235058a0ffcb048165022a008c0f6807725960262011c037010203fc965401781ba019c017807c8013019ca4d807c80070024aa8800900e2002402a801b002e037400180850012034c02c80eb285a209c702804b0ff6033407080231a2d0166001801b002e0214004811d063e452c06680e100b2048a024c049017e019200bc009002e01c6002815917690156249805507722474510913d01da035a025d5810009005e00483af0072012c07780710007001400480030882157409884e9018615041ad400380120ee400480c50036582400180dd01c2045406680f3046a0a1c48e8f870c0a03bc02b80da80070024001857506d219f467d8235050e032a001c009075e03140889609000600e4067801700920dc406a84cf00ed0356202800c819f0454064401781fa019c056801700b9032e48e8f87029503160898014818713a448d40bf880a0dc4215800c80a3104c02893370721012e70280098096002405ec00f00090026004800f020d00e6048842b00710026007800902320052038c11f019101b6040802f00610026004804ba9ea006a023c34301dd0026004802d801e02ca004c00f000a00b4048814d001206acabc402d801e00b400240438b1a040a016c047005a03bc08780c8805b011c0048015005a034c066957901de0d0c0898084805b0394004802d009207d448883d307b2010c1eb83f1036e03bcb0483a90b1e0e0c4438893025612642bf804b017a196413982792a460b6a025c073018a1754082402d801201240fa891100860fc40db804b0856044cb048071075203bc7ba858d005a030c03387370baa0774ad34047823a0052004c00f01660024071402383ae037a004c0050356003c06580b30012038c07283fd2c760dbc02180470766245403c94570342008c05f80e7019e17540b38bb11061011e1d9806d08be0554b1d81a301aa018c00a8047022e0eda091d321039603bc09c80de812b02d40348095085e00ba082c1dd0e66569a058d42f054e1b9457d40a38146041405a40a38146500c058411f80ca00bc04c410f81ca000400c80e28113100c044410d80861272085d47114c901ae0eb806b2851042606f81ab00d1041e05981ab01c5041602080950bf201a2001c0030599) (q (ReplayFast.packedGroup 2 0x1bc008800f001a0474064800f00020054001800900260dbc1fd80ef0226001c0b6800b0201001e003800b00cd001e0038013022603bc08c8009008a0fec1b78003099e007c0b6847d0522005c0434007800e006c06e84cf002600241fd836f000603bc0b680de802f04942218372802704640048157000a) (ReplayFast.packedGroup 0 0xf000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38950 : (runProg 6 (evenMask 217) (s38950,get4 s38950 0) p38950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5934 := (m.poolC false [46] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h52 h68 h78 h80 h85 h94 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u76 := (R u108 (R u80 (R u68 Z609 68) 80) 108)
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3382,(R Z7215 u85 85),(R u1 Z3 1)⟩,⟨(R Z1144 u85 85),Z4386,(R Z7688 u94 94),(R Z1144 u85 85)⟩,⟨(R u37 Z1913 37),Z5593,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2779,Z6572,Z2779,Z2779⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3617,(R (R Z7321 u85 85) u94 94),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4536,(R (R Z7793 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2140 u44 44),Z5843,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2899,Z6920,Z2899,Z2899⟩⟩,⟨⟨(R Z642 u14 14),Z3817,Z7506,(R Z642 u14 14)⟩,⟨(R (R Z1495 u85 85) u94 94),Z4692,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u78 Z2359 78),Z6169,(R u78 Z2359 78),(R u78 Z2359 78)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7013,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z932,Z4200,(R Z7594 u85 85),Z932⟩,⟨Z1734,Z5442,Z1734,Z1734⟩,⟨(R u121 Z2519 121),(R (R Z6406 u85 85) u94 94),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3264,(R (R Z7114 u52 52) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3441,Z7235,(R u65 Z23 65)⟩,⟨Z1183,Z4422,(R Z7721 u94 94),Z1183⟩,⟨(R u37 Z1960 37),Z5636,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2802,(R (R Z6615 u52 52) u116 116),Z2802,Z2802⟩⟩,⟨⟨(R Z347 u72 72),Z3663,(R (R (R Z7349 u52 52) u94 94) u116 116),(R Z347 u72 72)⟩,⟨(R Z1355 u94 94),Z4584,Z7817,(R Z1355 u94 94)⟩,⟨(R Z2195 u44 44),Z5922,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2932 121),(R (R Z6955 u52 52) u116 116),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z3859,Z7529,(R (R u78 Z722 78) u94 94)⟩,⟨(R Z1525 u14 14),Z4728,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2406,(R (R Z6217 u52 52) u116 116),Z2406,Z2406⟩,⟨(R u121 Z3138 121),Z7036,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z989,Z4244,(R Z7618 u85 85),Z989⟩,⟨Z1813,Z5469,Z1813,Z1813⟩,⟨Z2573,Z6454,Z2573,Z2573⟩,⟨Z3280,Z7132,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R (R Z7261 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z1208,Z4462,Z7745,Z1208⟩,⟨(R u101 Z1998 101),Z5700,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2837,(R (R Z6692 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z443 65),Z3716,(R (R Z7373 u52 52) u116 116),(R u65 Z443 65)⟩,⟨(R u91 Z1383 91),Z4628,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2266 108),Z6070,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2948 57),Z6972,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z776,Z3883,Z7555,Z776⟩,⟨(R u91 Z1586 91),(R Z5050 u76 76),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2434,Z6261,Z2434,Z2434⟩,⟨Z3187,Z7062,Z3187,Z3187⟩⟩,⟨⟨Z1063,Z4300,(R Z7640 u94 94),Z1063⟩,⟨(R u37 Z1876 37),Z5506,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2632,(R (R Z6480 u52 52) u116 116),Z2632,Z2632⟩,⟨Z3301,Z7150,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3572,(R (R Z7287 u52 52) u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1231,Z4502,Z7770,Z1231⟩,⟨(R Z2063 u72 72),Z5751,(R Z2063 u72 72),(R Z2063 u72 72)⟩,⟨Z2867,Z6895,Z2867,Z2867⟩⟩,⟨⟨(R u91 Z550 91),Z3758,Z7396,(R u91 Z550 91)⟩,⟨(R u27 Z1401 27),Z4662,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2310 101),(R Z6118 u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2980 121),Z6995,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z901,(R Z4088 u76 76),(R Z7575 u85 85),Z901⟩,⟨(R u80 Z1640 80),Z5366,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2470 80),Z6354,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3233,(R (R Z7096 u85 85) u94 94),Z3233,Z3233⟩⟩,⟨⟨Z1106,Z4348,Z7662,Z1106⟩,⟨(R u101 Z1896 101),Z5555,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),(R Z6522 u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3321,(R Z7175 u85 85),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3394,(R Z7219 u85 85),(R u1 Z8 1)⟩,⟨Z1148,Z4396,(R Z7694 u94 94),Z1148⟩,⟨(R u101 Z1933 101),Z5599,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2786,(R (R Z6586 u52 52) u116 116),Z2786,Z2786⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3633,(R Z7327 u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4544,(R (R Z7804 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2147 108),Z5850,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z2906 u116 116),(R (R Z6928 u52 52) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u78 Z647 78),Z3824,Z7510,(R u78 Z647 78)⟩,⟨Z1502,Z4708,Z1502,Z1502⟩,⟨(R u78 Z2368 78),Z6178,(R u78 Z2368 78),(R u78 Z2368 78)⟩,⟨(R u108 Z3097 108),(R (R Z7023 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z936,Z4208,(R Z7599 u85 85),Z936⟩,⟨Z1759,Z5452,Z1759,Z1759⟩,⟨(R u121 Z2532 121),(R Z6417 u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3268,(R Z7118 u94 94),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3447,(R (R (R Z7244 u52 52) u94 94) u116 116),(R u65 Z27 65)⟩,⟨(R Z1195 u85 85),Z4434,(R (R (R Z7729 u52 52) u94 94) u116 116),(R Z1195 u85 85)⟩,⟨(R u37 Z1970 37),Z5648,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,Z6622,Z2806,Z2806⟩⟩,⟨⟨Z352,Z3670,Z7357,Z352⟩,⟨(R u27 Z1364 27),Z4596,Z7836,(R u27 Z1364 27)⟩,⟨(R u108 Z2203 108),Z6030,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2936 121),(R Z6959 u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z749 u16 16),Z3863,Z7534,(R Z749 u16 16)⟩,⟨(R u27 Z1558 27),(R Z4962 u76 76),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2416,Z6224,Z2416,Z2416⟩,⟨(R u121 Z3149 121),(R Z7042 u94 94),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z4252,(R (R (R Z7623 u52 52) u85 85) u116 116),(R (R Z1013 u4 4) u52 52)⟩,⟨Z1818,Z5490,Z1818,Z1818⟩,⟨Z2585,Z6460,Z2585,Z2585⟩,⟨Z3284,Z7136,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3524,Z7267,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1212,Z4472,(R (R Z7755 u52 52) u116 116),Z1212⟩,⟨Z2011,Z5713,Z2011,Z2011⟩,⟨Z2850,(R (R Z6697 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z475,Z3739,Z7383,Z475⟩,⟨(R u91 Z1388 91),Z4640,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 (R Z2274 u76 76) 108),(R (R Z6086 u52 52) u116 116),(R u108 (R Z2274 u76 76) 108),(R u108 (R Z2274 u76 76) 108)⟩,⟨(R u57 Z2952 57),Z6977,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z3887,(R (R Z7561 u52 52) u116 116),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u91 Z1596 91),Z5264,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2443,Z6270,Z2443,Z2443⟩,⟨Z3198,Z7067,Z3198,Z3198⟩⟩,⟨⟨Z1068,Z4314,Z7646,Z1068⟩,⟨(R u37 Z1881 37),Z5510,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2642 u116 116),Z6488,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3306,Z7160,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,Z7291,(R u65 Z127 65)⟩,⟨Z1238,Z4510,Z7774,Z1238⟩,⟨Z2086,Z5784,Z2086,Z2086⟩,⟨Z2874,Z6899,Z2874,Z2874⟩⟩,⟨⟨(R u91 Z558 91),Z3776,(R Z7491 u85 85),(R u91 Z558 91)⟩,⟨(R u91 Z1421 91),Z4670,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),(R Z6128 u94 94),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6999,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z908,(R Z4098 u76 76),(R (R Z7580 u85 85) u94 94),Z908⟩,⟨(R u80 Z1652 80),Z5419,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6370,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3241,(R Z7101 u85 85),Z3241,Z3241⟩⟩,⟨⟨Z1110,Z4358,Z7666,Z1110⟩,⟨(R u101 Z1901 101),Z5574,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2753,Z6538,Z2753,Z2753⟩,⟨Z3327,Z7182,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3418,(R Z7224 u85 85),(R u1 Z15 1)⟩,⟨Z1157,Z4406,(R Z7699 u94 94),Z1157⟩,⟨(R u101 Z1937 101),Z5606,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2793,Z6605,Z2793,Z2793⟩⟩,⟨⟨Z300,Z3641,Z7335,Z300⟩,⟨Z1324,Z4552,(R (R Z7808 u52 52) u116 116),Z1324⟩,⟨(R u108 Z2157 108),Z5865,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z2910 u116 116),(R Z6946 u85 85),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z3830,(R (R (R Z7518 u52 52) u94 94) u116 116),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1509,Z4716,Z1509,Z1509⟩,⟨Z2382,Z6186,Z2382,Z2382⟩,⟨(R u57 Z3110 57),Z7028,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u91 Z964 91),Z4222,(R Z7603 u85 85),(R u91 Z964 91)⟩,⟨Z1763,Z5458,Z1763,Z1763⟩,⟨Z2548,(R (R (R Z6433 u52 52) u85 85) u116 116),Z2548,Z2548⟩,⟨Z3272,(R Z7123 u94 94),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7251,(R u65 Z31 65)⟩,⟨Z1199,Z4444,Z7736,Z1199⟩,⟨(R u37 Z1974 37),Z5658,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2817,(R (R Z6660 u52 52) u116 116),Z2817,Z2817⟩⟩,⟨⟨(R u8 Z369 8),Z3692,Z7362,(R u8 Z369 8)⟩,⟨(R u27 Z1372 27),Z4608,Z7840,(R u27 Z1372 27)⟩,⟨(R u108 Z2251 108),(R Z6050 u85 85),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2940 121),(R Z6963 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z754 80),Z3873,Z7541,(R u80 Z754 80)⟩,⟨(R u27 Z1565 27),(R Z5000 u76 76),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2426,(R Z6244 u85 85),Z2426,Z2426⟩,⟨Z3172,Z7047,Z3172,Z3172⟩⟩,⟨⟨(R u68 Z1018 68),Z4272,(R (R (R Z7628 u52 52) u85 85) u116 116),(R u68 Z1018 68)⟩,⟨(R u68 Z1851 68),Z5494,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2589 u116 116),Z6469,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3292,(R (R Z7141 u52 52) u116 116),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3546,Z7271,(R u65 Z68 65)⟩,⟨(R u8 Z1217 8),Z4484,(R (R Z7759 u52 52) u116 116),(R u8 Z1217 8)⟩,⟨(R u8 Z2031 8),Z5735,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2855,Z6884,Z2855,Z2855⟩⟩,⟨⟨(R u78 Z491 78),Z3746,(R (R Z7388 u52 52) u116 116),(R u78 Z491 78)⟩,⟨(R u91 Z1392 91),Z4650,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2285 37),Z6094,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2956 57),(R Z6982 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4060 u76 76),Z7565,(R u65 Z859 65)⟩,⟨Z1606,Z5309,Z1606,Z1606⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6278 u52 52) u116 116),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨(R Z3207 u94 94),Z7085,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z1098,Z4324,Z7650,Z1098⟩,⟨(R u37 Z1888 37),Z5528,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2700,(R Z6498 u94 94),Z2700,Z2700⟩,⟨Z3310,Z7164,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u76 76),Z3601,Z7311,(R (R (R u68 Z188 68) u72 72) u76 76)⟩,⟨(R Z1248 u72 72),Z4518,Z7785,(R Z1248 u72 72)⟩,⟨(R u121 Z2109 121),Z5805,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2883,Z6907,Z2883,Z2883⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3786,(R (R (R Z7497 u52 52) u85 85) u116 116),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1427 91),Z4678,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z6140,Z2329,Z2329⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7004,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z916,(R Z4110 u76 76),(R (R Z7585 u85 85) u94 94),Z916⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5425,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2478 108),Z6384,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3251,(R Z7105 u85 85),Z3251,Z3251⟩⟩,⟨⟨Z1114,Z4366,Z7676,Z1114⟩,⟨Z1905,Z5582,Z1905,Z1905⟩,⟨Z2766,Z6550,Z2766,Z2766⟩,⟨Z3339,Z7203,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,Z7230,(R u65 Z19 65)⟩,⟨Z1173,Z4412,(R Z7703 u94 94),Z1173⟩,⟨(R u101 Z1941 101),Z5623,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2798,Z6610,Z2798,Z2798⟩⟩,⟨⟨(R u8 Z309 8),Z3647,Z7340,(R u8 Z309 8)⟩,⟨Z1331,Z4572,(R (R Z7813 u52 52) u116 116),Z1331⟩,⟨Z2170,Z5872,Z2170,Z2170⟩,⟨(R u57 Z2926 57),Z6950,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z3840,Z7522,(R u80 (R u78 Z708 78) 80)⟩,⟨Z1518,Z4720,Z1518,Z1518⟩,⟨Z2392,Z6198,Z2392,Z2392⟩,⟨(R u57 Z3118 57),(R (R Z7032 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u91 Z977 91),Z4232,(R (R (R Z7608 u52 52) u85 85) u116 116),(R u91 Z977 91)⟩,⟨Z1788,Z5463,Z1788,Z1788⟩,⟨Z2561,(R Z6442 u85 85),Z2561,Z2561⟩,⟨Z3276,(R Z7127 u94 94),Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7256,Z35⟩,⟨Z1203,Z4454,Z7740,Z1203⟩,⟨(R u101 Z1988 101),Z5670,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2827,(R (R Z6674 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z411 1),Z3707,Z7367,(R u1 Z411 1)⟩,⟨(R u91 Z1379 91),Z4616,Z7846,(R u91 Z1379 91)⟩,⟨(R u108 Z2257 108),Z6062,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2944 121),(R Z6968 u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z759 80),Z3879,Z7545,(R u80 Z759 80)⟩,⟨(R u27 Z1572 27),(R Z5038 u76 76),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2430,(R Z6250 u94 94),Z2430,Z2430⟩,⟨Z3179,Z7056,Z3179,Z3179⟩⟩,⟨⟨(R u68 Z1029 68),Z4288,(R Z7633 u94 94),(R u68 Z1029 68)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5498,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R Z2593 u116 116),Z6474,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3296,Z7146,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7281,Z88⟩,⟨(R u8 Z1221 8),Z4492,(R (R Z7764 u52 52) u116 116),(R u8 Z1221 8)⟩,⟨(R Z2059 u72 72),Z5747,(R Z2059 u72 72),(R Z2059 u72 72)⟩,⟨Z2859,(R Z6890 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z512,Z3752,(R (R Z7392 u52 52) u116 116),Z512⟩,⟨(R u27 Z1397 27),Z4657,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2296 37),Z6104,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2976 121),(R Z6990 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z892,(R Z4074 u76 76),(R Z7570 u85 85),Z892⟩,⟨Z1628,Z5333,Z1628,Z1628⟩,⟨(R u108 Z2466 108),Z6285,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3211,Z7090,Z3211,Z3211⟩⟩,⟨⟨Z1102,Z4340,(R (R Z7656 u52 52) u116 116),Z1102⟩,⟨(R u101 Z1892 101),Z5536,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2714 37),(R Z6514 u94 94),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3314,(R (R Z7169 u52 52) u116 116),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u76 76),Z3613,(R (R Z7316 u52 52) u116 116),(R (R (R u68 Z192 68) u72 72) u76 76)⟩,⟨(R Z1253 u72 72),Z4526,Z7789,(R Z1253 u72 72)⟩,⟨Z2124,Z5833,Z2124,Z2124⟩,⟨Z2889,(R (R Z6913 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨Z618,Z3811,(R Z7501 u94 94),Z618⟩,⟨Z1455,Z4684,Z1455,Z1455⟩,⟨(R Z2351 u14 14),(R (R Z6154 u52 52) u116 116),(R Z2351 u14 14),(R Z2351 u14 14)⟩,⟨Z3052,Z7008,Z3052,Z3052⟩⟩,⟨⟨Z927,(R Z4118 u76 76),(R Z7589 u85 85),Z927⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5432,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2490 57),(R Z6401 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3259,Z7109,Z3259,Z3259⟩⟩,⟨⟨Z1137,Z4374,(R (R Z7682 u52 52) u116 116),Z1137⟩,⟨(R u37 Z1909 37),Z5588,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2775,Z6560,Z2775,Z2775⟩,⟨Z3375,Z7207,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3384,(R (R Z7216 u85 85) u94 94),(R u1 Z5 1)⟩,⟨(R (R Z1145 u85 85) u94 94),Z4388,(R Z7691 u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u37 Z1914 37),Z5594,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2780,Z6578,Z2780,Z2780⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3619,(R Z7322 u85 85),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4538,Z7794,(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2141 u44 44),Z5847,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2900,Z6923,Z2900,Z2900⟩⟩,⟨⟨(R Z643 u14 14),Z3820,Z7507,(R Z643 u14 14)⟩,⟨(R Z1496 u94 94),Z4696,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2362 78),Z6170,(R u78 Z2362 78),(R u78 Z2362 78)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7014,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z933,Z4202,(R Z7595 u85 85),Z933⟩,⟨Z1735,Z5443,Z1735,Z1735⟩,⟨(R u121 Z2523 121),(R Z6410 u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3265,Z7115,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3443,Z7236,(R u65 Z24 65)⟩,⟨Z1184,Z4424,(R (R (R Z7723 u52 52) u94 94) u116 116),Z1184⟩,⟨(R u37 Z1961 37),Z5639,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2803,(R (R Z6616 u52 52) u116 116),Z2803,Z2803⟩⟩,⟨⟨(R Z348 u72 72),Z3665,Z7353,(R Z348 u72 72)⟩,⟨(R Z1356 u94 94),Z4588,(R (R Z7833 u52 52) u116 116),(R Z1356 u94 94)⟩,⟨(R u108 Z2197 108),Z5934,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2933 121),Z6956,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z724,Z3860,Z7530,Z724⟩,⟨(R Z1526 u14 14),Z4730,(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2407,(R (R Z6218 u52 52) u116 116),Z2407,Z2407⟩,⟨(R u121 Z3142 121),Z7039,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z1010 u4 4),Z4246,(R (R (R Z7619 u52 52) u85 85) u116 116),(R Z1010 u4 4)⟩,⟨Z1814,Z5472,Z1814,Z1814⟩,⟨Z2574,Z6456,Z2574,Z2574⟩,⟨Z3281,(R (R Z7133 u52 52) u116 116),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,Z7262,(R u1 Z44 1)⟩,⟨(R u8 Z1209 8),Z4463,Z7746,(R u8 Z1209 8)⟩,⟨(R u101 Z1999 101),Z5702,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2839,(R (R Z6693 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z450 65),Z3719,Z7374,(R u65 Z450 65)⟩,⟨(R u91 Z1384 91),Z4632,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 (R Z2271 u76 76) 108),Z6072,(R u108 (R Z2271 u76 76) 108),(R u108 (R Z2271 u76 76) 108)⟩,⟨(R u57 Z2949 57),Z6973,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z3884,(R (R Z7557 u52 52) u116 116),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u91 Z1590 91),(R Z5052 u76 76),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2435,Z6262,Z2435,Z2435⟩,⟨Z3192,Z7063,Z3192,Z3192⟩⟩,⟨⟨Z1065,Z4304,(R Z7641 u94 94),Z1065⟩,⟨(R u37 Z1878 37),Z5507,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2636,Z6481,Z2636,Z2636⟩,⟨Z3303,Z7151,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3574,(R (R Z7288 u52 52) u116 116),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1232,Z4504,Z7771,Z1232⟩,⟨Z2064,Z5752,Z2064,Z2064⟩,⟨Z2868,Z6896,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z554 91),Z3762,Z7397,(R u91 Z554 91)⟩,⟨(R u27 Z1402 27),Z4664,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2311 101),Z6122,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2981 121),Z6996,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z904,(R Z4092 u76 76),(R Z7576 u85 85),Z904⟩,⟨(R u80 Z1642 80),Z5369,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2471 80),(R Z6358 u94 94),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3234,(R Z7097 u85 85),Z3234,Z3234⟩⟩,⟨⟨Z1107,Z4352,(R (R Z7663 u52 52) u116 116),Z1107⟩,⟨(R u101 Z1897 101),Z5557,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2734 101),(R Z6526 u94 94),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3323,Z7178,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3412,(R Z7221 u85 85),(R u1 Z9 1)⟩,⟨Z1151,Z4398,(R Z7695 u94 94),Z1151⟩,⟨(R u101 Z1934 101),Z5601,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2788,(R (R Z6588 u52 52) u116 116),Z2788,Z2788⟩⟩,⟨⟨Z247,Z3635,(R (R (R Z7328 u52 52) u85 85) u116 116),Z247⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4546,Z7805,(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2154 108),Z5851,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2907 u116 116),Z6929,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u78 Z648 78),Z3825,(R Z7512 u94 94),(R u78 Z648 78)⟩,⟨Z1504,Z4710,Z1504,Z1504⟩,⟨(R u78 Z2371 78),(R Z6182 u85 85),(R u78 Z2371 78),(R u78 Z2371 78)⟩,⟨(R Z3100 u116 116),Z7024,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u27 Z941 27),Z4210,(R Z7600 u85 85),(R u27 Z941 27)⟩,⟨Z1760,Z5453,Z1760,Z1760⟩,⟨Z2537,(R Z6418 u85 85),Z2537,Z2537⟩,⟨Z3269,(R Z7119 u94 94),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3449,(R Z7246 u94 94),(R u65 Z28 65)⟩,⟨(R Z1196 u85 85),Z4436,(R Z7732 u94 94),(R Z1196 u85 85)⟩,⟨(R u37 Z1971 37),Z5649,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2811,Z6653,Z2811,Z2811⟩⟩,⟨⟨(R u8 Z356 8),Z3689,(R (R Z7358 u52 52) u116 116),(R u8 Z356 8)⟩,⟨(R u27 Z1365 27),Z4598,(R (R Z7837 u52 52) u116 116),(R u27 Z1365 27)⟩,⟨(R u108 Z2205 108),Z6032,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2937 121),(R (R Z6960 u85 85) u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 Z751 80),Z3864,(R (R Z7535 u52 52) u116 116),(R u80 Z751 80)⟩,⟨(R u27 Z1559 27),(R Z4979 u76 76),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2418,Z6238,Z2418,Z2418⟩,⟨Z3155,Z7043,Z3155,Z3155⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z4256,(R Z7624 u85 85),(R (R Z1014 u4 4) u52 52)⟩,⟨Z1819,Z5491,Z1819,Z1819⟩,⟨Z2586,Z6461,Z2586,Z2586⟩,⟨Z3286,Z7137,Z3286,Z3286⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3525,(R (R Z7268 u52 52) u116 116),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u8 Z1213 8),Z4476,Z7756,(R u8 Z1213 8)⟩,⟨(R u8 Z2020 8),Z5715,(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨Z2852,(R (R Z6698 u52 52) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R Z481 u14 14),Z3742,(R (R Z7384 u52 52) u116 116),(R Z481 u14 14)⟩,⟨(R u91 Z1389 91),Z4642,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 (R Z2275 u76 76) 108),(R (R Z6087 u52 52) u116 116),(R u108 (R Z2275 u76 76) 108),(R u108 (R Z2275 u76 76) 108)⟩,⟨(R u57 Z2953 57),(R (R Z6978 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3888,(R (R Z7562 u52 52) u116 116),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u91 Z1597 91),Z5275,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2449,Z6273,Z2449,Z2449⟩,⟨Z3201,(R Z7082 u85 85),Z3201,Z3201⟩⟩,⟨⟨Z1095,Z4316,Z7647,Z1095⟩,⟨(R u37 Z1882 37),Z5518,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2644 u116 116),(R Z6493 u94 94),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3307,Z7161,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R Z7307 u85 85),(R u65 Z129 65)⟩,⟨Z1240,Z4512,Z7782,Z1240⟩,⟨(R u121 Z2093 121),Z5785,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2875,Z6900,Z2875,Z2875⟩⟩,⟨⟨(R Z560 u76 76),Z3780,(R Z7492 u85 85),(R Z560 u76 76)⟩,⟨(R u91 Z1422 91),Z4672,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),Z6130,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7000,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z909,(R Z4100 u76 76),(R (R Z7582 u85 85) u94 94),Z909⟩,⟨(R Z1654 u94 94),Z5420,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2475,Z6372,Z2475,Z2475⟩,⟨Z3245,(R Z7102 u85 85),Z3245,Z3245⟩⟩,⟨⟨Z1111,Z4360,Z7673,Z1111⟩,⟨(R u101 Z1902 101),Z5576,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2755,Z6540,Z2755,Z2755⟩,⟨Z3331,(R (R Z7184 u52 52) u116 116),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3420,(R Z7225 u85 85),(R u1 Z16 1)⟩,⟨Z1158,Z4407,(R Z7700 u94 94),Z1158⟩,⟨(R u101 Z1938 101),Z5607,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2794,Z6606,Z2794,Z2794⟩⟩,⟨⟨(R u8 Z305 8),Z3642,Z7337,(R u8 Z305 8)⟩,⟨Z1326,Z4556,Z7809,Z1326⟩,⟨(R u108 Z2158 108),Z5869,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z2911 u116 116),Z6947,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z3833,(R Z7519 u94 94),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1511,Z4717,Z1511,Z1511⟩,⟨Z2385,(R Z6190 u94 94),Z2385,Z2385⟩,⟨(R u57 Z3111 57),Z7029,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u91 Z967 91),Z4224,(R Z7604 u85 85),(R u91 Z967 91)⟩,⟨Z1765,Z5460,Z1765,Z1765⟩,⟨Z2551,(R (R (R Z6434 u52 52) u85 85) u116 116),Z2551,Z2551⟩,⟨Z3273,(R (R (R Z7124 u52 52) u94 94) u116 116),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z7252,(R u65 Z32 65)⟩,⟨(R Z1200 u85 85),Z4446,(R (R Z7737 u52 52) u116 116),(R Z1200 u85 85)⟩,⟨(R u101 Z1985 101),Z5659,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2819,Z6662,Z2819,Z2819⟩⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z3694,Z7364,(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨(R u27 Z1374 27),Z4610,(R (R Z7843 u52 52) u116 116),(R u27 Z1374 27)⟩,⟨(R u108 Z2252 108),Z6054,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2941 121),(R Z6965 u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z755 80),Z3874,(R (R Z7542 u52 52) u116 116),(R u80 Z755 80)⟩,⟨(R u27 Z1566 27),(R Z5007 u76 76),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2427,Z6245,Z2427,Z2427⟩,⟨Z3173,(R (R Z7049 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨(R u68 Z1021 68),Z4276,(R (R (R Z7629 u52 52) u85 85) u116 116),(R u68 Z1021 68)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5495,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R Z2590 u116 116),Z6470,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3293,Z7142,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,Z7278,(R u65 Z69 65)⟩,⟨(R u8 Z1218 8),Z4486,Z7760,(R u8 Z1218 8)⟩,⟨Z2032,Z5736,Z2032,Z2032⟩,⟨Z2856,Z6885,Z2856,Z2856⟩⟩,⟨⟨(R u78 Z492 78),Z3747,Z7389,(R u78 Z492 78)⟩,⟨(R u91 Z1393 91),Z4652,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2290 37),Z6096,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2973 121),(R Z6983 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4064 u76 76),(R (R Z7567 u85 85) u94 94),(R u65 Z866 65)⟩,⟨Z1621,Z5321,Z1621,Z1621⟩,⟨(R u108 Z2462 108),(R (R Z6280 u52 52) u116 116),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨(R Z3208 u94 94),Z7086,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z1099,Z4326,Z7652,Z1099⟩,⟨(R u101 Z1889 101),Z5529,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2703 37),(R Z6509 u94 94),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3311,Z7165,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u76 76),Z3602,Z7312,(R (R (R u68 Z189 68) u72 72) u76 76)⟩,⟨(R Z1250 u72 72),Z4520,Z7786,(R Z1250 u72 72)⟩,⟨Z2112,Z5812,Z2112,Z2112⟩,⟨(R Z2884 u52 52),Z6908,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3787,(R Z7498 u85 85),(R (R Z589 u4 4) u44 44)⟩,⟨(R u91 Z1429 91),Z4679,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2330,Z6146,Z2330,Z2330⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7005 u52 52) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z920,(R Z4112 u76 76),(R (R Z7586 u85 85) u94 94),Z920⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5427,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z6386 u52 52) u116 116),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3252,(R Z7106 u85 85),Z3252,Z3252⟩⟩,⟨⟨Z1115,Z4368,Z7677,Z1115⟩,⟨(R u37 Z1906 37),Z5583,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2768,(R (R Z6554 u52 52) u116 116),Z2768,Z2768⟩,⟨Z3341,(R Z7204 u94 94),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3436,Z7232,(R u65 Z20 65)⟩,⟨Z1180,Z4414,(R Z7707 u94 94),Z1180⟩,⟨Z1957,Z5630,Z1957,Z1957⟩,⟨Z2799,Z6612,Z2799,Z2799⟩⟩,⟨⟨(R u8 Z310 8),Z3649,Z7341,(R u8 Z310 8)⟩,⟨Z1347,Z4576,(R (R Z7814 u52 52) u116 116),Z1347⟩,⟨Z2181,Z5890,Z2181,Z2181⟩,⟨(R u57 Z2929 57),Z6951,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z3841,Z7523,(R u80 (R u78 Z710 78) 80)⟩,⟨(R Z1521 u14 14),Z4722,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2401,Z6201,Z2401,Z2401⟩,⟨(R u121 Z3132 121),(R (R Z7033 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z979 91),Z4236,(R Z7609 u85 85),(R u91 Z979 91)⟩,⟨Z1791,Z5466,Z1791,Z1791⟩,⟨(R Z2562 u52 52),(R Z6444 u85 85),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3277,Z7128,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3508,Z7257,(R u1 Z40 1)⟩,⟨(R u8 Z1204 8),Z4456,Z7742,(R u8 Z1204 8)⟩,⟨(R u101 Z1995 101),Z5685,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2829,(R (R Z6676 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z415 1),Z3708,Z7369,(R u1 Z415 1)⟩,⟨(R u91 Z1380 91),Z4620,Z7847,(R u91 Z1380 91)⟩,⟨(R u108 Z2260 108),Z6064,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2945 121),(R Z6969 u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z760 80),Z3880,Z7552,(R u80 Z760 80)⟩,⟨(R u91 Z1580 91),(R Z5039 u76 76),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2431,Z6254,Z2431,Z2431⟩,⟨Z3180,Z7058,Z3180,Z3180⟩⟩,⟨⟨(R u68 Z1032 68),Z4290,(R Z7634 u94 94),(R u68 Z1032 68)⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5503,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2594,Z6476,Z2594,Z2594⟩,⟨Z3297,Z7147,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3568,(R (R Z7283 u52 52) u116 116),(R u1 Z101 1)⟩,⟨Z1223,Z4496,(R (R Z7765 u52 52) u116 116),Z1223⟩,⟨(R Z2060 u72 72),Z5748,(R Z2060 u72 72),(R Z2060 u72 72)⟩,⟨Z2861,Z6891,Z2861,Z2861⟩⟩,⟨⟨(R u27 Z518 27),Z3754,(R (R Z7393 u52 52) u116 116),(R u27 Z518 27)⟩,⟨(R u27 Z1398 27),Z4658,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2299,Z6106,Z2299,Z2299⟩,⟨(R u121 Z2977 121),(R Z6991 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z894,(R Z4076 u76 76),(R Z7572 u85 85),Z894⟩,⟨(R Z1629 u16 16),Z5336,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u108 Z2467 108),Z6286,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3214,(R (R Z7091 u52 52) u116 116),Z3214,Z3214⟩⟩,⟨⟨Z1103,Z4342,Z7657,Z1103⟩,⟨(R u101 Z1893 101),Z5538,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2716 37),(R (R (R Z6517 u52 52) u94 94) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3315,Z7170,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u76 76),Z3614,Z7317,(R (R (R u68 Z193 68) u72 72) u76 76)⟩,⟨Z1254,Z4528,Z7790,Z1254⟩,⟨Z2134,Z5834,Z2134,Z2134⟩,⟨Z2893,Z6915,Z2893,Z2893⟩⟩,⟨⟨Z637,Z3813,Z7502,Z637⟩,⟨Z1456,Z4686,Z1456,Z1456⟩,⟨(R Z2353 u14 14),(R (R Z6155 u52 52) u116 116),(R Z2353 u14 14),(R Z2353 u14 14)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7010,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z928,(R Z4120 u76 76),(R Z7591 u85 85),Z928⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨(R u57 Z2493 57),(R Z6402 u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3260,Z7110,Z3260,Z3260⟩⟩,⟨⟨Z1140,Z4376,(R (R Z7683 u52 52) u116 116),Z1140⟩,⟨(R u37 Z1910 37),Z5589,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2776,Z6562,Z2776,Z2776⟩,⟨Z3376,Z7209,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3385,(R Z7217 u85 85),(R u1 Z6 1)⟩,⟨(R (R Z1146 u85 85) u94 94),Z4392,(R Z7692 u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u37 Z1915 37),Z5596,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2781,Z6580,Z2781,Z2781⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3620,(R Z7323 u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4540,Z7795,(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2144 108),Z5848,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2901,Z6924,Z2901,Z2901⟩⟩,⟨⟨Z644,Z3822,(R (R Z7508 u52 52) u116 116),Z644⟩,⟨(R (R Z1498 u85 85) u94 94),Z4700,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u78 Z2365 78),Z6171,(R u78 Z2365 78),(R u78 Z2365 78)⟩,⟨(R u108 Z3090 108),Z7015,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z934,Z4204,(R Z7596 u85 85),Z934⟩,⟨Z1736,Z5447,Z1736,Z1736⟩,⟨(R u121 Z2525 121),(R Z6412 u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3266,Z7116,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3445,(R Z7238 u94 94),(R u65 Z25 65)⟩,⟨Z1193,Z4426,(R (R (R Z7727 u52 52) u94 94) u116 116),Z1193⟩,⟨(R u37 Z1962 37),Z5645,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2804,Z6618,Z2804,Z2804⟩⟩,⟨⟨(R Z349 u72 72),Z3666,Z7354,(R Z349 u72 72)⟩,⟨Z1357,Z4592,Z7834,Z1357⟩,⟨(R u108 Z2198 108),Z5946,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2934 121),Z6957,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z739,Z3861,Z7531,Z739⟩,⟨Z1553,Z4732,Z1553,Z1553⟩,⟨Z2411,Z6221,Z2411,Z2411⟩,⟨(R u121 Z3143 121),(R Z7040 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z1011 u52 52),Z4248,(R Z7620 u85 85),(R Z1011 u52 52)⟩,⟨Z1815,Z5480,Z1815,Z1815⟩,⟨Z2577,Z6457,Z2577,Z2577⟩,⟨Z3282,Z7134,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,Z7263,(R u1 Z45 1)⟩,⟨Z1210,Z4464,Z7747,Z1210⟩,⟨(R u101 Z2000 101),Z5703,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2841,(R (R Z6694 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨Z455,Z3722,Z7375,Z455⟩,⟨(R u91 Z1385 91),Z4636,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 (R Z2272 u76 76) 108),Z6084,(R u108 (R Z2272 u76 76) 108),(R u108 (R Z2272 u76 76) 108)⟩,⟨(R u57 Z2950 57),Z6974,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z3885,Z7558,(R u80 (R u78 Z807 78) 80)⟩,⟨(R u91 Z1591 91),(R Z5053 u76 76),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2437,Z6264,Z2437,Z2437⟩,⟨Z3195,(R (R Z7064 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z1066,Z4308,Z7643,Z1066⟩,⟨(R u37 Z1879 37),Z5508,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2639,Z6482,Z2639,Z2639⟩,⟨Z3304,Z7158,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R (R Z7289 u52 52) u116 116),(R u65 Z125 65)⟩,⟨Z1234,Z4506,(R (R Z7772 u52 52) u116 116),Z1234⟩,⟨(R u57 Z2067 57),Z5768,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2869,(R (R Z6897 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨(R u91 Z555 91),Z3763,(R Z7489 u85 85),(R u91 Z555 91)⟩,⟨(R u27 Z1403 27),Z4666,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2313 101),Z6124,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2982 121),(R (R Z6997 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z905,(R Z4094 u76 76),(R (R Z7578 u85 85) u94 94),Z905⟩,⟨(R u80 Z1649 80),Z5401,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u108 Z2472 108),Z6362,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3239,(R Z7098 u85 85),Z3239,Z3239⟩⟩,⟨⟨Z1108,Z4354,Z7664,Z1108⟩,⟨(R u101 Z1898 101),Z5568,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),(R Z6528 u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3325,Z7179,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3415,(R Z7222 u85 85),(R u1 Z10 1)⟩,⟨Z1152,Z4400,(R Z7696 u94 94),Z1152⟩,⟨(R u101 Z1935 101),Z5603,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2790,Z6590,Z2790,Z2790⟩⟩,⟨⟨(R Z272 u14 14),Z3637,Z7333,(R Z272 u14 14)⟩,⟨Z1307,Z4548,Z7806,Z1307⟩,⟨(R u108 Z2155 108),Z5852,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2908 u116 116),Z6930,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u78 Z654 78),Z3828,(R Z7513 u94 94),(R u78 Z654 78)⟩,⟨Z1505,Z4712,Z1505,Z1505⟩,⟨(R u78 Z2374 78),(R Z6184 u85 85),(R u78 Z2374 78),(R u78 Z2374 78)⟩,⟨Z3105,Z7025,Z3105,Z3105⟩⟩,⟨⟨(R u27 Z945 27),Z4212,(R (R (R Z7601 u52 52) u85 85) u116 116),(R u27 Z945 27)⟩,⟨Z1761,Z5454,Z1761,Z1761⟩,⟨Z2541,(R Z6420 u85 85),Z2541,Z2541⟩,⟨Z3270,(R Z7120 u94 94),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,Z7248,(R u65 Z29 65)⟩,⟨(R Z1197 u85 85),Z4440,Z7733,(R Z1197 u85 85)⟩,⟨(R u37 Z1972 37),Z5655,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2813,(R (R Z6657 u52 52) u116 116),Z2813,Z2813⟩⟩,⟨⟨(R u8 Z357 8),Z3690,Z7360,(R u8 Z357 8)⟩,⟨(R u27 Z1368 27),Z4600,(R (R Z7838 u52 52) u116 116),(R u27 Z1368 27)⟩,⟨Z2222,Z6036,Z2222,Z2222⟩,⟨(R u121 Z2938 121),(R Z6961 u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z752 80),Z3866,Z7536,(R u80 Z752 80)⟩,⟨(R u27 Z1560 27),(R Z4988 u76 76),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2424,(R Z6241 u85 85),Z2424,Z2424⟩,⟨Z3158,Z7044,Z3158,Z3158⟩⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z4260,(R Z7625 u85 85),(R (R Z1015 u4 4) u52 52)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5492,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨Z2587,Z6462,Z2587,Z2587⟩,⟨Z3288,Z7139,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3539,Z7269,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u8 Z1215 8),Z4478,Z7757,(R u8 Z1215 8)⟩,⟨(R u8 Z2029 8),Z5728,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2853,(R (R Z6699 u52 52) u116 116),Z2853,Z2853⟩⟩,⟨⟨(R Z484 u14 14),Z3743,Z7385,(R Z484 u14 14)⟩,⟨(R u91 Z1390 91),Z4644,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,(R (R Z6088 u52 52) u116 116),Z2276,Z2276⟩,⟨(R u57 Z2954 57),Z6979,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z830,Z3891,(R (R Z7563 u52 52) u116 116),Z830⟩,⟨(R u91 Z1598 91),Z5294,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6275,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3205,Z7083,Z3205,Z3205⟩⟩,⟨⟨Z1096,Z4320,(R (R Z7648 u52 52) u116 116),Z1096⟩,⟨(R u37 Z1883 37),Z5519,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2645 u116 116),(R Z6494 u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3308,Z7162,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,Z7308,(R u65 Z130 65)⟩,⟨Z1242,Z4514,(R (R Z7783 u52 52) u116 116),Z1242⟩,⟨(R u121 Z2100 121),Z5786,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2879,Z6903,Z2879,Z2879⟩⟩,⟨⟨(R (R Z586 u4 4) u16 16),Z3783,(R Z7493 u85 85),(R (R Z586 u4 4) u16 16)⟩,⟨(R u91 Z1424 91),Z4674,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2322 101),Z6136,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7001,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z910,(R Z4104 u76 76),(R (R Z7583 u85 85) u94 94),Z910⟩,⟨Z1659,Z5421,Z1659,Z1659⟩,⟨(R u80 Z2476 80),Z6378,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3246,(R (R (R Z7103 u52 52) u85 85) u116 116),Z3246,Z3246⟩⟩,⟨⟨Z1112,Z4362,(R (R Z7674 u52 52) u116 116),Z1112⟩,⟨(R u101 Z1903 101),Z5578,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2758,Z6546,Z2758,Z2758⟩,⟨Z3333,Z7186,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3432,Z7228,(R u1 Z17 1)⟩,⟨Z1161,Z4408,(R (R (R Z7701 u52 52) u94 94) u116 116),Z1161⟩,⟨(R u101 Z1939 101),Z5613,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2796,Z6608,Z2796,Z2796⟩⟩,⟨⟨(R u8 Z306 8),Z3644,Z7338,(R u8 Z306 8)⟩,⟨Z1329,Z4560,Z7810,Z1329⟩,⟨(R u108 Z2159 108),Z5870,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2917 57),(R Z6948 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u80 (R u78 Z701 78) 80),Z3835,(R Z7520 u94 94),(R u80 (R u78 Z701 78) 80)⟩,⟨Z1513,Z4718,Z1513,Z1513⟩,⟨Z2388,Z6194,Z2388,Z2388⟩,⟨(R u57 Z3112 57),Z7030,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u91 Z970 91),Z4228,(R Z7606 u85 85),(R u91 Z970 91)⟩,⟨Z1773,Z5461,Z1773,Z1773⟩,⟨Z2558,(R (R (R Z6436 u52 52) u85 85) u116 116),Z2558,Z2558⟩,⟨Z3274,(R Z7125 u94 94),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3493,(R (R Z7253 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z1201,Z4448,Z7738,Z1201⟩,⟨(R u101 Z1986 101),Z5661,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2821,Z6664,Z2821,Z2821⟩⟩,⟨⟨Z406,Z3696,Z7365,Z406⟩,⟨(R u27 Z1377 27),Z4612,(R (R Z7844 u52 52) u116 116),(R u27 Z1377 27)⟩,⟨(R u108 Z2254 108),Z6056,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2942 121),(R Z6966 u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z757 80),Z3875,Z7543,(R u80 Z757 80)⟩,⟨(R u27 Z1570 27),(R Z5019 u76 76),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2428,Z6246,Z2428,Z2428⟩,⟨Z3174,Z7051,Z3174,Z3174⟩⟩,⟨⟨Z1026,Z4280,(R Z7630 u85 85),Z1026⟩,⟨(R u108 Z1855 108),Z5496,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2591 u116 116),Z6472,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3294,Z7143,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R (R Z7279 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z1219,Z4488,Z7761,Z1219⟩,⟨Z2054,Z5737,Z2054,Z2054⟩,⟨Z2857,Z6887,Z2857,Z2857⟩⟩,⟨⟨(R u78 Z504 78),Z3749,Z7390,(R u78 Z504 78)⟩,⟨Z1394,Z4654,Z1394,Z1394⟩,⟨(R u37 Z2291 37),Z6100,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2974 121),(R (R (R Z6988 u52 52) u94 94) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4068 u76 76),(R Z7568 u85 85),(R Z878 u85 85)⟩,⟨Z1624,Z5327,Z1624,Z1624⟩,⟨Z2463,Z6282,Z2463,Z2463⟩,⟨(R Z3209 u94 94),Z7087,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z1100,Z4328,Z7654,Z1100⟩,⟨(R u101 Z1890 101),Z5530,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2710 37),(R Z6510 u94 94),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3312,(R (R Z7167 u52 52) u116 116),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3603,Z7314,(R (R u68 Z190 68) u72 72)⟩,⟨(R Z1251 u72 72),Z4522,(R (R Z7787 u52 52) u116 116),(R Z1251 u72 72)⟩,⟨Z2117,Z5813,Z2117,Z2117⟩,⟨Z2887,Z6909,Z2887,Z2887⟩⟩,⟨⟨(R (R (R Z590 u4 4) u16 16) u44 44),Z3789,(R Z7499 u85 85),(R (R (R Z590 u4 4) u16 16) u44 44)⟩,⟨(R Z1446 u76 76),Z4680,(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨Z2341,Z6148,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7006,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z922,(R Z4114 u76 76),(R (R Z7587 u85 85) u94 94),Z922⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5430,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z6388 u52 52) u116 116),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨Z3257,(R Z7107 u94 94),Z3257,Z3257⟩⟩,⟨⟨Z1133,Z4370,(R (R Z7678 u52 52) u116 116),Z1133⟩,⟨(R u37 Z1907 37),Z5584,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2771,(R (R Z6556 u52 52) u116 116),Z2771,Z2771⟩,⟨Z3372,Z7205,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3437,Z7233,(R u65 Z21 65)⟩,⟨Z1181,Z4416,(R (R (R Z7708 u52 52) u94 94) u116 116),Z1181⟩,⟨Z1958,Z5632,Z1958,Z1958⟩,⟨Z2800,(R (R Z6613 u52 52) u116 116),Z2800,Z2800⟩⟩,⟨⟨Z326,Z3656,(R Z7343 u94 94),Z326⟩,⟨Z1349,Z4578,Z7815,Z1349⟩,⟨(R Z2193 u44 44),(R Z5902 u85 85),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2930 121),Z6953,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3854,Z7526,(R u80 (R u78 Z712 78) 80)⟩,⟨Z1522,Z4724,Z1522,Z1522⟩,⟨Z2403,Z6202,Z2403,Z2403⟩,⟨(R u121 Z3136 121),Z7034,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z980 91),Z4240,(R Z7610 u85 85),(R u91 Z980 91)⟩,⟨Z1799,Z5467,Z1799,Z1799⟩,⟨(R Z2563 u52 52),(R Z6449 u94 94),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3278,Z7129,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3510,Z7259,(R u1 Z41 1)⟩,⟨Z1206,Z4458,Z7743,Z1206⟩,⟨(R u101 Z1996 101),Z5689,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2830,(R (R Z6689 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z434 65),Z3713,Z7371,(R u65 Z434 65)⟩,⟨(R u91 Z1381 91),Z4624,(R (R Z7849 u52 52) u116 116),(R u91 Z1381 91)⟩,⟨(R u108 Z2261 108),Z6065,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨Z2946,(R Z6970 u85 85),Z2946,Z2946⟩⟩,⟨⟨Z765,Z3881,(R (R Z7553 u52 52) u116 116),Z765⟩,⟨(R u91 Z1584 91),(R Z5041 u76 76),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2432,Z6256,Z2432,Z2432⟩,⟨Z3181,Z7059,Z3181,Z3181⟩⟩,⟨⟨(R Z1037 u116 116),Z4292,(R Z7635 u94 94),(R Z1037 u116 116)⟩,⟨(R u37 Z1873 37),Z5504,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2606,(R (R Z6477 u52 52) u116 116),Z2606,Z2606⟩,⟨Z3299,(R (R Z7148 u52 52) u116 116),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3569,Z7285,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1228,Z4498,Z7766,Z1228⟩,⟨(R Z2061 u72 72),Z5749,(R Z2061 u72 72),(R Z2061 u72 72)⟩,⟨Z2862,Z6892,Z2862,Z2862⟩⟩,⟨⟨(R u27 Z522 27),Z3756,(R (R Z7394 u52 52) u116 116),(R u27 Z522 27)⟩,⟨(R u27 Z1399 27),Z4659,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2304 101),Z6114,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2978 121),Z6992,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z896,(R Z4078 u76 76),(R Z7573 u85 85),Z896⟩,⟨(R Z1630 u16 16),Z5337,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6288,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3219,Z7093,Z3219,Z3219⟩⟩,⟨⟨Z1104,Z4344,Z7658,Z1104⟩,⟨(R u101 Z1894 101),Z5540,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2720 37),(R (R (R Z6518 u52 52) u94 94) u116 116),(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3316,Z7171,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3615,Z7318,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4530,(R (R Z7791 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2135,Z5839,Z2135,Z2135⟩,⟨Z2894,Z6918,Z2894,Z2894⟩⟩,⟨⟨(R Z639 u14 14),Z3814,Z7503,(R Z639 u14 14)⟩,⟨Z1469,Z4688,Z1469,Z1469⟩,⟨(R Z2354 u14 14),(R (R Z6156 u52 52) u116 116),(R Z2354 u14 14),(R Z2354 u14 14)⟩,⟨(R Z3074 u52 52),Z7011,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z930,Z4194,(R Z7592 u85 85),Z930⟩,⟨Z1726,Z5439,Z1726,Z1726⟩,⟨(R u57 Z2499 57),(R Z6404 u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3262,Z7112,Z3262,Z3262⟩⟩,⟨⟨(R (R Z1142 u85 85) u94 94),Z4378,(R (R Z7684 u52 52) u116 116),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u37 Z1911 37),Z5590,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2777,Z6569,Z2777,Z2777⟩,⟨Z3378,(R (R Z7211 u52 52) u116 116),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3390,(R Z7218 u85 85),(R u1 Z7 1)⟩,⟨(R Z1147 u94 94),Z4394,(R (R (R Z7693 u52 52) u94 94) u116 116),(R Z1147 u94 94)⟩,⟨(R u101 Z1932 101),Z5597,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2784,(R (R Z6585 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3632,(R Z7324 u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4542,Z7803,(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2145 108),Z5849,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2905,Z6927,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z645 78),Z3823,Z7509,(R u78 Z645 78)⟩,⟨Z1501,Z4704,Z1501,Z1501⟩,⟨Z2367,Z6177,Z2367,Z2367⟩,⟨(R u108 Z3094 108),Z7022,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z935,Z4206,(R Z7597 u85 85),Z935⟩,⟨Z1737,Z5450,Z1737,Z1737⟩,⟨(R u121 Z2529 121),(R Z6413 u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3267,Z7117,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3446,(R Z7239 u94 94),(R u65 Z26 65)⟩,⟨Z1194,Z4428,(R (R (R Z7728 u52 52) u94 94) u116 116),Z1194⟩,⟨(R u37 Z1969 37),Z5647,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2805,Z6620,Z2805,Z2805⟩⟩,⟨⟨(R Z350 u72 72),Z3668,Z7356,(R Z350 u72 72)⟩,⟨(R Z1358 u94 94),Z4594,Z7835,(R Z1358 u94 94)⟩,⟨(R u108 Z2201 108),Z6029,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2935 121),Z6958,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z748 u16 16),Z3862,Z7533,(R Z748 u16 16)⟩,⟨(R u27 Z1554 27),(R Z4959 u76 76),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2414,Z6222,Z2414,Z2414⟩,⟨(R u121 Z3144 121),Z7041,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z1012 u4 4) u52 52),Z4250,(R Z7621 u85 85),(R (R Z1012 u4 4) u52 52)⟩,⟨Z1817,Z5488,Z1817,Z1817⟩,⟨Z2584,Z6458,Z2584,Z2584⟩,⟨Z3283,Z7135,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3522,Z7266,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u8 Z1211 8),Z4468,Z7754,(R u8 Z1211 8)⟩,⟨Z2009,Z5704,Z2009,Z2009⟩,⟨Z2847,(R (R Z6696 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨Z459,Z3724,Z7376,Z459⟩,⟨(R u91 Z1387 91),Z4638,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 (R Z2273 u76 76) 108),(R (R Z6085 u52 52) u116 116),(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,⟨(R u57 Z2951 57),Z6976,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z813 80),Z3886,Z7559,(R u80 Z813 80)⟩,⟨(R u91 Z1592 91),Z5218,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2438,Z6269,Z2438,Z2438⟩,⟨Z3196,Z7066,Z3196,Z3196⟩⟩,⟨⟨Z1067,Z4312,Z7644,Z1067⟩,⟨(R u37 Z1880 37),Z5509,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2641 u116 116),Z6486,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3305,(R (R Z7159 u52 52) u116 116),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,Z7290,(R u65 Z126 65)⟩,⟨Z1236,Z4508,Z7773,Z1236⟩,⟨(R u57 Z2070 57),Z5781,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2873,Z6898,Z2873,Z2873⟩⟩,⟨⟨(R u91 Z557 91),Z3764,(R (R Z7490 u85 85) u94 94),(R u91 Z557 91)⟩,⟨(R u27 Z1404 27),Z4668,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2316 101),(R Z6126 u94 94),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z2998,Z6998,Z2998,Z2998⟩⟩,⟨⟨Z906,(R Z4096 u76 76),(R (R Z7579 u85 85) u94 94),Z906⟩,⟨(R u80 Z1651 80),Z5402,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u108 Z2473 108),Z6366,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3240,(R Z7099 u85 85),Z3240,Z3240⟩⟩,⟨⟨Z1109,Z4356,Z7665,Z1109⟩,⟨(R u101 Z1899 101),Z5570,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),Z6534,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3326,Z7180,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3417,(R (R (R Z7223 u52 52) u85 85) u116 116),(R u1 Z11 1)⟩,⟨Z1155,Z4404,(R Z7697 u94 94),Z1155⟩,⟨(R u101 Z1936 101),Z5604,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2792,Z6592,Z2792,Z2792⟩⟩,⟨⟨(R Z296 u72 72),Z3639,Z7334,(R Z296 u72 72)⟩,⟨Z1319,Z4550,Z7807,Z1319⟩,⟨(R u108 Z2156 108),Z5859,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2909,Z6931,Z2909,Z2909⟩⟩,⟨⟨Z670,Z3829,(R Z7517 u94 94),Z670⟩,⟨Z1507,Z4714,Z1507,Z1507⟩,⟨Z2376,Z6185,Z2376,Z2376⟩,⟨(R u57 Z3106 57),(R (R Z7027 u52 52) u116 116),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u27 Z954 27),Z4220,(R Z7602 u85 85),(R u27 Z954 27)⟩,⟨Z1762,Z5457,Z1762,Z1762⟩,⟨Z2547,(R Z6426 u85 85),Z2547,Z2547⟩,⟨Z3271,(R Z7122 u94 94),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,Z7249,(R u65 Z30 65)⟩,⟨(R Z1198 u85 85),Z4442,Z7735,(R Z1198 u85 85)⟩,⟨(R u37 Z1973 37),Z5656,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2815,(R (R Z6658 u52 52) u116 116),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z363 8),Z3691,Z7361,(R u8 Z363 8)⟩,⟨(R u27 Z1371 27),Z4604,(R (R Z7839 u52 52) u116 116),(R u27 Z1371 27)⟩,⟨(R u108 Z2250 108),Z6046,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2939 121),(R Z6962 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z753 80),Z3868,Z7540,(R u80 Z753 80)⟩,⟨(R u27 Z1564 27),(R Z4989 u76 76),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2425,(R Z6242 u85 85),Z2425,Z2425⟩,⟨Z3160,Z7045,Z3160,Z3160⟩⟩,⟨⟨Z1016,Z4264,(R (R (R Z7627 u52 52) u85 85) u116 116),Z1016⟩,⟨(R u68 Z1848 68),Z5493,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2588 u116 116),Z6464,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3291,Z7140,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3545,Z7270,(R u65 Z67 65)⟩,⟨Z1216,Z4480,Z7758,Z1216⟩,⟨(R u8 Z2030 8),Z5734,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2854,Z6706,Z2854,Z2854⟩⟩,⟨⟨(R Z485 u14 14),Z3745,Z7386,(R Z485 u14 14)⟩,⟨(R u91 Z1391 91),Z4648,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2278 37),Z6090,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2955 57),Z6981,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z836 1),(R Z4056 u76 76),Z7564,(R u1 Z836 1)⟩,⟨Z1603,Z5308,Z1603,Z1603⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6277 u52 52) u116 116),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨(R Z3206 u94 94),(R Z7084 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z1097,Z4322,Z7649,Z1097⟩,⟨(R u37 Z1885 37),Z5521,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2646,(R Z6496 u94 94),Z2646,Z2646⟩,⟨Z3309,(R (R Z7163 u52 52) u116 116),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3598,Z7310,(R u68 Z183 68)⟩,⟨Z1245,Z4516,Z7784,Z1245⟩,⟨(R u121 Z2106 121),Z5803,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2880 u52 52),Z6905,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R (R (R Z587 u4 4) u16 16) u44 44),Z3784,(R Z7496 u85 85),(R (R (R Z587 u4 4) u16 16) u44 44)⟩,⟨(R u91 Z1425 91),Z4676,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2325,Z6138,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7003,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z911,(R Z4108 u76 76),(R (R (R (R Z7584 u52 52) u85 85) u94 94) u116 116),Z911⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5422,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u80 Z2477 80),Z6382,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3247,(R Z7104 u85 85),Z3247,Z3247⟩⟩,⟨⟨Z1113,Z4364,Z7675,Z1113⟩,⟨(R u101 Z1904 101),Z5579,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2764,Z6548,Z2764,Z2764⟩,⟨Z3337,(R Z7202 u85 85),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z7229,(R u1 Z18 1)⟩,⟨Z1164,Z4410,(R Z7702 u94 94),Z1164⟩,⟨(R u101 Z1940 101),Z5619,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2797,Z6609,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z308 8),Z3645,(R (R Z7339 u52 52) u116 116),(R u8 Z308 8)⟩,⟨Z1330,Z4568,(R (R Z7812 u52 52) u116 116),Z1330⟩,⟨Z2168,Z5871,Z2168,Z2168⟩,⟨(R u57 Z2918 57),Z6949,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z706 78),Z3837,(R Z7521 u94 94),(R u78 Z706 78)⟩,⟨Z1515,Z4719,Z1515,Z1515⟩,⟨Z2389,Z6197,Z2389,Z2389⟩,⟨(R u57 Z3117 57),(R (R Z7031 u52 52) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u91 Z971 91),Z4230,(R Z7607 u85 85),(R u91 Z971 91)⟩,⟨Z1787,Z5462,Z1787,Z1787⟩,⟨Z2560,(R Z6438 u85 85),Z2560,Z2560⟩,⟨Z3275,(R Z7126 u94 94),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7255,(R u65 Z34 65)⟩,⟨Z1202,Z4452,Z7739,Z1202⟩,⟨(R u101 Z1987 101),Z5662,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2824,(R (R Z6673 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨(R u1 Z408 1),Z3706,(R (R Z7366 u52 52) u116 116),(R u1 Z408 1)⟩,⟨(R u91 Z1378 91),Z4614,(R (R Z7845 u52 52) u116 116),(R u91 Z1378 91)⟩,⟨(R u108 Z2255 108),(R Z6058 u94 94),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2943 121),(R (R (R Z6967 u52 52) u85 85) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z758 80),Z3876,Z7544,(R u80 Z758 80)⟩,⟨(R u27 Z1571 27),(R Z5037 u76 76),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2429,Z6248,Z2429,Z2429⟩,⟨Z3178,Z7052,Z3178,Z3178⟩⟩,⟨⟨(R u68 Z1027 68),Z4284,(R Z7631 u85 85),(R u68 Z1027 68)⟩,⟨(R u68 Z1857 68),Z5497,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2592,Z6473,Z2592,Z2592⟩,⟨Z3295,Z7144,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,Z7280,(R u65 Z71 65)⟩,⟨(R u8 Z1220 8),Z4490,(R (R Z7763 u52 52) u116 116),(R u8 Z1220 8)⟩,⟨Z2058,Z5745,Z2058,Z2058⟩,⟨Z2858,(R Z6888 u85 85),Z2858,Z2858⟩⟩,⟨⟨(R Z509 u76 76),Z3750,Z7391,(R Z509 u76 76)⟩,⟨(R u27 Z1395 27),Z4656,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2294 37),Z6102,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2975 121),(R Z6989 u94 94),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z883,(R Z4072 u76 76),(R Z7569 u85 85),Z883⟩,⟨(R Z1627 u16 16),Z5329,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u80 Z2465 80),Z6284,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨(R Z3210 u94 94),Z7089,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z1101,Z4336,Z7655,Z1101⟩,⟨(R u101 Z1891 101),Z5535,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2712 37),(R Z6512 u94 94),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3313,(R (R Z7168 u52 52) u116 116),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u76 76),Z3604,Z7315,(R (R u68 Z191 68) u76 76)⟩,⟨(R Z1252 u72 72),Z4524,Z7788,(R Z1252 u72 72)⟩,⟨Z2122,Z5819,Z2122,Z2122⟩,⟨Z2888,Z6912,Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z591 u4 4) u16 16) u44 44),Z3810,(R Z7500 u85 85),(R (R (R Z591 u4 4) u16 16) u44 44)⟩,⟨Z1447,Z4682,Z1447,Z1447⟩,⟨Z2350,(R (R Z6153 u52 52) u116 116),Z2350,Z2350⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7007,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z924,(R Z4116 u76 76),(R Z7588 u85 85),Z924⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5431,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u80 Z2481 80),Z6390,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3258,Z7108,Z3258,Z3258⟩⟩,⟨⟨Z1134,Z4372,Z7680,Z1134⟩,⟨(R u37 Z1908 37),Z5587,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2774,Z6558,Z2774,Z2774⟩,⟨Z3373,Z7206,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3439,(R (R Z7234 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z1182,Z4420,(R (R (R Z7719 u52 52) u94 94) u116 116),Z1182⟩,⟨(R u37 Z1959 37),Z5634,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2801,(R (R Z6614 u52 52) u116 116),Z2801,Z2801⟩⟩,⟨⟨Z346,Z3661,(R Z7344 u94 94),Z346⟩,⟨(R Z1354 u94 94),Z4580,Z7816,(R Z1354 u94 94)⟩,⟨(R Z2194 u44 44),(R Z5910 u94 94),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2931 121),Z6954,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z715 78),Z3858,(R (R Z7527 u52 52) u116 116),(R u78 Z715 78)⟩,⟨(R Z1524 u14 14),Z4726,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2404,Z6210,Z2404,Z2404⟩,⟨(R u121 Z3137 121),Z7035,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z985,Z4242,(R Z7611 u85 85),Z985⟩,⟨Z1812,Z5468,Z1812,Z1812⟩,⟨(R Z2565 u52 52),(R Z6450 u94 94),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3279,Z7131,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3512,Z7260,(R u1 Z42 1)⟩,⟨(R u8 Z1207 8),Z4460,(R (R Z7744 u52 52) u116 116),(R u8 Z1207 8)⟩,⟨(R u101 Z1997 101),Z5691,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2831,(R (R Z6690 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z441 65),Z3715,Z7372,(R u65 Z441 65)⟩,⟨(R u91 Z1382 91),Z4626,(R (R Z7851 u52 52) u116 116),(R u91 Z1382 91)⟩,⟨(R u108 Z2263 108),Z6068,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2947 57),(R Z6971 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z766,Z3882,Z7554,Z766⟩,⟨(R u91 Z1585 91),(R Z5048 u76 76),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2433,Z6258,Z2433,Z2433⟩,⟨Z3186,Z7060,Z3186,Z3186⟩⟩,⟨⟨Z1044,Z4296,(R (R (R Z7639 u52 52) u94 94) u116 116),Z1044⟩,⟨(R u37 Z1875 37),Z5505,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R Z2616 u52 52),(R (R Z6478 u52 52) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3300,Z7149,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3570,Z7286,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1229,Z4500,Z7767,Z1229⟩,⟨(R Z2062 u72 72),Z5750,(R Z2062 u72 72),(R Z2062 u72 72)⟩,⟨Z2863,Z6893,Z2863,Z2863⟩⟩,⟨⟨(R u27 Z531 27),Z3757,Z7395,(R u27 Z531 27)⟩,⟨(R u27 Z1400 27),Z4660,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2307 101),Z6116,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2979 121),Z6993,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z898,(R Z4080 u76 76),(R (R (R Z7574 u52 52) u85 85) u116 116),Z898⟩,⟨(R Z1631 u16 16),Z5338,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2469,(R Z6350 u85 85),Z2469,Z2469⟩,⟨Z3232,(R Z7095 u85 85),Z3232,Z3232⟩⟩,⟨⟨Z1105,Z4346,Z7661,Z1105⟩,⟨(R u101 Z1895 101),Z5549,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),(R (R (R Z6520 u52 52) u94 94) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3317,Z7174,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3616,(R Z7320 u85 85),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4532,(R (R Z7792 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2138 u44 44),Z5841,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2895,(R Z6919 u85 85),Z2895,Z2895⟩⟩,⟨⟨(R Z640 u14 14),Z3816,Z7504,(R Z640 u14 14)⟩,⟨(R (R Z1494 u85 85) u94 94),Z4690,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2355 u14 14),Z6158,(R Z2355 u14 14),(R Z2355 u14 14)⟩,⟨(R Z3075 u44 44),(R (R Z7012 u52 52) u116 116),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z931,Z4196,(R (R (R Z7593 u52 52) u85 85) u116 116),Z931⟩,⟨Z1733,Z5441,Z1733,Z1733⟩,⟨(R u121 Z2516 121),(R (R Z6405 u85 85) u94 94),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3263,Z7113,Z3263,Z3263⟩⟩,⟨⟨(R (R Z1143 u85 85) u94 94),Z4380,Z7685,(R (R Z1143 u85 85) u94 94)⟩,⟨(R u37 Z1912 37),Z5591,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2778,Z6570,Z2778,Z2778⟩,⟨Z3380,Z7212,Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38950 ok38950)
