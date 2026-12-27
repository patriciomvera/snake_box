import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s36299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 8781713156148537688168) (lf 57349)) (node (lf 101716705222821) (lf 9150341751067296202780) (lf 101716705222821) (lf 101716705222821)) (node (lf 17248559281) (lf 1062924286836965384) (lf 17248559281) (lf 17248559281)) (node (lf 68727060930667) (lf 6051225687487578062860) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 900812294652502148) (lf 3309929) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040468655) (lf 9298275991627431346204) (lf 16040468655) (lf 16040468655)) (node (lf 15101190345) (lf 1062947927880466446) (lf 15101190345) (lf 15101190345)) (node (lf 2056439) (lf 9445426598155821203470) (lf 2056439) (lf 2056439))) (node (node (lf 10268893321) (lf 107212853608476) (lf 10268893321) (lf 10268893321)) (node (lf 93696104730989123072213014) (lf 8265096202707324796972) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567320846489042972) (lf 999902483382517820) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 16980599003) (lf 8191201130125690634266) (lf 16980599003) (lf 16980599003))) (node (node (lf 123158188490904) (lf 13423370352) (lf 123158188490904) (lf 123158188490904)) (node (lf 95509714830349899919687708) (lf 9298167936022699835476) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1099005867797004452) (lf 6493947543058389352456) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 116061638510494949099438144) (lf 8781541988576371720240) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 12550791341) (lf 9297942725255005323292) (lf 12550791341) (lf 12550791341)) (node (lf 127007083520135) (lf 846775145632071692) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104127590573) (lf 8707601870102859120652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113260302033030) (lf 3359091) (lf 113260302033030) (lf 113260302033030)) (node (lf 3288719405) (lf 9297969753449839362088) (lf 3288719405) (lf 3288719405)) (node (lf 1744981) (lf 999897533902471194) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 8781442890692871716878) (lf 8389566565) (lf 8389566565))) (node (node (lf 981886983952629915) (lf 878307491728326696) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543157) (lf 1144024268192858158) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 1112518863621029958) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768237) (lf 9445732849527552720922) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88255274414894044227608580) (lf 1117010368419266646) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139100905971885) (lf 1135032458745348196) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870068535266164902) (lf 8781388844198808289288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162371) (lf 9445804919216218685488) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1351813) (lf 3244363) (lf 1351813) (lf 1351813)) (node (lf 59927477723173) (lf 1026930676673052700) (lf 59927477723173) (lf 59927477723173)) (node (lf 1486246157188972554) (lf 1071933684510515212) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 110621361578709332567834702) (lf 8781496932788888633356) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14295441555) (lf 3391869) (lf 14295441555) (lf 14295441555)) (node (lf 106114751783081) (lf 9298113868637915480104) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332287348821) (lf 1112511164757819428) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 1044913185855569934) (lf 2023543) (lf 2023543))) (node (node (lf 12684861581) (lf 963877534318641198) (lf 12684861581) (lf 12684861581)) (node (lf 12416524441) (lf 1116998268758130752) (lf 12416524441) (lf 12416524441)) (node (lf 70925010329689) (lf 1071984266676387944) (lf 70925010329689) (lf 70925010329689)) (node (lf 141304358887647) (lf 8707709969688055742500) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412526040113757855876) (lf 1144040762276560998) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341871) (lf 630578718045208584) (lf 8523341871) (lf 8523341871)) (node (lf 13282196226605860028456) (lf 9445579717244617195528) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293453) (lf 8707908141265799938108) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7305658333200028598407) (lf 3162463) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304007577765) (lf 1008892085954936860) (lf 130304007577765) (lf 130304007577765)) (node (lf 6375989319) (lf 1112485874513608718) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 9445732841830971326476) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671562903) (lf 1035935126880305176) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 6862999537914772619308) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 96762929242160) (lf 6376087579) (lf 6376087579)) (node (lf 113643491687329514818043960) (lf 738675007189975066) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 122608365592719) (lf 1026927929907249210) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026805) (lf 1135032463845720164) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 8559919828922833928200) (lf 1876069) (lf 1876069)) (node (lf 70927023808609) (lf 8707908128071660404772) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 26940786647049) (lf 1026904285441196056) (lf 26940786647049) (lf 26940786647049)) (node (lf 11806492703664705601592) (lf 1112485874110955528) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 8781695088973470040072) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 1044957166320730200) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 128105521160357) (lf 7822194192156302082076) (lf 128105521160357) (lf 128105521160357)) (node (lf 1859779) (lf 1112519958971924488) (lf 1859779) (lf 1859779)) (node (lf 68726792478765) (lf 693631314334793740) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 3260781) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 8264916051025648255006) (lf 131404458762415) (lf 131404458762415)) (node (lf 13826097352) (lf 1071955127135223822) (lf 13826097352) (lf 13826097352)) (node (lf 2056419) (lf 738668410120208398) (lf 2056419) (lf 2056419))) (node (node (lf 12416393353) (lf 878294296917508126) (lf 12416393353) (lf 12416393353)) (node (lf 1515671) (lf 1008900882047959084) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 1062952878165819452) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816699) (lf 891797394520850458) (lf 17114816699) (lf 17114816699))) (node (node (lf 15235063971) (lf 963886881576763476) (lf 15235063971) (lf 15235063971)) (node (lf 139101174472891) (lf 9150593984532266614870) (lf 139101174472891) (lf 139101174472891)) (node (lf 61029942616135) (lf 8191047997842755108872) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969569) (lf 1062946276331159600) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 128654538801314) (lf 7822257242551085383708) (lf 128654538801314) (lf 128654538801314)) (node (lf 8486430125394151096454) (lf 76971719942156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1067481769849749676) (lf 7305703363693911605260) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1006739465) (lf 3539315) (lf 1006739465) (lf 1006739465)) (node (lf 4362477615) (lf 9150422822457658785832) (lf 4362477615) (lf 4362477615)) (node (lf 16376307922) (lf 1062934181702950938) (lf 16376307922) (lf 16376307922)) (node (lf 7852564533) (lf 8191201123528620867598) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537051025421) (lf 107213658914856) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543145) (lf 1144024268595511348) (lf 4362543145) (lf 4362543145)) (node (lf 122610245099679) (lf 135805256138840) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224653501) (lf 9445804907121590779930) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517413531813) (lf 123158389456992) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697948) (lf 1135043453861691504) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66527500755045) (lf 792708307113869320) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260675) (lf 8707755018878469062716) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3162451) (lf 4764852231) (lf 4764852231)) (node (lf 11879686309) (lf 1144024266984898588) (lf 11879686309) (lf 11879686309)) (node (lf 1925325) (lf 1153019920293822476) (lf 1925325) (lf 1925325)) (node (lf 131407411994799) (lf 8560181039900245147660) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295670937) (lf 3441023) (lf 14295670937) (lf 14295670937)) (node (lf 105564995961004) (lf 9150593959243499175976) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287348761) (lf 1112518861339328548) (lf 53332287348761) (lf 53332287348761)) (node (lf 974935) (lf 8560289127390813863950) (lf 974935) (lf 974935))) (node (node (lf 52228882882575) (lf 1116999921649516590) (lf 52228882882575) (lf 52228882882575)) (node (lf 1531963) (lf 9372062987713613070400) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 1071986461069115443) (lf 1843423) (lf 1843423)) (node (lf 140203773386943) (lf 8191246171619522560036) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6912598055) (lf 1135043458626453624) (lf 6912598055) (lf 6912598055)) (node (lf 12953575583) (lf 639585917299965960) (lf 12953575583) (lf 12953575583)) (node (lf 136904835915977) (lf 8781541966586139164680) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326223) (lf 9445795918614033694780) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740061028098481635332) (lf 3318163) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884133) (lf 8486529180390187106332) (lf 130304812884133) (lf 130304812884133)) (node (lf 6375989263) (lf 891811142040076302) (lf 6375989263) (lf 6375989263)) (node (lf 70926084186161) (lf 8781713105571002810380) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14429642899) (lf 1144021517937393688) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 7084387488397454164012) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569883) (lf 999897535378866224) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284712) (lf 8781388854094412939290) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15100797085) (lf 109964250579008) (lf 15100797085) (lf 15100797085)) (node (lf 68723570860085) (lf 138551887888496) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693605) (lf 5682236760618164142088) (lf 7315693605) (lf 7315693605)) (node (lf 70926889590897) (lf 9445804912619148918820) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 57727649128457) (lf 8264852999531353325596) (lf 57727649128457) (lf 57727649128457)) (node (lf 12953575613) (lf 891787497708085256) (lf 12953575613) (lf 12953575613)) (node (lf 7449960547) (lf 9445804897225986129928) (lf 7449960547) (lf 7449960547)) (node (lf 3375401) (lf 1062977062656868440) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 9518673074317735018500) (lf 3522875) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 128104984289417) (lf 9150359765465805717532) (lf 128104984289417) (lf 128104984289417)) (node (lf 178127595274244) (lf 806222408020246540) (lf 178127595274244) (lf 178127595274244)) (node (lf 68726792429613) (lf 8781343810401557757964) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112160656171140) (lf 3244399) (lf 112160656171140) (lf 112160656171140)) (node (lf 12819226767) (lf 8265105202209998159902) (lf 12819226767) (lf 12819226767)) (node (lf 5839167571) (lf 738675004706947098) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 8781388847497343172622) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 107212987826206) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466519) (lf 9150611975841031946284) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664186958) (lf 1112519962461585468) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889607277) (lf 9445624763136495632410) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 29140078370853) (lf 116555749425163) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399599773) (lf 9298185957018279116896) (lf 103916399599773) (lf 103916399599773)) (node (lf 128108608643271) (lf 9445426594857286320136) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304224751809) (lf 8707863098672456384560) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 837755300114546716) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 999897532962947084) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 8707655913298387664908) (lf 1957999) (lf 1957999))) (node (node (lf 149536802717704) (lf 3424633) (lf 149536802717704) (lf 149536802717704)) (node (lf 7583703085) (lf 109962437984296) (lf 7583703085) (lf 7583703085)) (node (lf 103367511432038939215151126) (lf 1071941381091909658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114389) (lf 9445579720543152078862) (lf 16712114389) (lf 16712114389))) (node (node (lf 1279055281468424204) (lf 878300894926897196) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 8120639513) (lf 1116994970223247418) (lf 8120639513) (lf 8120639513)) (node (lf 8265145767599913156766) (lf 140754065293400) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1153060609606910140) (lf 8191147092427720228900) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 125905424130181) (lf 1035953271707844708) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592315) (lf 135798813253640) (lf 4362592315) (lf 4362592315)) (node (lf 66527500754985) (lf 8781442887394336833544) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 1044938474623008828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3211609) (lf 10134560903) (lf 10134560903)) (node (lf 12684992677) (lf 954848890426392604) (lf 12684992677) (lf 12684992677)) (node (lf 1794243) (lf 693632415926796302) (lf 1794243) (lf 1794243)) (node (lf 1076488969238724782) (lf 999876089399148556) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 954862087519273106) (lf 3178881) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 434227) (lf 9150611973642008690728) (lf 434227) (lf 434227)) (node (lf 66526426865689) (lf 1153019921904435236) (lf 66526426865689) (lf 66526426865689)) (node (lf 2023639) (lf 8707908115977032499214) (lf 2023639) (lf 2023639))) (node (node (lf 12819095707) (lf 109964250480692) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559963) (lf 1135023667752697940) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181475939) (lf 5239505895649074839560) (lf 7181475939) (lf 7181475939)) (node (lf 9445881518900173848766) (lf 999889283538681892) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15503532199) (lf 109961364242456) (lf 15503532199) (lf 15503532199)) (node (lf 17114325179) (lf 693629112828510216) (lf 17114325179) (lf 17114325179)) (node (lf 136904835899561) (lf 1062924286098604040) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490073) (lf 8781650087062056714310) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92919001325701) (lf 3375461) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433647) (lf 9371972895929856196636) (lf 1433647) (lf 1433647)) (node (lf 1958095) (lf 135799216209934) (lf 1958095) (lf 1958095)) (node (lf 13577380161132188991536) (lf 6493947546356924235790) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 7895918115861830975622) (lf 878304192388087836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460773) (lf 9298023798844391161900) (lf 134702859460773) (lf 134702859460773)) (node (lf 6107602973) (lf 1071953475719815216) (lf 6107602973) (lf 6107602973)) (node (lf 1153058410315186360) (lf 792718202718519322) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12953297049) (lf 1026927930309902400) (lf 12953297049) (lf 12953297049)) (node (lf 35738221977645) (lf 1144052857240010876) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307497681061) (lf 7305550239107557474312) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889525313) (lf 8560136023695180660784) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 89464347826477860678582280) (lf 9297870667660967264284) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115557171377) (lf 135798813556744) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846266603) (lf 6936615359831718608908) (lf 16846266603) (lf 16846266603)) (node (lf 3522857) (lf 1153051255569743960) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 8560081976655523119240) (lf 7822203199355556839452) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1468220762757849094) (lf 1112473779751305228) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 13429788191944845590572) (lf 7305649320498383061004) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 131404458745999) (lf 774711502401011752) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698602707) (lf 891811142845382682) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 792711605648752654) (lf 8389599349) (lf 8389599349))) (node (node (lf 102815008792731) (lf 878296496611885096) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 1144008871808729132) (lf 2023591) (lf 2023591)) (node (lf 123710025195735) (lf 135802974306374) (lf 123710025195735) (lf 123710025195735)) (node (lf 8658067517) (lf 1071941381092212762) (lf 8658067517) (lf 8658067517))) (node (node (lf 88253503491431971867082756) (lf 1144030866671910996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472885) (lf 9372081019704308629600) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407143297191) (lf 738665111585325064) (lf 131407143297191) (lf 131407143297191)) (node (lf 1157564759124410560) (lf 8781695110963702595632) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1122437) (lf 3293511) (lf 1122437) (lf 1122437)) (node (lf 33538393350157) (lf 900825489059872796) (lf 33538393350157) (lf 33538393350157)) (node (lf 745551) (lf 1062926485121556492) (lf 745551) (lf 745551)) (node (lf 62129856897071) (lf 846753701665669132) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1728659) (lf 3539321) (lf 1728659) (lf 1728659)) (node (lf 7583834161) (lf 8265096200508301541416) (lf 7583834161) (lf 7583834161)) (node (lf 1108007568553951382) (lf 90165859475492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 8707754993589701623822) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537361549) (lf 107213927350316) (lf 10537361549) (lf 10537361549)) (node (lf 16711622837) (lf 9150593972437638709312) (lf 16711622837) (lf 16711622837)) (node (lf 9371950412022486253726) (lf 1112518865231642718) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726687) (lf 9445525689442251440164) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8412526040113757855906) (lf 1144039662764933220) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341807) (lf 135802302988339) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642281) (lf 8191201120230085984264) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178765) (lf 8560289152679581302844) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3195229) (lf 11208351879) (lf 11208351879)) (node (lf 15906349229) (lf 8265105201110486532124) (lf 15906349229) (lf 15906349229)) (node (lf 1941709) (lf 1112479277443743758) (lf 1941709) (lf 1941709)) (node (lf 62129856946281) (lf 1152998479011446796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080579607) (lf 878300893584719896) (lf 2080579607) (lf 2080579607)) (node (lf 1482931) (lf 9150620980841263448104) (lf 1482931) (lf 1482931)) (node (lf 12691900407449987481624) (lf 1112492473865175088) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 66527500640313) (lf 9445795893325266255886) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12819095695) (lf 107214464221236) (lf 12819095695) (lf 12819095695)) (node (lf 12819325083) (lf 1144031966519083094) (lf 12819325083) (lf 12819325083)) (node (lf 15369789603) (lf 6936606350433440595976) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841393) (lf 1153011673150980132) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15503581351) (lf 9150539907251877609496) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 1112479277041090568) (lf 1581121) (lf 1581121)) (node (lf 1117020816129425576) (lf 8707863076682223829000) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277083) (lf 9445777909713082318918) (lf 3277083) (lf 3277083)))) (node (node (node (lf 756688309476966532) (lf 3359079) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 91277957943850287122137102) (lf 9371981903129110954012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893165199) (lf 1044933529370951694) (lf 13893165199) (lf 13893165199)) (node (lf 2056437) (lf 8191048001141289992206) (lf 2056437) (lf 2056437))) (node (node (lf 10330573028832560988168) (lf 963877533110681628) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 516153) (lf 1026930677746794540) (lf 516153) (lf 516153)) (node (lf 8389402653) (lf 1153057306105086000) (lf 8389402653) (lf 8389402653)) (node (lf 8389615675) (lf 8781442897289941483546) (lf 8389615675) (lf 8389615675))) (node (node (lf 105563720745112) (lf 1135014321366990912) (lf 105563720745112) (lf 105563720745112)) (node (lf 68723570810925) (lf 9371909876321398472788) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081079461) (lf 8707502788712033533960) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926620958785) (lf 891809489148756016) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 128104447402149) (lf 8264898035527627112476) (lf 128104447402149) (lf 128104447402149)) (node (lf 17248559293) (lf 1044933528968298504) (lf 17248559293) (lf 17248559293)) (node (lf 1958123) (lf 8559928838321111941132) (lf 1958123) (lf 1958123)) (node (lf 3309873) (lf 9445777922907221852254) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 9445804950002544263272) (lf 90117)) (node (lf 97318121808009) (lf 9297915703657241051164) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602264933595545776) (lf 1112518859460280328) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 62129722712109) (lf 6493947545257412608012) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 106507) (lf 3178861) (lf 106507) (lf 106507)) (node (lf 97318524477583) (lf 9372062967922403770396) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101173961) (lf 1062927585371848718) (lf 15101173961) (lf 15101173961)) (node (lf 2023651) (lf 6493992582353198022670) (lf 2023651) (lf 2023651))) (node (node (lf 1253513) (lf 1116999920441557020) (lf 1253513) (lf 1253513)) (node (lf 1515699) (lf 9298113870836938735660) (lf 1515699) (lf 1515699)) (node (lf 1567320846086340636) (lf 1112511166368432188) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 16980598971) (lf 8560136011600552755226) (lf 16980598971) (lf 16980598971))) (node (node (lf 1335331) (lf 136352865214584) (lf 1335331) (lf 1335331)) (node (lf 95509714816837451367415836) (lf 1026937270790029396) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1099008066820260004) (lf 6936669400828223897608) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002361) (lf 9445624775231123537968) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 15772016813) (lf 9371729701549977747484) (lf 15772016813) (lf 15772016813)) (node (lf 127008023044231) (lf 1112492471449255948) (lf 127008023044231) (lf 127008023044231)) (node (lf 130307497500845) (lf 8781388846397831544844) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113261375774854) (lf 3391859) (lf 113261375774854) (lf 113261375774854)) (node (lf 35737416622121) (lf 8412553059507934543912) (lf 35737416622121) (lf 35737416622121)) (node (lf 696403) (lf 1112511164086730778) (lf 696403) (lf 696403)) (node (lf 8389566549) (lf 9445525677347623534606) (lf 8389566549) (lf 8389566549))) (node (node (lf 981886983818403986) (lf 954870334661230632) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639465) (lf 8265105211006091182126) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862863) (lf 1071965570347876403) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224768189) (lf 8707908122574102265882) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 99517145063587) (lf 1135024766928781398) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971869) (lf 9298276031209849946212) (lf 139100905971869) (lf 139100905971869)) (node (lf 9076870067985174806694) (lf 9445471630853560107016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3187075) (lf 891816086218522684) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 1035937875927810076) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695949) (lf 1071955127001006092) (lf 1695949) (lf 1695949)) (node (lf 110620845065368920025317422) (lf 9445579719443640451084) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295474323) (lf 3416479) (lf 14295474323) (lf 14295474323)) (node (lf 106114751766697) (lf 8265105207707556298792) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426882133) (lf 1044933530847346724) (lf 66526426882133) (lf 66526426882133)) (node (lf 991351) (lf 1062927584633487374) (lf 991351) (lf 991351))) (node (node (lf 12684861581) (lf 1026927929101942830) (lf 12684861581) (lf 12684861581)) (node (lf 16711622825) (lf 1135012667536048192) (lf 16711622825) (lf 16711622825)) (node (lf 8657838169) (lf 1112519965414375528) (lf 8657838169) (lf 8657838169)) (node (lf 141304358887615) (lf 8781496945983028166692) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1368103) (lf 136352529055856) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 806221308240166920) (lf 8523341855) (lf 8523341855)) (node (lf 136904835916005) (lf 891787498916200456) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326221) (lf 8781695117560772362300) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (node (lf 130304812916909) (lf 9150593952646429409308) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731143) (lf 846754799298174990) (lf 7449731143) (lf 7449731143)) (node (lf 70926084202545) (lf 8707908114877520871436) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10268893319) (lf 107212585173016) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337380) (lf 7084360466799689891884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070931) (lf 98418102566960) (lf 14967070931) (lf 14967070931)) (node (lf 141303956283625) (lf 8191093043734633545754) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140077751713934) (lf 107214866874426) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026797) (lf 1144039663100477540) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315726437) (lf 8707493781512778776584) (lf 7315726437) (lf 7315726437)) (node (lf 70927023808577) (lf 8781695104366632828964) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 57727649128485) (lf 9298185917435860516888) (lf 57727649128485) (lf 57727649128485)) (node (lf 11806492703664705601584) (lf 846751500763291656) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7449976939) (lf 9445777875628221857800) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 1062971565098647640) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286727) (lf 3522871) (lf 286727) (lf 286727)) (node (lf 128104447385737) (lf 8264916049926136627228) (lf 128104447385737) (lf 128104447385737)) (node (lf 21744091220) (lf 1153019920025387016) (lf 21744091220) (lf 21744091220)) (node (lf 68727060930661) (lf 8191048000041778364428) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3020136461) (lf 3309933) (lf 3020136461) (lf 3020136461)) (node (lf 131403519221903) (lf 9371720695450234617886) (lf 131403519221903) (lf 131403519221903)) (node (lf 15034073292) (lf 1112519959374577678) (lf 15034073292) (lf 15034073292)) (node (lf 2056403) (lf 8191093037137563779086) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 878297595452440606) (lf 1269787) (lf 1269787)) (node (lf 2023609) (lf 9298167914032467279916) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 1112518862949941308) (lf 53332690001951) (lf 53332690001951)) (node (lf 16846119099) (lf 8191246166121964421146) (lf 16846119099) (lf 16846119099))) (node (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 103916399665325) (lf 9371954913417183887446) (lf 103916399665325) (lf 103916399665325)) (node (lf 61029942616103) (lf 8559982879317617229832) (lf 61029942616103) (lf 61029942616103)) (node (lf 141304358969537) (lf 1071953475720118320) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 872488965) (lf 3260741) (lf 872488965) (lf 872488965)) (node (lf 128655344124076) (lf 8264979100320919928860) (lf 128655344124076) (lf 128655344124076)) (node (lf 8486466154191170060422) (lf 98415686647820) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1135037413930401964) (lf 792710506137124876) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 3288457229) (lf 3252619) (lf 3288457229) (lf 3288457229)) (node (lf 7583703087) (lf 8412580081105698816040) (lf 7583703087) (lf 7583703087)) (node (lf 1761367) (lf 1062947928685772826) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 8560136005003482988558) (lf 7852433461) (lf 7852433461))) (node (node (lf 1946378253) (lf 1116999921246863400) (lf 1946378253) (lf 1946378253)) (node (lf 4362543129) (lf 1144024268998164538) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612319) (lf 129754385449048) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104664527037) (lf 6936768495413189017636) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 125905692598437) (lf 1117015865977405536) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401632412) (lf 1144050653250650224) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 57731273498665) (lf 8191147077034557440008) (lf 57731273498665) (lf 57731273498665)) (node (lf 3318163) (lf 8781541995173441486908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 3195219) (lf 4764917767) (lf 4764917767)) (node (lf 12685025453) (lf 7896161312436369653788) (lf 12685025453) (lf 12685025453)) (node (lf 1695939) (lf 1153057303689166860) (lf 1695939) (lf 1695939)) (node (lf 140203773452463) (lf 8707754992490189996044) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295670941) (lf 3473791) (lf 14295670941) (lf 14295670941)) (node (lf 105564995961000) (lf 9298167911833444024360) (lf 105564995961000) (lf 105564995961000)) (node (lf 66526426882073) (lf 1071946878650048548) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040055) (lf 8707863079980758712334) (lf 2040055) (lf 2040055))) (node (node (lf 52231030431759) (lf 1135014320159031342) (lf 52231030431759) (lf 52231030431759)) (node (lf 11585104751533025091634) (lf 9372081002112122585152) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 17248821471) (lf 1071986465699643500) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099734106334) (lf 8560181053094384680996) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11342766243) (lf 1144050657881211000) (lf 11342766243) (lf 11342766243)) (node (lf 17114341567) (lf 806222407751811080) (lf 17114341567) (lf 17114341567)) (node (lf 136904835915945) (lf 9445624753240890982408) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522833) (lf 9445804925813288452156) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92919001325703) (lf 3342687) (lf 92919001325703) (lf 92919001325703)) (node (lf 130303739076749) (lf 1026906484464451612) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731087) (lf 1112497969141694478) (lf 7449731087) (lf 7449731087)) (node (lf 70926084153393) (lf 9445795892225754628108) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10671546503) (lf 878294296783290396) (lf 10671546503) (lf 10671546503)) (node (lf 12685090997) (lf 9297996777246626889772) (lf 12685090997) (lf 12685090997)) (node (lf 16846119067) (lf 1112511165563125808) (lf 16846119067) (lf 16846119067)) (node (lf 9445854497302812360888) (lf 9445471640749164757018) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12953313433) (lf 954870336271843392) (lf 12953313433) (lf 12953313433)) (node (lf 33539064438813) (lf 139651399532656) (lf 33539064438813) (lf 33539064438813)) (node (lf 107598678076773038304280612) (lf 6051171642093026263048) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70926889590881) (lf 7305757426680649449520) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 89464347826477860678582308) (lf 8412426952121298173980) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12953575601) (lf 1112497968739041288) (lf 12953575601) (lf 12953575601)) (node (lf 8255299691) (lf 5682236762817187397644) (lf 8255299691) (lf 8255299691)) (node (lf 3408169) (lf 1071984262045827160) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 1106053) (lf 1106053)) (node (lf 128105521160329) (lf 9297933718055750565916) (lf 128105521160329) (lf 128105521160329)) (node (lf 178127595274244) (lf 639588120886624268) (lf 178127595274244) (lf 178127595274244)) (node (lf 13429788193594314408036) (lf 9445426597056309575692) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 112161729912964) (lf 3260783) (lf 112161729912964) (lf 112161729912964)) (node (lf 16040583343) (lf 1144001175227334686) (lf 16040583343) (lf 16040583343)) (node (lf 12470404365078758055954) (lf 792718200235491354) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 1728691) (lf 9445471634152094990350) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897477251082) (lf 1116999920575774750) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564839) (lf 1035922479812231212) (lf 1564839) (lf 1564839)) (node (lf 105784551419033653416149022) (lf 1153024870713393212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8389615725) (lf 999883785980543002) (lf 8389615725) (lf 8389615725))) (node (node (lf 55528357437477) (lf 116561319690324) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021021) (lf 1117015860944175200) (lf 139100906021021) (lf 139100906021021)) (node (lf 131407277777095) (lf 6493992579054663139336) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304224555201) (lf 8781650074967428808752) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 106501) (lf 3211591) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 9150422815860589019164) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595147913) (lf 1112511163147206668) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856929895) (lf 8781442889593360089100) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 4362477609) (lf 1117002670025932840) (lf 4362477609) (lf 4362477609)) (node (lf 122609976631495) (lf 792723697793630244) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712114357) (lf 891790797451083790) (lf 16712114357) (lf 16712114357))) (node (node (lf 1286299) (lf 878307491996762156) (lf 1286299) (lf 1286299)) (node (lf 12953526453) (lf 109964048597056) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161194654) (lf 1044957166320730163) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1139548161054703804) (lf 8560081973902582349860) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125906229502117) (lf 125357412712548) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 135799215906830) (lf 4362592303) (lf 4362592303)) (node (lf 66528037642341) (lf 9445525674049088651272) (lf 66528037642341) (lf 66528037642341)) (node (lf 3383707) (lf 1062952873400926268) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3227993) (lf 11208302727) (lf 11208302727)) (node (lf 11611185293) (lf 9150539909450900865052) (lf 11611185293) (lf 11611185293)) (node (lf 1925315) (lf 738668407637180430) (lf 1925315) (lf 1925315)) (node (lf 1144045712696787118) (lf 1044912086343942156) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 954862087250788484) (lf 3211649) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 483379) (lf 9298185926231953539112) (lf 483379) (lf 483379)) (node (lf 66526963769369) (lf 1153057305299779620) (lf 66526963769369) (lf 66526963769369)) (node (lf 2039929) (lf 8781695092272004923406) (lf 2039929) (lf 2039929))) (node (node (lf 14966579355) (lf 963877534721294388) (lf 14966579355) (lf 14966579355)) (node (lf 12685107355) (lf 1144030867007455316) (lf 12685107355) (lf 12685107355)) (node (lf 7181492323) (lf 5682227753418909384712) (lf 7181492323) (lf 7181492323)) (node (lf 9408965512754617893054) (lf 1044925280483475492) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11745419427) (lf 1144024266716463128) (lf 11745419427) (lf 11745419427)) (node (lf 12819226783) (lf 738665109102297096) (lf 12819226783) (lf 12819226783)) (node (lf 128108474212521) (lf 1071931485487562760) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162395) (lf 9445732873716808532038) (lf 3162395) (lf 3162395)))) (node (node (node (lf 110511187370117) (lf 3391845) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060943) (lf 1035913683719208988) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695887) (lf 999897533097164814) (lf 1695887) (lf 1695887)) (node (lf 958563) (lf 6936669404126758780942) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 878307490923020316) (lf 1253401) (lf 1253401)) (node (lf 16443220149) (lf 9371810775139363586092) (lf 16443220149) (lf 16443220149)) (node (lf 8389353501) (lf 1071955129416925232) (lf 8389353501) (lf 8389353501)) (node (lf 2056315) (lf 8191147086930162090010) (lf 2056315) (lf 2056315))) (node (node (lf 15100780697) (lf 1035935129564659776) (lf 15100780697) (lf 15100780697)) (node (lf 68723839311925) (lf 8265105231896812109908) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081112293) (lf 639585919782993928) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889394241) (lf 8707709976285125509168) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 89464347826477860678565896) (lf 9371657643955939688476) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12953559225) (lf 999873890375589896) (lf 12953559225) (lf 12953559225)) (node (lf 1941739) (lf 7305550241306580729868) (lf 1941739) (lf 1941739)) (node (lf 3457325) (lf 1153052355081388120) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 8560118005452542083208) (lf 8264925057125391384604) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1468229558850871302) (lf 806234502648332300) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 13429788193594314358828) (lf 738667310608580620) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 3154370575) (lf 3457393) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959783715618958) (lf 9150359772062875484200) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1112497969947000858) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 8191147080333092323342) (lf 8121131109) (lf 8121131109))) (node (node (lf 120409073901723) (lf 878297596123529256) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023575) (lf 8486313017503677579310) (lf 2023575) (lf 2023575)) (node (lf 140202833862875) (lf 1112511167039520838) (lf 140202833862875) (lf 140202833862875)) (node (lf 8389566573) (lf 1153006175592841242) (lf 8389566573) (lf 8389566573))) (node (node (lf 88255274378863047984037892) (lf 1008923970718318603) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557073053) (lf 1035953266137808996) (lf 106115557073053) (lf 106115557073053)) (node (lf 9076870068535266394310) (lf 8191093033839028895752) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1157564759124213952) (lf 9445777897618454413360) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 59927477755949) (lf 8412580074508629049372) (lf 59927477755949) (lf 59927477755949)) (node (lf 876623) (lf 1062947927746248716) (lf 876623) (lf 876623)) (node (lf 69826572574767) (lf 8191201122429109239820) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191848) (lf 8412670153098246389800) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1108003719927611542) (lf 135800692604964) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443547861) (lf 8781541969884674048014) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684861595) (lf 1116999921515298860) (lf 12684861595) (lf 12684861595)) (node (lf 12953526441) (lf 9298167925027583557696) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 1062977067421630568) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747998) (lf 846766895805202468) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8412490009117514285188) (lf 126456924340326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341791) (lf 135802974158899) (lf 4228341791) (lf 4228341791)) (node (lf 13282160193960349040680) (lf 8560136001704948105224) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195149) (lf 8707863105269526151228) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3244381) (lf 13355835527) (lf 13355835527)) (node (lf 15906218125) (lf 9150548916650155622428) (lf 15906218125) (lf 15906218125)) (node (lf 1679501) (lf 792711603165724686) (lf 1679501) (lf 1679501)) (node (lf 70926084202605) (lf 8560289126291302236172) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5838675991) (lf 878307490654584856) (lf 5838675991) (lf 5838675991)) (node (lf 1532083) (lf 1116985074618597416) (lf 1532083) (lf 1532083)) (node (lf 1794139) (lf 891809487940640816) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943320) (lf 9445804900524521013262) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14966579343) (lf 1116999922052169780) (lf 14966579343) (lf 14966579343)) (node (lf 16845856923) (lf 1144037464077221984) (lf 16845856923) (lf 16845856923)) (node (lf 15772475619) (lf 7305541231908302716936) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841377) (lf 8560289139485441769508) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15503515783) (lf 8265105198911463276568) (lf 15503515783) (lf 15503515783)) (node (lf 70922862567473) (lf 792708304630841352) (lf 70922862567473) (lf 70922862567473)) (node (lf 1049465172316979368) (lf 8781650052977196253192) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3326235) (lf 8781713137456840015942) (lf 3326235) (lf 3326235)))) (node (node (node (lf 900803497552822404) (lf 3408231) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702695) (lf 1116978477548830748) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 1044913186862333966) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 8559982882616152113166) (lf 2007267) (lf 2007267))) (node (node (lf 1261056277933662216) (lf 1008913529384468508) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 466983) (lf 109962706419756) (lf 466983) (lf 466983)) (node (lf 8389304349) (lf 1112497972228702268) (lf 8389304349) (lf 8389304349)) (node (lf 8523833403) (lf 9445525683944693301274) (lf 8523833403) (lf 8523833403))) (node (node (lf 123155906789528) (lf 1144021520621748288) (lf 123155906789528) (lf 123155906789528)) (node (lf 68723570810909) (lf 8412724220483030745172) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008067021611234) (lf 8781289765007005958152) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926084087873) (lf 8191246178216592326704) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 97318121824393) (lf 8412471988117571960860) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953526449) (lf 1112516660436992008) (lf 12953526449) (lf 12953526449)) (node (lf 1925347) (lf 8707502790911056789516) (lf 1925347) (lf 1925347)) (node (lf 3375413) (lf 8781713150650979549278) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 128104984289445) (lf 9371702679952213475356) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 1071931485487259656) (lf 1630403) (lf 1630403)) (node (lf 68726792478821) (lf 6936669403027247153164) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 122891) (lf 3195245) (lf 122891) (lf 122891)) (node (lf 131403519221927) (lf 9372080982320913285148) (lf 131403519221927) (lf 131403519221927)) (node (lf 123159128408264) (lf 1112518859862933518) (lf 123159128408264) (lf 123159128408264)) (node (lf 2023635) (lf 6936714440123032567822) (lf 2023635) (lf 2023635))) (node (node (lf 1515673) (lf 1135014318951071772) (lf 1515673) (lf 1515673)) (node (lf 1564857) (lf 8265105209906579554348) (lf 1564857) (lf 1564857)) (node (lf 1567320846488993820) (lf 1044938479656304700) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 17114816747) (lf 8707709964190497603610) (lf 17114816747) (lf 17114816747))) (node (node (lf 11208532131) (lf 138551888470140) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187765) (lf 1117009263874408532) (lf 106115557187765) (lf 106115557187765)) (node (lf 1099008067021611172) (lf 7305604282303086018568) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304359002337) (lf 999895880608448560) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 15772115117) (lf 7084360458003596869660) (lf 15772115117) (lf 15772115117)) (node (lf 8486466157489772093634) (lf 891811141905858572) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135037413930598604) (lf 9445471633052583362572) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 113261375897743) (lf 3473779) (lf 113261375897743) (lf 113261375897743)) (node (lf 3288719401) (lf 8486340035802906968104) (lf 3288719401) (lf 3288719401)) (node (lf 729173) (lf 1044919782925033498) (lf 729173) (lf 729173)) (node (lf 8389566517) (lf 7305757407988951777294) (lf 8389566517) (lf 8389566517))) (node (node (lf 981886983952621714) (lf 1026927928699289640) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639449) (lf 1144009971320356910) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862815) (lf 135804584968280) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180221) (lf 8781695098869074690074) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 99517413499043) (lf 1026943873429831776) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905906333) (lf 1117019159479058534) (lf 139100905906333) (lf 139100905906333)) (node (lf 1908841) (lf 6936768480020026228744) (lf 1908841) (lf 1908841)) (node (lf 3227907) (lf 8191246184813662093372) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1006706695) (lf 3293515) (lf 1006706695) (lf 1006706695)) (node (lf 59927477723149) (lf 109961632677916) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679555) (lf 1071933685114978316) (lf 1679555) (lf 1679555)) (node (lf 110621361578709332567638062) (lf 891789697939456012) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12147990681) (lf 3359103) (lf 12147990681) (lf 12147990681)) (node (lf 864788446912544936) (lf 9150548923247225389096) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 48934106603545) (lf 1112516662316040228) (lf 48934106603545) (lf 48934106603545)) (node (lf 1040503) (lf 1071934784022446094) (lf 1040503) (lf 1040503))) (node (node (lf 1302559) (lf 1035935128356700206) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 1144019866925006912) (lf 16711622809) (lf 16711622809)) (node (lf 1585337444088922200) (lf 1153049059969204328) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 141304358756543) (lf 9445579732637779984420) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3154452519) (lf 138551552344176) (lf 3154452519) (lf 3154452519)) (node (lf 12953575611) (lf 630578722608611336) (lf 12953575611) (lf 12953575611)) (node (lf 128108608659657) (lf 8191246156226359771144) (lf 128108608659657) (lf 128108608659657)) (node (lf 3162383) (lf 9445777904215524180028) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1677795335) (lf 3244383) (lf 1677795335) (lf 1677795335)) (node (lf 130304007577741) (lf 9298167905236374257692) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302181903) (lf 1112492471583473678) (lf 5302181903) (lf 5302181903)) (node (lf 70926084186217) (lf 8781695091172493295628) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429659287) (lf 1116999920173121560) (lf 14429659287) (lf 14429659287)) (node (lf 11363716799950966136882) (lf 810742498443296812) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16846151899) (lf 135801497911344) (lf 16846151899) (lf 16846151899)) (node (lf 136905641238713) (lf 8560027925209495666714) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10671595673) (lf 1116999922454822970) (lf 10671595673) (lf 10671595673)) (node (lf 68723839311931) (lf 1144040762612105318) (lf 68723839311931) (lf 68723839311931)) (node (lf 59930430971941) (lf 8781280757807751200776) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023743073) (lf 9445777891021384646692) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 57728185999397) (lf 7822131141761518780444) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806492703664705568816) (lf 846775145363636232) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7315742819) (lf 8781713103371979554824) (lf 7315742819) (lf 7315742819)) (node (lf 3309861) (lf 1071978764487606360) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 286731) (lf 286731)) (node (lf 101716705222793) (lf 8412490002516081475612) (lf 101716705222793) (lf 101716705222793)) (node (lf 21743960068) (lf 1153057303420731400) (lf 21743960068) (lf 21743960068)) (node (lf 62129722662957) (lf 8559982881516640485388) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9887652997285959254020) (lf 3342701) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745419407) (lf 1026930676807270430) (lf 11745419407) (lf 11745419407)) (node (lf 15034073288) (lf 1152999578522771470) (lf 15034073288) (lf 15034073288)) (node (lf 2056371) (lf 8560027918612425900046) (lf 2056371) (lf 2056371))) (node (node (lf 32437673631771) (lf 878307491057238046) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564851) (lf 9371954890327439704108) (lf 1564851) (lf 1564851)) (node (lf 69825498701855) (lf 1071960072789655603) (lf 69825498701855) (lf 69825498701855)) (node (lf 9372081034554964132026) (lf 8560181047596826542106) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1859747) (lf 1026937276360065108) (lf 1859747) (lf 1859747)) (node (lf 103916399665309) (lf 1144031961552912470) (lf 103916399665309) (lf 103916399665309)) (node (lf 108203214782563847118798886) (lf 8707556831907562078216) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358772929) (lf 1153018270220746800) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 2483101701) (lf 2483101701)) (node (lf 128655344107682) (lf 8412553052910864777244) (lf 128655344107682) (lf 128655344107682)) (node (lf 8486466157489704943750) (lf 76973800620044) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298226494919463764140) (lf 8191147079233580695564) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3288457225) (lf 3375481) (lf 3288457225) (lf 3288457225)) (node (lf 3288703017) (lf 954873083440300072) (lf 3288703017) (lf 3288703017)) (node (lf 52232775721043) (lf 1062934182441615386) (lf 52232775721043) (lf 52232775721043)) (node (lf 16980582645) (lf 8707709957593427836942) (lf 16980582645) (lf 16980582645))) (node (node (lf 4093878299) (lf 1135014319756378152) (lf 4093878299) (lf 4093878299)) (node (lf 8120705081) (lf 1035930176393625658) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 135805524607064) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153060609606975724) (lf 7305703376888051138596) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99517145063557) (lf 1135030264486920288) (lf 99517145063557) (lf 99517145063557)) (node (lf 9298023808193998979228) (lf 1144052852273938544) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66528037642343) (lf 8560081958509419560968) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326211) (lf 9445624781828193304636) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 4765048839) (lf 4765048839)) (node (lf 11879686285) (lf 8265096193911231774748) (lf 11879686285) (lf 11879686285)) (node (lf 1794255) (lf 693632411363393550) (lf 1794255) (lf 1794255)) (node (lf 1144045712696983758) (lf 8781541968785162420236) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 810733705035399300) (lf 3506559) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 105564995944616) (lf 8486529186987256873000) (lf 105564995944616) (lf 105564995944616)) (node (lf 66526963769429) (lf 1071955128611618852) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089207) (lf 8781650056275731136526) (lf 2089207) (lf 2089207))) (node (node (lf 10671579287) (lf 1144021519413788718) (lf 10671579287) (lf 10671579287)) (node (lf 94905178124558541550665754) (lf 1026937276695609428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2105569) (lf 1153052358504087662) (lf 2105569) (lf 2105569)) (node (lf 9445881521099734106302) (lf 8707755005684329529380) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745435815) (lf 1144052856904466556) (lf 11745435815) (lf 11745435815)) (node (lf 12819325103) (lf 639585921863368712) (lf 12819325103) (lf 12819325103)) (node (lf 128108608430249) (lf 999873890375893000) (lf 128108608430249) (lf 128108608430249)) (node (lf 3408153) (lf 1062958370959065158) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187370119) (lf 3490145) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884109) (lf 9150611967044938924060) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695943) (lf 78071231569934) (lf 1695943) (lf 1695943)) (node (lf 111225898279995991999184944) (lf 9445804899425009385484) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14429708439) (lf 878297595318222876) (lf 14429708439) (lf 14429708439)) (node (lf 12416622757) (lf 900825490133614636) (lf 12416622757) (lf 12416622757)) (node (lf 1126021967331868826) (lf 1044933531652653104) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153058410315284664) (lf 6936768489915630878746) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15100797081) (lf 963877535526600768) (lf 15100797081) (lf 15100797081)) (node (lf 68723570860077) (lf 1135043458961997944) (lf 68723570860077) (lf 68723570860077)) (node (lf 130307766132963) (lf 6493893499862860808200) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590849) (lf 846773492874969136) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 89464347790445215167578120) (lf 711654510547943452) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197744817) (lf 74772696686600) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040960235) (lf 6051171644292049518604) (lf 16040960235) (lf 16040960235)) (node (lf 3424553) (lf 1153049056546455640) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1204357) (lf 3309885) (lf 1204357) (lf 1204357)) (node (lf 6789194545579406164104) (lf 9371720694350722990108) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630279) (lf 1112467182681440268) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144620) (lf 6493992581253686394892) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 112161730035853) (lf 3285391) (lf 112161730035853) (lf 112161730035853)) (node (lf 16040452239) (lf 8412490009113151242280) (lf 16040452239) (lf 16040452239)) (node (lf 14430150867) (lf 1112492472388780058) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 6936768483318561112078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957988797898440714) (lf 1135014319085289502) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023615) (lf 9150620983040286703660) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664121374) (lf 1153057306910392380) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8658067565) (lf 1044919782925336602) (lf 8658067565) (lf 8658067565))) (node (node (lf 55528894308389) (lf 1117009268907638868) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138605) (lf 1135030259722092640) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407277777063) (lf 6936714436824497684488) (lf 131407277777063) (lf 131407277777063)) (node (lf 141303956119745) (lf 9445732861622180626480) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 303109) (lf 3227975) (lf 303109) (lf 303109)) (node (lf 26941055082509) (lf 9297996768450533867548) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012041) (lf 1044933529236733964) (lf 15638012041) (lf 15638012041)) (node (lf 62129856929839) (lf 9445525676248111906828) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1237139) (lf 3473785) (lf 1237139) (lf 1237139)) (node (lf 62126769446953) (lf 1144024267790204968) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609976631447) (lf 806241101328810020) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980549861) (lf 8191246159524894654478) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537361549) (lf 109964250415148) (lf 10537361549) (lf 10537361549)) (node (lf 12416622761) (lf 1144024269400817728) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161129118) (lf 1112516666208354398) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1153060609204256956) (lf 8707655926492527198244) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 125906229436549) (lf 1117018065000661092) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 135800021213210) (lf 4362592287) (lf 4362592287)) (node (lf 62129454227497) (lf 7305757404690416893960) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211529) (lf 1071960072789884988) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 13355786375) (lf 13355786375)) (node (lf 15906218149) (lf 9298113862040845713436) (lf 15906218149) (lf 15906218149)) (node (lf 1925339) (lf 806234502782550030) (lf 1925339) (lf 1925339)) (node (lf 1144045712428351662) (lf 1062926485121859596) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 954862087519223940) (lf 3309953) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 417827) (lf 9371972902526925963304) (lf 417827) (lf 417827)) (node (lf 12691900407449987498068) (lf 846773490995847216) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528306077785) (lf 9445777878926756741134) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10671546511) (lf 1026927929504596020) (lf 10671546511) (lf 10671546511)) (node (lf 16845873339) (lf 1035945575461994582) (lf 16845873339) (lf 16845873339)) (node (lf 15504023779) (lf 6051162634893771505672) (lf 15504023779) (lf 15504023779)) (node (lf 2105473) (lf 1062939679261392932) (lf 2105473) (lf 2105473))) (node (node (lf 15503515811) (lf 7896161310237346398232) (lf 15503515811) (lf 15503515811)) (node (lf 17114325167) (lf 806234502379896840) (lf 17114325167) (lf 17114325167)) (node (lf 136904835670185) (lf 1152996279988191240) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195163) (lf 8707908146763358076998) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110512261111941) (lf 3424613) (lf 110512261111941) (lf 110512261111941)) (node (lf 11142112670088899641358) (lf 9150620974244193681436) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972615) (lf 1112511163281424398) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 7305604285601620901902) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1261056275853262856) (lf 109964250284060) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 16443154597) (lf 954873083708735532) (lf 16443154597) (lf 16443154597)) (node (lf 8389402709) (lf 1112519961656279088) (lf 8389402709) (lf 8389402709)) (node (lf 8523849851) (lf 8560081968405024210970) (lf 8523849851) (lf 8523849851))) (node (node (lf 15101075613) (lf 107215269527616) (lf 15101075613) (lf 15101075613)) (node (lf 35738221912093) (lf 963886876006727764) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307766132901) (lf 8190993954647226564616) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926621089889) (lf 8781496952580097933360) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 97318121824421) (lf 900812294920142876) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953559217) (lf 999897532694511624) (lf 12953559217) (lf 12953559217)) (node (lf 16040943843) (lf 639588118806249484) (lf 16040943843) (lf 16040943843)) (node (lf 3440943) (lf 8707908159957497610334) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123400) (lf 8412499009715336232988) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12027736550504854511622) (lf 806241099718197260) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 139104127639781) (lf 8191093036038052151308) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 81605370723245044522893318) (lf 3482023) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1450033) (lf 9371720700947792756776) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 84668301336602) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 8560081961807954444302) (lf 8121131093) (lf 8121131093))) (node (node (lf 837756402579759250) (lf 878300894658461736) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361316282518) (lf 1026930677881012270) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025195679) (lf 1044943977214443590) (lf 123710025195679) (lf 123710025195679)) (node (lf 8389500989) (lf 8560289133987883630618) (lf 8389500989) (lf 8389500989))) (node (node (lf 88255274414891845003001860) (lf 1008923977362178134) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139101174472877) (lf 9150621013826612281444) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076870068535266394278) (lf 8560027915313891016712) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1157564758855778496) (lf 8781713125362212110384) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1155205) (lf 3162443) (lf 1155205) (lf 1155205)) (node (lf 59926672416781) (lf 864776897878818844) (lf 59926672416781) (lf 59926672416781)) (node (lf 876635) (lf 1062926485860220940) (lf 876635) (lf 876635)) (node (lf 69826438324327) (lf 8560136003903971360780) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (node (lf 97318524526761) (lf 954855487496159272) (lf 97318524526761) (lf 97318524526761)) (node (lf 1108007568553853078) (lf 999889283538378788) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547829) (lf 9445624756539425865742) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286285) (lf 1135014320024813612) (lf 1286285) (lf 1286285)) (node (lf 12953526425) (lf 1026926275673751616) (lf 12953526425) (lf 12953526425)) (node (lf 6510338137) (lf 1112518865902731368) (lf 6510338137) (lf 6510338137)) (node (lf 115457138711704186634747966) (lf 8191201135623248773156) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8412526037914533249156) (lf 1117019164512288870) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341883) (lf 135805524607027) (lf 8523341883) (lf 8523341883)) (node (lf 13282196222757368004648) (lf 8707709954294892953608) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244301) (lf 8781650081564498575420) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 13355901063) (lf 13355901063)) (node (lf 103915728511141) (lf 9371909845535072895004) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906480269) (lf 806241099852414990) (lf 15906480269) (lf 15906480269)) (node (lf 62129856946225) (lf 8707863078881247084556) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 5838725143) (lf 954870333587488792) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 1134999473396514856) (lf 1466531) (lf 1466531)) (node (lf 778331) (lf 891811144321777712) (lf 778331) (lf 778331)) (node (lf 113643749955258445950943288) (lf 6493992588950267789338) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14966841503) (lf 1135014320561684532) (lf 14966841503) (lf 14966841503)) (node (lf 9224227824150620029082) (lf 125357748256868) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007331) (lf 630578720528236552) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841345) (lf 8707863092075386617892) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8486285992611741450374) (lf 9150548914451132366872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11806208975238779568176) (lf 806241099449761800) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1117020816129196200) (lf 9445732839631948070920) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3391773) (lf 9445795924111591833670) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812293645844612) (lf 3424615) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12819243183) (lf 1134992876326748188) (lf 12819243183) (lf 12819243183)) (node (lf 14966972559) (lf 1112516660839645198) (lf 14966972559) (lf 14966972559)) (node (lf 2007251) (lf 8707556835206096961550) (lf 2007251) (lf 2007251))) (node (node (lf 1253527) (lf 1026927927893983260) (lf 1253527) (lf 1253527)) (node (lf 466967) (lf 1117002670294368300) (lf 466967) (lf 466967)) (node (lf 1567320846489043028) (lf 103366106218556) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 17114833147) (lf 7305757414586021543962) (lf 17114833147) (lf 17114833147))) (node (node (lf 123158188507292) (lf 125357748936804) (lf 123158188507292) (lf 123158188507292)) (node (lf 68723570745373) (lf 1008922872280514644) (lf 68723570745373) (lf 68723570745373)) (node (lf 9003074085041039229092) (lf 9445372551661757775880) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 116061638510497148659695712) (lf 8560181059691454447664) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 128104984289447) (lf 8486258964412544385052) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197695665) (lf 1062924286098300936) (lf 141300197695665) (lf 141300197695665)) (node (lf 2056427) (lf 8781289767206029213708) (lf 2056427) (lf 2056427)) (node (lf 3391797) (lf 9445795937305731367006) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 90119) (lf 90119)) (node (lf 101716168319113) (lf 6862963500321660567580) (lf 101716168319113) (lf 101716168319113)) (node (lf 1728707) (lf 1071955126732570632) (lf 1728707) (lf 1728707)) (node (lf 59930565189677) (lf 7305604284502109274124) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 221195) (lf 3244397) (lf 221195) (lf 221195)) (node (lf 105015240155279) (lf 7895981169550786134046) (lf 105015240155279) (lf 105015240155279)) (node (lf 123159128408264) (lf 1071934784022142990) (lf 123159128408264) (lf 123159128408264)) (node (lf 2023603) (lf 7305649321597894688782) (lf 2023603) (lf 2023603))) (node (node (lf 12416393353) (lf 1144021518205829148) (lf 12416393353) (lf 12416393353)) (node (lf 1515687) (lf 9371909854331165917228) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 1112516663926652988) (lf 1826911) (lf 1826911)) (node (lf 17114816731) (lf 9445579727140221845530) (lf 17114816731) (lf 17114816731))) (node (node (lf 1351843) (lf 139651400097918) (lf 1351843) (lf 1351843)) (node (lf 106115557187757) (lf 8486511197877514797142) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892455) (lf 693629115311538184) (lf 1892455) (lf 1892455)) (node (lf 141304359002305) (lf 1044931877553242160) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 873787397950718084) (lf 3195205) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102266259734690) (lf 810733702350274588) (lf 102266259734690) (lf 102266259734690)) (node (lf 7896134315035445444742) (lf 1112497969007476748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1135037413930598572) (lf 6936768482219049484300) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 927837191354310790) (lf 3506547) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 62125695688745) (lf 837761897184313384) (lf 62125695688745) (lf 62125695688745)) (node (lf 958549) (lf 1112516661644951578) (lf 958549) (lf 958549)) (node (lf 7852564565) (lf 846754801177296910) (lf 7852564565) (lf 7852564565))) (node (node (lf 1286173) (lf 1035935127954047016) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 954873084245606452) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612375) (lf 127555362160728) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719037) (lf 9445795899922336022554) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125906229436579) (lf 123152819290123) (lf 125906229436579) (lf 125906229436579)) (node (lf 7084401006900703232156) (lf 1144040757645934694) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 62129454243941) (lf 7305703361494888349704) (lf 62129454243941) (lf 62129454243941)) (node (lf 3252619) (lf 8560181066288524214332) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 3342667) (lf 4764803079) (lf 4764803079)) (node (lf 11068316686594672459788) (lf 1117002669220626460) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1794253) (lf 1112519959240359948) (lf 1794253) (lf 1794253)) (node (lf 110621361578709332299202606) (lf 8191246158425383026700) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12147957893) (lf 3383707) (lf 12147957893) (lf 12147957893)) (node (lf 97318457409704) (lf 8412724196293774934056) (lf 97318457409704) (lf 97318457409704)) (node (lf 66526963769431) (lf 1062947929356861476) (lf 66526963769431) (lf 66526963769431)) (node (lf 974951) (lf 1152999578523074574) (lf 974951) (lf 974951))) (node (node (lf 52228882915343) (lf 107214061568046) (lf 52228882915343) (lf 52228882915343)) (node (lf 9150449853405299277976) (lf 9298276011418640646208) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 17248821471) (lf 1153057309863182440) (lf 17248821471) (lf 17248821471)) (node (lf 140204578824415) (lf 891802892078989348) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6912548903) (lf 139651063988336) (lf 6912548903) (lf 6912548903)) (node (lf 12953575599) (lf 1112466082901360648) (lf 12953575599) (lf 12953575599)) (node (lf 128108608659625) (lf 8707754990291166740488) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211535) (lf 8781713131959281877052) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2751668233) (lf 3277151) (lf 2751668233) (lf 2751668233)) (node (lf 103915460010125) (lf 9371954881531346681884) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 891790796242968590) (lf 7449862223) (lf 7449862223)) (node (lf 62129722695729) (lf 9445777877827245113356) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546515) (lf 1135014318682636312) (lf 10671546515) (lf 10671546515)) (node (lf 11363716797751741530148) (lf 9297969755648862617644) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14967070875) (lf 999895880608145456) (lf 14967070875) (lf 14967070875)) (node (lf 141303956185273) (lf 8707601877799440515098) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12953313437) (lf 1135014320964337722) (lf 12953313437) (lf 12953313437)) (node (lf 33539064504349) (lf 136352864600176) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258149) (lf 9445363544462503018504) (lf 7047258149) (lf 7047258149)) (node (lf 70927023743041) (lf 8781713118765142343716) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 57727112224777) (lf 7895918118056491204636) (lf 57727112224777) (lf 57727112224777)) (node (lf 11806492703664571351088) (lf 1112492471180820488) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 8255283307) (lf 9445795890026731372552) (lf 8255283307) (lf 8255283307)) (node (lf 3326245) (lf 1153043558988234840) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286739) (lf 3391803) (lf 286739) (lf 286739)) (node (lf 128105521225897) (lf 774704905331245084) (lf 128105521225897) (lf 128105521225897)) (node (lf 21744091140) (lf 639588116323221516) (lf 21744091140) (lf 21744091140)) (node (lf 68727060930605) (lf 8707556834106585333772) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 94568470126724) (lf 3211631) (lf 94568470126724) (lf 94568470126724)) (node (lf 16040452263) (lf 1144024267119116318) (lf 16040452263) (lf 16040452263)) (node (lf 15034056904) (lf 1152999578523328526) (lf 15034056904) (lf 15034056904)) (node (lf 1859795) (lf 8707601871202370748430) (lf 1859795) (lf 1859795))) (node (node (lf 50029859676187) (lf 1035935127282958366) (lf 50029859676187) (lf 50029859676187)) (node (lf 1466535) (lf 1026915280557473836) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 1071960077420576828) (lf 69825364418591) (lf 69825364418591)) (node (lf 2072701) (lf 8707755000186771390490) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1035944475614822484) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 1026943867859796064) (lf 139100906021045) (lf 139100906021045)) (node (lf 131407277777123) (lf 8781343808202534502408) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751841) (lf 8560289146082511536176) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 73733) (lf 3342661) (lf 73733) (lf 73733)) (node (lf 128655344124066) (lf 8486340029205837201436) (lf 128655344124066) (lf 128655344124066)) (node (lf 15638012103) (lf 135799081992204) (lf 15638012103) (lf 15638012103)) (node (lf 1135037413527748780) (lf 8560081960708442816524) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3288440841) (lf 3408249) (lf 3288440841) (lf 3288440841)) (node (lf 4362477613) (lf 1026930677478359080) (lf 4362477613) (lf 4362477613)) (node (lf 52232775721031) (lf 1112518860668239898) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114405) (lf 8781496933888400261134) (lf 16712114405) (lf 16712114405))) (node (node (lf 4093878285) (lf 1144021519011135528) (lf 4093878285) (lf 4093878285)) (node (lf 8120639529) (lf 9150620990736868098106) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194702) (lf 135805658841176) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153060609606975676) (lf 792723700276658212) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 125906229469349) (lf 1144037463741677664) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 9372081032898448162936) (lf 1564735) (lf 1564735)) (node (lf 62129454243881) (lf 8707655911099364409352) (lf 62129454243881) (lf 62129454243881)) (node (lf 3514795) (lf 999902477678215228) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (node (lf 15906250925) (lf 8412670146501176623132) (lf 15906250925) (lf 15906250925)) (node (lf 1925327) (lf 806229005224329230) (lf 1925327) (lf 1925327)) (node (lf 1144045712696983726) (lf 9445624755439914237964) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954848893111255172) (lf 3539327) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1466419) (lf 1026913081534218280) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 1112519960850972708) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023655) (lf 9445732842930482954254) (lf 2023655) (lf 2023655))) (node (node (lf 10671579279) (lf 878307492533633076) (lf 10671579279) (lf 10671579279)) (node (lf 12819341499) (lf 116561655234644) (lf 12819341499) (lf 12819341499)) (node (lf 6913040483) (lf 1153057310265835630) (lf 6913040483) (lf 6913040483)) (node (lf 9445881521099733975230) (lf 8781541981979301953572) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11342766215) (lf 9371648634557661675544) (lf 11342766215) (lf 11342766215)) (node (lf 12819325087) (lf 1112467182413004808) (lf 12819325087) (lf 12819325087)) (node (lf 136904835899593) (lf 1044909887320686600) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424537) (lf 8707863110767084290118) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709976289488437388) (lf 9298185919634883772444) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827023) (lf 98415820865550) (lf 1827023) (lf 1827023)) (node (lf 13577380161132323209264) (lf 6051225688587089690638) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 14429642887) (lf 878300893853155356) (lf 14429642887) (lf 14429642887)) (node (lf 12685058213) (lf 864785693971841068) (lf 12685058213) (lf 12685058213)) (node (lf 8389353557) (lf 1062947930162167856) (lf 8389353557) (lf 8389353557)) (node (lf 1121531563521933496) (lf 7305703371390492999706) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15101075615) (lf 1008913531800387648) (lf 15101075615) (lf 15101075615)) (node (lf 68723570860061) (lf 1144050658216755320) (lf 68723570860061) (lf 68723570860061)) (node (lf 128108474425509) (lf 6936615357632695353352) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889525345) (lf 8191201142220318539824) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 89464347826474012186542088) (lf 9150296715071022415900) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 17248559295) (lf 98415418212360) (lf 17248559295) (lf 17248559295)) (node (lf 15906726115) (lf 6493893502061884063756) (lf 15906726115) (lf 15906726115)) (node (lf 3457321) (lf 1071986461069115480) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123428) (lf 6862972507520915324956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1468229559387799623) (lf 806229005090111500) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 13429788193594314407980) (lf 6936714439023520940044) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 918828892453707908) (lf 3309935) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131403384938639) (lf 8486276985408123666472) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 891797393312735258) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 7305703364793423233038) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957989897410068490) (lf 1144021518340046878) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1368215) (lf 1116987273641852972) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424395685918) (lf 108857557303347) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70926889492541) (lf 1062934181703254042) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 55528894341157) (lf 1135023667417153620) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557138589) (lf 9298276029010826690656) (lf 106115557138589) (lf 106115557138589)) (node (lf 131407143526599) (lf 7305649318299359805448) (lf 131407143526599) (lf 131407143526599)) (node (lf 1157564759124410592) (lf 8707908134668730171440) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 9371783744745506291740) (lf 59926672416805) (lf 59926672416805)) (node (lf 127556839325832) (lf 1112516660705427468) (lf 127556839325832) (lf 127556839325832)) (node (lf 69826572574823) (lf 7305757406889440149516) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1269907) (lf 3506553) (lf 1269907) (lf 1269907)) (node (lf 7583703081) (lf 7896161319033439420456) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568553951430) (lf 846775147242684452) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549845) (lf 8560181040999756775438) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684861595) (lf 1026927928967725100) (lf 12684861595) (lf 12684861595)) (node (lf 12416622745) (lf 1008911877164236864) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918370892693662) (lf 1062971569863491678) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2089087) (lf 8781442902787499622436) (lf 2089087) (lf 2089087))) (node (node (lf 6641602578041397330052) (lf 1135032463510175844) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 135801497608240) (lf 8523358271) (lf 8523358271)) (node (lf 66527500738601) (lf 846751502642413576) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326217) (lf 1153024867290513468) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134610055) (lf 3178845) (lf 10134610055) (lf 10134610055)) (node (lf 12684992653) (lf 9371900838335818137628) (lf 12684992653) (lf 12684992653)) (node (lf 1053962173398220994) (lf 738668412200583182) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9372022478413690945710) (lf 1071933684510818316) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 954862087519273092) (lf 878294296514854936) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 417811) (lf 1035920280788975656) (lf 417811) (lf 417811)) (node (lf 12691792317210438565912) (lf 846775148047990832) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 70926621024345) (lf 8781713106670514438158) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14966579351) (lf 1035935128759353396) (lf 14966579351) (lf 14966579351)) (node (lf 138001394393243) (lf 117661166862422) (lf 138001394393243) (lf 138001394393243)) (node (lf 15772459235) (lf 6493884492663606050824) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841401) (lf 1071946878650351652) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11745419399) (lf 8265096191712208519192) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 738665113665699848) (lf 17114325151) (lf 17114325151)) (node (lf 1117020816129425608) (lf 8560289124092278980616) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244315) (lf 8781695123058330501190) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110512261243017) (lf 3457381) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142328850567662002190) (lf 9298194926834138529820) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 16040714439) (lf 1044913185855266830) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 693632413846421518) (lf 2023669) (lf 2023669))) (node (node (lf 1261056277933662230) (lf 954870333855924252) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 9002857885867424759972) (lf 963880282963492908) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510256157) (lf 1153019922709741616) (lf 6510256157) (lf 6510256157)) (node (lf 8389615723) (lf 8707655920994969059354) (lf 8389615723) (lf 8389615723))) (node (node (lf 15101075609) (lf 1116999922857476160) (lf 15101075609) (lf 15101075609)) (node (lf 68723839311917) (lf 9150548947436481200212) (lf 68723839311917) (lf 68723839311917)) (node (lf 134705812644005) (lf 8559928836122088685576) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926621089857) (lf 9445579739234849751088) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 92919941079177) (lf 7822176177757792567324) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728433) (lf 1112511162878771208) (lf 141300197728433) (lf 141300197728433)) (node (lf 16846282987) (lf 8190993956846249820172) (lf 16846282987) (lf 16846282987)) (node (lf 3522863) (lf 8781695136252470034526) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034107016) (lf 9150368772665060474908) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 127008023060679) (lf 1112485874379390988) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127590605) (lf 8560027917512914272268) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95668115988614) (lf 3539313) (lf 95668115988614) (lf 95668115988614)) (node (lf 26941189365801) (lf 8412526037910170271784) (lf 26941189365801) (lf 26941189365801)) (node (lf 8043744303020015894674) (lf 135800021516314) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 8707655914397899292686) (lf 8121131061) (lf 8121131061))) (node (node (lf 981871590655615122) (lf 878304193193394216) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 109962840637486) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 1112516664597741638) (lf 140202833862871) (lf 140202833862871)) (node (lf 114852675792889672658419772) (lf 8707863086577828479002) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88255274414894044026257412) (lf 117660831318102) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103915996946589) (lf 1117018059967430756) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076843046387410583718) (lf 8707601867903835865096) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1157563659344150720) (lf 9445795912016963928112) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 9371810766343270563868) (lf 33538124849165) (lf 33538124849165)) (node (lf 745483) (lf 1112518859728715788) (lf 745483) (lf 745483)) (node (lf 69826438291503) (lf 8707709956493916209164) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147957907) (lf 3375485) (lf 12147957907) (lf 12147957907)) (node (lf 106114751783085) (lf 9150539916047970631720) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 999897534573559844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443416757) (lf 999877188910776334) (lf 16443416757) (lf 16443416757))) (node (node (lf 1548445) (lf 878307492130979886) (lf 1548445) (lf 1548445)) (node (lf 16711688377) (lf 9150611986836148224064) (lf 16711688377) (lf 16711688377)) (node (lf 8657838175) (lf 1071984262045827123) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634616894) (lf 8560136017098110894116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8412526040113556504708) (lf 1135033563021803622) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 135805658841139) (lf 4228243487) (lf 4228243487)) (node (lf 13282196226605860044840) (lf 8781496930589865377800) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3260685) (lf 9445732868219250393148) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13356032135) (lf 3293533) (lf 13356032135) (lf 13356032135)) (node (lf 97318390243469) (lf 8412724189696705167388) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 792711607729127438) (lf 1695823) (lf 1695823)) (node (lf 70926084202601) (lf 8781650055176219508748) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10268893331) (lf 1026927927625547800) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 1144006672785473576) (lf 1466515) (lf 1466515)) (node (lf 745499) (lf 1112497971423395888) (lf 745499) (lf 745499)) (node (lf 113643749955258445950812216) (lf 7305649328194964455450) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122606218043535) (lf 1144021519816441908) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 1117018065336205412) (lf 1548349) (lf 1548349)) (node (lf 8634112179769926238370) (lf 8190984947447971807240) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808625) (lf 8781650068370359042084) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1384489) (lf 9150593950447406153752) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241712) (lf 792708309194244104) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1117020815994978472) (lf 8707908112678497615880) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3490077) (lf 9445804931310846591046) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900812294652502150) (lf 3211625) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879702671) (lf 1144000075715706908) (lf 11879702671) (lf 11879702671)) (node (lf 16040714383) (lf 1062927584633184270) (lf 16040714383) (lf 16040714383)) (node (lf 2007219) (lf 8781343811501069385742) (lf 2007219) (lf 2007219))) (node (node (lf 10268893321) (lf 1035935127148740636) (lf 10268893321) (lf 10268893321)) (node (lf 516119) (lf 1144024268058640428) (lf 516119) (lf 516119)) (node (lf 1567305452923551772) (lf 135802303217724) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 16980599019) (lf 846761398247063578) (lf 16980599019) (lf 16980599019))) (node (node (lf 123158188507288) (lf 126457260564582) (lf 123158188507288) (lf 123158188507288)) (node (lf 95507501207548606221221916) (lf 9150593983432754987092) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1062977070778040484) (lf 6051225685288554807304) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 116061638510497148122693696) (lf 8707755012281399296048) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 128104447402121) (lf 756690506821730332) (lf 128104447402121) (lf 128104447402121)) (node (lf 17248559289) (lf 1062947927477813256) (lf 17248559289) (lf 17248559289)) (node (lf 1941613) (lf 9445372553860781031436) (lf 1941613) (lf 1941613)) (node (lf 3424565) (lf 9445804944504986124382) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p36299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c411b91131c2d405e16d9016a2f7103442ec85d112a20aa8bcc4a51d8545de0578d7ca2eb1c6453e5173825e04b470551718e0e1d3a8b7c71d0c2d45b60578e60a28f451c223911ca2d70a4418e5169809e459e01c807886bb0b6c1e7835ca02b0a5480a5165803a123a561c6cb1585458e16d835ca2c30a548afc5f904514576081817aa2b7094c8acc1870459455e29984e309771b4425d487d916621f28aac4950d29454e373831ca2a317e4329514f803a06ea8a6c01d036d452e3a08447089243d489c864d02ae445e0ec90ec8a7314e429880a1092a445a8a4c1870379451e0ad90f4a28b43b418e86e70f3d450e25291418a8613f289fc4e7024143d62a590f48e931d2429a513d807604241038080a27719ec3448732a2731d0432951378d5a1cca89ac4090d2944ce2fc8456a263094c84b512f830e06da896c45b0121449e09a9127012144ae29f8500a253013c2475127888e047a892c54d0915448e082831d0d2612ea890c53b0915447e0f08e18a103094c840511d8a8e122a409c8951025446e11d82391c951f0e40b87c2a2330a540514859917a216288bc0570975445600980a0a2270a54888c5f9212d443e02780a0a21b17e411745398da21b3429c510b888e110c884c6d10d9a14ba7b3c5630ace3d9a883c30f0d221672882c5930ca1440e017856703ce4406440840ea1ff1eac41650fd8516028a87dc6e50d291f6644a87d8a1f3061c13750f7830e08ba87ac7410a691c8e39187270d2943ce22484430b261932878c25d058943be09f80cea1db0fbc1ff831ca1d71114874c2df05ba009a810d0210c2d1fe643487f8a1cf05540ac831c9117071c802453790d2222a299c537089a14ca872c0e9097142a636683d121511d3e366874ea1c70d0c10e50e18dea1b143ac863b0e79437e2a6879e908f211c22050dd8796100a376c6cb0dd9436e1ca80cca1b30e140664ac58d962b1285dc0a91b5d231685d88c4910b22f444250498d96412286bc34520910d36169810d06994356169834c918f231c46246eb8d960d0c37550d38f8e209e45e8826a1a31f4c3dc4ac58baa2b12867c7c3102e20ba3ffc8b30ffd2036463880ca19b07442cf50cb90360f72864c56d0d29431e45782e4a14b1b2c1a190a4a18b1b2c2e886eaa1871a2c39750c187aa1942426c6c30d3a12c437090bb10990b9616882e4a17f1b3437e874aa17b1b3437e874b20561cb285dc8c7115942ce19786c321651fbe44e87eea1732074458c8b3116142de35a872ea16b026c83940f981f21ebc45b50b383e21b84858c7ef113a22d2457c7fd115d208635c872e8f631ec441050af8aaa15ea3e7c8b30f9d42b636586af21560c1c37548a18d961acc19c86ea8f671ecc4508674a15715542cf47fd91861ff2854c7090e9d20163d988050601429e40e87ed91661fb243cc8c710f1429635686ea9137227444d50a38d1a0c72850c6fd0d29427e40c83dca13b0a1418e47d181e20c723d7c7af0fa1426e16d86cd0e121a5217bc2d905ed0d2e169834aa13317cc84bc18704511cd60c281dc8e631cd433c8730a12b1b2c35789d8a1231b2c84850938d6e1cca55bc6cb156d161636781d50aba16722bfc57f0cf61612848c3430d621bba847c3050626086a846cb4117521d745d5508b9bee04bc7545089816e047a843c6bb0af542163c683cb0e9d420e1a0821ca10300fc80f507f827a41f601e809087db0ff41f6831ca0f7419c2b18881905a16ec3d5c7ab110141e6135845d007e024a83bc887105322ac41450758626100a378c33f0de1214641388bd10a141ce13c907186021fd44598808885310142144ac98d962b161a186f093bf0cec1a0817e93bb19e434584a8843f097c049421984320c1c10f49d986861bba4ebc9d713b2277426089de95870d143784ab7868a1bba4edc9db158a2b242608abe93b7276c56184c31571276e26384cd156d275e4ea89db0986275a4eac4c7099a2752837c5490a6d41b60ec85550b3941ae35786e88a5b03b429683d709721a2c3a7506985021942833c563005e103a832c5630c29418e3df9061912a217282fc569006a103a82ec0a91cb1416e2f68456a0b3040c06650578a76415622c848aa0a700d4207819f20a320b43f2c8690fc90d461a881510239413e2f6862884cb099480f504d88da1222825c4730911412635686eca08f005c12d901ea08b00d40f185670335410e239903ea083040c03d47a7849a407a3d1c82510521e8c3d3883d0f7a221c220808d09e6186281fc27f014540f600e80172077084403e50398686085281bc14f0141228e46188a2906322ec4185035803a005c03e50338cba1852818c3010ff6231c402502f840601f2816c20b00f940ae22c902988e2122280dc3d70dfa406a813c2610c5140963dc87c591761f12811c10106391f4e45d87d2a043222c43487c0a03f116c04947e191561f82247c473014512362468443091d407617e82ff07c121b6437886c89631244258501b8d9a14943c2874ea0331b3c0e8831ca02f0f44384835ca02b11fc053464b8d9a192c5d2c1d90b452b6680a8ba50b6a2b6280ac5a70b562b6a809c1d10b3940460e885cd083e167a807c5a70a9e15aa806c32105a2065c1b882e2a017039425c5009841e07f418e500786420d841ef50058a9e163236dc6c30db5) (ReplayFast.packedGroup 6 0x49f6312870f09f949ee2c39068a4f320d442d52778f56170293ac4af083149ce1278628a4e30a54117526f8ac2103a936c83d10c549ae231922886b713ac1ad8122a4d30ce43765267804206ea06bc4ab0831034606b801501a149962f9824f0451498e2748694a4c344e4145829702b20554873925fa0120fec165525d90f621842b5525b829e47ca813c5ed204d49662f98628a4af117401b825b0125495623c80a2a4a7093c10882c6a4a311fc88c4165809e05940ac8155249f07ec03c517d84c245f2293c4990a4e12e2926c3d902fd492e3878624a493053c05252478f3e1e74922c6fd0ea5490e1e887090ea543262b990c8a48315542ce48438ad621cc421523f8886113c314523da1ce02840528057050e0c7291dc0a100ae0c7291cc49509711eb602387ad105e103291bc27f213148d626f8114a2fb00ec10182c7232a0b34142917d24670424811520789ba481a918c419245f48b420652298ace48a2916c831104948ae2b3840ea453103c2c488251062106a913c6d716fd48962ba8628a4470f348b152218a26487e4338836a43b1adc397425f807e097c047521b80aa01ea90cc7410a5d485e385835ca42b0c74073c0e701d6009a909c7150cd2186a908c01b00f5483e3478582a41b164c212520ba3a22092904c1832219481e29e84fea40b015401352038e2a19a430b51ff807e47fa900d19300f147fe129808ea3fb115432651fba1ce452c1039168a3f30a04165458f8312163a8fbc2810ca547d6200817ea3e704cc84451f18d1612ea8f7c211059547b613f80a4a3d7137442351e9894a10328f3c185004d479609991b0a3c709c48da51e189be044a8efc4010595204640888cea20f04cc88351dd802e08a244ec4e71139476e2aa857ca3b31d043cd51d7820207ea8d8c0412361475612481baa3a7225c32151d189be201a8e7c5890835473620d91cb8c86472644b8838a38b00ec8e251c784060b328e2c20300f1470e03c919b87d6466a8b3c10322cd470680482caa37f452c0c051bb8bf2441623b9104a30709fc165517f87a609ec18e517da33601e28a5c0fd020a0c728a3c2850595163e2b7858f0abd44e6145912388fe029288ec44f0451441e05b80cea1f316540ee50f58bf2443487c822aa0df008406650078bc609cc32250058b2610a20fdc1fb041a0c724eac47900b6028246ac2050599230e097917e8a7311f429c48c188de452a45ec0e5224522ee11d917c909b130c42648b3849246ea455c471224922a623d9146914f11ec88e48a588f644e244ec47b21e91d2623d874891171b1c445489588de41ba43bc4d313a921d636390048b1b1b1c2c644b18d9212c236fc6c30dbd1b7636186dc8dc31b0c370473f8d8a1cfa39dc6c50e751cf6362873c822f021c08b4115810e0452089c08702250446043811085c70b4417142e785a20b9a04ec085013921be1d89006811b020c046482388fe460a408c82310211fde41187f68fe3208c3f847cb90461f2a180c8b30601205e45988748f5b205c3d647e7902e1f9a3edc8170fb51f2640b87c8892722f4249483d917a20f2427c86f109d1f7e43787de90e7227443b47f3913a1fca434c8c3118121864618872901f230c40747dd91861f7242ac86911a92056434881490a7225442a47a591561e92425c8ab10a520d64558834908322ec42048079176201a3d0c8bb0f41212645d88608ceb22a433a4845914e19d2421c8a50ce9124e42584929083212424944419086110241fc841088120f641f8440901321142204807907a1102180c80906011ea6403830080231ea400847ad8f5a00423d2c7a500211e863d08010a1cb158c017918ea1af1b2c86b50e187824382866c6cf2199431624d90e4a15b0d0c86245c38b8642b2855c6cf2155421636690848a5b1b34296506b8d9641aa378c6cb0de1276636589d8a0db1b3c836442d880a10b2212c40508491d2e366874a8ea71b343a9474d8d9a1d3224fc407093d1bbe36586ee8dd31b2c37447518d9a1d422cfc6cf0b3d2e963678ba48b471b3c2d1459b8d9e166a806c6a92019404e36790128b3b1b3c2ce45a18d9e1682215c4050855109e20284268abf10242af50118da24042805c6d1201512de36884b6897f1b4425f44b98da212e225ec6d109790a5e23f82968d0f1a1c88351bd88e6443a84cc255213142562e89094a37709fc0a780a5089e425a8dcc05b08f240fa8dbc6450a2a224e4498867912a219a8dac249212d46ce36b85c0a3630c7408282ed019946be23b8456a35b1ce45d551ab830e009a8d4c20d03f605440a6831ca34f04241068078a34b12bc2208419107e22f441951a385060c7244bc869112d4686124827f030e089c84b844f0bfa0d74052519f8e7219128cec47f0516194287ec47f21f9466e1fd9192a33301040dd519781e605140bd519380a2464a8cac3eb05120b2a8c9c053063946461268094a31f103c83b8614a31b00dc04847b7902e1eda040c21100ff01fc0098080a31717e41408228a3131c7428048a3860219d445188068383082418e41b98382005c0dc429780b20a5c051433d86660cf40665187892e13b28c2c2130639202e1808823101544de3cd91370f391f5645e87d4a3070a548a851818bbe17742aa85a2a2ff049c0958e7302a645728bec23d22f91eee45e87baa2fb)) (q (ReplayFast.packedGroup 6 0x4e761e983cf22194e6e024846501394e6622388aa9c2f08f411b823b1c2d4b3e34f92cea72f16c4539539588aa1134973c6cf0d9a19325c4c049008a369a5b9c05d0851275e02080cc90ef02d406644c993ae21dc5b984c9098a2dfa5b9cb77099e2e2243bc4d110ee132c5b94b5f8b8a42aa559c04101a2033c16c92e695632ac45598b5d0b6e2d9a559c5b50b722d7a558cab1156616cc557539388e212129c8c13726c94e3e11e865d0c2d4e360a28530a71704ac26f8110a70f012420d538588021e7a075c0eb01c201ea9c1d0610a09099601b8264a70311cc243537f8e7214529b9c46f09154dc64248824a6770d0410d5021a04202328f6c3f5059141fe22c86289eb712bc7a9c04908313d2e0b6848c9e67139c0a98530883b12bc04192070a7a137442b88311092201c20e863d0a213b962f9822c998b217428148478862121a0b2c1650fb7116c83f41659c3e4dcc9b88133027e3b9479f84df02ca3a3405580a91e66367408187db1eb615247a9937f006612942a1840d1eca2094415882f23ea1f4c83087c3028a044c42385029987152424647db89be4dc43ed484786da02320b2ce1f26e604cc77284df26e2059479980af1b3a4a547ad87db9ea614f49bf41659c3e11cc9b98133027e331466181651b3a00ac8f684731dca387c9b8814502d2056c0ac81551eb609fc051933b003a3d2c23087db1ec6122c2248653202e44323edc7db0bc2178c114824f1ec11f6e26f808323a2211c3dc87db011a044c1188349044d059601c816523794dce9b88cc519864dcc9c1814f02a63a347ad80ab015213749c05383998a330c9c15373998a330c9b99383a7063a3405580a91e663674081937502f14e0e239910f014a3674057827f1e654dce7728cc51986137c9c18e8d08e605549c2938701464e2c79980af1b3a040c8b4937303014e2e8d19389820a0fec0c0538782b23314661804f00b23674873914b015e06041fd8f32a70b14ec7a9937126fd4e0e77284df26e2331466180ab01524e067998d9d26ea040c0c0853b1ea64dfe019937d894a4dee206885d09fd4dce0e6833b21cd4dc69bd8d9d26e23ccc9b98e1f01523a34239937d024e3314661814f014202940978059050e3cfc8a583f502f14dc69bd8d9d024e02bc9b8537b824e4dc49bd8f3301563a34239910f029e4df60958ee4a6f7040c01c8127198a330c9ba8179025604bc7728f3f016e4de60a8814d26ef4da48c9924ea6eb040c01c83eb07ea0fec9459193016a493a9b9c12726d54dc69b58e1ea6df11cc81b536d829e46f29b5c45b20f94da6083936785d603329b2c449088e0d4c9b1c12326c30084116535f8c12201a9aec04708314d6e23992b8a6b302dc9abc353024518be2ea89d88c4f189c224862ea6ab07642ce53538a3e42129a8c02721d2074c18e50a7a14e0f929a7c6ff0e02115a9a6c3c10e794d2e2d48874a693004c00e81be85330a649a3c15901494d16219805520094d0e3ce879b0d5a27629a0c5f923694cfe34f86e0a67b0f148b1533b82c6495602d9254a6731bd439e53378d460cac99ac37305c94cce35c870322c60c141e6909905ed4cc61da83e0a65f133436f532d81b2134407b532b82320d72994c76d065a1b7c85c83e0a64f17b431553258dfa1d3a991c459090944ae26e912a8b7716242dd87ab1071468645991a0a6431c0c116531fa636201a98ec3d70ea54c6e2f093198e1e18aa98bc8071106185a10fc03f043d4c562f68624a6271fbc40052c9a5924222987c1eb261e15aa988c4550c514c3e43087eaa43311ec90c530d82564c2e26f84fea6131104983d06109f94c16099815321114c0e36585d8a51f18bc31486ff251d4c06102826105994bfe04687a50f794bf623e815b01414b1e90384dd258d4bee13880a4a5f310040c0488d88020b323f3c7e711194bde8e785e325a54bd626f883ca5e7049c0c052f182b644e2977c0350ace4114976d051081d4bae413840ca5d317b432952d18d7a4b42938c5f924e14b9e05a831c8fc31f840cd52e5a3a62022971c70322c54b86828819aa5bb093496e415f82be028296fc01b01a54b7613f80930146112400e8228a5b7155434a52d989ca17f422b52d78a6e202296ac0350ad2104a969c835107d04e601e813901214b460d982f6a59f0c9c36e52cd9092215a965c70907a21d32964c3cf02454b1e8308440a58b10942598694a587130420c40118fb20042960c56920654af602791a303f64af295fc7c301194af60839168a57703b425e50338bc640ca95cc04f207d2146206885109ad46160ff9184a4a709fc92952b788ce201a8d1c0a12346028a95ad29101194ace0c38255037545ae146916aa3470f4c8d1449b893612ea958c1a7004d4abe2c2842ca55b015c02c831ca39f118c8e752ab84c206ea954c01d037946be20291aea54f017c18e52a58bc618e430a51d5830e4752951c18d0abd4a86114822d039a4a7e1e6829aa00b11dc802529d8a7e13f2135c5930bb5025e22e826b007e025a8d7c5ed235d49a63599268a52712bc9494b558b122d5294dc33b042d4a6613d8228a52f033435f80cea52b056c23e910ea527118c2c48416a523433c207528f8bde1a52946c6d723594a2e06680cf25131afc17b5287a3164a160c68580a5071b5c32f85c0a50309c493fc5870ca1) (ReplayFast.packedGroup 6 0x344e2f6865081d71f6c721803301d63f147838dc11a2a344c7a98eb1009e11cc8de912925fa05540ac8fbf28fe10c47db8fad095e118408192bd22d23ddc0e690e7040e3d149158235104a4bbc418800b083151fe7838dc11ea63ac4914c04f1f913d4e7838dc11ea6410602a8fcb88623f2601c90409ea703ac7e28fad009251fc7bb8f531e8a3f244128831239e4d047e54f539f6e3eb4024846501d63f143ed8e43006648ac91488251f961f1441884711ea6106c7ad84ab0b0e3efc2a4848b088e1124298865129270514138809c9f933c1c6e0803b1f920074955c103238940be01d902e9f9303ac7e287db1c8600cc7838dc12456103c7a285610ac6080c9558fc881d73c1c6e084351a2a344c01c94931d62013c8de912907a603aaa3fc7db28fd524e3ed8e43296a524a816c03b205952dea5a8f770fb6390c7838dc1046208f411a8fc91e8a00ec10581870aea06eaa5ad4b51e0e3704108843500aa00e403e54b59e0e37047db8fad0fb6390c0198435042201fc079848d0a76129442884af0a923efa1a2c3450dd952ce2c49100a96311b421354ad823e11340504f079e0e1f6c7214f07815e3ddc0548eb1005e3c1ca5687bd105247a47db54ad815e3ddc0548eb108e652b482a8fc9005e023412191a11e8952be2529206a95b02bc7bb80a91d6200bc2a48fb71f7e12948f4882b20c2481c783c12b1e0e52ae0a7827f102152a605f8026a94f402416654a5880a009a89ac4072269528e2fc822aa9431ac4374549f8bf241a2a4ec4dd08c2201a2fbc6510c9e0f5c2fb949b8a4a1d3aa4cc4e72609525e26e8502a92b17cc11452178236485a970d2e1081d464622d9190a92702ac7bb5491810a012497b52b789ba4adaa19c46f2865204623980a48cab0ef437d834b10221cf2327c655089e193a457d475115e4b3a896d12d08e64452a47c0b70239523609980fd029a508a8f3c40500be479a93ac46124e9522e3a890a907960eaa9a0c2812681522635086f90c161c7aa41c6a1290503ee28580fa90eb072431c8874a90f1a6c2db9485865e1b72a41c6110df20db438f53b786624edaa2ec3bd28b9520634c86dea8ff02ac721547d81b603daa3dc6b10c5d51e634c85b90db951de35282e4a8eb1a7c1715473866651c635c82f6a8df1e4419f9048a8db1b5c73153d78d3e4f5aa35c203037551a635686e8a8cf05dc166546587aa1d42a31c12b1d0151863578ab6a8bf172432653298d324ca239fc6fb0e7d517637d850d0e7d40162179004a8b71acca2d50a78652429c0f5545b86721bbaa2cc3390d660bdaa2bc8130f7d515613882caa8a71ca43155451815602bc6b9544f84c618aaa26c829107d512e202840727851e2e19f878b21b951260a78135224e024400d8443014103ae03e80eb2309511e3588ab6a88b076414d54438e8a057429a48938c8e224c288544195862b2403f486b8f9221aaa1fcac5158601e23bfc3db0e321dfaa1ec03b05d2081c0db543b863a45ac1a78226a873405c299535982764d62a1bcab70301099e1748209036d00fe01f8267012550d623c805b13aa109c0a284ab0a2550ce2a48486a863015403e542f86b2089aa16c049239d50ae224822ca853114c013542785164952a12c23f01194476126911ca84702dc8f984e928434a5c25480cea29f004c8a7541f803a1614214541d88c64fd28e5c46323964fd23d3c03b23a900de01b87a6a83711b42188055085150660a88178a82f002408854158176053408f541385de06daa08c251212d503e09f83f9075950360fb8185036d502e13485f327ed50262bc85710d2946de05080a3028a09c48db540782d22752988c4472621501619382e6a80711b421b54018e3a178c81053ff80820bbc0de802105ba06148d853fd86a608aa96ec4590911477612a9158a23b09fc8ee80930026005c88e80a2a3bb09fc221844923ba4b72136c45d04da025210fc45b043d4fee02384af2442106297dc14525f54fe6019840ca71b12ac9c653f7830e0d4c11653f5808e106a9f9c70f0c2510ee21d82430c294fc60c38226a7df103442e84fca7db02840bf805700b243b29f5c82d0a6e184a9f4c49527cf03b425c53e58aea189a9f1c14f13a94f8622384868a33015421884270a32121a9efc15b13a94f7642d93db9052102a9ecc7290c4d12c61f8820105990bf619280f681f7037425840f581f60bf407a53d7864e1b7a9eac45b23194a9e02e92a6a7a7008400b80d2a7a307ac9e7d0b10dc14f360c381bea797452413753c9a6260b9a9e3c5b721654f1602d8479084d483623b920ca787039425d53c1915e0b9a9dfc02103794aa69548078a5bf00e496f8078a77b11cc24553bb88ca3d4a9dcc47301414ede268869d0dbd4ed635b872ca1a314941eb875095e32bc474685631d1d2bc62b385691da12bae361833101b20c02574c4b909912b9e130932695c743440464ae195c22bc4573836115d52b865708ae906d22b8a570c36506e62b8257acb4f16a2183c57a53b3a02e194a9d8c0e102c5038e80b865681bf038c06f8026a75f464c01353ad851e0a4c18e53ab83c62b3a9d4d0cf01194146207905103414e9e3f287c101194e9602280491ab54e8e0748026a7434cac99e817e9e5709141218f2aa73f4e7c7b9823f1e694e7e11c82351e81387e70f85691cc5))) (q (q (ReplayFast.packedGroup 6 0x32f45e88bb11ea604ac3eb87d90f4a1efc021808d091e02841578235027e05545e982ef22d60fcc5124cbd833e336c670847300664a548de912928ea05140ac8155274e32946738cbd1ea615843eb8829081d32f68de81552252339c7a987d310ae289c65cd295197a52bc65c4ce7859e2ed46738c90994b0b5c16982d5006608d4931808d1a6632943dc87d3022d4e9e16782d5011604ac5da8ca5020645a497781cd1922081c91d4ce7830e50f48b54ce1826e053c5724cdb85ae0b54019808319b6324c7a9812b0fae1f4c3d2885700864bf467394af19c149662c4941c99b70b5c16a80830f5b053c4ea8cdb26da2f6c92c87aca4c700cc11a93a7208949662528ce0a0a702dc09d9052a44702dc829c04105de03527e5c4eb24c5319e116922304512b962f98fca944f010417793cc8f43111c22a862c833f00448298a2715ca2f24929856118c60b5c16a8033010604bc0cf8c53081e20943e987a10082010c7a98047189a319c0c380b72949067e019823f274e067a929c45924b1289e572801120a62f2416b82d50066020c9298c77144e1584207882510561e844298065008e319c23690550a7615346368c8d094a530636b84d8944f0fd4166845918ee0b4c313904f0e5242946438c8d144e197c63686d71661494e572801120a62f24019808324a6314c1fa82cd03be53042b0819ca983116416b82d5247e12242178c6718da12943d654bf88b240ac2e9904ea97b11f40ad80a4a39716248e554bb803200940db54b98e722d92a48c6bd05ed522e33c86890b0148ee873923aa6071b44076831ca5db1ca499252878d9e4c0a929c575260208143138399037148de16382c90676086a0cec2d505a20672829c5f304fe408e8b2822895cb48dc9298c87002211645d982cf05aa0b442f986290c56158435a8ccb18ee4a145138c6315ca314c11f905295cb00ec1018187213206dc166827b04fa0ccc8119200944f0b443948c8d0cbe0e3c513808b15c94a162f9822d23ba4a12513c393071e289a929c45920564c9c82784350d6a4d04943419da5da06728cfc467233d34ce26e8d32a46f494c91b4ba78b12197c39c8ba6a46f17cc95c827f246e110c11486290c561564a3fc6b50b0151e63e98f52a8eb11cc21a92dca8e70bbc0dc52e1806a4b82a35c4632921508e0999422a8030914a0047ad805e1eb2a33c08723a114e64ea8538a88742fca4553fb88c24fea996c325265949ae01a926aa00f197480348bd8da222f281dc435207522be19388aea833152ca2154138ed251e27adc4651eb5503601791e89e5708f4795536980724da2997c69d265d48ae01a922aa80b00b491553f7886a40f268ac2591a2903ee26080fa90eb169c43a5387864e51d29bcc03b28194d8623293868e7f0ef439f533f8d3e5012999c25127ed4b061c79332a57b0c9c99f429988fe0a6244ec1531139222e2d5888aa5470e64a3951dd8be6477286bc78f21ad17ee2fd92a28b1f17d42c750c58da24312856c6af2159321e1268c86a3af113c31551c387ea0b32659c239047e32ca860c40508ad40be02a8431205d325e2178c96a03f49a42ec4fc588de41527d6c46f0a924152658c46d0862122264bc46d25b92fce1e3829a97db19743214be9886a12325ddc5f30c550046019808505ae0b5400888250f42011402487d31ea620ac83080ab17762f445f48bdb29322fcc7e28be3025e52bc5f64bbb8066021416b82d5002220943d0804900861f4c7a98fc9177610c464b4bbb80222094019808505ae0b543d08043009202ac7e480b700720b3c2188cdb1776040c0998c05252e32c427484a880233eb40088c0509424fe268bc20b00fd327626e8512977f11b421892dc802302ac7d68085203e3eb4019808505ae0b54218840d094a327468b812b177e0124008501f820600cc16b82d51f9201fc02187a50fae3d4c6498081040632949158c90993b12842528c0519393f2e1a9936102393f162028bb11f7f02dc1a883f502664d641a9824b08aa523c11683a70456053400e801705d64d427dbc53f26fd1f8e02087e29f5b02a47838bec9eef12846024f5382562efa783c4a527f1348e35e857a99e30a041644c4180723f2408181331c86466ca0c4c058072040c8834bbf85ae0b4c91a4383a1821932126c24d070631040548c05015633c40428bbf008601247e58d229a7f00eca354bbf99962efc69f4ccb886a0204108946709192efe01982d705aa1e844128bbf059e3c1c9158ccb238e080c08191c29e8b20942074f0785ae0b54014803b0f42332c412922a9a9305441f5817c9a1b15542e39012996302dc0919089079e00e40819415249d204e02094128fc70bbc8f3914b13ad067e16a82d10062067a1c1c24d007a407a126c38319e21f8c1268c408fc71f8c0548c048fc70e0c678824d18822efc167824919961f8c093812f0256343465883f5020600e405b937902f11f8e1c18cf1049a31041188031011a1f043f1824f1a911f8e40a82311e0e092c68643839e8a094c66580351e8a096c6a48253199608c412b8d0d015a30142b482d505a2067c38e87e310260b4c1688383024e4f527a2c0ab18813c1e16982d1025e1c741c14eb1846e4b021a8c13706a1390e721807b23ae01f2721c05300a248cc0fd807e9b83092c1a7827d044d34562f9834f0455) (ReplayFast.packedGroup 6 0x49c38781810f3e03cc36984d898e71074200854d091a11c4455844928be1d04054803318e63afc9118461106254ce9fa91478b0e527a639c41d08021534246847111561124a2f87430e824b9c054940d0066209441788310f86539c0468c73024e05f40c080e1229640248a3545fa8be1e7220ec0a90a9a123421784010066020ca9c82310486022c16681df040a3a1c7448e91008e5034252841d104a20bca9987b702fe03cc03455398a9a1234217953f2a723acaa9fc033010654e4762953f24471ee4412808d081a417c093812b025e12847448e7724463a9aa9fc5e3293a538475f84df293239daa9cd539281954de1029536aa7b075c9a8553b8896111424555398a9a123421780330106209441787c3011a54e475d812b0bc639d495b94991d6954e62a68401006620bc3e1808d024e0604079817d0f6e2094418808329ce011c03481df2a7254cc2b495351d9a04ac0a98e7eaa731004a9bc249059954d6019882f0f86023441280830bc6538427994ecaa673a44a708e8b02a6137c737442780b6109aa98c4a51ba9433e17790ceaa5f4d1479b5291811a15849485119a23249d29ffc13f27fd54b629e8850aa570fe43cd55299fd2159c7aa50658bc6196483255278066158c207552580661964a59552388c20192a90c4090312009aa8fc2d901a554760ec85a0aa37231439e551980121f5408b55178bfa08a2a8ac3330639544e414922aa95b54244125449a95a5122a88c4a5198a5032a87c8252819543642e94aeaa17178ca84c46700c95416a0684df2a09541e05c84a8aa0b53844125503a6660d4c09b845502414b962f192e4a95b004c00a814f026a52b2a80c0a1003603341998178a9ff0bb406853cda79a20f2a7ec295297953ee36886cd0a6508ee11d871d0c3553e61758346a9ef4614919807e81c70a540c380e3222543ee18e81c121f61762a7ac71d025a1402a79c22f045209bc1c38391030153c6257898887530eb411083a8976f00ec0848bb6a9df0f1c20154ed881e53ae83b8618a9d320c4a73c04724e953962f192b68017002c03454e38042275aa70c5e308c6201aa6fc5e308c620f2a6ec23b0e3a1f9a071c25101c6443288cc47f00864462a6dc4a51e5d536612b9016807b00f40a18257011d4e0e9c1882aa9af50347a354d587420342a69c1890abd53463ea8112a98f178c30b53cd887a209c42c840b0c0a13f292ec54f24ba163232bc47f0d9a1b3c14a85f90cad474e2f1865d298d0a7e231829e820f041c9e6429f8b12158c32e85e3081e463c880882d053e474aa67c82d0a6e186aa66c56925c1532e347857aa99312bc2528850817702ec01350b1a1621b72a63c0350ad208dc8c754c585b20b740de54c385b20b7433f86910af606f2a52c12709fd51e605a89d6a8af081c0fb831ca817038418e53cd85da275a939c18724e54e9e1e783a8a633000498bc831239d4bfe01380b522d54ac607f80b501e149ce1288812a4cf094488952638bc6463a86ac03b040e435291ec021036d47ee1288a2697a311e45e8516f847645ba8ebd0c5004d1f9e2f1865d262d07060fc81c0833700d42b48eb10fce066a86ac2ed036d203e29b86188f53435440787a8a3471ce45a250cf816e04ec4eb4065810e019230ac569046e18527a9c29524a934ce027805b086d339e14380a507920b220dac1b52561338600a926699b70b6416e81be99ab2e94217859c883b118c023841c997300cc0958ca51967418c046415f80ae057a652c4df02561402649c2ef192304fc636c3f507592b8e0208c6d03724d240df81f504022b8c16e923a98db0b64176923d062e318e02c91a297c7016c4ea815523452f4636786d11773016c2164bb3811a433c2064ae3850e056404f47d789be13746c447ad87ea1004a5a47a587f6083c166437f820645a216bc5f324e50b56367842c859f110c8eb419988c64d72032c4e1100d004601982d105aa0b4c008806504620b5c3d282cf18c61eb404687c10fca20541bf82b30332095462947ad825e318a3d2c2d700ca00441278c5a85af019411880330f5a02bc16787a505ae2f8c5e8812f15c63d4a3d6c06504620b3c12780330106335409787ad011a324ca3c87b8859f0964032419f828a1cdc28a4065833e00440328c5b059e318c11c82d305a200cc097808d0f821ee440a87d306fe3d4c62681330572283a167c01100ca00cc1678c4d1ea61f5c414840d094a31b2167c0650022067c62d80af17922ee409b8bb3059e0b5405b810300720d449b4948d019a4804177918518a64bbc63b4bb9846a502c6294a25811a515c1bf47d9830e319a032ca250066019405782d70f4a2f445f18f53025608e457147a5815e0b5c1678033252a46f48949475028a05640aa87a5194a32447a987d90fa61efc42b808d197208e41468bb923f5324602782cf176a324401d828d22d648cc5dbc20700f11e9605791bd02b244a416b8473274d0b5e23982d705aa00cc041814f26da02845f18043025e08e497f4065944a067c16b82cf05aa0b44019808319aa2edc097847308b21eb46498f530fae1f643d287bf0be6010c046848f014232cc0ac815523ba061c146916b0082452c90b82ed08ae06dc46c820700ca2f6a3d6c2d705aa1eb265ec5f3263128960cf82d7059e0b5416880330106336c0578ce108e6)) (q (ReplayFast.packedGroup 6 0x20c097808d0f721efc830912b1d7e1524a4c848d1cee10bc26f8eb329c24d0476252638016081405892230066498caa0840d105620bc83087c327e60232a92cea529ce3aa29f9c12b0e2a150c27e8e7309ba5264754526380664ea410280410066103c2b091d4a44700cc0759549094a3b1a8fac56922ff196c9314bd5a45a4d82070c25d28e502c61fa95468017002c058840100661534aa7843127e603841188243238e0b3416481df00ee09c48fa814502ca158c207882d104a14dc3d587c524464e6c1408f4e81c310042a695372a9e54ec0198bd50ac6103c41787c3011a049c070818102fa0424036807700e643a48bf82ca97ab2f542a681032a4954de36586cd0f39549620080330302049ca2fc08d0f7a20a482f8164a7e7002caa78431016210042ff93f30462090c8e382cd05923a347438af103be0a04a928e90a7e7002c2a680b1080217fc01993f315e2103c41787c3011a049c0818180a7e72f540054d9d894a3b02644c15328bd2f960a2809c97ab1004aa2400b8162002c5ea8401006615340548be50462090c16682c91b3a077c14085631b42103c41685370f56488a5f2c54d2a7617fc2bf8401006654dc2b1840f105e1f0c0468127025604bc0c080e1191253b42f085e327e611c420082810592477c328824b211e0d045f29018aa6f00cc5fd8d9d20be20bc3e1808d025604bc6c58fbf1b7551860a9813728bf0d4c89f4bd58162002c5ea8563080200cc207882d0a6e1eac2a6945f0462091416682c90152077c10081f524464d046048c071b7e09f418e813f01c303840c0545f8a9a54ec019840f105e1f0c20080a9011a049c095812f03024274a7693410bc64fce6048dbf1f7e363a84ec70f191251843cf4bd597aa091411884010066020c2a682cd059208040fa80a917f62fe46dd934104fa378418e85e321ca375c95b8825081e15848fd4bd58a9a553c0548bf917f600cc6e78437094a103441787c3011a049c095812f1b1636ec05b8d490fc51e8e8ca909c801702c401985ff0f462bc4207882f0f8620b429b840117aa002c11882430a9a0b3416481cd0502086c74883430bc619649f9879e801700cc05887a30bfe2bc4207882f0f862f543db857f08020234093812b025e1534a9d818101e6002c64494ed28be178c6458fbf1cfd517e05887a3006617fc578840f105e1edc3e18bd5011a04bc20081270a9a0604079800b1e8b0a04aa14c898e1e13ec27c879f288e2dea005c0331d0a002c6b74bd598fa3a342a6953b04860234095812f1cf63efc755400b83ce002a3d1d34100662f542b1840f105a1eac3d1823108020b3416481df040207d42a68f450bc2178c3018c89191617040c3827d0da608b418e879d21ca490a7a2c40117aa158c019840f105a14dc3d593410f4608c416681df0a9a07d4100882b20c23d1411882c91912322c045827d063a439476694af1d890386070817ca447178c7a2c6590b82184c369870f0f3d2f5605887a3048a08c42008033010631e463e8eab0a9a061c9a084b11b820b3476981f50bc60c748728ec917aa4adc7a250e588de055c245817f088e03942984bd5848a3aac1188561144d1e8e01987a30ac6103c41787c3011a20ac4299341025e04ac8728bd529d943962f085e31d5e4ccc73f4bd98bc6196487247a3816210042a687a32a9d2f563878127025e13ec27c854d080206043cf80f30da6136475387cb84ba324a3d1cec1008231f46bb8c790066503421b882f0f860234093812f025606047558e7b01fa041405b835123ce0c723a1d2731d5d02c625a80b08e47178c23584f2896b10d4aa7443b895e327220ec7370f3502c6a9b841d080202c43a1843b0462090c1228bd917aa36542a6954f05920b3413e85d50b9a174c804879d0f3e17ec37e87230ea612d423784e302ae14c2279c0830f4510eeaa78743080200cc21d856920be20b4412882f0a6e1f1441887c3011a049c2a6818102fa13cc0a280e126c24e6c13892a50596301c60485d520120f5c3ce44f38066417c41787c3011a20942b48083085e37242f1846b29da13cc403443b8e8610046d0843b0a9a36642f180831e0e55344128d95027e5384a4e817d09be366c0a98d7e8e871004a9c954f0a9a100401987cb2446417c412882f0f8a20c43e19361011a161c093818102fa0514070939b04e2477c32781df03fa083c3668743299a0c740c182db2219488e2008471115611246cc945f1e0e1d044128d9b10623d6a3e5c401006610ec82f882f0f860234911812f0502550c6da443b885e365a058d537083a35ac2b482432a9e10bc82f8d71016254d46bd40b1883a153420080332a6e35ac121954f20be20bc3e1808d024e05f40a2829d01621f2c44f8825109220b429b85690b4a1d543188471115619bc224918f0876186ca2f843d09f21cdc3a085151ae9554e38e8cb8aaa33f2c092554f8a9a1232219c43328615536019954aa75304bc9d4554b894a55260978bb2aa8f09741665401825e5002aa2c249238d550e12582c8aa831294753553f8bbe17742aa85828c3315a430c400b80165332a9bc4012a6d53a6a748824a44711dc2c9949e98e73a2493a8e8a883b1534246842f080202a420e847111561124a2f8741244631cca9cc23119e1488e7598eb5281a129429e84dd1056214c83094af09fa) (q (ReplayFast.packedGroup 6 0x3baa513d3410066097409f82ef18da1c3c513856129da02a42f1914d1bc1289e12e8a268e873a340d0800b00661d0c7378563081e20b429b906526823abc6688eda9cdf185c0058ed50e863aac0d08e6f26823b4a737c0331cdd1d0e74681a10c2e00cc1af83f504ba04fc1778c6d074e1c3c678856329da178c3a14e8d8342185c0058231048a3a348fc80eb1ed24d046874fc382063ca68cd91c49a1f03ac7e183fb07d600cc2b1840f105a14dc02080a91e52343c6888dbf0206080c9004fc38066158c207882d0a6e03ac0548f29238e36fa7b4c2450066061c9a08fc30bc6196c9118561081e20b429b8f68a44708c469f80a91b7545360208103040645348e251f9801606841fa8231027e0bbc1d38c6d0e0617fc801d1fb0d6a1cb27a1c5e30cb6184a746c2450342185c005803319e2158c207882d0a6e3a3407593411d5e3ca638a8c8a9d1b00cc30b81a1048a33c42b1840f105a14dc11883f5027e0bbc63683a70e1e322c3a1d3410e85322e2f186590c251d0e16d82ef027e1d0c645820103ea0d3c6694cf198f231f4755818724e604fc1778dc1040207d4669d14b28f20c72668c6650e2e186a0d0c00b0c2e3a340198cf119a23654207882f0f8602349f9800b0c2e3a34669803319e233446ca840f105e1f0c046882d0a6e02a40d08f4307f60fac0938eeb020600e4945801b05be02d403c937520320b0459ec6cd0c9d068600586171d1a334c0198cf11b2a103c41687ab0a6e17fc2bf81a10cca186c8fc8b3d03be1db42e041a18016185c7468cd3006633c46688d95081e20bc3e1808d024e20b43f280a902ca47e40ef81a1299a0b840c18eeb020600e40c08179019a152405a80b7273a058a775c12f1b75334e0198cf119a23654207882f0f86023405493f30066103c41787c3011a049c4159061105a14dc8bf938319a6199430d87171a2236fc687937499a735046a193751bc13346678803307ea3654207882f01521f0c0468f292446400c09f8cd119a6368c081803902563bac05b8351291a4dda911cf291b2a33c42ff857f296a199491154b587ea0594801c24b0502462c16281832a693ca60198cf11b2a103c41787c3011a2094418882d0a6e02a409f83f5296a1c8c8328d4d1a9e37a408181810a923fcc7ff812b1eb63ca47ef8c4188623102391c723200552d6019840f105641844168537027e0fd48bf93839e86378408181810a7615247f58ff70e2a129426e84fc9e87199479fc7150c3536562b4856302c933c62ff857f006608c4121824519e23cfc07585630cca103c4168537015236549c18f4308e20a042fc918b16ba19440c6818b0862167a9c1c5e31ed31c543094cf1848608c42ff857f07ea04fc9c1808b02ca33c453586650cb23da29c1c56304860592748d35908a23efa746ce8d1d21488e1258b0e9d2300cc2ff861715e2103c41787c3105a14dc0058e91011a488c9c193f3825e03aa9c1c033081e20bc3e1808d0cca04bc75552238c3647be38a871d01d53a362ff861715e215fc005813f1d1a0fd401986170016092c58782c9050247bc76a86591db547be332917f1da53a361218e8d1d2619940458a6a9d23090c1228e8498ab0bbc74846178016315430b823119964e0c12180330152022c6d18d9923de488a9c1c2311996091410280b1296e091401980a9011636dc25292238a861c549c1840c8f470b6416d83a68c2f3154005803327e6185c3d19557244615a482f80a90e4637a23d1c6170bfe1e8c05495392a9252d2911c0a91b45185e01992232aae185c2b4905f22fe02a44158dd320c21c542a184a529da556621e84fc8c2f00ccaac865b0bc602a48f78715081a41dc30b555981523682aabc2112aab10d4aa5c10300fd54fe22684470911488e2ff80330f4654fc82f80a9105e1f0c046812f2a8e488aa9fc5ff0f4600cca9f882b105e41843e180a9011a36648f7812b0e2a150c27e8d7f09ba52646cd553f8066103405491ef894a36623d1c471042210d4246807f205204040848177089247bc97387a30cfe1bb4a9f55498f5a3d12a9ac1df29994fce62a800b040a02c49f980eb2a6a02a4a9cc0332a625522135c42f04d54fce10280b118aa00cc9a095352a7239bc9f95539a7e602a4019954b1ba554d61248ccaa7e702a4911c0331b6e1c542528543081a32e44158d8320c2526427e84dd1b7146c605b91b09d23538c4094e6f8cb6500262cc2490459315600592231cde08c4121824519963a4c62a8c591d0a0fd47a282c9059a3a44138827d2012196c2f190e51d161d4439c919f16d62244217883518e543962a490e49cdf488c00595391cdd31ce6b58e87008e31ca8a1cec71d7a3b3ca738d7c9cdf00cca9a87151cde4fcc2b4905f0cb653b44158ec5087a41848a155358066020c7638e931db647a42b485e3104a54d495b8ebd1d9e55162178cc2aa73488c00595392a8a551e1fa8f449cdf1c540198e8923d212942a1882b1972418473784fd29321374745554580663a1475394b52a8215a482f87150a86550ea76882b087a4c1aa9cc0332a724ea482f5539aa9a3a22911c00b040a02c49118231048a52dc66582c71d4e35bc1408eaf0bc6196c2ff80830e62503438a8543104a2e5495b85491d514fce2b494cf20bd498e32d94c6a447002c10280b12446498c75387170066) (ReplayFast.packedGroup 6 0x5c06752918e721442937c35b0e9e3532931c249040600ec86587a7030e06dc86a86bd0af61a0c20486890aae319c11480b704fa4eba92fd3171049488e93486ed0d5e06f28fcc24904fa0b1a8e3c31d1fbe0b2c8e2c3cb0ca546c621a90289fbf0a147ef519d85be547a070c25d0066351c07081272521462e2a3848c9b83014c10891510496462c6e082cd2302464c1fb867f0dd9454636786cb0bb943c61fb82cca1970b6416e81b691ab0fdc46a5003840649ca7f9c471293d3f9621894309fbf0a2418e4f6988e2194a7b1c43709113cfe223848a9dd310bc8264ed38a761232737c2d92a29353e140910c9a9b0a048a84d4780820bbc07088130042062484380d49a8b20a49374d43a6b211549fe4d4184920b1a667c4a51b8533362b0914e86bb1e3c934400b80160d74774912895c7053c092435d80160d74145847f052e0a6492a94bd15c634d422486510ca6167c3448d4d0e9d2b8e005835d0e470a2c666954f1156477c2e6844923390d76571800b00660d742398ee924aa52f424780a500b205643918d45081e158c7378d411a86351c667923a9a8b20944188d451a9b10dcaa74d459bd23f7c7ff94e71fe51c8e23980a502b2123c02b8059297a3cfc6a68d4f24be48ea1aec72315c6002c2ff80331e4a3ba4a5e835d08e6123c052805902b2351c7698f630402351476f854d04ba54dc91d868d263a44da7b1d0cb00153b4e0058ae300661c8c792835d1dd211cc052848f00b2351c0ac94bd24aa0b2c10d83431da615349234ed380663c942f18ed31fb2103c23184f29a8f10041fd8d459a8a351c873435d80163ba47b1835c9e7f1004aa7854d05961754923435d9dd2002c23980a5091e006c0098f690596083c164824b06ba1124245816d02d24a2a1aec473014a05640a7848f00b2007479f822f24761a041ae4f6982ce3f0a7b1c20521953cfe16d82dd045d2766923934313b219e43a94f258bc6158c32c918e8f5b4adca874723848a08c4571800b1dd21eb42478059246e08c43918edf88020b223d6c7ad059132fe093902095c7002c23992b9001611cc65f875515c60a2c14b829924aa52f469a84490ca2194c2cf86890e9d34d621b902895c7002c0198edf1e4a2b8c69a85630cca471269ac00b08e632fc6a08d431dd2123c052805921ce08048654aef826646c2571cf251dbe002c65f80330cb62b8ca5e8f630eaa002c76f8f2515c652f423980a502b21d44247805900264954019917f0ac6158465f914f19b6080491d8d350e7210dc57f4ae3806645fc2b185610cb6002c2398cbf0eaa0a1c79f8f690ea23d8c32d8aef15c60282577c755229e4d2416088a115de2c643b18b1695c709c4041814f15c6196c2f18d1f1a6a329c8cf84e129be223a7b4c287050611cc97e815b0a92004ca7d91c704020af466d923a9e7f00cc8bf85610cb6002c2398cbf27be3cfc7b1c25d280200cc8bf85631f72119c8fc4f3f97a22b8a792c2311dbe002c3aa87238bfe1c8c8d04ee984fe002a76fc00b08e632fc0198edf1dd2196c3328e6f081e20bc3e1808d025609fc9248f249dd33b7c65f80331dd239bc207882d0a6e3cfa774c0331b2a45fa76fc00b2372090c118800b08e600cc7b18563081e209476f8f4f04fe123ca5e80a5003a3d7c0a7822908c23ba42f080649dbf20c423985e304fe123ca5e80a50086053c8e78edf2a123d227b1c243197e0592667c2010595330619793d0997f002c65f820521e132fe0058755199a400c8dc8cbf198133362398f689983330438a875500163334667853f09ba32e47b1905f1056418489584fd025e12947da8d2f1d223c627b1cda11eae3d3c76ad4e92819333e38a80331ebe3f942b4905f0a861294aa14ccd88e6056c2a494bd02be122c14384470a6a14c48f8874c99831c54019917f24c647e42b4888708c620a4a6b8d96997f11cc11882431daa339c3d28f63244607f465f8cc1199e333491d4cc18e2a020c2f192b710ae022c8954cbf997e330491d5223846209fc16351f98e2a00cc04185e30cb6498c8108883110e201c41484f10819471e23992fd02b61524a5e815f0026007402c914f050e53140de831d057e0cdc0bf51c5a31e178413f91b4a1e302c48d050cba3420fd48784f69851644e47b484492052122c0b785f70b9a0b2a7b4c28b297a0a649738f690ca5400e21a91bd1e9602027e1c3f507f605ac9454f69a4c21a343a74f6589aa1d5c2884f6384fe52f276ac23121fa00748c54ed38ad2158c7b24e8d8ffa432a737c5690ac63d8a69fc593241a2dcc326838309721a2c3a74d0f88d2201a668c71524c531b600e801700f51d0e0548eaa8883110483085028b231a2c396456f8ade1642391cc93027e0fd417783a70e06400a2c8c5910bf5186ea67840e8c2f09c49cd41a18e2a3d0a005c1a10c2e002c0198e8d0e861c8c2b1840f015220b441785370f864194046861b27e60974177914d268237a230dc0330e46158c207882f0f860234093882d0a6e199430d870f0e2e31b49a082491a1d31b612e82ef18d91c8e9a08722944f134437047238066289c20780a90e4600cc207882f0f860234093882b20c220b429b917f1a8635049c18fc31bc1289e513856119a202a46f187a784061e9a668c5610e2a061c1248d3f19a202a46f04cd18066178c32d90210152))))) (q (q (q (ReplayFast.packedGroup 6 0x503441590610a0613fc642c70f0e3214ec9c28ed8902b32146408d1d0a9a3b7c20088149a3b3ab476c87310cbe45d2667cc930e1e3b0c252940d10564184a5785031d96137ca4c8e7c95e3022c0058c85046207f42d28e8f0afe2bc4915823f10563ab4830813f1d2239f47618c9189be129427f8a4f0a0614ec3878d3b019232425fdc4df0a052bb69c883810c5128e6252917b295d1e9e02a843129611d0e9a881d70639185e23792dc87e33ecc11f87a71ea90e062f983f083fb00cc0fe83810e862bb451c82d70ac2103c41787c3011a049c41288310f8a040c7d6812f02562fec0248ccf04c60fd40bc82c9028a185a667cfb124ea3ee25fdd041020600e47868fa71a3e3474a46942302a2098c0fd91c297f34c846334a3995da1d0c1c081fd0066333c2b0840f105e1f0c054808d17f62fe40938eeb0256098c1fa8d8b23860b2405b81cd14720d4485e4ccf95da1d0c1c084590066020c7d680a91b9e375c66784dd0a7a11a420688251056201c83085e124f9333e2528dce95fb500c860843695db0e047ea83810e8607f46ce845900663eb47748ff5081e209441788310f86023409382d7199e01249b08aed1b8604bc6db4aed9f5a098c1fa91c30ba61744a5f954f15f62bb457e94430eee4d9457f4ccf9f5a2fac667812b1d2236126e1d2752a9a36e2667c033199e36d46e28dc3081a04bca864d9d81521d0a678c0b70266048a3a1c38103fa00cc3a18fd519e23aac0978d9c99e30e043a18fd519e1367604687bd105236742064cf184c6116408191c3027e080c6784ff58ac20b5a7eac0390422116421a903b086640a496e807f091a45440299181089e435c7b0c24f0c551d0e1c087431d823eb476484dd1aee5034252853d10564184a5784fd024e04bc3878eab04c6324c51c91c29e53500c2464d3d84c6189c395928e996700cc0978cb31a0934ee09f83f50301341638c912a8e870e040fe84591dd200cc7d682d70ac2103c412882f10621f0c046812f0e86098c1fa91c30ba61744aa78afb15da2bf43bb914285af116416b4c4184c64f621c0c1fd001634141c095571fd2002caab8d3b1a7a00cc08184a5081a209441788310f8602340938d43030215247fa8f5b02563f546208f229a87040c79493749a0b07f40058033070202a46018c7d081a20bc3e1808d025e04ac6de8ccb9d22363263ec4a51ba131e60c5822e870307f40058033070231ce04687bd105245e4206481584fa09ec8df438180164ddc0978eac83fb00cc11881fd1a0a332c0208c730406022c22c82cd07b21e9c2b0840f105a20548ee85f3030e0d2431581b70e1e0b841c04c73999631cc1188d0503fa0d7c63c8459008247742f99099030e0b6c315827b04fa1c0c63380a9016e2fec6a14c79999601046398d0503fa0d7c118803318f231f48ee85f3030e116431582d70d6a1c0c2b09409226a319c20780b909d2209401384571062010c236846f1d6e3b2493a8ec0999731cc0fe823f02c931ce1188ccb18e53b4601c810327a131ce6828dc11a0a11640fe823f18e600cc0548ee91b2e0b5c7d685611b3636642078ddfa45a3d6a639cdc108b200cc16b8561081e209441884591f5a3ba46394dc1808208142ba91d49a0b07f411f835f001634147688f6124c602a46ef4d058462332c0fe823f0462002c019808b1b8234141028041001600cc0c391d5036e1584207882b015241848fc82c7059a300c13d84011cde379ca468dd10e3236342a18ca49b833a3c020820523aa0b342b08ec30802103c76c882b20c212942a187190a09350ea4691e49a0b002c0548d9e87e30d4c315872b250907f600581fd07e200e4118810319963f046838d0508b24f44101820d0be60b5c315948b0d6a1604a48818d18ce334e05b813301991d0eaa0922f19a50fc60fe874307e211647748fad00660b5c2b0840f104a20c46698d43015236e47ad8db69a8702a46da4cd39ade549475343f180163ab40548dbc83fb07f41f89479040604fc118810307ea06042a48cd308b233c62f982d70c561ad42c092850d1e0e3c25480d099a7002c0198d3d1fd23fd4252840d1d2220ac7919061025652ba1f8c0390462084421a93f7207610cc16683f11b8107f609f81fd046233c4a3c80a917f62fe41fa8a3905920bbc10081f5074e0f346694a3987ea0b240e6908f04360c241858341147133c611883f523860b240e68cf11a8542f68a590ce9a870fd463e8c79211e086c8a58309147305e40c08e910a92058a0fec13f1a8607f4118808b28f202a4a5f83f508b217cc16b862b0ae6171c2e885d30e5229145238a43147250cc85e8a490eee4d9631b8de89a8707f4118800b0066022ca3c80a918062ffc1fa82c91ba209f42529009081a43944158dd920c252ba179c0b726b2350c1a9936506b6113416083ab074e122c179854d0e5951e611891c283fb04fc11891c30116002c0fe823108b217cc16b862b0b8e17442e98729148a291c52194bf25ba11bc85f8a490ebe18dc76d41fd846232046bc8c8507ea1e9476182cd059207f413e831d21ca3b2c9bb950d281950c613e8d14a7e703fc90053d180f2466c16653afa62213a486447438e8636ea9cec68509514e0e0958d8ca6ff1ce456f40178be60344960822d0042005a9bbcc851d2204ac73e52b988d613840a3937e802f) (ReplayFast.packedGroup 6 0x3654a945375878e0f4c0bf5371879a08b29b2c77716d54c865d6908d175f2eb45d752ffa64242345d692fea6431d7c3b38759168d402e347900aa62f0f4c14d4baf8ee22eba5d6c7770ec62eb297fc75f0eae2d0a5d6c76d17594b4e188869309714ac603f817905820ceca774cc98066332270fd2b11c3d3326664808ca563158c2b38e20a51f00e4a11527da296439c1f98180a4cb0284052801303ae452ca80923a8c9319240ec8f40a4c712bc29e8f0726e232728ecd48b0c49050e0a1907c9087178c32e916e8def152c8ec46058e524c9a2a8c5510c0a1bdc421522183aa15742cf5205830e4bfa8fcc469095e48849dd51e58b724b3a19fc33f0d5e46ae3ca86ec820f0c9417340ff816e041c8eb91bf13ba00ec8c991ab019203fc18e9457030a06f401386bb226946ae05b91d7237e277494b91352355475e33b939ca37f1a4c33f84a8a33b04ac64a4ae194fe29ec3b08a60846708cc570518d80820bbc0df517b985614f46185179815602bc6b4455f8bde157a291c0a307a602821a5c6fb0695146e291851b08ad45d609e918c97c711e45f1514d88b64dca8a3c6b10dd9450e21b953ea1e30b6c8ee50cf80b611e421450cb85b60b7c0a781330239430e33f869305b20b7c25480d4a0b300e482c506f89ce0b6c16f906ea18309841028575037142f6679900318b909b60f381e317b905060a0826ca147040c8ce506f82a60492801c2dd05b649c27fac7530f2d3fce12c8ee585ba0b6c7724fdd8c42160a7e2c30f061a0b7416d8227045a17e414d4d4f85ba0b6c6a74ccf84c2333a7e1c2dd05b6093c7724ccf8406333a689c28b08fe344a7dfc2dd05be10149024fb9819e0cdc06a442780b611e42028427283e475a663ccc71c393e9e3cf879b0dce1d1418e4f418ab61672793d31305c53b660208ed89e0b3c948328001262e220a775d06f10253b6610291d4999333243de48d584ba235276bc27f074d3b4623184af29ce1ce4721c83710ce14426cecd9d1cb1379e26e92d329cd377e165805907d9373e833922d24b1370e19781ea9b3b539c73045bf8f5616fa28bc4630e7215042578516983300c4a1249319262065449b40e581ca12f2277c4ef081522464478891104e20d42078001239d057e23e815e982f306460b831c9a8f09fc9324b8d8e722e3268fc409088a114c315947f0c51333e01d90ca9997159ca594cc99052104a663c7391c49324e26e84a502564dea63ec67d2185106e20d808c98e7098c8784b118b021af435d93d28837544c3de43f18a4212e21d3c24b04510bce34090a28447151c7e2420d8d7612a4347858081c304ac73f40b381c202cc1f881fd041a1694931420d801608340198fb31eaa4ea4915420d820600e4005803305e648ac41787c3011a049c0fa8c05016e508c94b928b1f860544254830b060608340c08e43080e125c240848308ae3b4411182ca85e755347a040e181c202cc1f8800b015236f4019812f011a1ef44148c7d081907d6097812b1e09038605983f1001600cc756812f18e502ce179900303fa16941f882f316220fd412e800b006604fc1778c93008203843d180a9074e07d40598703083602dc9c14b1185e6400c0058d7919020bcc12e83f103fa16941fa813f05de324c667804101c20e9c381812b03ea39f405b841a873f0e7c06942f3998e33240fe85a50afe0fc400583f5199600cc915882f0f86023400582f31a5a04ac7488f1685e70fd4019922b105e1f0c0468127020606042a68179028a20943e985670b4a002c12591c303be2b2417992e11622003c36b938b1e4d332e09f904102063d340c08f550a923c1c6ef8f5c9993331c00581fd07e202a46cf8033245620bc3e1808d0016300c0958cca998f0fc40fe800b00663a3c915882f0f864ddc0464c85a28e4d82578c4011dbe4394166827d102929ae2a194c0947701249354815840207d418e44ff84fa50ba1f8c3f109fe08c40fe85a50152022c40a82310b4a002c019808301664d046f2846b1ba2061c6de84a5081a20944159061295e37642a494991b1a137c28188070e1e1c642f08de718b2100480b879a81672ffc020813f07ea324c1778d47074e07d46e883490e06106c25280b3016e10346c6882509be1f4c08a441b819a035435b84a90e5a1a142a68edf22960f4c0be43f183fa16942bf84ff001602a40458a3b14d60fc4915823f104a20c48208fa908ca0124935841b1f8e161c7f943f1820600e40058cc9198e41047a68af1190a0fac8cd8167249e4ac425583f1277634769168f06990b2bc40998ee70206137c7a083f119223c1c2528549104a20ac0bf87d320c205148f0836d0a052bc66638cc902064dd40c08549192129ae5788d9e9477022c27f81fd0b4a15fc118800b027e0fd464281031a7641048e185490a9a2b24648922b0ace209451d8a6d106229ac3bb85ad26c23f72648cf551eba54347834c85827e022c27f80a903fa16942bf82310016300c6cf922b0ace374441588fd20c23efc6488d8c95e302a411f8dbc89ff08c40fe85a509fe2bc440ad14d05de498a27fc08b001608c40fe85a5006635e45788041199e3ab40c393411dae20540998e7d09be347c2b0840f105641847618d1d094a06dc28184ff212a321268fc1331cfa137c0c38d79199e3ab402085a5037e3476761945b094a)) (q (ReplayFast.packedGroup 6 0x4bc0958f011942328c46148c18886013c291800b006612949fc882f0f862304093812f0256326c77e8c99118749f408181cd22d103861198075091a10d482080e1001600cc22384a527f220bc3e188c1025e04ac46180ab1d4a4d6473a48c39ed64d6477748c1888e1114221808d046208f4121824519ba3dac7968851830e50f45744073a21214c429a817b07aa01ca070c233006601d42468435088e11142218271094a3c1c4168825105e225c3e288310f862144884909313c208f40468127118604ac4608c8901c23c1473d48c1a082123421a807504663c1c41787c30066111422384a5105a225c4288443221209c441288310f8a424c4f0823d011a04ac0938537176e054c6278e7b0ac6040c90981811182518a5dbd1090e9214c40bd807382020424036807309364d424f0c00b04e23a748bf8ea113c204ac9828e7093c3002c74e856318ba33241188243048a3a0c5db8e9490a300cc7838825109220ac83087f90f8a20b444b84a5001611141388851273605140558f8f19d633a44f0856322fe33247c98231048609147988f6f176f00ec0c3943d22dd2786093915c90a300cc7838825109220ac83087f90016214474d47f9a95e049c3fc48519e0e20bc3e18825109200cc223823d2a9a0234093812b0ff23aa49ac8e788ff3129429e84dd08c212bc42891970a25191625d868f0b3d0aee5db916a850b50b48e4917e846701d424684352082116422d8449088a110c13884a5050a1914875857f1c3e102c41688250ff21eac3e28831020608cc15d8def1eb6424c71642bb93c23d6c84982ba93c337e46f6914913c1424e223844327364e349dd42bb9bee387472e8e5b2736078c11b8667028a493415d423384e2110c223845b08b2123421a807520820a1422284490c8a43ac2bf8e1f094a102c41292f3020627744159061252a4db48b481cd042e0cec19a8181024e04fc9d094af04de38ec8498e1d046638b2979c4a517062dec29e92f3252a38b472e86671cb54bce41887c522924e6c9dd8145095614c49798e2d26ea39728a4cdef1bf2199c6fd50eb8886112422d84592082123421a8075050a43ac97b8309060a04241038bb7009e45229bac5630cce2e0a97bc459091a10d48758443088a116c8208075050a111c574c10315d14bce41887c51bf24e6c7ad814525ed2ba657492f2a1d700ec875806f29854bce9ba803b2402464c0e693b128ad19162528e491c9638a46138c250ac6102c41685370f561914726829505260a3c91993a900764bcc8b753a99c963924333857f1c3227864f08b8f03c64e7e26985c0a5e70c246128c272466081c8a4516f85260a3c91993ad23264ec490046459c92158c33385e31d6240cc0d08c8b22de38641188e4f0e1e38dc01d8187287a0fe43cf945b0dde1abc0df4285894a09c49ad82851c92392c6f98563081620b429b88970502393432c85e308d6068464586451c9e1c3c39b84010f350a169ad84a504e20a146fc8dfb0ac6102c416889722fe0a046fe517f8cb216242f184630c850a16223844322fe137c142810325e54e1626f853d028e47e2979c44708862ba497983110d260c0c33f91bf09761bbc2644ae986361a1436591d722122ba2979d375094a09c49cf8145270a4bcc29e91f8a73f05fc01c919b058201e29c2c14502ae4e6c0fd87c7104e103420580290ac247546ca52f39cb651ac1408e5e850b12941388c3f1876398c97993bb285a12ac7348285051248cc9c28f5b1cb94e1661d8c3f0a6248640a281571cd64e6c18e85430f8e0fec42c94a503014bce61d8c3f106620ec41387c908164e6c70f814502064aac8cd817ea2ff45fc70792f329323972979c53d09ba47e40a291f2a2ff119404284a525e645fc29e8f5b279a20ca97bc5311cb54bce25284dd22ff45fc72d94991c1945fe1388563081620943e2883127364eec0a284ab0a6247cc7054075891a10d4820845908b601d44ef8e451caa394c8bf84dd09be394496fd4991c1145fe9ad8df50092119404292f70502395a4efd35b016501d624684352082116422d8447088609c403a8f871f1238ac7bc80832a4e20943e2883113be3a649cd93bb028a12ac2988f85028e47cc77849dfa52a3e1426e94e1052a3e2a03ac48d086a116422d807506fe112422189df02064b7c01d8c2b26ea45fc03c52df9caa394c2b186670afe4eac70d49df8892110c13889df0076040c03c9375298645fe0289149807601e4029829b25ce4eb417692df2292434e84386bb0d1e12a24efd385020608f40558ec11d12078c9794075891a10d4820845908b61124222844304e201bc03a8077039a43ac9ba939f05364b9c9d893ad28ae277c0a290d322fe4ea2869ce1b1c8a39546fa905f21a64e6a9d8c309042e061c05a8026a753077c138938525e602ac760539f891a01dc9ba807500de43ac21a904108b2116c138936d237a05548bf939f275234b47f48f1728ae00cc095841b1ea94ea68bf81df00664bcc6948f1528ae04aca2f52f38066199c2b1840f105a20bc3fc87c3057602341ec92f2a73f391472a8e531e0a0a5472b517fa2fe30bc72a9457046e386a8bfc23d046a34b4a2b8f549e573cac9cf4d3187a64ec265dccbb19ca34bc6968c2f1a6215a411a917ea73b475c8df9456a7173e249c2c0ab1d854e0e34984baa6ef) (q (ReplayFast.packedGroup 6 0x4fc3f1489388ce224a243c70508ad00de2438ead006e3dcc3ed80ab1c7d121e6858d09090e3aa46de9129237a10d4070815902aa4e048c2816d00fd3aa601b8f73015e3aa2243c473006e3dcc7d98efd1b7a3c044ef92fd0a9234cc24380af08b638fa780cefd1b7a50344159061104a20c4a7394af1f5227540a781f51d513bf689491bd252a03840a289df208245d47d48e3f1a0311849314037806e3aa48dc80b2806f34046de935b016600dc71f4d019a0202cc754c7db1c7d34067d9940d104a20c47d48ea913be3bf422d8e3f1a023f0492c92f11f8d3bf67d48ea913be15249de4ea99daa3eca5aac4af16a904f609e91909c77161c2558741243211ec8fe4d019a0202a47564d019a0210bc7d98fa908e6342c68492611f8e5034412883129ce06644ef84ab1b73152469bc15b0916340e22385309a03342c684848d0a761524930954f1f66277c7e380eb281a137423388251da22124a1a8fa8997710bc2464c998a924532649c47f052e0a6491d4433841610ca2afc40f10ba14020c4c1890b2e157a5dbc5e325ae40ca4efc9df192636e40578bb69927324c7549129237a0f4c4ef8d031a024db40aa8f011f5e1f6c1bf8e3b28ae00cc783812b1e7a20bc11a92be9927277c0558bb6992319341c191709913277490e4c818bc64e3a4efc9df1edd313e238848a93bf277c5dbc7db1c752ba62f191d093bf2ba49ad8db9005611cc7d7800b094a50347dd882b105e116482a90610f8614ec4ef8505011a1c3c1188bba95d33ebc754800b094a3eec22c8bb720aa4b742a681fd27f220944188c4f1f4a41045744c4f8b4a340c6808415285a4d8421b8fbd0b0e45f42f6864d07064c948ec874e976f3aa4238846d1f7a3e940248f0724be07f25abc34923b92be623992510bf20a5400e801f08ae029490b910c95eb10bc9c94ae9815236e24efc0891b7204ac78080a9015e422ca558f6e918711cc0a7911528452216290923889df158c2f18885104e20f42778c8a8f47005490842bb84a24562119c12b1df90386070823300e6120c2a4854d08b2116c22481031f9200e4636807f0036013c02887a31186049c0ba813f0e6202cc15d89df0d9a0f54854874f045a1a34a2b826e857702cc01982bb011a274407548c3803600e408180cd019e0cd446149d1848a08e47cf42bb80661ef441491e881c308cc03984830a921534820845908b627440818fc900720aec03f801b00a205d409f82bd0f461cc413780e1227a06a406991d7237e4e749d683d513be39ac71a865d1cd9277e97f9321166927461198073090615242a6904108b2116c22481031f9200e4636807f00361e8c07089d1066a230c60280cf027e1cc44ef82f70cf2319a4efc2030416277c7318e6b0cd638c24efc4a515e9230e16c810323ae032c46149d18072040c06980cd13ba04fc0998c668f4749a41a1914701a508ce039848308b608cc6158c2f0f46040c7e4803900fe006c06683351187464c1e383d302f11e8e22d80730a9a08cc72c84591caa1c542a48e5120823914138812702d244ac8de88571bea1f149cd814702663822119c45913be1e8c11982ba91830b6419a90e6857701cc24181031f9200e486182bb00fe006c06783d3019a475c19a9192857701cc241854d02063f2401c81792562006c86d4233846600cc03985490a9a14ec22c812702d202348de87c10f7e14dc830938b05762304280813f02661c544e847a3846601cc2a4854d08b21e8c7f88fe319663ecc09f845900e615347f882330a923f8c6598fb31a5634b424181031f9200e400d805300a2033c9b4831d13ba4ed41e383cd07551e8e03984832a9608cc03984830a92153415d87a3015648a446149d181d6554c78d48c39d8e3afc6598ea68f47073403984830892110c3d18fc5118621441e383f305364b9c8c98fc891871e8c9c88073090615241e9816300a23f223d1c233006601cc241854d08b2116c22191bd009e148c0aa829502d205b40b7807b0f4600ec65d91850afe4ddc57c48c1887a13749018fe690a3040c09f8178857708cc03985490a9a14ec2238f8d1f0a1c546598cb91eda4d64778423380e6120c22c84490462277c15d823d048609146728ce31e5e08cc7b642bb846234b46958f89047208d47d98f550467061c116803b227a0d3c8c9807b00fa073491940e1820603845b384cb13a103867e48051097a2d5a03ac12f183101ce1198075091a10d4820845901c20aec22380b3118200cc222844304e23c1c412882b105e1f14418884920c21f0c3fc8073118627840558e7d190204ac0468231046a3ab44288e8e93c308e4aa648c39d3e424c7c8407380663c1c4128849105641843fc882f0f8620c43e28271118602344f0909300e608e474f49e19f2202ac765407390621f142238445088609c484981531d5a04dc03948c3888e049c09781030072526405b81811f76436409148c19efe02ac75c42bb81c208cc019807520821164221929526da46f415d8fcf1e1e14f464942bba52a0554027852326b600cc7838825105620bc42490610f861fe47c888c31a7234dc046810322d208d4a2b8c9081c308cc03a848d086a410422180e126da46f40278523118205540279295001600cc7838825105620bc42490610f861fe4461808d047a090c6758ce905763cc2461d295024e) (ReplayFast.packedGroup 6 0x8841128f9b1151142e0b8816b078a1b446d28e6e8a1314242858a590a1e299a285c50d0a162972284c9e913ce14244f9428382ee05ac08180bf018e05c41e2818719f6277c1418be71b6e39bc29e91e718ca36946da8d6f095e2a444ce809b1152075c591428382ee05ac67d89df050614f445e4cfb88de526499e90170e1614d245ec16b078a22f2141c16b078a0a0c45eccff1cde31940548ea6850703240bb816b018e02fc1418187117a319405780a900de100493480eb2a82489c0fe4c6580b24ee245ec083020605c40b58177078a0cdc73782f3117a1b3c3668cfb29f64cf44ef9089095e11842288b8b170e379c45480af0c7a018403791391a210a0e1e289d523ce39bc0548c64813f0164141809e9f37006c0ed811f089a139c32892429eeb016404f4f71883e12ea7b5c0ad1ac93bb631c925c9d2b02b46b14e279416284c27a8a089b4b031c05f91e7097e1a2c24c9089267933661e2833305b21b349218e6f03164eb48af4af7836a52420e7c33705b20c740e781cb1153031ca5444bd839e401a1a5c80d069507dea57927924e9035e9aa842c80df3db40378da501ae277ca0688251062539c7b5846d09ba00bc252853d26f61f6c713812b1dda07dc7cd8e9483ef389c037911881af01bc6d287db1c4e02a474a8f6d29323bb43ed8e270256137c97e94bd03ae4f7c7b5815f0a9201bc6d2802f19b2335ca0695111f82209438780eb106222a48768f7524b23e9c7b8407381ae3cca037c06f198601bc23785490862122c0398f6a80df01bc08190d900fd01be66c8cd700de082c10381f721b212f48738e952a9e2bda25ed0d900de082c8de8e95097a2bde57b90411ed52bde0758f71214600dc39887151eda510436b8b6c897b4364aa7406f80de43647e4406f809e3a5402a8f6b00de01444ef87db1eda12f425790a304de385c57b50eb82064a3a851d0a321d5453632f86d7175532962a18715194945262b381e725c143ae8158f74a14743ac21a90a2a1d743ac92b8e26a1d743ac7b850a3a5ba1234237853b13be137425a80eb1eda1ce485150eb8092473c419882721d544660548da4a22b049c985510f8c664fd286dc5f304aa47740c386290c5615e42b88bf90e0644d434a84e908ad436621890d880e710d47b88f6d08b6120c7138f07104a20c4224846f252a01cc74a942d26c249fc7ba50d993be3dac21a910f1066436c86c510f93be3db442c882721d6389c9ea8127295d43ae7838f6ca1b7277c7b687db1c4e34747b68f5b22323a5286ccf6d1ed63dc49498f749a2717b414b828b1a262d7c052865320361892863c6e920d61ab431250a388d242362578e431eb5422e2399054a0e30a04a51505b83522c1a81bc4cb28f9401e0e580269f9f1a6c2d986dc9f8f094c8ad844901251c16382874a9f8312947dec54326f53eee257854109a91fe62b487f89f6700cc09792b49f5f073414d4fa9a0e209d27d2c47f20b53d9623084af1eca13f23a2c74507a614d27cfc9d50142015c25e4f958be608aa7c6c70b18cd3e0e4ee91869edf3d6c916905e9e73101421b4f298d1e1a242764efb894a4f742824ea39e52122a6d9c4611bcd33e633c86890b0533de347867b09512e6e2d785a715552b5e2d78ad093a310144e84acd959a2e6c56785a915ad2e6e2db85b117352b362dc85ad0b662b325d6c4730142007c9a749d188da115a465c5cb2199108e8628027084603bc25e48998c761cf639e866f1136232a339c6390cde226443e88b10b1a19cc36e44818fb63e344e88f83175a3a8c24087bd105250348208db2975b27447c18f6f27be3e524e8cf6f1f2a15245d68ea3082a38d47d280331f1a3c1c252882b105e41843e1808d1ede3e540af8fa508de52640ad8f2b1df6111c22c84df0a623e7c4e885030976183c0758495027e29425d6ce3509021ef44148f071f19120671a8f6f1f2a02a46d98549175a3e7c22c8480975b38d47d280a91b66040c019808d1ede3e5467b8cf90bfe3ea41228f3901d62eb409f817b02ae0574a2b4fa59ede3e947ca4fa99c6a00cc7b78f95048602347d2c12b29323bea7d0c6530c9a07642cf4f6f9f1a14f47b78f8309ba41046d987db1c6a00ac23684a526f604ac77d80a91d463e6e02d90369ee70d443f14f6f9ede1f6c71a4f6f9ede36cc76a8f8c9edf3e3429e84dd08c200cc24084a524c6111c9bd814523e604ac77d4f3d88b2313a795c54926e51fe61218cc88fb317cc3ec44819f1a45d471a90411f063c1c41288311e5610d47cd84811f2a4a542a48ea3285a313c7d044819e0e20ac8308825109220c4019846124c63d6c3fc81451d4612048874f2ba0823e0ca1992291f2a3d6c7514bad93a249cc0754b0d90fa2262583c33528e12c1616c833506392a2e1ea924487cf171492043e3874206a4a2c42f987ce0be41f14a898d3e431c9674a87950e2c14544850f16192a1e5838a870a122a2a583c50b0a1a2c1a5a2cefd211a2eb45a24e17806e385c7958e269e3717cc31245bf8b7e20e2780c1e103d2059277ec73725fd3ab6195933095cb096457244b184ba12c266ac1d919a92f8e5e88be29d5311ac80341898ae2062271fc0b72591041e355810686970ef41a54dbd8072428a62cc18718b1342e13093e4910b0cbca09449b81da2212074c0e90935342623391b68fc7)))) (q (q (ReplayFast.packedGroup 6 0x26c263827703860a0c13c863914e909de12f81710982516419b949114da4a8c54084c702d627bc04d822514660eec14e81b5150618ec13b44c792061fd43fb887d119e21d48708a7515060a0c0da44c18b1a100493484c7148a05c412f817714c6130452d86d10192089419b82f511f22962263c58d0192097c0b8840124d205dc19b82f511f2294c52684c714961b4447f4a599486073e05f80c7057e0f1c0e74a4584be05c42c681770986133452c86d1066e032412f817105ea163447c88ff817e031c11283eb1cde0614522802691f323dca2588f90986130448191ab11f516362c6818f017e031c0b8825f034a0a7411280c9066e2a940d392d1035e23fc013817702d60fac52180bf018e075c0e781b50da253ec2848d2491ff23ac47b8a990d3a2a6c66081c711fd2a6647688eb153223da2c6c2f5066e163420086ec8b1b02fc0b8825f044a0cdc481817707d605ac2008a6313de2a9457b8a45036a39bc54194fb0a1a1632552c2d9034a0fac55280c723a92a9e2ec8436954b081469488148b1b3f9c3b28ae086fb21f42c6425f84be049c112816b291d097e1be8127011e097c1be8a91034a0fac06380bf02063ce40e78d07194e04a461b41cf866e39bc0e7953d058d2806706812d1c79023e063808e87db2a9c097919c84bf28040938225066e0fb4a488575154a05aca47825f154e002c0fa4aa786320c5460b812d18452a9619b8a0107da52440d3837d058e0f1c73781d702ee54ec4544a01866e0b6410282f70cee0fac80443ed86fa0b649438a010bb251648cc9269030a0fb2500ca0106fb049c9b5833725a208940d2817707d605ac200837d058649a45528aa9025a0cdc7068aa7182d2aa60d28c231c7a39bc553c5d92a760a0a552c22502ee0fac0b5837d020604bc0958c951b0639bc04f80a91ce50df6093837d02412a660e28dc3065e1a749e74a979bae02a47644a09941228a41b68a54952305dc2464a7393d6026c50e4a4583ae290e12493f094032a6c16349ff8d961b343cb45df8aea177a4faca7d15021d7c54249db95021dd453241a58b4a516c0d2499b948a27d447a85af0506290a459c5990bda11dc0da8652893f127c45989fd0b5a27fa459c5b9272d127e5008a7b0b5e29d2210c49f0e1a1a520dac6cd079639ba0d2ca911166276c4cd81b5058e06cc2fd81a50842076c45489250b7226ca210c6cf14dd0186036842100c2448c2d041b593b622cc4cd8225066e0afc1e38a9b0bf6031405f825f036a075c7378a970b7216c45968b1315ae29ca54bca990b5a27f454b8ad715492a664ff8aa715ae2a620dacaa9156216b449481b49563249c57b4aa98b7216c44dd8af693b722cc5588a9b0bf603144ed4a9b878e1b3c0ec8e6e93b7266c12f8ab1078e0afc45985a5044a032419b82d9017e2b6459181d71cde05dc4ed8b15153616bc58b49db8da2276c55485af14ea2b5c5974aa994f62b5c59849db94022aa44ed836b011638e2591cb23170e16bc49581b4970f270c0da4b23937a06d256cc6cf1fbe41b2558c99b044a4fc44598a911336169419b82d9034a06cc4da8ab10bf61b3c14188a900da10842cf85a100c217d423f91c69167266c11288b295af022c1b58c229523266c1128a9111670b0416181a3044d1c262b088b30e112a46112899b15222b362248c58948f27d42db8a4695230fac2b085fb0d9e39bc543844b05052a1e0bb848a93370cdc17b8677133629be1f58e6e93370cdc05f80c728b25244112899b097a0a0c2fd4a5d94ea16ac5004a37945628cc3b08a36944b29bc516836d14190a0e0ea828293370094229899b13e70b0411749e782ee54ea4cdc5fb03b2114c012822e916716dc2d989288e1324ac4e185b5136917ee5668ad9173e2b5c5ce450b866e0b6420292a71151089619b822505ee19e499e80c502ee05ac844837d889a3cfa141c1db115108961e2818702ee05ac0b880c7017e0bd414187090a1608941be85090bf639bc8ff8c328bf7277c0bb816b020605c42fd933d0e0647fc6af8e511166150c7308c65080237dc45ec0ad1c5922ce47d8a6511521c740eb90991cb91c261e294fb13e6479c737437d850605dc0b582f5020602fc0638171066e0f140c3850b044a1c2473782f3267a4224893844d08a2111c22a8c33178e30bc454853d1166275460a837d236a02b460f437d98460f141108a8706fa22f4973829a917b10041408c4b0e5e311c39c8b98916714f45e386cf00c2309c57c84af08c2311c5c58b87133618f46f34709850605ac08180bf018e05c419b818705b20c648f385fb267a47fc459951722d609ec38448b3a3fe09241108f750e1322cc096870913bd22ce6a98e03015a37aa384c12d1c7237c49c28e368bf70c6417a82d92112114438584e9117a22a434a81b303b617ea141c17702d6040c05f80c7066e0a0c38488b323ce27cc09789e693e752644f991f1267927cea4c943893cf0a0c1a483d905c2279c0198a2493cf0cdc0bb816b02e2040c141870911660c640c382d9046208e445e9089267a545c8b5827b1d3626760548daa917b114422a88a903ae425a459c3c506920f641708e6f05e653ec5fb933d005604bc5128239015233ac4598c748e130a0c0bb816b05ea05c40c385070a1608940978508844b0f1416c86cd202e1c2466c8e6f226a) (ReplayFast.packedGroup 6 0x27c030822500d6031c05f816b02e2523c0bb8313063223fc0eb953b26a103961dd834c812f1f6c137406b866e027c030831308061d540b88225019201ac04b80e50e1e068c52989f70d32521445a889b14a20adc03786711412182c9688a4e83470cdc04f8061062605c40bb80e50e1e025c03584030eaa089439f84f50e1e0cdc5318a6113f2151415b88b500de226c12f92d114be182c33840e5812e01ac19b809f00c20c4c0b8816b02ee100c11280c901ca29f43c38a5114f628c44f68a6114fe1a7428686da81cb025c0358337013e0184189817102d605dc2018319044a03240d181d328e21e1c0c280c7017e479c07282791152069450c8a171436287c0e78a2284f323c447b890711f6073c48141d3920a28840eb81d31151068e19b831302e205ac0bb8403019209c47ba81a304f227c452a8a811406299404d84cd054a3a6213cc1d502e205ac0bb831306321e1c141850b11e223dc48388fb120603940e7c69d0db5068e19b831302d609c4201875502e205dc0e1831905b2068ca3887870e6a193c95380e504f20aac0e742798c7618e453c41cf9f261fdc9b941a39502280c53b832f054a19ca04bc06b066e027c030831308061d540b8816b02ee070c18c8225019251643c58791031e061404b82f5034a0164aa789e5117e068c51a8a85140629f437d83b9054d068e32781a314a213d453041a38556068c5388a730c763a820d1c60b0d420aac7768a2f14f21be41dc8898812f061418c81db05e901c627a89f680d701840b881030b4a516c4cd849f1e720a0a030c0970b4a516c04b85a502e202fc4ed84c7036a027c19b806b04f2110c222844900c22bdc1a586530b0a22a2030c3ed13b602fc0b88097013e01ac2d283c9098e01c41a5806113dd01c619b89db02e2025c26381ce80d7169419b8217210601c40358077034623d4013434b86962974536434b869627ec2d489fc869716c42db8a68839f1af40e7949084f3025c2d2817702063a8a0e7c5a5035e127c85585550b3a22cc8574097866e073c35c8279012d0c5631d82ab0e7909e63c886ec812f0fb418a82d921da073c0bb833728e2025c0b889db07da0f240da81030e62208422c868b0d121c0437f8bad13a2313c9e185a301ca14cc13c85750c52416c2ec41cf819208940da83ed0792276c0b8833706964b440bb89e9039e28b44f58a71149e29b452f850d0e7e1b6a0e7c9e902ee05c44ed83ed079206d411280c910da0fbc51b850913e6073c531486d8d361a9c52943ef93d205dc08183ee8a132a1452a88c514ca1b6c54043ef812e0fb404f83ef090214246ea80af1cb114261f683ef02e203244ed84c7036a027c284886d119a2a02284c1710192276c1f684c7036a027c1f7886d099a233453240e58a0e039428449e9866e0fb418a82d90d6643b437648bf9432288427a8a1a8697025c0b889db07da0f2426381b5013e08944f4834b02ee032450486a704be13d451a8a85118a1b6c5068a808db713343b086da869728345058a13142a281c5088757069622fca448a0e94173e549f88e1693d305c44ed84c7013e089450589e8941b4fc4a2c49e980de0cdc4f48a1d05422832505c17113b6131c1128337144a27a69f8949093cb173ca2d473f8d3a1a8c54045458b72521204bc545098e0cdca3886b9018a025c39986ff226115164ed83ed0792131c0da809f044a032439f817702e21514934886d119a2a042668a64919b49a427a8a671436298c3ab848105562982436ca4d1432295452b875b09020aac528454582e205dc06489e9145227945268a5514ae1d6c286945d119a21b42a249e982e205dc4f4926914162a045428a2114ca23143b0809b1fce52f47634a0ba4d213d45338a1b14c6026c3ab912d1d8d27ce3b5875b150527a64f884f513d10a9e31d82a70e79231653289f10a1a2a1212fca2b04be299239fc2d907da0c5487646db8db6231439f49ef948e2902210c22b21ee09ba17ac2f5017e031c16c88a92a421144229944b0841276e1f681270792131c04f8225291e23fe08187db11f223fc4ed812b015e360a4edcd59015a20446f848ff825e04b46a980ad102237aa47cc06f025e04b470148cf957213ec56547f78886111c29a458da2e6277a1f6c1b5013e089419b8e6f02ee05ac0b8867705ee031ca47810307d9131e04f8225066e05dc0b58171018e040c1e38e6f0cee523c17b81b507db3f1c1f684c1a9f61b442848c3317ee02bc6754279952e396a0d2c3c703ae39ba04fc09f089208940d2801d13e62a4404f81a5066e01b4200926907d611241128c5905b2524417b86771cde4a9c0ed8aa6834b027c2248225066e09e433b80bf018e08940d2427998b20bda0d2c3eb034a39ba12fc36d1415073e3ab8a66813f100404f41a584f6062ca14822e813f0fac12f81710982516495181cf152209e413b809f013205ac19b82f70cfa19dca4880bf018e41f40d28e6f02ee040c263944b1ee23a8c25e85d8898f142429981fd1cc109e619b84c105ee19e41e5874d0e9e11ec543427793ea1da43ab8a7e813f073c19b84c105ee19dc951945902e241f412f81a514de05ac04f817704ee09e4530876b14f909e63b489da84ef07f46ff41cf82d60cdc26082f70cee4a8ca2c949102e2097c14e8225120628cc4f78a7b14da2a040e783bb143e)) (q (ReplayFast.packedGroup 6 0x17b422c90c691531374299413d827a38e446288a9027a38e2454c8a90ce63a9a454c8b3015236dc21888a8916722cc8158fb49167116482588b3209a3e8a459cea711663cec45fc04924d607f2459c21f1c7222fc4598db6918b002c01b48bf843e02a471c48b3a05e22a67d188a9009202644598077118a3ec445f80b3040640ac79d926b1f6922ce4598fb1118b084445f48b3813222fc059803911663eb40a289df2846051c77f48bf815601ba459c04908ca026405982031f5a116479d89df24d648ac26e8fb5104a17b42388c4f0f8a212429d939b0a2a09c439b865291530dfc75388b311520f241e980ab059601ba459c37f1d4e040c01c8cff19fa01e402a8fa3284600cc77f80ab00de02cc8cd8fad059a277c165812b0462051c138808d204a4e6a454c8a90fb638e2454c37f1d4e040c01c8cff19fa4804055806f01660fec436c24f0599211e5fc862a8f231be407246db839a1b6c10e473fa4e602d4a2b473d8bfa0d5415d473588de138c22b454588b215cc2a2862a8aa31a842a84725963e51945b546ed88b2413a36dc305053510a602f8599085110ce01d84328d3b137490987150a7e4c1c44446878dae49dc41646739a8e09fc8b2464f88e21164845904b051649546894623806604ac26f937a8a8b1c9434a4533810a343a286c0412409142e16883b520621332284c783264913e61e9921489ef0f4ca0544cd8d4a0dcc17144c78d620d12077c0ef2745130606f8060897f21cc400449f899e036417e41ef8d5206549e481ee88870e4c97143ef8e0a42fc31543ed887a14f425284fc873318c43aa865f0e7242fc5b5439788da211a1a6c34d00a60144a7b434d80f601f40ff9232866f150476842dd88021bda04bc06d027a0b7403680971f8630ea16ec09704ae01b419b8bff1a5602cc239803305ba0b6c8658cab094a503409584df105e4dec3e1853b011a122c118942a861b01240fb42a78b4a07f204bc06d027a025c2ff806d0d2219fc005830d0af630d42b182a70082336a153cc350cfe17fc348857b04ae2f0c036830f0606086c60d91c303ce0a9c54a430d80da002c04b82d9069a0d2c186434d84ae01b40058bc3005e025c2ff86910cfe15842c1840f040a02c441682cd184214dc2008c491a9e1c5c7a18c42812f01b4348867f0bfe025c1248582812f08c412b806d069a002c5e18c35005e3c9404b434d80da0924036800b061b306c2b4830d085e553c1cb430d84ae01b40058bc3005e30ac2078825106219fc187830d06061a4c1888c250976539c618906f1e56152460b84a9088e021c26f84a529c22dec1a68543243231221cbc5ff0d1a19fc3968c490e2a2d821a6c06d0016310a1a5c20503710cde7e1806c84f3136c26f84dd19420b6c16f8ae2812f353c621406d812e32d413c8bdd00763efc346867f061a0c0c349831119ba01b42a6854909021d3c3768ce9097e338c25484af094a2dd45bc875f16ed01b613c8bdd012e32d401d867f06061a4c188848d2a7610d43778ce3097612a4264806d21d109e604b8cb504f243c46774279812e32d40208279183a17fc0318097196a1a4c1888283066e10bc66e8ce30976011c054940d18ba2094239883124ea36e467443378bfe1a3433f86932a9e338c25484810e5a129438a8b5085070c3c181821d298509e604b828284db10d46614097812e095e33f8693095236f20a1cefd26422d2a04bc257012e33b4186826d19ba11b40a192d3278a483421294451dd20b7416d8449045d09b66718bdd04da050e2378ce304ae0c3c0c78303042a050c348867f0d260b6425284a9164e2ab40ca8b4d0b06188c244425786221a4c04b8ced085e12ec66e825717ba011c671940d104a20c493a854919d1095e5ee8ce304ae09b676a8ce884af2f7423787db183a02a469b8c5c812f063c348867f0b4a16042b3826d0b4a0c3c0c78303042a0c3416d82d915462a7c04b8cef08b217cc7f9862519ae0d8455584030f261e442fd8c4f0d0d025e187818f0606085413685ff159e025c037865917ba050c85e825704f1025e0a1818f06be025a17ac5671529050e7728142844b1534240414399de050c16d82dd045a11247e28473044a33cc0c786910cfe15a42c18b0f0cb64494240414385b60b7411684490486090460e814300dd0ab60b780a0854f0a9c1218245196d0a9e60d824118410a860198f248507420465a42798152307212fc3a50301089e16c82df20b108968018fc483a719443a641cf859e41520dacabd09f62b720d6c4350afd0696222862b0b0505ae3ac8a82818f0f2c3a740bf9c6a1c54718406181920182047c19302c901c66ca8f3480c301c40308395072e0e640bb81a480e301c40bb8061072a0e5c047810300c20fa40b583f5072a0e5c1c280c7017e06b40da8e6f0982022c60f41ad839e062c0eb822680e301841ca839707320cdc14e81770206031c05f82ef034a0ac415082ad00e208540e689470979069671381ad034a2c2a0d6c4fb09f22c02038c1d3035a13e403841d395822b2c27b8a02839f062ca14822c835b233c4fc41a589ee2c0a0d1c31918c5027e6ab8e2f03ce3852035c5430a7a3982030c225013e01840bb816b02e201ac0d180c9039a031c05f948f11fe12f447b890509ea23ea0d1c06100d60cdca3881ad017e279c25e406b866e) (q (ReplayFast.packedGroup 6 0x3de07b8a8f0d5a2dc43598b2906e60c843fe881b16d61dc499841ef8ee20ad41ef40f79e9603d63598b290d622d4c3568b710cfa274c07a875503de03dc59a41ef81ea1ac45a986ad16e21e5417e40f7864a0dcc99b88030ffa1ebc40d82f71d5a40745ac8a8f01ee091c2678b5a81eb274c07a8b350d662ca43588b530d5a2dc499b88030f5e19f417b8b5903de2a3c12382fd89ea2d6a17bc4c501b60bf2123c0ed07e107be3598b290d622d4c3568b71266e1ff440d83731d5a1dc45b540f58d662ca44e986b10d5e2d8c3568b710de2169407a81ef14462a3a0f7cb2916a6274c47e88030f5e127c5ad817509f6292207ac32506be0de41b48aff16560f145128221156a2c840e2806703dd032633e94ca818b2ad45158b3507c22bfc1c68b6f065a03d45ad8779048e2ca40628a4903020dd417c881d11624cbc0648b52848f1de4196869f06e2046617c881d0ffe0b92062c0c5071a2dbc59a80f516b61de419683e115fe28ac4e9817f09a61e7408c82f901d620741d188b129022dc208cc37702322dc207ac38d16de0f8457f8a2b166a0f3c5b180f502e605a44e98a8f048e0d7c1b8836306ee2ca45958b710e061ae439981332581091e06c83b5065a0f7440e87ff0f9e403459480cb01ee13445a940f581ea2cd41c68b6f07c22bfc5158a4906ea022c1f18375031e207c3f9824681eb0e345b783e115fe28ac59a83e5165203d435f86b916a62dc43b6837705f2207445893b713a613ec51640f587ca2ca419a838d16de28ac59a82f706be04fc52480f516560e3c5b8876d05f220743e7844309f62d4a07ac3e115fe0f94594833505ee04fc524808b06be0e345b783cf16c61a6c59a832d14560ec41ee881d103622c43e787dd088604c45a9810d151e05b44e984d1144e03d42d285a900c62d940e8821a87cb0f3c5b18b35071a2dbc1f08aff14560dc480687fd10360f8a1e7cb35071a2dbc19683e115fe28ac1e783e3103a1ffc1f28b290d3e0b921f2c38d16de2cd41f08aff079e28ac1f1881d0ffe0f9440d87dd0f9e22c419a9491027e2924045813108862d4c27d8b71071e2cac0868a8f02da274c9b293b688872cd419680c913a605e481b849b16b10f960c781af270e2ca21f1d36505f10f3e1bb83e516e10e361f08a2b166a0f3c1f18aff08862dc41bb83430c220e345a9914721221d542d282f916d6207c2bec89b0ce10e3657f844316e218442b0837716d6189c3b8803705f2207440d87ff10d2172ca418b29165613ec1c68a4888870d0c3c79048879f3b4c5ad411986c60dd45958a4902320f3c22143e586be0dc459481af160d0f8e84a8b6287c328ac59a8b6b07ca2dbc246834307c21d543b8904916e10f861f08b710afa0be440e87ff07c6516c59485cb8d4a0c84172457d86860d7c1b98a2116510f8e2e88b630c161a842e58b6510fa205c43a900f1642063c1f182f906be0dcca2c8b2887c7206c434822116560d94a4443e187c6435c3c78b2913a6120485290ad064a0af42e58b6307c22c845b2881d10fa21d21f2cb6b14562cd4196877707ca28a41f08b29103a1a7c4588fcf0dba2d8c2d285ad03561ad431091db16c90f9659a8b6b0eee0cb43698b710f321a6424082bd16420ecc1f28a1f103a2d8c3ff88b103561b742d285ad16ca15540e8859d215611dc974857d0d7a4cd459443e187ca0f8450e4a2d82e62922515cb3505722daa514c3a120b50f861d883e106be0d841b28b2920b62dc21f2c2a907660f92512c33b0586100a511c16f0919288635981a905ed287e19683e521723f3a50ecb2b04422c8250dc63910ea2c343374a19a54e10b2053d2ad014d23f6192947691df23ac477819511f9285e19983950805018607e806083b319340ec8652942748842cf8409004d28462f6864c941b021ca824a0b81563e724fec0ab1f2114e622693e0836b049c0978d83006606d40058d8d1b0e11641318a0b094a14ec65e8a10836b3604019812f1b0628346c881b51b1a27f438a86691b0e12942a18a11088e284c2a48b7d22f2056c29c4a139b121a742b0856923f635fa0daca0d1b2206d43878d8708b200cc252854314233cac3eb93ee836b11640978d83036a09a45dd41b588b228346c88d81025e360c0da8a1108b214ec2a487d71b12361c509856104b2189a509c4a50066104c412882b1dd2212442990611eca36120dacd7f1b02362c10c866b0ace078c567820d036928366c0854d141a363422c8a11a77a45e2507c72905de09a4a074a0d824e04bc6c183f90a9a00cc5069179091a05f40c0842f1b0e056c0798d85094a3624257952c941b049c0978d8313fa0fe42a680331b16158c3338181213a186a27bc1cd09ed282e7d6908b07ea34ec13182c91a6205f230dc5630c3527f611e89fc94130bbc128940e940f2e4c5ca876d166d280e358943693fb002c6c049fb81563be24fcc1e3199527de36b8fba93e715ec2fd49f184a244424f7c6d10d9e10924f6c46d085e4c8a30fc61d0c3e115a1cfc39f019d27ae3948259264d27a6274940893cf0f141e3910c93cb0ccc19d81bc93b70f141e3822e933709a48c64907864e2a2247fc75912e923ee26e8715253923de0c5828d292923d618983050439157e31586290e1e15842af45298a524f9a478c69b278d233e09b8ae4919b137423393089167) (ReplayFast.packedGroup 6 0x3dc4c285cf0fb903de06d80cb136e271435889970d4e26143ee8ac50b4a17244969269137e0ca415a81c712ba153c0ca81eb261e29243f440db8196149407b8a470d62036c0658771081210143ae89931366287c32586a31302267c4dd8ac50d9212442d5854f125249a44ac82d1032a13343fd88010f6621cc388856a81b7032c3b883d90812101c20290ad0d5e170c1a2875d132624a447189bb143e426c35183290d8e071c4cf896301b60b4c1d88365100a1fec1728959144e228207bca47019603dc151875d01961dc4868898108961f742e485f68547149406540f78196149452380cb0ee21024203875d128e244450f83b3133e1b2406e850b136642b43578929068a426c19481c50546238c4b182d306ca03dc84f450b81961dc44c08ac5125249a419481c512b2065428546b1880e1ac2529c3d729351f763ee8f38948f032c1ec876c91ff23fc4bc4525948e1dc43b989a88247114401181230a4a047a528c6b7080e12a2527c45100464d5a526c4091a450f461e8822e948f291c4d64a1f880e101450f4a4b881206440c9895d136e1af42c14a4990f2196c44546b18d6212a2522c4091489291e3bd89c4948b1abc2c14a419386271c3ab89c48ec31d844e14a378a9242a251ac445089605d424544c78196006401180cd01aa05dc26388fc8dbf009400c86b50dbd0e262298025071123c603384cb11e128ce1e391c4946325943b48966926f182c49b4a2f888a00640484a2d8d6e0352292c525215128ae2298025045928a62228019003e10140bb80791a691c264d9861113891afe38486be85e3102401280190afe15ec17881b6855b007c22582ac872b114c012839505f70e1411641f38eda032a0f6c1f305f607b2498c9310322064c4aa4a278eda173c4c04a23927e0ae44a3438987120e741164a21860e41d250fc51f096d16ce4de85b3136128762298409089610141f245b18356085a2d7c5af0b62270a2d5c5a70b5624a24e9c6cd0dfa44d2266c3210999262635785808b6316c44944953928e25243b4894a9187114c222862b057e1db646189c513861db44ba48fd91fa26ac4d687691351240648289010ed2240a47ec8fd138a1dd44e448fd8ede1dac4e148dd91ba1d9c3bb89ca8ebb1d743b3877113991d764e3875d138923764bd875f12ed230e46189790ed225da461c7770ee2272240fc81f0ed21dc4481817512ed207e48289c902ea1ddc4bc4817a1921892401c445089612222d7c5ad0b5e24aa3e7c1d10b451b7e35c81bc8d7f26cc49285b913690eb615e865086e30cbc1b840cbaa760eb40658407080a152425b86bf1b9654c46ea94f11bb91afe2a487db075a006401186bf02d205b406746bf803e112c20280a10d7e393c0548ebc8d7f007c22580a1080e101425b86bf20ba3b1a35fc4a5131212bc73080a91d9d0f862f18d95231d0eb61d683e1102d0fc6057848087c31f6c1f083ad89420064203802313ba12a435b86bf0f9e4a5c065801f0896200c36f953b02da05dc05083ad07e2120413180b28dbf03ac09786de90071144222844b0046047c0b6848a8f9f049c09f81330dbf114c0128033081a20bc3e187cf01190f860658445080a393c6b3940d104a20c47958d9c8197101c20283e12a76152425b881f10061f6c2548e4f1cc21b7c06586b7095e04fc0ba8953134603ac1b9896c903f0f8440bc7db1cb1200e36f8407080a54ec2a484b70032007c2528173131201ec03c88dd158a132c4ca47dd8032007ca1f43e18dbe111400f844b07c202840b4848a87c31114225848b0dbe0f8409b8019003e14ec0b9807b00f210d43ee848101563b1c74087f3894a188a3eec0b30406098c68f43e18dbe006400f844b2a7605cc0b4807b014210d43ee87310032007c03c80230fe6080c5838d1f01a627741f047dd8032007c03c80eb0fba114c2228019003e008c8d380b304061894a48820d01a51fce07587dd890202ac4f08ec68f9f08c463346df8032101c011810328411a861a9825926c514ce0a9913e85bf17b47b441af88b2098431541858aea394c2528561081620bc3db882b20c201042bc85331bf211cc2e58e670a8606140d782df11860dfc88a8e0c86ff0344a8380cc85bf077c61b8c3501e6040c0828d61005e01a402185230146073491d4185986e30d41bf8d61005e0b7c13488130d4200740c285232295172e22c85ca8d4301041778269027e3baa299c5751ca612942b0840b0a6638bc412883108b202b46b090411c923d6c7958e5a8a6720ac830882508b209847d68e5b09ba14cc29e931b09f90b7e71e871909ee396ca4c8e0d14022fea05ec2df017a502234dcd650c4f02b471945cb8a9a4ef227bc4dd0a7e4fba262c4a527dd12fe238849f83b242ac326449b89ca5022221c1fd1d390fc6055917687cb0c4c2cf838287c7161492081bc873f034c1cf945887c30e9490e43cf8b0209842bd43c980aa076c2cf43a3852617e41178229069e09ba1c6d55924050dde23191cc86830d0427b431587820c521bace8d05c90bfe0c38251287903e634c93290dbe0bfc07c4371a16207ca05dc05101750d8e9ed883e865b125c25442fd865e0c9c550424787920f1c05240f781b20ed440240f585c612fc80740c5818a2cd454880f4818b1abc5b186b316521ab45b883d9064203dc26681950189)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aec35e83310586264c4ac80f912e904661b9811889a315fc2c083310c561aec35e82c3131e255c4b980f989a20dcc07c456b8b4a25fc2d685a7130606ec4be4193811e114c01281930586074e1608228832711142258489011e064c2ea876d21be032a0c9c08f03260cbc0e945598ab224f449b89388ab31c24307860d136d074e2028409219a114c22286250896036c06c89c512f226dc4df82c3058224f44a586510c1a18e48004193811e114c2228409089610140c9875501b6036407b8979139a0b0c16083cb0c56074c866857b0ca219e43a641d388a6112c10285c719f2074a0c9c08f0ab215ac0d581928ad7425422984450c5615fc526818f04063ce44c28983126a25441bc88ae8ab3023c222844b0a53174c24445258c6219b21fec7952a750fde03388de86cb0ca41b243b191621fb444281f1038e26f21b2c3b106ca07ba1e7c91d06e624821dcc445089610147b1408f811e0e2e06c832f8a9a54ea0ddc4091311064e127857e811f24b40dd89b7065e064c04781650b6a2712047c193037626dc04789c9125a0654a2d895c83270cbc0dd89b7125a114c2228019003e112c1c5893d012618b40c989c50c1a388481f80b287170cbc0dd89b7011e2724365892d08a611442048407077206544ae82d90d665164934869507161c343c4953a8773169419781bb136e023c4e4892d053a200c2e489bf038e0ee44ae945924d20fdc1c5875512f2259c1d890a687730a74191836b0fd21fac3f6887910c22074354829d0812101c2e489c5137e21d4807888b1296196c31b82bf019627344bc86e3213621bc4b3436b8b4a07ac0e389bf0b922612197c1bb0032475217bc3c1113106ee04789c908a6111420486af03760f3c169c62b0af506ee222808f1392039622585cf0911023e496829d065e023c07287550376252c0e289c505960b1c2dc83f707fa4b444ae91e5116a1fbc44d81f100c6261479c85c5137e18e433741bb81ca1b4c0dd82bf0f3e153407241bb911a03920d2c78d2a750396047892d065e1b4c14e8409080e101406580db01ee025c4bc89cd0d9a06ec15f864b11fa2714461893d137e16e40e382d31b861fa43f8880d11720694a5d86bd02ea1a5484d89050de6259c1b580e502de24520d2c453081233e40d293530d2e1aec4d186e10986265a169c18f149506ee4a580f7139a0bdc965896707720b4c06d897907961d3433c8751125a0714065808f065e1b0c369829d081223f44e282c721a2147c1e789151346026c06e90730c7226fc2e28984811f114c012808f03760bdc07b89cd259608ba0ddd1df011f24b44db85b70da60a742048405011e1d54a4388b5113606ec0e181c7137e168c3258631138a1e6433682bf0c1a24f20ddc9b7125a1b4c2db808f0eaa521c45a87ef065e0a7420484051b8607c40c98063127a261415f87990c962a9a047c9b7125a10240128019080a036c07b8979139a0afc32585d9127a06ec0474227844e350a285c5f30d4113ee2038734899b098ca2944918ece2eba214c033081d0f1609e8f6c877f126429443bb88ee10a206cc70f01b10e0612c8380876711dc69f4385820a54021b7d15123010cfe2ac8b10833708dc0cd419d806a0672192cccf22f90bde06c80db12f203dc4e6829d08961114244953b143e268c4968453129619440e282f70b9217144e489b711e20c7e0bb88e685ef036406d8979145254ea172c409080a232a15ac931124a24740cb891881eb271c49789c11372257c3058323032a03d206cc0db01960ad406c896f0ede25d206cc0f701b60ad44bd80d9143e25b418f86b112d605cc46d86a3019649a44a7832505ee1f343fe871905c90c7e15a80db01b21ac44b584fb11e50ad606c82adaa761ac40f9c175004600640bb80ce81b3032c15681f301b223f4065876902ee238a06cc0cb056a07cc14e8097055a1da418f88fd06de0cfc06c891086df008c00f80f307d60fec0e18a410d9a0c7450f80f0867f0ab419882b503e60fd406587690d860c7c47e8a41122205d409190171202258c08682d30df20dbc1dd87a8863f05bc47e42b581961db406582b5063e05d4480431f91fa032a15ac0cb056a23f40bb81270032008c06683c506660e1420142fb824e008c228811f08a6009411483c5070e285c2018a25202e0c7c497895f122e23a44a681c5054a0b4406c809b077e3ea215ac0cb08a60094515822f078e285c47e81270032008c0bb80cc855b03dc06d8453004a25dc4e583cb056a0ccc1568a1705f6100a156c0db12ee032c17380db12ee0fd407b89cb0196240c51788fd02de0ab40918913202e2594086836f1ce6381404d88c51186254a173c17511f90ad64ad80db12ee03dc4e580cb11fa05bc0ba81771226240c472837b064a51dc3fd880d0f2228dc4b240f781961cdc07b8a4105471d7c3ac89c881ef032c07b82a30d620b9c93483b312ba1aac378833f0b4a0ad44c243b381960a8c35882e70d461d6407b86f1067e16944c082b5958a172415a42e7932e1d644c942b581960ad44db89c512ba24b44df8323032a18dc445887b0ffa0b9a15ac6c50eb21bd44ac89b3125226ec1688323032a153c15a944b133e12443d987fb10e20b8c38b856a856b128400c802301a50a8e15187590eb626a2151c9c50eca26b207bc0db11fe032a06dca4701b6) (ReplayFast.packedGroup 6 0x9400c81bd08a61114312808f03de3cd46c981f105a6019c473860b11c507be03881ef0ad20a8a169c92d0c1624a2151c71d136d07be03b80e508a61114312808f1b5e07bc0f8c3f7124907be0478453088a18940728daf00ee03d40ddc38b125903d6033819511b1039603b807106be023c159878b07f901c603b808f08a6111422580e5091206ec31280f5125a27144ae89b705460adc0ca807081eb114c22280e5089612240dd86252a7614ec3658077011e1024203840501b21e243ca82b300da01bc16982f70d2a1a5c3718f3900c60c542cd80f503de249449385ab0c163e5a0f7c1ef12e6253c5cd81f083df1bd406c875506520edc0f788191036231c43493390e3e18dc30589b0862b114c00c801f0896008c20281d91426193217bc45308a20d5438641bb8b9e06ea169c0d90eaa24a44ac89c712ea0c8c35286f5076e0f7c40e881b0ffe21a4171871f032a17fc52289b285670b4c49482b312e90b4e15b82b9124107c616986a5064603644d889a5038e1e243ca81f101ea25c43f683b7103a07ba169c1950c163cd2151c077125a27144ae89b7056e0c8c35481951e4e0daa072c077004a00640de86af088a007c22580e509123ce455b807881cb01dc0128019037a11140724119a19a04620d4c93906f225620b3c959115e270a03bc38b00ed043608689c3023304344dd85a9136504362d985a70b5a26d203bc07708a6111422589c5021a4b9c0d482b912f20f1c0b3953b143e1e3408c868d1e5642120b3c0770896114c08681cd088a19340b384888353023c036844b08a604349738077039a1114a9d848902ce0e0c3268a1f065e04620b3c409080a16d208cc1cd003e008c06d833b02ee05bc3e8410d8896007c0478077081210145d289bf138a043431b89cd07aa3ebc050953b0a9a4342086c077081210145d289bf138a023c222844b021a0b4c4e485ad07a204344e28077039a023c222844b05620ae449e897903560cec2948216821b271403b81cd011e114c2228019003e112c312810d05620ae449e897904420cec5f989670142059c4828091023203dc4e687550caa0d7c1b3826f0352257208cc44b003e028436681190cd2069406541199a96439a086c077081210145d289bf138a26dc2d38453088a18940e6808f003e112c0368cf51f3a3e642ac856904423cdc4b38209035225744c285d5139204344e683d51f5e439c050410d85460ef437d951b259d01de229844b021a194c2e180f70eaa0c5416985d108a6111418a82d30c4a112c08686530b86023c1fe82a900ee271c4e0894d096e26e203bc10d0896114c32985c3062a0b4c1fe82a9088a189407b8755011e1bd42878077137626cc0e4863f0232153c7ce88c90ac60df203bc08f0896114c08686530b860c5416984450c4a0ff4154850f0dea03dc3aa863b1f3a182c17b85a5073e1224848945b00ee0caa287c947128a250c31b860e87fb0ff407b4315821a03dc22584530ca6170c04784450f321e5c28786250bee0c544e389c1129a26e415584b78c72183a18ac755096e1bd418a89bb13620aac31d860f8c163e7218ac1c90c7e0464464887d062a270c9a589b2862b0464464887d10ea26d42d683148bef03dc3aa85d1938a252c4df89b70556169c50d450f8896114c08686530b86023c28789c5129626fc2e889c88a1f04343cb808f0eaa17dc4a684b788a2111400c8407004610141fc854b02ea05bc25b809111da047c48589410a1e16322fbc44b08a6194c2e1801f014617dc4dd89c3138e072437a863f0782046464388c902ee05bc4718aeb122117de2e182ab0bee18e42e88ea1013605bc48945f78556270431d8ea1013605bc48745d18556111422586390b5a0f462948f9885a71744169410d821a009422983d08b87102420287ce8b6f07442dac5cd0b3d0aa651182a9055625d2086c38b02190beea6c822e821b0434172c32f01b504360d2844b003e028c0478453088a04344e482e50ca23cac3a8410d8196252c4e282ab0e6e1b4c36188fd02ea05dc0b7881f0246245417d809b12ce0434738456b86120c5c10e44d1864e4f049eb43ad8d4a1a644ad42c380c610da10dc3cd23b9074e222801902e202420c9c6bd0b01046631f934c81f3073498b40db81b603644bc40f781b203dc4e6408f811e114c2228409080a064c2d290cd01f2074c10d8063040615ac03b8119137e16cc4de88e10ed2134208cc5a5053a114c22284090b5a169c4e488e5136a03642bf85810eaa18ac34b86bd0586256c08c89768437169410d85ad1e72260a0e9c0f9080a102404781930b4a433416981d304060e7e2d2821b0b4e3ce44be421b9e7225fa0e9c453011e064c07c8025073e074c04781930b4a0b4c07c8453088a18941cf80190126101420490cd0ad60eb4a3d8343053a008c16481cd04364d6c0598e1f136e0cac8779458873f16942028409219a15ac1d6947b073d0eb603b8f38873f0064011839e865703643aa88df131a25c44aa86a302330cac08c40f9880a102404781930b4a433422984450032112c4dd80f913860b4c31289b30ac6159c4c08f3904064d6c7a680b30b1238847b383ad01250b4e2298445081206ec35781ab05a503e64e280d90eaa1014204808f0326169486689bb08a611142d4898113663ce4031820300ee15fc2c088e30c56)) (q (ReplayFast.packedGroup 6 0x272a072c1a9053a025c06580e5007e262c4c987650eea26644ca86ad13a506a60f981a594a200fa0c8c0ab1b5105c605780a91d31048e0568e2a820f25640c8893881ef019c083931303d90396a9d84a103e5036e204840705ce1afc36780db0d6a428206dc409080a0c542cd40d9871200fa048c7932a75023e7c485691e5d01de2b385691f2d00fe01f82e480e3270c261899e807f00fc1ca803f0666023c19790dd01ed00fe03b803f0556036c038836901220adc15281a912c608844a3409180ee00fc15580db00e20da41bc89291232247c11081ee80e301dc01f80db055603643aa81bb0b4a01c4483809081b7247415b8958812324ac15b89c2807f00fc0c7809103761694038807701b624b4494891d12560eb43b483270dba22d445b889b0f5e0394091835f06f60da4475891f02e2235c20486710bfe160c67c86bb2656248c9968908824701dc49680d9011e03d61fc806e81cb06ec2d2807700e2036c4958929125a1da448e8327075a1b7445c87b106760be449040db80e2036c4e480d921be01c406d81bb0122260c2e289bd139203643aa895b0646270c2d28077011e114c00c801f0896101407287971396193437a86371f0203d41d88db1119201e439d944b1f1612bc4d040f580ce05dc47240e580e2036c4e481a501b1036e03881bb0122036ca9d854d0195036e2d287550eda23f406c80f712ba261450f869f0b8a268c4df81c702ee239c03384cb216500fe04881bb0b4a01c403b803f125a25744e489850b8a26fc0e38dc30fd61ff499f403f812206ec038807701ca03643aa803f03761694038807701b624a449592cf0afa22d206dc0d90eaa01c41d6803f012206ec2d28077080a036c96788b50fde226c6e181c3038e03d44c0852506dd03d62d285c50ce226ea06dc32301b21d542d289c3130617144de81c703d61fac3f887fd113e0b8c336837906d218e449d89650442252201fc03f065e036a072c5a5123a25644ae895b110a254445a85c50fde255c0e38dc281b701c403b80cb01b2036c47e892d00ce0c7a01fc07700e206ec2d2803f01ea0e2c496895d13920bf40f6869f1e4d00fe0488561011e06ec03b8019003e0394037803f086a01f201fc077011e111401280191b2606dc01f8231035903d607a8123075a0dec48e837112b5048e496895d13921a7c1b840f5824e0d7c3aa871711fa03dc09189c506ce2572072c07101ea032c072890081eb17fc0dd85a500e201dc00c801f0eaa03d40e9807903e207b43f888b904a6257496789c884a70eb41b8895b12060dcc0b8897683e30cec0b888ea83a701dc0128019036e08c40488561011e094c0d6cd57027300cc95a40f5812201dc0478019003e364c0d6807c812306ec0388077011e114c2228409004a006400f84050c4a06f42ec82b501220bc407293cb01ea04e41518d9300f2074c0f842a3811e01dc0128019037a03d40388091024e0bc40378453088a189415a93cb01ca1d5479a81391dba137c38e895d1392544434f84d08273111409c40f588a61114312808f00ee0ad400c82f12796024409a8077004a006422984450c4a023c15a82f1279601c404880e503761764204840501ea07c63cc864b05f503d604782f100de114c222862500ee0ad400c93cb06520a8c6d784070046074c0f880f5125a24741b4891f267a034c33c84a88547023c178806f00ee0b4c15142f18122023c03b82b500e206ec2ec802508a61024202839b0722036c178879882cf2f5482f4091811e01dc15a80710376176422984450c4a169400c809102ce4f2a15ac025003206f422984450c4a0caa0b3c35f004a114c2048405056a293c0b3892d12ba27240ca88af0eaa1db407b838705e3192c117416786be114c222862501b21d5417882d30c16059a178c025003206f47188f351dee04ac47742b586be26cc4db89b512aa1da448341bb80e201dc0478453088a009400c81bb0c4a1afc0de816505e23e5c2b489b3136e26d44aa8769056a23bc1bd8906856b06ec03b808f00e21afc1788025003206f40b28453088a18947cb8569124a26d44db89b3110a22e43d882b506d60bdc4b8806f06ca0e444b0436b85e2023c038807703761afc0128019037a059422984450c4a3e5c2b482b507360a8c03741bb83760bc61c582ab80ee24b415b89c483df0adc155891a837701c4047844500320bc404883b903760e7c01981ef01e60daa0ddc37d037601c41db43b9811e38bc1be81bb076f0e2c4e4437d871627120ddc0770b7206ea178c07106fa01dc178839b01b61e7c0b981ee85e3114c222862b05e10e7e26380da86fb01c4047806f065e032c06c80f701ca23f44e2895d120a048c1b3c367202e28c21b5c4051efa54ec2a3853b1f0e53247c7433b879e24b2173c5af124e26ec2dc89bc83df01dc00c801f00f20ee2072c0cb05ce036a038c07700e203943578019003e01f403c85cf156d03962228071089612242e78f3880e301c41af8077011e114c2228025003218940de80e503de09bc195c559056a3cd20f7c08f01ca01dc0128019037a114c222862500e2007c0f7807d00f2074c17b83291e6a10d46ca4329811e01dc00c8453088a189400f807903a60bdc03e82d30ace10d47cb41ef83de074c17242d385a606544ac860b12b90bde4db895506e625c20f7c0e500ee) (q (ReplayFast.packedGroup 6 0x121e3b8876f0ed22ce222ec3d70195115e0198bb288a7010405b91e715dd0b5636882d4837f061c12a81be88a32804097812b1e050f4e1eb83d30ca5112e2599408888b1d042a5879c82873bf40a18b4509221da45a4442387ae4c9208bc1170012027209ac1350639102601c837c880f31cc84a8798880b08e465943fd83c646ca1fbc27106923e521e7c3cf1d0a08e474143df8502093c16443dd82ae1fda1e7c23f079d0f468c9837c879f08d403743bd847e0b921dcc04105de04fc07e887686e70dcc6b043b7825e30648319206876b04bc0958e728763522c1b8874f093d0b962b38138854748041518216842307ac41041c98ec629fa07fc03b02063014099942302a203fa0a0c7c517c902560a08094826b00e49f9410189d64eba04ac45d04b6040409a80948203117417240ef81de12ea040c211207a02048ca9151020204249198fdf03910ebe2ba826906c200848c643ad829e041a1cfc77122550e6e0ae8748872b04dc2854391828a0e2e23084af0a7a32721c4d48b1e5213b433e858086e70dcc0f18d54817302e405b84ec870f1bf43c2872e86fb02dc013410d821a1cba1bcc1e71e690dd635b81eb0e5d0dce780809e86e30c4c855838286d7091411e806e86d304ac0da436782fa0d040c0436582fa06041a082c8814f0aa4053436185de04fc4eb40db81b6168a1abc12f1d4d0d5609f899b05de040ca7142ff85de01040c385f904a20aec17f941126f20d3c9d682ab23261cfc06f80ef01e10cf6252856308150cee2558f3281c717e423f80e2865f137ca7a4121826e0d5c090432b802a4efa15ec5f105790ca62f794d2864f1b6436a88a2864717cc12c93fc864309644ef431fa686223218ac1331c210a2e13191ec834b0a2c0d292608607129474c4301900e20c488742fd829e233a17dcc7906390be60978d0485ef014c14d42f18ba62232173c5f9050222920d4c18703510b9612d85f3208e211a171d3411af50b4ea7f8ab285a3505457742bd89ca076a15cc26928e504960748124856b1b1c3648416856711ec9ca9108856314d4981852e855f021c97a422b86aa08aa05dc1eb09d9006600c80ba855b006430f40e78032039a155c01909f10aa600c8742854b006426040ef803203ba151c0190979037e00c80de84a700647d2422f8032108a0f9c0190a3507c600c850c83df006489941ed803243a20f5c019269d079600c92d883b7006422b40278032009a0eac34f052208aa0e9c52b019507268c990f8838f2e04a508b968387331420541bb9f1a08b20c5c22d07a6062c14d41ad806a27e20d4c5f3108d06963678b3c832f0f2c3c39324832b137c1b14119825e4622086c67d09d9041e099948e81ef17cc11740e583a2171c85540dd8d76455206dc01903aa076c01340d980320f543a140cb803245c4243874e812713748d240918dae2e7a038c1e5060100fe7808f8f03d2079c7984025825a00da011cf8f1d9202ac72d401fa5aa41dc30a40198122024c4ba803f004a01c404989c301b6169419780cb0122006400f8023080a1d8c4e389d306060c3c04b8a13053a0acc06c85b10219036e2d28409080a19fc35a811901b5024e03880250b4a0cbc0658091007e1024202866b11ba025c4e980db0d6a43340864071804a1694197844508961f74244402581ca0cbca9d8091007e041c012894f12e201c435890d712d6236c4b48ac5056603dc490407181220394012894f05a201c419780cb2a7600fc229844b11ba25dc37e901b0d860c9c0d2890d12d625a450f896d01ba21342618507257a42fc3a788ad075e0f5450e8383100a24fc2e681c512410096083807101ca0cbc065953b007e1ddc15c80970352406c4e981a50d2e1ab44ca895b136a244c1688321076a260c50f89a10d9203740ca81ad137a06ec4a480250126065c49d822112ca0d841ba402592b6009400c81bf044225941b082bd08a60aec0374093807e025c4e986ad0896007ca9d901b0142536c0fe80928377072431c90b4812726d401f86fd065e111400c83d5057a1d34049893b209e183471041ad881210142db419580e20cbc0658777007e54ec07281070352406c15c809713a61ab448989b512b6112c00f80a10122102420286df125606540b285d90c962524165809b1d0506a615c832f01961d9ca9d8091007e23744dc895f0d62435c4cc898711d22b1407b892e820f01c4072832f019654ec048803f0032008c35a8107012e274c46e86b121ae034a083c03f0d6a024420482b305720ac449981ab1fb901c60488975007e54ec19780cb020e270c3b189c7203624441da86fd01ca256419081a51326287c4cf807101ba213495e8507117242a43a787b112c60f541b082a907b9041e0728959065e54ec048803f0d62435c4c988e3020e26cc4c08ac5056624a407bc19501ed041e01f953b21ae238c19786b113261ab436580e512b202442048407215a0acc494809701ee1a540c781070c4233e2072c32f019654ec048803f05b21ae44e980e512ea271c3b1835d1385039601f86b905b2274c19780cb2a7602441ae88dc81b30abc15c89388123114c01289db01b2024451a803f2a761e4c201801900460cf2048c03f012206a406580e5055a06b43b2875f135506b63b089a881cb06a414e8097007e039435b89d3019626bc4e3877528de) (ReplayFast.packedGroup 6 0x55c0ae900905960fd41fd901705f51f1e413940d04e91ec6413846b010a178ca0687a88f5f1f1c41990928f53354c3ccc4a50ad206523cbce491ac2398c5068e0c8f2b16942cdc43719850b163ba846b010a555c82082c5096e1e2c26e8a3b1c96178c2b284a506c50b1682081032aae1dd423580852932152469d82c5009228ec7318e0d1c7a11442f1859a8f271ac427b47918cbe1a1a25bc4b71cb61e3601a85c28f1728ec723477b89ba0d8a092cf33024a14d23bac7751f5a387429e84dd08b21dec6aa802f0f0b12943c0c6b127dd1dee70e853d09ba32c4354c039020638649c291f90d5238023bac0851c42178c3bd8d550eea1e140b2878b1c3210bc65d954f198614ec7128e1d094a1e023c5d4e12a1d1e163ba85e308d60214252856306c51dd626f84dd0ee91e0638a88cc8ef738842f1846b010a555c82081651c320124a35809309be1dd670e94991c011dbe12c83948a03140c961850087ef1f143e9809d07ee044a3b6c0ab1b4d1d9e0558dae8a83197c36b942d1ef61ce42a087808eb71b947c78f971ede3df2372c75b0dc91d8e45094a101a11d6e12186408dcb28ec7bf46bf848a0232320c659006a0f822f7c5ef28590d16102803b205e4fdc21a903b1a2e1234029854706de488c37283448667357c6b0863107de06e43ad8d66854b095c101803b0492061c35f912f059a0b1c3418333054a0f1c90043c19ac6356c7b78d5e84eb417c6b14125a59604920e2ce291c32474c72540718ace00d42c484630bc6196439d827522fe49ac88086410fea0f040e2804b00e11d868059012858b392470c8e4b1c6e00d41208f24826b061c12490d5058a09f413d8134858b061c12482c4803f197400f475d9b5236bc6d38dab1ede364a3adc65f25191d5e74a8e308e871d0c70a441183c6159c2e090ff08211d2e2b381e3110210423a4c0ad04e60a146b14743815a355239fc739090109d639d917f08c619642c485e30c820f049358049009a09d239dc56311211cd610585de8e4f2f4461344e589ca49ca1b2c401111a54dc1b2471f806a48ac20684a51ca51c4672a94af1cb91b76a978f2c89c3138436e470d9cb60cf4728431fa0be0c7c20541fb83f60b2a26bc4a509ad19be724833d1c890c7e2528e1a85bb19bc714425f87ea0b74222825f0e4e2ada12fc31f07ea0b742a5825e869f092c1a79070863f10043a0854b063d1c268c68d0d10251c1647d8f928dfb161494c92408df7139c0ed441f883e14ba37cc41f24311b262c98477241a2dcc25c447b88f61b22201c9e508051bce0a7810724b604cc1ac844d24c90e16050801307091bc62c3889280bf17cc00e805f045a4a7ca4a46e380824aca370c25523ba426495981bf11ee0f3458246dfa0122232203c2630d7a1ca42038c408dbb02142f1926d25710b16a8b8a43267a0b1236ccd47003a40fa0dacd5f00163762094c12903691b564628d588da304ac0968d588d9b07f46b040f581ea1bda364c7410c991b160209099037e0bb40f84287850e4d1a361cf230ace3b9a06cc6cd01b11afe8ea8d23225d10ae368842a8d7b490ca21872907551ace39c8892872b0d4c2f98395119e08b422683bf003a4aba358c70f0d5f17cc7b046ab88ea0792354c14528451a9e1278f948d4b1624a5c46a3a66611549ac46a18e3a15a496a86a1105a10f440746a1998a4b5234fd23302fd030e06180268d2f00eca2b80788cf713cc96a411789c2051c08b4671847208f401b466fa23600dc11e8e36819f4a5c19680ce898315a4260466d8be609649504655a8da3952325cac324d22b2483592a88c7f1b5c2b28b9e8c774eb44f8463984a22c2230fd3611c764eea30ad1c90c8d183e1fc854b0ba1166e38e84df055e201c41988570b3518361fc85d0826f04dc0be460b8ac604e22fbc0330c35174608185d0895b17e49d990f4864f137c26e8f0a829700c411a808c829314440a58149095a0c9a1e5c3cb1fe917c6916942c8bdf20ec3e4939a8bb300040fb45d1827e0602215c6cf085516b62fc85ac803f178c00f45c781fe383a2e1c4a5245e3d6a2dcce3f08a516de2fc8295220916d637385dc8b67129496a885d0b4d0f2e3cf83cb0f2d16c6024808508c23d6c049927907d916be11d8e388b53199c2d445ad899607ba168ce3f05a116ae95d8f9e86e73c041b945a98aca4eaa2d3c4dd0a7a1c7427e45a388fe07ba2cdc32f2586140a28dc6b90a3515f60d1923a8ab31c143a5870703b5153e8dc8d5a8a8b2164469452b8e0642da080c2590be604045764529a48651947ca450b88d6051c95c886b0139040609b81010a15149611f8cb28a371c0c1c7872e8a1f2ccc5b3876316d5072653d81c9147914362f982550c5513e65b38b6b0eae2da2272d09909a3086c7d741d3889a074a265c44d192106a612a81a889770b6c25d41b9a0d606e206ec6d101b906ee22a81ba83470c3c0d143298ae20ca2263c56d0a89130e4ff91448733141c1cc44c1806a41420d1c317034509de369827682c7039c0b14233846604bc0968e06897b19ec344872e843b0c2c18c821c846708cc71b44bb8e16127434a44b783fa39220dcc8a1159206e2259c20705d20fcc08483468937138c24d44918ede124208fc14f023d12a60f590b6802b005491e44918eea1dec5a34487940e121c5cb87771675)))) (q (q (ReplayFast.packedGroup 6 0x423470c419d812207140a48097033a0e5431983ab08da10bc96e846b094a42ec1ecc0310bc6090c2b4867a875700c44ce85c30c7d0e560a4819d096a1204320904100620f6429285c300de337c1d58f7f072a040477743958a8604ac1ca43d9894a150c6758f070c4620bc77987c300ea01bc1d581011f210eae018824323e906760428e2d1c2a307c26e853d006a12942e18e2908da06746ab940d104a4dec9f792b70e1e17842f18e3108b2076c315862504b215b42b98fcb11f1067625a8c97090238c432d84f282930eac37883ab015612941ec8035003e12dc26e853d0b8605247318bbf1c91052601a846b010a078c3308567033a104c1b1874b082220942f485eb0d8e162c31e88490292145225bc035094a396c3c586612836161c3a543d984e638740b284dd0a7a19841ec87a7283610c425585872a9e331c44943d98a7a137435443ab87560f6425b86330e3e267426e853d094a00cc31880a90c464dec6c0812f0ede01ba1ecc2191c5a027c7178e151aae129429e8567281a20b43d583d90a9a4a0c24043d9958e083455c43ab8dbe190439f8459196212940198f07105a2094415882f10aa20c483087c30eb601d426e853d0b8652bc03784fd1efa049c095870f04b23bbc1a983ab07b20fe42a084808eb73e3ca168f7a8e7f1904820875a8c8300cc79885c30c811b7e2358e2d1c5e385426e853d0ace00d420785c3104a38a442487a7086212acaa7873f0a2107162a4846f038a1b7c13680ab094a02b46aa801f20aa358a36fc1c508de1524048826d0dbe18cca4c90550e8712940548daf06d21fe236fc46b010a355ca0688252932380c26f86df100d13ce70a80bf1c6212942f192d50ad24faa0e2c09109e60714378c0ab04321d0c05684a51ac2078c3308567157a083456741c5815609cc37890411f5a071402484a5003e49ac73146f182ca410470c82851f5a3882279c09109e61bc43198fad0e3d1db6a308d808e3f02a46d68daf04860a82378c46b010a38bc70a8567094a526470184df06c61b7e2f186359f5a38c2279c6351f5a1b7c27986e58862330a279c03108d61b947cb8f0700ee178c12184f28dbf059401984a5081a2094418942d0c83410479646359c5e385438f8825106250b48208e28896f12dc4ce86330c6a18fe0548da68c6b14f423584af0c6a50b4a738dac8c6b137441988370f76219c03a851100de1cdc39c84810a9a1ca4a9546338152364a25bcb89133a12dc054876c896f11ac04280930bc642ea227c4af0cc62e320fdc4ab0de1024604882a703f50e56a5792cd257107ee0ca80b3089e22fc0fe84a5089e00c422c86310ace02a4214882f0f8601d425b81fb08b237144ef82d70be6093c1ca8632896f129422c81fb2082040c22c89df1a3612da319c38913a112de09f826305ae1abc748820d002d113e22c816500661294206882b20c2113c26e853d0d6213f2227c033094a10344128831285a3d2482080a91b350dee2a6954f05f7500c82a42f184623b7a160c24b06c907ee26e853d0f01073e38a863f0aca51a45d041959f5a02ca0bdc0e103f5055e3ce8a8b0f3d024614e80970eea02447d684590582055c2368c9720aa14ec2a6817b09ba06520bdcd5f1cc2396ca06856703ce1e420abc77501220b0422c815702f6073c26e853d058a00b43c241cf88b23eb423580851abe39841278035094a50342a18825039e0bc498f93ee85e330cc26d84df1c1604cc8f98e3f282a05bca5341cf9f5a415424681cf089a48fc38785610ba63bec8e1858d216e1c0c678417b8a9a553c82a824f02f50b163c68d5a82f70bc491f4157858211647d68437096e450caa792dd0f16055c0bd844f0cbe1b5c8638b66858311647d69557208212dc3c584dd0a7a065601a878482f714f426e8e4f27f64e140a291f31c25055e7d6846b1ab6357ca1684dd0a7a12bc9c291f9106e354c0a2886723e61444226873920aa15346b340918eea0b140ab8195012205ec72e8e631ac6137429e842f005a1294a0693ef2a7e553c4128e6b10921c6495c803726b2383a0bdc1950bc611ac042817b058210bcaa784a5281a15a41b1882d09ba14dc0d08e608583396c70f86de82f715a43bd409188d602142d2857f0c8239746b184dd0a7a011401681e7094a503470f836326f64fbc41781270f6e01a4079817b0a9a39ac3b1865f012105ee6b181e70b4a387ca06802d008a20bc3db806901e6049c252857f05f634ec5638b7b02f635249c48181171e00dc944814d20320b04319863506f62c6a320c5a508d602142f18569094a19041b1824109b6137c26e89df26b2382a3cac53d0a9a2e3a3bdcd5f0dbf12943bd419588d60214a4c854919760bec7318e1f1c1a12942f1819485f715fc235808505f6358c7078045005a079c2528e1f09be1f1c1b187b510fe01a40798d3b006e04b49bd84d30b8218cc2de42fb88d602142f185690cb21ea4022802d03ce2e3c3d887b510fe4e7c0344157810a4e940ab83c105f6392c72385e30f590bee016926b096e0bec297c5c31cb90bee23580850bc636cc61984a5281a15a4506882d06c6382c29b84db026633c40d08e3f282a398480484010dbe0884165415788d60214a4c854908de1e543cb8f2b02ae392c70385e30f31055e8858449088e1f1c41987af277609c425585310a5e) (ReplayFast.packedGroup 6 0x37041bd806b005e503441287c5094a087c22c909905ae09ec13e850d035a09c42b0870f07721a8c258809d27de3bec0878c168667008c00c845905ee087c1308dc106ca0dec199436584c2080c44691c303590bde0118099012a02420d6c45923ba0b5c295850c82831164130820323860b1c13892ab0086453c2b081a9081e43ac0a08824822f17cc12a91dd2132061c95083cd05ee459a011c7db022e02ac01181ad022e42ec08b82a5813202ca08bc4a5035a008c04c8091003211ac0428c3b1ac63974022802f015a503426e853d26f638c441293ef024e1f143e992b70bc209240c38229045a07ec13883491cd6027408b8719028a383ca818036835b008c04c8091003218c415281ad00660d941b7c9fd0b8602ac7bf4365807610cc27941ad813202441d580230032397404c8091007618c42798e4b270a171a011c0990122006423580850bc6008c0d684a506de00cc1b292c7256e170c09788250156503404b8da700de2f841b483b9016e0d44229436f804606b425285e3003211ac042836f09ba14f495b88092612209444b870f0e2a1c74a068d671ab2355c2a683f9083a3aa21b7c8bd1abd0d96055899c835b008c2f18099012202142528365040a02c40d6853d256e2334412871d281a1b520d6c09901220d94102800b053a025c01185e3003211ac04281b518665034412880709b6137c705804123e606b405b814d02a20c1c1548d4086cb026400580230bc6024400c846b010a18c425b84dd1cb61c342b18659105a14dc0d086131cc21c7428789de80470264048801900760dbc1d585e308d6021431884f30046137495b883f104a20d419e8f5b06ca3922011c53501560264011875b1066209ca93436f8bc60264048801908d60214318902f00160dbc29a84dd256e20fc41288351eb619ba29ace471cb617c4386450f84ba0fd42a68edf016209f44ec44fb886a345a279c43100aa1e9ca0d8fe50ec201ea152c099012218c4152836f840640bc01d84b5086a40ec9fb913d00a6488c1b7405f8ad24b5412094ea8033326404c80190156017a0f2c5f303ca1bec23a41958bc62fb202fcfad013200640ca82a7094a017c9fc8825015211ac0428daf0bc6201c26f94991b01065604c801900be065425293f9104a02a423580851b5e36b42f182a1100e0dac26f876c80bf026464c805e882300d420841019fe60402273c3b927fd136686586f28997090435044c78076192a08bc469022d10ee230843a89372b0c3b1447584aa1f621eec45509950f1e22c8604872b11644f5437788e228420d1c30703450d8e22c8ae686ab116499342d188b2409a15cc459235d094e22c8252812711840494285898e41fa0d6c13305a1054e33081ac80bf0064055809107560064372805e81df04ac22b405f832a00cc23580851f5a526402f8f971dea3c1c2f1920a80bf12942358085081a2094418942d1efe2ba4777401981220ae400c805f01de15244f680ad1ac619745e1846f085e27bc139846b010a15bca4c81531aa615dc26f94dd25ca35642c3873d258903be2358085094a02b46ad80ef08161584a4c81539aa6137c8fd8d5929ba358c092c459035103be2a48273104e03a63d78f2a80bf006407484a5015a017ca4c8d5280bf2f0c5e3829d08d6021431884df00820d546b1845904aa11d40c385f300be076c950802709363382074c4370a9211bc0568d611ab64c8c3a4401987561b9400c906f01dd00662378549007618c40c380ef02a6139c7998125003253ec0749419004e014c876869e81df061c14e846f007618c414280ef08b2426412a81e509a2204c3ec40ef8a9209cc2358e631c9619840248589285a17bc1bb8839028a178444b86470e6e1fdc44a84fb01dd0a16252827308d602141aa84df1c1a0a1470343558bc653741b185610ac647ec71e42b98122025c1aa83c72a8a0f1c2358085072a355ca0688252932307c3188e0309be201c2f085e31c62116484c82550d5613ec36d87d928120ae21cac54908ea18c41ca815309ce53ec29a83dd1e564b2c5664395830e09247d6854908ea11ac04284a5072a30fc6b18e0f07ba503426f8e6b0372209441586550a86201c4298b7f09b217844ee80f31a76319a1cac5490bc612dc26d84df221238341ee8563067a0e5470944b7894a0d8c4038563104a503436643dd84922bc21e3c59b078e38a46ab94991c06283431a43c78c621524795910b089208141248187236a09f494c8c59111a1e9496583dd06390d56372809106aa0eae1059554872b41dc0d0435588d602141ca8e2f1c521294a1688330faa209c277840b081a38c42b0800529320d5470188f916ae48d21cacfad05490d960558f7c8403080489742c58a9a10040ab8ede83f715341b2412582a6139c092412189d604820e2c5f305ae093c37e419d89b6076a0a4c5890b7d024604881c5033a02ac0a481fb072a1294056801f1abe358c64b82c4872b09cc25a806b094a00d400f839509ba170c1d587a72836325c25585871cd6198c35943ab89ba12d421a8273184a309c7258e4f0cc61ce41d58e07020238dc38c877f0a8a13f21d5c50b00863f221cac4b5086a18c46188c331cc2198c3928b4f163e1cdc01c834d060a0f1c8a3850e83f709cc2358e1d09ba14f40568d55096a38946638663072a1e9c0fd941a872b)) (q (ReplayFast.packedGroup 6 0x3a2011cd95085202ac04b88251062002c0118f5b19d63cc425285850ff204ac08180391de6508c66980b702a20bac1514023885202ac415906100163dec29e94af020600e42c28023024e02dc06793588103037471080352082392c040826d0a5d020606e90411c9638840408e31006a398c70f81e323d2170c4168e5d0f56121473586550cd61702040cc3b0102398c9158825106241047258f5b26c239742c38f2b08920ff206ed04101ba0e9c242826d1c3e0c7c41288310bf20e6c9b0858707f9100e38a914087fb11c42288f2a87373924333839a874f11c41d384b5086a46c422480e10ca642a4886801d1f910e9e82080dd1c3e15fc2fc83fd063e209441884710cce100c1d393611156161c228c0e10ca1100e3338e470f2a0e6a1fec1651c923dbc72d43a7905a20943d588311eb638741fe8e6087373864727905f03c61a1a06ed04108e203741368e1f0afe0c7c4168825105614dc4189061073639246428e2e87371294242839b090202fc2a195590add0e6e2389547293e1cc48f7858717424d843328e4e81bb410404b847100d6020470f949f063e0e9c2c3882510624d8470c8e470b6638da035ce151c523dbc716405581ba0154035838d813207de059876680d7015406e806b015607da1b7c7150a860e320fbc5490bf2002c01983271b4e12948f481f71056209c118836b20c244443b68271194a1ebc4558480864f129400581f727f20dac415876d20c23294229848080d702ac00580331b5601ac2e18da680d7002c6d58415094a14f426e8097001600cc31193ef1b021c740354323894a07de22b949906d1015606e81f708e24d0401d818700aa0c8c2a48485015601ce0198f7f0902119402484a523d2150c4128623106201cc77b43238076061c02a934100660dba16acf7f0b863e420fbc0dd26820d84055836b2a9a01ba074c6650bed037606e8d630756061c01d80551c9630fc20e80ff006e383c9c28e5d0a920c8c73584c70e6219542a18719172d037616a8bc5178e2f045e1934108e212941cd80dd1ab64e940988d5f0a9252646a984df03ee356425686d10e3a09c4281885901d107de02083b90b1504c6252808509ba170c2d881f701264e147ad84af000a1c7438d87130262179441984930fbe211206ec58f178e2f0c2fc8471064e10bc2c989dd077648345b98383092a037487d439ba682355c5e38d610ac6199c19e882d0a6e08ec6ac813f13e247ec939828f0526420c86982d2864f4d046ab8bc7178617e4238842f200a164c8dd8b4f00ba0e0c33481c1275a16d46b342d5820613ec0c3803b06c203fc081805526820b542a48323098e1cc4193846500920e6c7178e0d08a238f473384a523de137c2a183db03862cec2b089e708050e6e3988563067a47bc4128831083212ac2648cf7210e278c5d184d317210c9e7248e070466158c25291ef09be070a16ac32705aa396c70589df0b1a12942b184df07350b5602482d508a207da16ac2d51eb50c9e72483271c6e08cc2b184a507371c740e142d59066209c19e405588e2015421882d5096e0eec7df84ff073648ca242c4b506450e6e2a4853907350d860818041027e0ee41778361218603441bf801b23ae1adc34b83e9274e21420dac42f06fa3ba4aa78449076505ee2388d610ac60cf441688250a6e22a42b781b51ace15246618f2b0e8210dc2238449083d014614e80972aae080c9558103232a16fc00d919b00a212140bd88aa810310d404045bf8d9e19dc34186cb13e630da2cdc13f26cd162e0c3825104ce18ea293c4710b2610bc212864d16e6149a2c2c36b1f6601ba2bbc21f055915be38a86650c2515b62248452861b00647c9830d1f011516236848a883f107c32644bf8bda11c497390c9097d0e9622c85ed0dda0e94312454188e217b427983b104d20d5229ac5c52055147e05d81da8a1f0b241668289102913fe3d3822f283513ce24f83712649134621783b2835f11c422c85ed035e0ec431244cd8bda11c49738459099a098c69e83dd06aa1ad496d44b78862486a242c0392986464c1768485068d03b622387410a8e48643fb913701da47c2242cac32942034a229c547085612321bec47106f910ae23887410a8e229c32684470df110762fc82bb05b60bfa0b3c58702cd0fde332861a874f0a042fc83a72442527a1e8ce4711f6393a1bec42f0b2640a490684490c9a147c65d432388e21d042a388a70fee1234223844903b24864218864d01da19120e7c665039d062e12c8ff30be6506c21880550f4e10ac1ae8499050a1614a4a9371288904ee09d85f304b20d4c191818b15c90d7622c85f313a10cce23786fa85ef081413085752182342c22c85df247e0d74242422b849608aa13ecfcb13a109ee22c82d7055a1aba10fc4e909d6502498841358ad20682087c7d3282e0fda048c203008209240c39273026a13fc86a83d080d702dc6d38be11ee601ba011c4a50c463bba00cc6310132008c087806b0152008c04c806b01120244130801906ca37041bd81b9094a087c019845905ae1abc0d6856107021c3c209836910ba525a10fc4a51bae37742a1865f0dae188c58b8d890117022c0998a7a80d7008c04c863100d6043e17b809d808211648ee9099030e0f34268829b24e6075c1be81a880d7008c00c846b0666018c02282f7043e) (q (ReplayFast.packedGroup 6 0x4140b682c9064642a408382c6864717b423892e705be19342cb85810cfe4eb2164c54d059242a48ee42c98082430c2f6847125ce041407e93ad05bd09ae2a6847108b217b4820826a8513153423884590bda40a418f8437051205e416486ed0c4a098c108c21106ea0342164c45920520c7c21b854d0046294c211836329150a2614e80970bda11c497380fd020a3f7c32882c905961664130933a80470a7404b854d0bda11c497382df03b21934144914b0b2e064c4ee86bb041a1a541b1802318f9064e169819301a10c7e2a685ed08e24b9c820832504e90b9e23884590bda17242e783770706142431242d588e211642f681da858f0e2415c42b38dae19ac56d427588e217b40d783b10dda098c13a42a388b2143213ac4bd1f420f94992426b893e0dc406540158fb6005212fc8ab08e2122c1ee81730792433403c425d8ad253b421e93ee844b137c096951084071ad41bf41f7894a13749f741cf8e2a13da0e3c43d0805046633e859081eb1c7412286bf20421efc21e9061023103b6847919480ab3cac2248549091a100407a825f00aa03b20cfc665172905ee10182c681c30e0c26140d9885e1b24345867d241a4b4c802805d0026006c23889ef0776164c06e8af5089246ec1d983830c9a0364261914b0b361cca06ec54d09a21124774406ba0c6046202ac56d189d008e1fa825d0772143a00ac0230152008c056801508e201542a480dd01c238547188e2920be209441584a500d5038606e80550a920054011806308e21234795843708925034412882b104e20c483080f501c205ec72540e188921194070417b894a393c70c85430e2a100c282843d09be049c02f8e070a660d4c71b40f5880203a623d85c9088903863d7928127e9037606e93411c61037602a8549002a008c23893411c521294a068825105601ae4189061277612ac7998e0309be100c30f848080ab00540118471017e015403584a5281a2094415883120c2037407083d081bb5034412883108e2100406e8e4701c31194a9940dda81a20ac83084a51daa169c7a28e36817f392c76a8e5c80ab4d047148ed51c590056011806300aa1d5c00a80551c42008c0178045036a398c70f857f094a50340f3882d104a20ac41787ab109241843db806901e602fc2a494991a76383c01b82e709be04b47de8e6a817f12947318e5d0e2211a429e84dd024e4fbc38780811cd6126c32a87190b8200dc3b883f5167d015601180ad002a008c0228055036a152401780631c3e15fc207882f0f6e02fc10c809f00d22b1c26984cf0bf22b4455d8453294102fe70f854908e2123479584470892107c2298747094a02fc73385430e2a2dec9da8b90817f02fc2a18665171d02fe017840f105e1edc4159061105a1eac71281e700d203cca4f8587293234ec2de8e1301d6134c1974055836a0054011802f00c6387c2bf840f1056418425280550432027c716853d11f608945634055894a00bc207882b20c2018c23880bf1cb601542a680dc817f1294017840f105641840318471017e037470e81cf1cc103762d388fb293e0a040758599049648da05fc4a5005e103c41787b7008a153420080551c3a079c03480f3030234ec09384cb13bd0156252840f00aa209200ac023002a06d403187571876129405f854901ba3cac01b844908a639ac39886550a861c640e340bfa81a20ac83088251092397438884690a7a137445483ed024e1c3c0408e6b0e321f2c01b40818a9a10043cd819f02f900560da8023015a008c04093411c5e419c2b184a5105a20ac3d5885320c202fc11880150902199436b8a6b00ce170200ac549113a1d040708e0309be140c020812711f20fe417784452686005406a944718a902fe717802f01d2120405f83f681d338bc833882b20c212942b1802f08e222743a08e0309be0384a7685030bc223e43268a0923f61ad485740e18e1e1c7407a40dd8a920acc1fa825d21ca143a040c02f010a4d047178e2d20ce129429e84dd08d2209440393ef0e3a02fc304860100de153431c40558a7a137445493ef0c022e3a011c055004602041c680dd0102015401180ab0016364c3ae8243064503760408055004602640fb808100aa008c00580dd085e0384072837d0d91039633e920e81c310bc1dd859304d640e42eb40dd8102015401180dd015617e419340dd80aa3654040800b0066008c0558d930b0a36ac3a184a50a7a13749f7871509024e649ac408180aa008c2388d631aaa02046ad93a50782119413a8549104a20ac418906126c210642c384ab1e66354c2fc84a509be11ec2018d66810306d4040409b87da22a2040c0550046358c6aa8d610afe02040398d56810301540118d631aaa129496a882b20c205ec21e84031ace10041738f451abe16cc36a4073843216a2011c0810046410404c80b3015600cc23882d50a921214039402388e20204820802323621124070865325ce09b421a80dd0156002c0198019013615a479885c30db9026e04b8b1d01362a341eb8039069903760409041004611c48d8844901c21944329843504da12d40058cf901ca1d3c81a83a280473654005847108522094415883120c202ac0118549090a12040748465009210642558f33054603746528ef481bb090c055800b01ba1202151cca51db903a6055800b1e5a3df412180dd8e2a) (ReplayFast.packedGroup 6 0x76425f85cd0c4a322407840618bda11c422c81db09d6526482a88ab14a642a4083405180a217fc05b8133002a002c05580a91b5200e408180ff019e023c9ac858480a302dc09987db002a014471580ad1aba00e4602810301fe128466980cf1c364b541708cf1046e15a441684c106a614dc15b85ae80a31f6c00a94991ca239142388051104a20c445493610bc249ea028c7db185630bc2ff80b70266417c70d8051008235740179067081a394c2508205220e3ee406a919501fa3f7c03091c0833f11642f685410dda18941d294d4832f04ac3fc419387121bb204fc373013d06466a68281069e08ac3a741318dda42dc1aa412584e20b7a063cbbf04ca391205dc4710bda09d40d784f305a1026e0058da8810311c422888aa8053005471540198322005604080a90102005400c80bb010250344159061104a00a422c801500323eb43ed8e5f0d62026a05dc7db0c4d020600a80190fb602ec0408da11aca031c25280150fb600646b28033005211647d68ddb0b8614f426e83b71b9236fc236826307ea04fc8e1840725ba0fbc5628de9098a04363878142810304340989041002a00640409499024a04ac4fd4081894a0202086d04100521164795810c8263410405d80291f5a04340148fad2082005400c8033094a4fe4412882b105e1f1483087c30262119402485c31ebe01d44ef83f50516524c4284131894a00a47d68459002a00647e88f4f076e22a404d8fab0bc21c3ca27410d81761f6c00a80191c4639343c68e5e81771f6c00a80190176359406380150fb6006405d8d6500663024603818f00523eb41308ddb0b8614f42528dc90c46363c10f810c817700a400a809901760272092c029002a02ac7d6830c81770d94014c7db0052064c0148015003202640598a0b005241040984081a7f2209441880ab002a00647c08f5b1f2500a600a80191cd231140148e330102393405d8e5f0a9204947b54081803200540148e3320823daa014c015003239a46218c4501021c3c0148e4d0176397c2a49499024a38446b284df044a00bc26295111c82150c09382c11cd900a600c8015094a020438790411aca0114017940d105620bc42987b7005232ec732819701e634ec3988e410802089418a8180832f01a453581df03ce39b444682491c4500a62a4854d005104c6055800b0066005400c80851f0211942528f070b8620944158f9320c2526477c812b09be115c9af85028177012400c8015049a04c2040c0bb0102065c00a8019013202cc50580990166031c01980150032123421a84a527f22094415883120c202ac7c08f9908ca01242e184191f2612ac2378f331df204ac26f860b28ce18242804197810202ec00a80191cd2393423284a5024a359476a940d1cbe2094415882708de20c4830935d09563ccc70884df080639b424680150032359472684370c4e1004795879f0f5e1754a2a4125894a012423280150032123421a8e65067a2094415883120c23d6c20c8e5f095611bc7998e1109be100c736860f1c821c740968500810302ec04081250327026405980c682f3070427340818176049400a801901021a6a092c4310919020600a80191cd202ec65d848d1cca10c419e8d65104a20ac42490610102049473687150a86067a092c4010f3e516ca4c8e11024a39040b1c71d04490496125940e8103005400c8e5f005211a429e84dd295e049c04040bb817615242a68125054a00cc00a801902c63fec2e18fda82c712947838015003220ac83080ab0e0a1202092c015003239a472f8e6d1c9a1c542d840bb8176006400a85490a9a41040638028821b301c6c78da1026650542dc40c7802a006405580a91b6102ee00c8015013215242a69041016600a66b28e691cbe39b4252802f039d005600a84591e56005479e801508e2116406381eb0bda076c2a68029026604fc0864029802a031c2a684590bda11c40ed810501760f742ca81eb25ce00a463e88210e5e147c068867f02da452c1ac810680530054063854d08b217b423881db020a02ec1ee902b0b8a1bb40f580b90a761c3c26d83a101aa00a426240f188e211640f585ed25ce0a741319195012e31f4410914b0a3e04cc06840c7802a3cf405d801508b217b4312847103b6153429a83dc8177005422c8f2b002a3cf400a847108b217b42a680bb026604fc063862518fa147a063c0bb026600542a684710bda031c1d8838906b9031e00a80bb026604fc09240b5a0560a7418f8097086e0b1c81585ed08e24b9c2bc857104c20d8c1c382cd0a1e193480880b500ba03c205dc0150a9a11c422c85ed017628cc0bb8023018e1bb43128a17073a322406840c788e217b451992e702c6522c10680c703b219342aa8192804711642f680230dda189415f819705bd008e815831f086e05dc2a681630046522c06341058d6e0cb205dc01508b217b404c81050c4a1bb42a684710176096410840bb802a11642f68099020a1894376854d08e205b40bc90a9017505e600a816d08b217b404c81050c4a1bb42a6847105be088405dc10704b231f405d81ee82c711c422c80410af20dfc17781b309520d52082c54d0bda11c4973902b04d610dc082817907a6058ca45820d14a6076432685970325058e23885ed07a64b9c020857921860dfc0d981a706aa15dc0b14105a05609ac21b854d01fa))))) (q (q (q (ReplayFast.packedGroup 6 0x647298015003201240228e2b04e630bc61580290a0e116404c85f304b2043c294810120fe18ac72c8e090ae61ce4331814700422c9454980ad008603e48b38d5c82cf01140148019002a38ac05683611ab900a60228019002a00a4715415d9aaa356c0a98d608053005400c80291cb2012402280bb0a9a006400a8c2f08b2026425a83971ca639140a980bd1c3500a626e80490032005439c853f0052198c71c87190efe234c4688859109202b495c8d5d1c123ddc27e4029808a0064014410f88b2031a085c6632345031e2f9825928a502f62f984592132477412a850d043641fc394872122c6010405e810e8093006400a8e56808b011400c801500a2395a022c4590d5e0b5c35a824f0be63f0c3188019002a3eb40a08e51008a008413886a7051614aa010c4dd002a006472c853f185e11ac0ae822d004206342858e0904fa5544722814502164e6a022c019002a011402480c71ab9057600a80191cb20d24381872f06a638240a392b90a16546443141419f5a093c22c86af05ae1ad4aa782c50c5e2232055c5e3035d017e38e805f09e24b5c05541318ac6322a055c2410c31026e2778832803300640558fad0135006615280ab0031042e43580a8815702ac0858051002a04c40058fee82630054055810b00a234bc12b80910072555c081801785ae005c1069106821702ac04c80b302060504098810b01560d9400bc45905ae093c2f986af041a522c19f8017027e319a0a0d557015504c60988049006611ac05580150132555c059814102ba3b849358f1482bb30140559557006611ac0a0820d05ad04c682080ab04ae005468c8f0921d604cc00591a9044e21b47e640ab82ba014400a809901563e2c0b38f852082040c08b8f2f026210d425a8c6d00fe120433685250789059e00a80ab00a23e2c0ae8099208215245f481170261036e2ae80da82bb014400a8169002a02ac7c49041002a3de40b38f870352070400a843519ca095c235803902060d3425a87a306a20fa42408ef110a217440ae853b09c23e120e0c01501ba059c7c384350bc6339412b803900660f14081834d096a1e8c18284812516196c38b8cbe835300547bc816707563e1a092c4e503c9043e84c81870436009c0eb829a815313747db409b802a02a46e6812517e22fbc318809b1ba200640878263027e0fd40fd86bd1baa1ce41fa8263238604fc16b8e91215a0da45418a3f0eee0722087c01508b213745f7846b1b6e04bc16b824f0d5e1ad40e08d870352051c0878d990f7201d20e0c0b702660d6c0fd872e81370054055809a824b02a409241b38462082c666902c835f196c8cf41a7838217720b9c5f304aa48920b4c0ab1f15059e2f89526826300547bc8f8714763cba092c051002a374a083c12f00d503f6041944d281901ae03586be81af11e402d93df24aa275479483bf01ad03ee25283b681db010436280570dc1037611e82431e5d02d67978da903ce3e1a00cc0a90031018611e82431b25014602885491e7a0182028c051002a410407680fb01fa03b4028801500c2037422c85ed08ee026482a80f10a76049c09f817502d205cc0fe813d016a0ef4376862505a208c43878cb91dc103f60768051002a018406e904108ee04cc07880fb815603f2078c02320a903b6028801500c2037482087db1aba02b479e8e2b004605d41ef402380460a22072c2b909d213ac05b84770bda4b9c020818928123f2c31286b91459037606e89ec80c3005403087db1caa014482080a91ba1018603080ab00a24104083806081b310bc66180d880bb11dc8028593085e0ecc973805d084a19341c186c9091a4b4c3c485d70bba0704072406180a2005403087db208202ee0568d5c80c3014423b8015012e1f6c8208e2b1aba06d472990670ac620b4412853700c202ec9a082811a9a527c70d85870b32440c91b86030496452480b9208817717fc00a88a90ade394402a8e5880c301440da80150fb630bc8208477293204cc05b9341293e03b42cc926f2296153497c4051817602ac04c805100c203ec078847108b207bc05d80150152450c1538da881e311c422c81ef0bf203c48d886890e0e3e82030c0bb0156018405d81078016005407ec0a91b51018605d80ab0176002c2ff8051002a025c7788ce5025601847c3860b04860dac17f8f2e80c3040c01c87db086a018207dc0bb002a0a947c440bb80a21f6c23880151c8a382423280bb1caa11640f784db1e7a22ac795853b1ca20f740a3858726c220dc41d88670f9214549cd8737024903c623881ef0072040c8d88f2b1e5202e412f80ce817700543ed8e450bf202ec71580ad1aba03c470d82370ad2417c41688250a6e20c490993611cb2161c04040f18fb6005461780bb1c5602b46ae80511c12137c7228465185a30a4042841d075638e4729812d0e3a158c33381c30476129c2518883110e22243e98831100e20a483093bb0bca179c207832f108a001442780fb022102ee00a87db1c8a11c49a0949f02ce386a030cc6d069a0eac1d1405188e2005409980b700a202ec03080ab01523e246d485ed08b200e408180cf03b5018605d829d054a025c03040bb80a202dc09987db08e200546158e550bda11640ed80611c5602b46ae80390206033a030d4990bda11c422c81db11560f7481584e909d6133403080bb0262) (ReplayFast.packedGroup 6 0x4b041c9872b036215c4a0484bb092e0352026c5ed06aa06ac3124023804618c404e8020804700846e0804d026a0b1c010809105f604d4163802101220bc416484a5005e15242a682bf00460b7a026c135058e008404882f10592116417b82ff281a20944189259209a0dc2025d341004300841b8804b009a0b02025c055060a012c14e8211006a00841b8814707ee0b2400491e900e20afc41282ff08de15244188be905e228340cc805f86760e7202ac21100420dc4025804d058215a401a82c9001212948f482bf10560154795906105be1c5420185431df610e421e843f09be097402f839d04624e441b94073857e0024164404b85920844166808105e207840108371008e01cc2388035026a012c1608569046e417ca6684c1105a2094417818305c214dc41887b7074617e4a738069057e03cc2a494f3051e484c16f848d189e1d0421b84470c9a0ac42e485cd0155012e010837108b2012a040c07308e20b34010837104220b240d082ff0102159c22c85ed11563cac16f88b307621b5c3358b9e81030b34108802106e201cc16481a105fe078c01a82c10ad208dc2fc86670c36440438a858701020b7a0d0c26d00120afa039c2cd04220c1403991d3058101ce0108371009b1164164804b80123cac15f402da3160b7a011c4590f2500862368021085e4b74010842f04224104178802d0582008c16f8715091a0b242a484a509ee0afa011c021085e553a010d04105e2084417f81e70ace501441685370f56008c182804b0582474c32c81a100420b342e082df0e1e100436990de8097008c182904105e2084417f9405105a1eac2b381e700960b7c32f85c10dae0b22025c45908da4492011d04105e2084417f9405105641840f3846d009a116401182cd043222ac0254023a0aa3eb415f82c9295e049c011404da0820bc410882ff08da0b042fc804d0502527c2c38599220648dc332824b05be0dccaa7842b057e16cc164404d8afe0b04820821105fe01cc166404b85920bfc16f88b3056500260a383f7076a001e2578461094a14f426e8825105620c4424885320c249d420b843b0a22135426b84fd000e0024025804d07861bd434c8331293a210440585530ce90ed676a82f1094a14f41da84af08c2137420680350422108c1b0839d025a0dca211d0eb01fe05141088513006a4bac43143b589ba17649bd4015802a0ed21e7c015079d0c0e00a830286af00541ab42e3802a0b8a20fc0150885107600a8c4c883300546284407802a320a1fec01518fd0fde00a8c1287d3005473b43e5802a3a021efc0151af10f5e00a8d7a87a7005462f43c9802a3ae21e2c0151d3d0f0600a8d6c876f005474c43b3802a31821d3c0151d750e9600a8eae87430054739439d802a37aa1cdc0151cfd0e5e00a8e70871b00546b44387802a39d21bec0151cf50dd600a8e7886e700546f84371802a37ca1adc01518d10d6600a8d70869f0054759434d802a31aa1a3c0151d050cfe00a8d6e865b00545e64327802a2f3a191c0151d090c7e00a8d6a862b0054744430d802a315a182c0151bf90bfe00a8df885e300546a842df802a37fa166c0151bdd0b2600a8df4858f005460a42c5802a39f2160c0151bf50afe00a8df6856f005476642a7802a3a82152c0151db50a2e00a8ec4851300547534275802a3a92139c0151d5509ae00a8ebe84cb005475a425f802a3a6a12bc0151d91093600a8d74849300547654241802a3b3a116c0151d2d08ae00a8eb6844f005475e4221802a3b0210dc0151aed084600a8dec83f7005474741e5802a3a4a0ecc0151d0d075e00a8ec2839f00546be41c9802a35ca0e1c0151d15070600a8c5a8367005476341af802a31ea0d4c0151795063600a8c8e831700546384169802a31da0b3c01518a5051e00a8c0e826b00546084125802a3232091c01518dd03e600a8bc8819b15d407640bb8036004c06640ad8946129c3d940ab87fe0d1a04dc5e3100d0266431888f0a2e4bec0554085895e390c93a4051a6de035c1ae4049a98e41dc20640458cc64dfa014c09b239d00563ed8014804304c483b906680331c3c50440158032005401080511cae11ac72a85e3010a00a4022880709be4b7a022c0150032008472a80451ca6158c0288e570cb200a42f18883104a068430990671cb21c746ae860f1c71011600a8019008a357409180150032012470d80290a9200840288e5708d639542f18cbb1e56391422491e301321eba024c015003201146ae802f0052152401080511cae11ac72a80ad0ad238ac65d8f2b1c8a103c4168825104e14dc41887af026a4fd413892a505e23962022c26d0053005400c802100a2395c72a85e31ca222a444180291ca601146ae8435096a396409a81a119a206cc70d40458032005472880291ca600840288e571caa178c4548825005e02b4207905f1c56158476c8e1a8053006400a802100a2395c72a85e308d6021426e883d106622a44129067285a35748208e448043014400a8019008a00a47298e2b0092006400a80210c2e394204cc2af25bd012621a80ba8053005400c80451c5602ec00a80190042394423780451c56012422c8099005239140a981251c3500a600a80190042394423784590be614640ed40218092011400c8015013200a471581671c36008405681531aba062c7224021802a)) (q (ReplayFast.packedGroup 6 0x722069c2590be60724239845903b62fc45f780d30d1619e43858701050a4a143d040d3812a35740878dd504b206340e4827f1b520a546e9828d052217cc239845903b62fc45f7874d032a138c24e84971b9a1ce41b4923b033208d46cc82e90082452c0694199827e28520cac1c9031a17cc239845903b60084276418d812a11642f981c90666373413f8da91aba172c17e8dd5080a36da07bc5f3039211cc22c81db031a485c8b280f6831b20440e4408590460a541ca82591a2a074c8b0801d202900f623e805b13aa148428e842d1e822bf2010cfad010a008401e83c529320e5c1db8303003204d63ed80088033137c09587f9068e00cc22b840d26f60dac415854320c2120400c8502807b52640108135058a06341c6803d04da0df201ec021031a0e341f486670ac60cf4416853704760e8401e8009047a0a84909839b090a0f920c6c02100c632648bc8008826b00843ed8009015e00843ed8009026a08f4095818d006602343de8829039200843ed80092a4e09b4110418d80421f6c0048135047a05ee09584a508ad04d601087db001204ac09a87db0012115c3388235015e07ec1b083de82bf08f422b415b80160f7a042cfad00420214795402182be15249ef817b29fa056c23e8f2b088e1fdc29891f1004105ee0ad847d0a9605ec18893df277a4e0c681417b82b6152c23e93df02be52f40bd874507aa455a0bdc54b02b653ec632847d22964fb20b1cf0106f10586356872c828f073c126873907ad04d625281d6826314f49be4125848204947e981311ffa04d46ee935b225248a42408271086a3fe414a8fff08c6162439d8194826b1f6c73081311ffa04d40058480826b1f6c8b64131848204c4339848082633f9c3ed8e6108b209049de853b026202bc6ee413184824db43f98f20824b41046ee80f38482016c7f3847326de3c8426f87db1cc200ac09584a501e64dec82b8ffc81e7002c1f840e9824a063404d8617048102ee1f9813f229602ec2a6818081770fcc239813f22960bac06880bb13ba028c9da83a88133537c04c40e1812a0bc204dc0071e0d00863a68161004102461e385410dd901ce039853b076e03a411e860b015e0d5c30681c880e701cc29d90550916021622d809080e701cc2398471010a14f404d80e1028206ca070c473012a0024236847103660d3c1db80e101d3088425a945081c3062c1db828b02a602f418a40d5812a035204dc0850a7a11cc039809b036503560578008813711cc042853d013a1f6c00481d70106021429e847108e600cc06a80e10516158c04284dd08be026c4418825026213d420940e1810a14f4239822081ab021429e8473096a02ae0b881c8813b1f6c048c0b30011021623987db00120214059847308de01cc120808508e20502042c47308de11c415b87db001201cc120846d04be02141248091046208e4167872913bd024612f87db0012099404880af049902463ed8009096a09ac12b954d02a6277c50781c2810b11cc2378471056e1f6c0048073048208f4057824d096a0a8412b408189ba5382039c46f0a7e11cc2a1826a80e302bc12f405f88c2119c7c0405588c20212025c3d50195012623e82bc805b212c4324023a63a1d4c010c3d50149002601082cd059200b41b8804b060a008c160800905fe0cf414f93191049002600482f1059200b40d0837080130b24016837100120afc025830500460b04506949907390086164804b060a00b41b8846300460b04010804900aa11bc2a384a500e20bfc1a282f1008e00bc506805f246101c60258305005a0dc423180230582178c01086590b12373c782873b0c860bc4118827102f50156016807306e10126016837100e6008c16082df0e2a012c182865b059200b41b885e3004201c41788055040a00bca0684a5009220b441282310a6e20c4309941d0ac2161c80f834a80e3012c010834500a900b601182c100960c142f18021005a0bfc2b182c9067a20b429b856f0262419416f870f0e3a08c41b982ef281d00b621782c901020bc4038802d057d02062198020805b00b4a06882b20c2129401182c10806136c26f9305073901c626e802f00460b0402583050bc6008416484a5281a14f441293ef2a121c741ce86a306e5012e01182c1009601c416f871501020dc4217934505e21234017853b0a920afc0fb82c8810302042a480728103008c160807105be1c540258471091a10d416482f1094a50340048543005e209415f93ef106210e426f805f26b901c60258023058204d425a82f100e202041b882c900120afc44e86f7073a0fe40b1837281031534238842f15ea164c1dd8b7308920382038c54d009601c43c3808106e243cc57a408180e20fe41b9870f009612d417882c90012089415f889d073901c62a6804b08e2008409a82c70bf201c41b8842f15ea164c8798b7307061e0c0d340718096153424682c9001203a415f404b85fe012c166805500460b0433382c9004204d41638563067a20b429b823b06e6061c4f8825105260a3c020918d14120bbc09f914b0405015616482ff00460b0416f8563067a1294416882b0a6e41840e3856e809b217419e402380460c142388459004204d4163804d030e09548ee81ef0a1a087c9608041036d0136011830508e211640108135058e013412a91dd03de436c0f586ed043e) (q (ReplayFast.packedGroup 6 0xa6401089dd0e9e208a049c051000a0f7c0e48021049a0cb407c80550942137404981cf0806217c42d85371052480c2f080b109a2026c1ac40b1800a0f7c0e4833d0435024e010824d039214f426e800507be22ac22380330342041c6788353067d01560188005046201541ef8daf222608d46cf4055846200c411e82430782444c6c940518fb600c46ab80051ac601443338d610fb600046ae40518fb600146b180091aba33dc0008d61210e158c0ca8b5c8087001c02891e8800300843ed8d5f0a7a13745e08bc5001216dc4118d5b0e6e001c8f4800100a900a6231829f0002000c014403d830e01640fc828d03b900c6002803100860014018803c808700846ec403d98022ff43ed8d63007a371c04d8dd0807b001401891b907bd00c601891b9008600f2028c001012500f601087db0079010e02187db00162f145e08d611aba356c003833c8087002c018829d012e1f6c02181a51ac9010e01887db0086357425280211abe2f045e280510e3a356446a8d5525aa001c2a740518bc61f6c25280211abe14f426e88cd00061312021c03108e600843ed800b1abe359c26e853f00a235942f187390cb63424021805b1ab601546ae40518e4600c201ec00b1abd00c63ed800902b600160188005063e00f431882e301c900f60028031063e0c9c01e81cf028202f201ec00507ae00f419f8021049a00c418f80e10eaa1ce412a909923ba14a41e681ad03320a6c11c83db14422bca002c051007a008401887db0fae02c46af8d551aa6357436894af0262215c00287d316ae0452058c0210fae172c1b480b11bba37346c484a5018f150c31140b1806604c4069405188e600843ed814f26de04cca4780b7219602944ea83850026015c1e682a917d6034c3608bc71762026c5fb403d804200c43ed80511abe09346cd8bf517ee00f4134812505de373425285430c4636240a7936f0242496c4f4934880a300f401880511b4614fc6cc84dd17ae2f4c3ed8d55063e026c0d093e31b2d014613482a300a217b4238812925ce1bb482a80e1035207242bb853b0209014601e82a30e56008485f80c701620a74272829d003611640d88051209502c601e84590042066404b80b107ea12c498086eb01f6051c10d83d7229a072207dd04b17c610da063c269007a073c6058c0d08e6031c0cc84b119ce15f2063c03d039e11cc6068c0b054609a414e801b018e0ab42bb80d72285031e1349252807b116401887290b96153418f8269059e122a018c0310b4a006c01e81fd01c100f60188673003500c601885cb0062116401e80c7067d00c601087db0062002423986d90fb600c46b38d5f001204a46b2873908e611642ac8d610cbe063c10c809f15bd00c601e818f006218c407d821b067e00840a3815d0332086411a81e304b214a454e415d81f6073c0188021049a18c410d803d067e11640c7826307de0b5c0e28ba706b20d741c0838881f700843398199031e086407d845908e617cc0ed8235007a063c4ef8dd704b2078c17e838905e903ee3398199034e052c3df9061295e034a018c0310332116401e80fb067e0f5c2f684711e7a35340f9819081f700c43398198806300c414e823501ca0f5c6f081a7083500f60d58223007a093401e815d01f607220d5c03d039e00f40ae80210a4a09320aec7db007a0022094c64f01c900f6239818f08b21f6c01e8d61004204a40cc80e50432027c6b286610b961f6c6b28d5f1ace15649bf412988e64b742398d33207d00f611f81b70042375c01e819901ca376c0ae805b26de04a4172403d836e08fc097847308b2422c32781a320960b946eb803d086d05760c787db02ba00840d581b7836e20bc3e18074836f172c91585251bc506c6699904a8357375c0a98dc4834f039400d8199024e0da4097814f13aa2b946df8dbb02a636d2054c4670151041626e81a080a3014421b40e5804211c42f6801b08b206643ed80e5001235746b081db2096172c9de82991a6622cc6b380cb014219ac36b84a5175605bc5c281051df9039622c803320563cf445584370a76069c0d481c9049a086c0e7866b0dae129426e937d0342104407241a7832a40aa0d0c03306d24df2072c31f024e039200dcc970035047e23981da80370664010801b01c203e419683590392026c126401b804216943ed801b1aba356c5e28bc11abe12bc00384a509ba47a420580010006001401a9275012620cc42c84930aa20fb200dc01b01a504761f985cd29f1006e22c93bd0a76008400d84a513c2188c4ef82fd1b11006e0198459277a14ec25284dd27de4fe49bd870f104a049c1b48831029e4dbc00d8043023e047493a845509d613a416d8beb102d06663ed8d5717be2f6c0108dab0342325c0cc41a18782116423985f303b6068402d8f5326de035a0d0c0211b562f6c5ef87db1aae06666d3809b1b5103de6e880f71b6d06567a9843681ef06546d480f7001635720cac0f71aba04bc122871d06be17fc0e48473053a00cc04687c10a6e32046e98295031b492425640f786be072422d80f710be14dc0c68da910862be46e9418da23a072207bc1c908b611cc89081c9065e51246c340d3839217cc07b825901a6408a07bc5f3039211cc22c81db01ee06340ca8d5d04b6411c0dd4195839203dc13f8da91b6e08e40ca8dd5004232cc6e641958b96) (ReplayFast.packedGroup 6 0x43c357870f0732137401581b30a7a1312032c0af083d018602e805700021f6c0048061005609cc0978a390441018602180010fb600240308065028201b2032c001003e1f6c004804300c2019422c802b025e15340a083cf011a1ee441892590a8a0ef40ec406580c2010c00087db001202bc0a083b30179018602187db0012000403080eb00ca07940d683f080cb01d43de88292809018602b87db0012007c00087390cbe0184032832303ce50142b3882d0f5646cc144406d815e01ba032c53f0a4a0be438c885f10aa1df436b831480c3015c02187db0012000401585f304aa061c0d692a1015e01bc17c885b1a8a1b8a02ec0010fb60024021805700ba16940fe80af192e08b202ec5a51daa07f40b8405780861f6c004800100ae169401081fd00e1015e3ed8009003e000402b805d0042095c1358d1d24b10176010826480af1f6c004800100ae008403840578fb60024000805700a20a742368459083e0084a02882f0f860b5c12786af04f601d435a838913be0d4c9424057853a11b43ed8009003e0004130841f004209ac252940d105641841bd905501e606e429d865f0dae4c3458b808b06e9014601081c2808700f404e83c4807b1f6c0028008803f04d400282a701660a2c000801f074a04bc0158a390063008415b401f800a0a9c22c828b000200ac13181fd094a1694010837b07ea470c15b83ef054a2b2408684f6800b02bc000c00100620f04010824d0fb6002419680f9000a0f7c00f865d0cce0f5c10d85f90392026c02e8358803f0004010824d0fb6002400283df00620f0411e801f06d200cc04687bf20c252bc0e4401f800200f419f87db00020024097801f0042093400283df006603d429e8072807b4d6422684470916153400fc0010fb6002400283df00620f0411e8021049a073c01e833f0e2a14fc65c838d0d460c7c2b4801f0d3900f6000800507be073c01883c10fb6002411e80211966093200fc4a50391000e0a781368003010c3ed8057007a2f1c5e18051024e000c0308d551aba1f6c0188d57000a358c252801f00023592030c18704a249cc1778041041207e406880df2875000e3ed803d000a358c0108d5f17822f1402b80431ac2357419e8825000e356c7a98d650bc6000ca8490531aa501463ed8005007a358c0188d570042357c0288d650bc619742338060809b0134a57406180421f6c6af8d5d008612944c892c680071f6c0028d630062355c6aa82370042357c23384dd1ac2027c2b29033176e221c00680030fc1014614a87db007a00846af84dd08e63d4c92880a51ab600746ae8145029e49c429e843b1aa60d24a688862807b0144032803d00c200cc010808d0f7e41840368d9b295e3662036c08100ca00cc01e8061011a1f0429b8eb100d902060328033007a018404687b9010600840188dab29ca01b2030c03100c101b602b8021000a01b45fa8bf70126376a036c00500ae00c40408be100da024c6d84081800a015c04090030cae024e6498299052e02ea040c065006608f404687bf20c252bc6e9403d80ae499c128818700ca020c2398043004249cc829870923f601043eb808104ce00f42e990cf01260aec0ea82db2476553c6048beb17ee2fc404c8c0c812711cc22484888103015c8fd8561008209440c392670e1249cc028806508e6008401880050ad60a0c04994110aae15ec33e84b91772020c2148139104a08f40404093806223d42b5821d00ae001414680bb22d5020601080311b5636c40408da680cb001460184d906d200cc01080051bb228e46e8405780ca008401880050fb6015c6b18bc71abe355c6ac84dd08ce537404384d91aa5015e032808300ae00cc04980a7011a01461b4812f00a1029e01080310f821ee429b94e51b56210c4ef40938066015c01080051bb200dc097808d0f7e4184a5780f680cb00c400287db00ca01ac6f2406580ca1f6c002803100d70a54239818c80cb008400287db1bb636fc6b284dd025e00cc035853d01ed015e01880050ce20dac6d740558b42547402c848e80a30eb426c835317cd010e02880550942008400287db008637946ed8d65006608f402b808d0f7e41849038dd280af0f5c60487db00ae3592021c0050fb6010c6b183df1806015c01080050086376426e87db1ac600cc0988dd08087010c2f180210fb601946af8467001200843ed8d5f178e128426c8d53010e4b1c6ae406580860154250815e808700843ed80431abe09345fb805789b20da2021c46709ba015432e84a1003e1f6c02183270352002418f8083006608f4a008369176e0cfc05b85610ac60ee41a881790435010e23380550bc6128400f87db00ae35543ed8bc317822f1c5e28127094213646a980870da2019442b88fb1ace15341fc817d030235740ac80c100861f8c6ad405788e6049c1b483ad26de053c865805900ae02941c283cd23ae0c7202ac0510942008401880050fb636ac1e08be11aae01b46d78db108e6119c04983d900aa364c093812f008202dc037814f06a20ee41c280a6812700840188dab000a36bc3ed8d5706d2015626e84670bc6020c01991eb29ca11043e18825011a1844209405180a20084018800500aa36ac1e08be100da36bc6d482970532324c01984dd0a7a02ec083806e80ab024c0288055094202c4455844708ae496c1b440b18126)))) (q (q (ReplayFast.packedGroup 6 0x11cc0d1801726b6000418e8c170e4e28346234099aa4654247264091801233542ad808b9e52047a03ac9d5001101ce92a800880e313e40388b710ebe2db2038c7590ed22dba036c487092201b43b9876b168101b62488b430ef22ea2032cddf001101867278dcf1cd901762a6803c80a7055ca9b915280a32dbc06286e880875124004403d801234cc2464031829e002200fd043001100663398008802f52ac0044015852a002600c8459002a005c8d8801f00120a2a00fc015002e0024aab803c8013007c01884610032025400480111e0e026c4128831056900f600b8015096a0edc018850700320254004845903661ce433184050512096403983ef046a2c62018c043007a00c2021c0150b4a01d400c403d802e005403084b5002e005421a80390032007c20a803d0aea082c39a85db24d206f419580da807b005400b84350032007c04a800900a208d401e80e913c2198c02e825915f500f6010826a802f00542d28019012a00240fe8001003202540048171003e02cc0108ed504bd005600f8019012a002420a804300da00f401c80210206005400b801500e201b400f84150086006404a8009007a014c2d081030072019405b8133180a334c0678e3f282a475ca2d8b050bf50056010806d00320254004803d008600cc1b080ff06ca005451c825f13c20172038c019012a0024036803d0206008401c8043003e10541068c05002f005c04c406d803211c422c8021115616b4021801f082a00648158437012a002402984591156040c01085ed16be167c3128cf7033e12f2021c01f003202540048033082a116402185ed205610dc0108103115609ac0d9806d076e1014144819f0a821284060406d804211c40c5806500320254004832501e2024418a8127077a0a22021c01f003217fc021841500da045c04e406d803217fc021810300720d9400b4065803e105400c8095001208840108070803f022c065806d003e006404a8065001101b6045801900da17b429382b88117006400f822b00da1164053808b016608b2045c019003e01d604a81fd001101b600f806d045600642ff8043086a025400480211faa040c25a80bd00fe31b4336406d803217fc8208042803f022c036801f20820e9a036c01908b201b404f834f00ea02c6658800080eb0c5400c8095001211c42f692e70b4a1164a02882f0f8601d40f7828904b200840808192813f01b42d284a501a6018c2528019012a002401985ed08e211640ce80b10e1e027c26240b18042018c00c85ed08e2169404a800908b21894315820d046202bc22b80b1024e431c0788219068e12040f386d7157d034e0008019012a002401985ed08e2116401090411156099411383b10183492c27b406d88e200642f692e7012a002422c8021018201b40009041064a0d8445580bc80db00642f6845908e2067404a80090066034c38783630c5608c4134806c81a7008400c8095001200cca8884c5025e14f42a189df04ca283c07940c1803217b422c8471033a4b9c04a800902460d3c0c490410002030406a857901a609f409583e881ab006404a800905a205c2069c019012a002401984590c42157c04fc53b013d030600c809500120d8c0b840b381aa0062045c0b320820d6c04540b38c6200f2045c0210c62006404a80090bfe0d3c1a682650086137429e803300a64df4097808b01c209d2058c8ab007902ae2188000803304d405980c1003202c405580df027e008401e8001094a5034057882b07a6070412f834720c2137429e809b0ad2100c27e822d09021c3c06c854d07f21e7c2bf8a0316f502ae0608019015602c605880d3062a15a407283e901d704ac09c40e5820600e405b8133180a033c25087f926b20d5a070c13f020600e405b90eb19a60d449b4814d160a4802069d041004202c402980e101a60f4c0e0825f013608b2070c1d903860c340b3809a81a7129408180390ad24b543fc882d024e04bc0458537218602dc8758c0519a6484c0a8814d23ae39bc58292010302166c2a680ea803303040588019015603fc1d58361002a182c110401980820304069813f21860d840008021094a02bca06801907660f4c0e0825f072e001c05b83510fc608b2069c0c10162034c06fc0c101620004019806d81be04bc03640df811a1ef4414940c81a7008482080ff075601c400a860a8197410400040b1847a0dac05883b70d46129400c83968183075c1fe8407078a0084124809b0792410400240bd845a089c132840504e902c611e8243068d02460598bbf04c60242053d1b10001027e79e803c813b0d3c11083b7062a054c14540818196050a029c0812836014c189830f06320c5c01c80210206459c92786970396102404cc033094a022c51c845704be08d40e1408b825600841ba841d0832026c1c3408180a607448b3407184ae06bc0b4809b0455015e35686ee807b00f43ed804300ae002400580618042097a02ec02113bd015e3ed8009000202bc00f80430fb60024000846709ba178c0058070808700043ed80090056010c02b806100ba02bc1db8a39025604ec1cb407389ca0c52038c0fd076d0176021805700ba018422c850700e2071416b86af0d6a50c47f985f304c6500c21b838115fa4a1428f838909320e3c342804104022862038c04300c2000400f87db0012015c02e806508b2) (ReplayFast.packedGroup 6 0x6b4862842d07ce0f8c2ce809113ca051c344913b09064c7489b806d0325017e008805b0339008e04e80230bfa1c1c08f40118fb6004405b802101823b54059401180420044079810d001204f4095805f038e0084098810d001204f40958097094a283422b8105012606a202fc021021a002409e84df005e06940c98fc10245004604681a50326008404e8459007a0044017806300ce0024071812b00be10dc8158a390202015407a86a50009019e3608107013603c202fc08d013a4b740d281930042116401e802f012e04ac51c8107019a01bc02f814f02aa062c17383772296047202fc08d034a064c017812b1472033403780f50a7e188c25081bd0106017c080813f013a137401081a508b200f439c806714fe05dc1808a3f10ae0e7a066c107012e149406680de80cf00840d2809d08b200f4031813f075e273c068806705d6281402580e481c704dc76a80fc811b020c0178097039603d4083813308c2137400480fd011a20cc9fa858701c610a40dc88250126538408040e381fa04ac09980830ac2023c8fd80e300de040435f94e10f710236095802f0f76209c157808d0c0e103a0e5c02f1daa03c40048a39025604da0e4c5f304b218a20e3c0210245007e00f91ce838b059482f81348387035c1ae41c188b217cc08f41bf88ce2eda0afc041037e477412a82d90a3603b43d0868102be11d20a3c04b028d021604282d480131364004400380060022011c0230011047e08f8008817702ec004409381260022005c00b084101ae004800b00d502160428008816b002c05a401b8016006a024c0490011017e005805e837b422c00441bb8b560022066c0cd0011035e06b800881db03b400440dd801603720dcc00b0b0906de7a980088367002c16e41b18e4e00220d7c6e1001106b621380088357002c94d41a980160daa071c0e30011069e9338008807f002c01f408f8016023a03bc00b00ed06962e58008834723dc00441a1848e00220cfc279001106769b7800883333e7c0044195a7da0022037c00b00dd064e005848083232304004418d95f200220c5cc9300110626867800882ff432c004417d8a4600220bcc1f1001105c69e2800882d72f440044169a4a200220b3d23b0011058ea3a800882bf496c004415da87600220add43500110566a03800882ab0a640044151a2d600220a7c2970011053645d80088293439c00441478016438a051c0a3001105060058f9c827b002c779405980b2002209dc47f001104de0058eee826b002c7cb413380163e22098c00b1f2104a60058f8e8247002c7c2412180163e6208bc00b1de904560058c1e821b002c675410780163392082c00b1f2504060058f8a81ff002c76e40fd80163bc207dc28d001103e6005826e81ef0a4400440f580163de2079c00b1ef503c60058cde81d3002c10b40e580160852027c04f00110386005821881bf002c79740db80163cd206cc00b1e6103560058f36814b029400440a181420022069c48f0011032e0aa8008818b056400440c1801638b205ec00b1c6502de0058e288167002c71540a7801638ba04fc47900110276239800880b7016c004408b8016447c71440718b764962032c5a30011015602a800880bb052492c405180163c040b18f968097002402c81cd091d00f6004845d00960292015c0090bea022a002c0050fb6394a002c00b001200ac7d884731a52349c7c3803d0b960144118823502ca17cc47b81d5037248ec259800480a300240108fe10b963fb429f845900563ec42398d2909b204fc24d8f15025632e438780511fd6156439c825914290146004802104a60a648b88070807b00240158fb11a52349c7f4803d01263faa01ec00b1f0e08f40158fb1010600847f084dd08ce1f9c38a80af1fda00042a6860c8057002c004808900423f847c3835f047204bc0198cb3011a3fb43e085cb00d614dc7f488431fd5002e00486730015006639c86d700a1005e82580088017005c0058018804b4ef400440178012005c02e83eb07f600640958021053a025c2398025034634e491d40178012008414e809726b6000400c802b002e3c5c6568caf19523c7c04d8473007a28e478781a303ea02ec5f1405d8012006409584df00420a7404b935b000200ac239803d034600947f18d39281a12949be95112476452c41284570a7602ec3e9817f006e05141b691e0804b002423981a3007a0a7404b935b000200640158a391a5a48ec18480bb027a09fc8d0903f1eaa08fc17285251fd23fc41078064803f162430a40198012447400c805d0012007c9ad8001002e383ca06882b20c230fc61d84730346008401e923b1cba02ec01294ae80e309dc4fa816b14f5018600487271daa30ca02ec009223a002400f84730db2395200fc01f007b00242398286803f0024239801f091200f41fd800926b609fc8dc82cb041e10da01ec00900ba0a7404b8473034648ec18d911d0079007e004805d053a025c23981a308b6007c91d831b007b0274617401f80ba00841fd801f00c2153492386e700790186004802108b6027c00f83fb0bfe017439887512306002402d935b00ba000410783431a6601c4030409f801211cc81f8449003a3b5c004406180c2399a02ec00921fa0a7404b8299034a509c0108473034606c4224906923ee167c344805d0e9d0276004829d012e)) (q (ReplayFast.packedGroup 6 0x14dc83080652a9e0492012ce4d001a503425282c3105640ac8308e4b2a9e0f42001c02f0026000c0d88025001a137429e940d094a1314415870f20c201140308e4d02aa053c0c5806d0612392c1e8854d0985018664b81b5085e39a4aa787151cd901160068003004a50344159061104a2124017853d09ba131438784a508ce0114217815a808b02740308e4b08b206940468173007a3c6c727808b0ba60112030c3d10cba53942a689a6804b000c723805b192e10bc0ce8e5d2a9e382c09284df0e2a003401785430989000e0178013013a00940aa814f001a01840c5830900825034252882d105614dc830806d00ca04942a684c300fa1c3c0018e0b044a02ec4ef40038a9a000c03540659cba0034201836f09b6137c118814d00ca4e44705406d88b2069416a808d1e7a136c1ee853b098a17143879314804b1054012807b0019009601280419daa0032012c0251cba00348e98e1d281a28344168e0b0a6e210c35189de804b11640d2800d004a14ec22c802f0be6070426d8ed5024a13143878719064218aa009c013024e01043ed8081001a021403b806c810b00848bd4041809e00e40f64013a37e1a44346867f0d260b6404e80210fb605fc86180d109da004c020803903820284040858302da00348bd8c3b183612942b48b7a80b3016407d80d280fb06841ff816680f7397c76a8e4c80e3020400e4067807603fc033406d805e4df2033c0f300f1018e3608bbd0136019a00bc0ab02e10036617800d010e0024704400d80c6395c0108e5108ce13740068e1b030e005401780171caa02cca7294dd104a38e420782510ac24632031c00d1c36005c01ac1a700d500560068e1b002e395404e80b3185630bc027803b0092028400e8005030e005407d82ab1cae03cc014807d0156391200ec03b01c6036c03e400d813a30ac6178035001a036c03d400d801a007472b400d8166078400b8e55046e15a4819819b11060034a7280211ca1007600b818f185630bc2fc801502d20074114809301f100d600b8e550ad2063c05980050afe078c01a8e57002a01240318aaf036e0b0a024c09d009e028a01ac0b3002e39540028667046e00d40c783e0802f005c07084590391005e0248e1b016601c40f080851cae038422c8c2b185e043c2f9806d04b2396408f866301ce0a1431584e325da394439c8adf0ba6005a073c4590092386c0428e57016617cc08f80e104b2068c002924102a6391403a83bf00a101c60248e1b010a395c22c80b3003602c400281531c8901260428459013a30bc024804f003600ec05880a100aa0ca40388579012f11640c391dd0be6009c25d811e80e3061c07381ae8093069472c8049185630bc07640498166021472b8663005e11646158c2f0ac2025c207807100ae209472291011092161c02884ab0092394426e810280930124225410388ce14fc948408588b20214070ce3908b202740598c2f004200240d280251ca206347048e59007a395c096866307b61ce4085817514fd01ee02780390142028c03e83410001018e03180e0800301ec000407d80fa000203cc079000101fe03f800081ff042400040f3840e0002078c213000103960ff800081c7082c00040db886a000206ac103000100e601c8000807700ec000404f809e000205dc30b0175007e231801e819b47ec0af405d80ae0172038c05700e102f609d8fa0816b3654361409f80ae41ea04bd0790309023604e92dc810302bc008407b809e01ea03ec04f00f901e602780788037058c00d40778042067a036c0f71a29019e0b58d2080bf05ac64d405783d20042028c05b013e10b201fc16b01e10046036805f0022016c04e817d00e601d401780630042067401f8459192e069400b848b0122038406b80810a76019c4e8870f0c3a17ec00281f7025100fe008805b033a0084036805f007e014409081c5026a04a4046811680a301d4065802100e605ac04b842f2a9e05c42468151032614b425c93e902b205b40b7811902860ce4068403f80be169401f807700ad00fe2d2801100b60674010806d00be018c05a805103ce00fc19e80d501fe0236a85882480af017c2d2857f00c6038400880750196016c0ce802100da01cc017809d155e103c41687ab00ae023436985bd0b0e10b425c867d0d161ba4377931d0a9a0ffc3cd408d95a62b3c2d285fb15a202449aa876909061a241e5819280af00bc2d2806d00c6017c070857f159e103c41687ab155e004402d819d01ae01d40658021013a05f4039816b012e2a2c56a808d13a2116c2418ac70eca064c02b85fb222e055a02bc5a5012e1b4c02b85bd060e18dc05d8141037202f2046c5a5013a112432486ff091617ec3c7816080cf116404e81a502de019a03bcd9500ee036a02fc01100be325c22c807300ea016c04e8017011a3cf40668455077e10b48368cd523ba0954347811b0c5a008428f40cd80220d7402f408d80be004403a805b013a05f40b5808d029e0b54010819d02b205b47c182d2811b017c0088459002e01cc03a805b013a0d748ee851d077e046c048842c810341aca348f1a80bf017c0088187085e05c40c4807501021484020822e8103017c65d801080bf017c036c1b70021017e010805e80cf02040c9405f830e004403980fb00ea016c04e817d02d6018c04b805f0292010417680bb004e) (q (ReplayFast.packedGroup 6 0x2740508145007a002c04a80070a8600e406a80790096070426d800900664df409380cf01721a0433c819106fd002606a803900f22b240258021009e067404e80a1028a001c36b8009016e3934723866b23590026252809d009e02840a2817d0042004c00480c11866397c0b3815300ce3872004c38b005a27da003c125000e39b4727838b243e4a4a003c53d094a34043118f1080071f6c00c40018fb6001400a8021002602740048003187a397461c8c3f009e05f401c80d5000201e406d80ab0096398c7258167000e019c9158e208013001400a8021002602740048081009e012405080cb001e003406d8045009a01fa006c04f033a00340bd80b500ce00ec021400d80420054007809d009e05f4019801300b20034095816700ce28e409882351eb9003e0318d38801b013c0ce800d0169002600284a500660054209882b20c200240078081002a008404e804f014206740a28f1f1a0200c4a57400f802a00140048081001b027402d80590026013c033819d195e059a004c033094a104c41590610042004c04e812b240e332404081311a7208d47ae805900b600a2002c0150026027400280091a5a1f6c006800f009e012405080cb0002054406d80670afd003e00a8009015e04ca004c009010202740108005009e006c0be80a1033a032c02c81c107123ca42bc80670076025c179868509d9002e22c85ed005602f2004c0950019001600a8021002602743ed800d0106007402c805b00223f8c0998d2d1eaa13740048167229608d478b8309017604ac035803702963fbc65987c10f723fc43f287d3256e153403e81950bc2051408981110692003c005904500a60012008c7db001a06940e0801103263d6400c800101b6008c0024011813a00840e0801f0fb6003400880af013a00840e0801f0022069422c803d0fb6003402780490002036c00b819d02d2001404880231ea23d1c5d38f568047000406d8039009e008411a92ef05ca060c09380270046277405c40118fb60034019801101be013c01c80d50002036c00b816900f2001407a810103be197c665401d8fb6003400a80251a5a0072012c1a50199007604e805b00b2004c0b3808100cd005600e8015210200340128071000900a60338166804b17fc00a8025210200d2012c015003a17fc840800d0026027402c805b030e0094118823d0352041c05d83b902b90096840800d00260204027804900ce05e41508d2e802b007400a87db0019005600e8015004a01040ce4025803a0054012812b005215a47704029825e04ac00e823d010617fc01080131e26327c77f84dd012606fc78c4025803a005411e80af0002036c6ca8138802b17fc008804f033a03f404787db002a0374075401d80260274252801d0022013c02480a1028a032c0128029005e011c2d992d500de2094415884920c20e2c47d94af007e064c093854d07f20604026c0ff02a100be01087db018100a6012801d0022013c0ce84a5004200a409e819701b100a60448025013a0074008804f014205140ce84a50bfe011c68080310ff1009604e801d0022013c05080cb028a0124010801300ce00940a8803f1a020432012c01d0022019c840809d009e02840658049002604540a8401d802602740179081004a013c0248067003a0284065804d02d205446238c37005206c2026c02f2102009401d8067047a010e019804f033a02740be84a50042004c06a80790096103422b816702561b04651805f176a001a017c02f00861f6c01280478fb617fc04e804f014206740a2804d008e059419e882510920e2c018404d809a0594023c0db0001011607880e50291010e3ed802f094a4b544159061295e209442480430bfe0274012804f01420e44018c013013a013c01c80d5000205f403c80db0156012c07480bb046500be2528021002602740188569046e4b544168537242604942a6802f009e012401c80d5000201e406d80ab03be012c07481ab299a06ec185834306ce060c06184c88087010c0ce8025009d00c601080311dc6010c0ce8e1d008302bc0274031894a00843ed8e1d047a03ba017c7db004b02bc00140018072035400040238072035403c80d100960cd4074401f877e066200cc0810007004401080250c62000c0228055013a007c22c81a5004600bc330800d058606ec0188e470032393a018c05d16aa1b5c092402f803e070426d8021002200940d280450006396c7248e67066e003200fc01100420114001801f1cb60104724401f802200840188271005e000c012804500ae19840308e4b1cba30f461c8051008e017400f92590bd217ac39c88331076209c3db840d00d24edc05688ac80c300bc8e9829f17b2019470c86a3036500c60018025008a02740528031001a02fc03080658c6200bc2f1829f20ce391c70380991049016e07b80c50149014672591cb1cc5011602280750196016c0ce809d02fa01cc0b5802f002600340288e5d1c1e28e4096805902a202ec01b4051801a011403a80cb00b6067401280030cba018404f85630b0e014425c93e9019212945c140618bc6396c70694ad28190116001805b033a009431881c2804b000c0178025036e397c0b580750196004c039815100b2016c0ce8e11013a05f400680d71472070409680bb1c8100960018025001a3b54a0684a500f60b0c416882b2056) (ReplayFast.packedGroup 2 0x8404e8005000211640d2803d0006013c00d80a1033a02c40a281bb001602540038009001a029c7248e5b089e399a006c4a5001a04940638f1c801b129429e8d011e1a3f6498692cd015100267fb8fd71a023992003c005004200040d28003009e067422c801b0162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36299 : (runProg 6 (evenMask 217) (s36299,get4 s36299 0) p36299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [44, 4] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h46 h74 h80 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u46 (R u37 (R u34 Z1910 34) 37) 46)
  have u40 := (R u104 Z2011 104)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s36299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,Z7849,(R u1 Z3 1)⟩,⟨Z1026,Z5085,Z1026,Z1026⟩,⟨(R u80 Z1652 80),Z6019,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2755,Z6918,Z2755,Z2755⟩⟩,⟨⟨(R Z193 u72 72),Z3799,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 Z1178 85),Z5190,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 Z2042 104),Z6158,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u121 Z2935 121),Z7067,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4176 u120 120),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u27 Z1377 27),Z5474,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6514,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R u121 Z3137 121),Z7348,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R (R Z4576 u36 36) u120 120),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,⟨Z1523,Z5800,Z1523,Z1523⟩,⟨(R Z2591 u98 98),Z6767,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3289,Z7658,Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1070 85),Z5113,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1801,Z6058,Z1801,Z1801⟩,⟨Z2797,Z6956,Z2797,Z2797⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3833,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u8 Z1204 8),Z5350,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2117,Z6274,Z2117,Z2117⟩,⟨(R u57 Z2951 57),Z7116,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4272,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1395 27),(R Z5550 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,Z6592,Z2415,Z2415⟩,⟨Z3186,Z7391,Z3186,Z3186⟩⟩,⟨⟨Z909,Z4640,Z909,Z909⟩,⟨Z1544,(R Z5858 u120 120),Z1544,Z1544⟩,⟨Z2645,Z6804,Z2645,Z2645⟩,⟨Z3317,Z7687,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3665,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1113,(R Z5151 u36 36),Z1113,Z1113⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6093,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2827,Z6990,Z2827,Z2827⟩⟩,⟨⟨(R u74 Z489 74),Z3874,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1232,Z5388,Z1232,Z1232⟩,⟨Z2224,Z6384,Z2224,Z2224⟩,⟨Z2999,(R Z7154 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z711 80),Z4392,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u91 Z1428 91),(R Z5747 u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2441,Z6694,Z2441,Z2441⟩,⟨Z3245,Z7519,Z3245,Z3245⟩⟩,⟨⟨Z935,Z4708,Z935,Z935⟩,⟨(R u27 Z1571 27),Z5953,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2673 u36 36),Z6838,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3378,Z7727,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z139,Z3750,Z139,Z139⟩,⟨Z1134,(R Z5174 u120 120),Z1134,Z1134⟩,⟨(R u37 Z1969 37),Z6124,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2866,Z7030,Z2866,Z2866⟩⟩,⟨⟨(R u91 Z544 91),Z4104,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,Z5431,Z1307,Z1307⟩,⟨(R u37 Z2291 37),(R Z6465 u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3076,(R Z7313 u108 108),Z3076,Z3076⟩⟩,⟨⟨Z770,Z4492,Z770,Z770⟩,⟨Z1501,(R Z5777 u36 36),Z1501,Z1501⟩,⟨Z2541,Z6727,Z2541,Z2541⟩,⟨Z3270,Z7561,Z3270,Z3270⟩⟩,⟨⟨Z1001,(R Z5043 u120 120),Z1001,Z1001⟩,⟨(R Z1629 u16 16),Z5984,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2700,Z6879,Z2700,Z2700⟩,⟨Z3491,(R Z7823 u108 108),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1030,Z5093,Z1030,Z1030⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6024,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2762,(R Z6925 u108 108),Z2762,Z2762⟩⟩,⟨⟨Z247,Z3814,Z247,Z247⟩,⟨Z1183,Z5215,Z1183,Z1183⟩,⟨(R (R u104 (R Z2060 u72 72) 104) u120 120),Z6162,(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R u104 (R Z2060 u72 72) 104) u120 120)⟩,⟨(R u121 Z2939 121),(R Z7088 u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4192,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u91 Z1381 91),(R Z5490 u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,Z6522,Z2388,Z2388⟩,⟨(R u121 Z3144 121),(R Z7363 u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4592,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1530,Z5820,Z1530,Z1530⟩,⟨Z2600,Z6774,Z2600,Z2600⟩,⟨Z3296,(R Z7670 u108 108),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5129,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1814,(R Z6073 u108 108),Z1814,Z1814⟩,⟨(R Z2802 u120 120),Z6973,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u8 Z354 8),Z3841,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u8 Z1209 8),Z5360,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),Z6281,(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z2955 57),Z7123,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z679,(R Z4300 u120 120),Z679,Z679⟩,⟨(R u27 Z1399 27),(R Z5616 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2421,(R Z6640 u108 108),Z2421,Z2421⟩,⟨Z3199,Z7397,Z3199,Z3199⟩⟩,⟨⟨Z920,(R Z4660 u120 120),Z920,Z920⟩,⟨Z1549,(R Z5869 u120 120),Z1549,Z1549⟩,⟨Z2649,(R Z6822 u108 108),Z2649,Z2649⟩,⟨Z3323,Z7702,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3697,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1122 85),(R Z5156 u36 36),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1892 101),Z6098,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2845,Z7005,Z2845,Z2845⟩⟩,⟨⟨(R u74 Z501 74),Z3883,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5400,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2230,Z6392,Z2230,Z2230⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7163,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z742,Z4412,Z742,Z742⟩,⟨Z1447,Z5751,Z1447,Z1447⟩,⟨(R u104 (R u80 Z2470 80) 104),Z6701,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3257,Z7534,Z3257,Z3257⟩⟩,⟨⟨(R u27 Z954 27),Z4724,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1585 91),Z5957,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2681,Z6854,Z2681,Z2681⟩,⟨Z3390,Z7731,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3756,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1139,Z5178,Z1139,Z1139⟩,⟨(R u37 Z1973 37),Z6134,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2874,Z7034,Z2874,Z2874⟩⟩,⟨⟨(R u91 Z554 91),Z4120,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1344,Z5443,Z1344,Z1344⟩,⟨(R u101 Z2320 101),Z6474,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3099 u108 108),Z7318,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4516 u36 36),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1507,(R (R Z5784 u36 36) u120 120),Z1507,Z1507⟩,⟨(R u34 Z2560 34),Z6732,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3275,Z7566,Z3275,Z3275⟩⟩,⟨⟨Z1008,Z5066,Z1008,Z1008⟩,⟨(R u80 Z1635 80),Z5993,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u37 Z2712 37),Z6883,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3508,(R Z7827 u108 108),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3596,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1034,Z5099,Z1034,Z1034⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),Z6030,(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨Z2771,Z6930,Z2771,Z2771⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z3821,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1188 85),Z5285,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u57 Z2067 57),Z6237,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2943 121),Z7093,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z640,(R Z4240 u120 120),Z640,Z640⟩,⟨(R u91 Z1385 91),Z5496,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2403,Z6528,Z2403,Z2403⟩,⟨Z3160,Z7369,Z3160,Z3160⟩⟩,⟨⟨Z894,(R Z4605 u120 120),Z894,Z894⟩,⟨Z1534,Z5841,Z1534,Z1534⟩,⟨Z2623,Z6778,Z2623,Z2623⟩,⟨Z3303,Z7679,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1095,(R Z5134 u120 120),Z1095,Z1095⟩,⟨(R u104 Z1851 104),Z6082,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2806,Z6979,Z2806,Z2806⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3860,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u8 Z1217 8),(R (R Z5378 u36 36) u120 120),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2193,Z6285,Z2193,Z2193⟩,⟨(R u121 Z2975 121),Z7127,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z4320,(R (R Z692 u10 10) u16 16),(R (R Z692 u10 10) u16 16)⟩,⟨(R u27 Z1404 27),(R Z5702 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2430,(R Z6652 u108 108),Z2430,Z2430⟩,⟨(R Z3208 u110 110),Z7507,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z925,Z4676,Z925,Z925⟩,⟨(R u27 Z1554 27),Z5874,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2656,Z6827,Z2656,Z2656⟩,⟨Z3339,(R Z7714 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3726,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1126 85),(R Z5161 u120 120),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1898 101),Z6107,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2855 u120 120),(R Z7017 u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u74 Z508 74),Z3887,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5405,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2239,Z6398,Z2239,Z2239⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7167,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4432 u36 36),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1476,(R Z5759 u36 36),Z1476,Z1476⟩,⟨(R u57 Z2493 57),Z6713,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3262,(R Z7547 u108 108),Z3262,Z3262⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z5017 u36 36) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1592 91),Z5965,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2688,(R Z6866 u108 108),Z2688,Z2688⟩,⟨Z3437,Z7789,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z181,Z3775,Z181,Z181⟩,⟨Z1148,Z5182,Z1148,Z1148⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6144 u108 108),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2885 u40 40),Z7056,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨Z560,Z4144,Z560,Z560⟩,⟨Z1351,Z5462,Z1351,Z1351⟩,⟨(R u46 Z2336 46),Z6485,(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R Z3103 u108 108),(R Z7336 u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 Z815 80),Z4532,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1511,(R Z5788 u36 36),Z1511,Z1511⟩,⟨Z2574,Z6739,Z2574,Z2574⟩,⟨Z3279,Z7639,Z3279,Z3279⟩⟩,⟨⟨Z1014,Z5071,Z1014,Z1014⟩,⟨Z1643,(R Z6004 u108 108),Z1643,Z1643⟩,⟨(R u101 Z2734 101),Z6890,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3515,(R Z7831 u108 108),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1038,Z5106,Z1038,Z1038⟩,⟨(R (R Z1787 u33 33) u36 36),Z6040,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R Z2778 u38 38),Z6950,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z300,Z3828,Z300,Z300⟩,⟨Z1194,(R Z5323 u120 120),Z1194,Z1194⟩,⟨(R u121 Z2102 121),Z6258,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2947 57),(R Z7111 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z647,Z4256,Z647,Z647⟩,⟨(R u91 Z1391 91),(R Z5505 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2409,(R Z6576 u108 108),Z2409,Z2409⟩,⟨(R u46 Z3174 46),(R Z7381 u108 108),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z904,Z4620,Z904,Z904⟩,⟨Z1539,Z5852,Z1539,Z1539⟩,⟨Z2639,(R Z6799 u108 108),Z2639,Z2639⟩,⟨(R Z3312 u120 120),Z7683,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3649,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1109,(R Z5138 u36 36),Z1109,Z1109⟩,⟨(R u37 Z1879 37),Z6089,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2813,(R Z6985 u108 108),Z2813,Z2813⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3864,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u8 Z1221 8),Z5383,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2219 u108 108),(R Z6373 u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2979 121),Z7142,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4356 u120 120),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1424 91),Z5735,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2434,Z6680,Z2434,Z2434⟩,⟨Z3219,Z7511,Z3219,Z3219⟩⟩,⟨⟨Z931,Z4692,Z931,Z931⟩,⟨(R u27 Z1564 27),Z5910,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2665,Z6834,Z2665,Z2665⟩,⟨Z3372,Z7723,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3743,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1130 85),Z5165,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6116,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2860,(R Z7021 u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u27 Z518 27),Z4072,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5409,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2249 u36 36),Z6452,(R Z2249 u36 36),(R Z2249 u36 36)⟩,⟨Z3072,Z7171,Z3072,Z3072⟩⟩,⟨⟨(R u80 Z758 80),(R Z4456 u120 120),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u85 Z1487 85),(R Z5767 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2523 121),Z6720,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3266,(R Z7551 u108 108),Z3266,Z3266⟩⟩,⟨⟨(R u91 Z980 91),Z5026,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1606,Z5976,Z1606,Z1606⟩,⟨(R Z2695 u120 120),Z6875,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3446,Z7793,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3784,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1173,Z5186,Z1173,Z1173⟩,⟨(R u101 Z1997 101),Z6154,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2931 121),Z7063,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z590 u16 16),Z4160,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1363 27),(R Z5467 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 Z2345 46),Z6492,(R u46 Z2345 46),(R u46 Z2345 46)⟩,⟨(R u57 Z3112 57),Z7341,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),Z4548,(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨Z1518,Z5795,Z1518,Z1518⟩,⟨Z2585,Z6745,Z2585,Z2585⟩,⟨Z3283,(R Z7653 u108 108),Z3283,Z3283⟩⟩,⟨⟨Z1019,Z5081,Z1019,Z1019⟩,⟨(R u80 Z1648 80),Z6014,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6897,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3550,Z7845,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,Z7851,(R u1 Z4 1)⟩,⟨Z1027,Z5086,Z1027,Z1027⟩,⟨Z1654,Z6020,Z1654,Z1654⟩,⟨Z2757,Z6920,Z2757,Z2757⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3810,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1180,Z5191,Z1180,Z1180⟩,⟨(R u104 Z2048 104),Z6159,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 Z2936 121),Z7083,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z4180,(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨(R u91 Z1378 91),Z5479,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6516,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u121 Z3138 121),Z7349,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z830,(R Z4580 u36 36),Z830,Z830⟩,⟨Z1525,(R Z5803 u120 120),Z1525,Z1525⟩,⟨(R Z2592 u98 98),Z6768,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3291,Z7659,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1072 85),Z5114,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1811,Z6060,Z1811,Z1811⟩,⟨Z2798,Z6957,Z2798,Z2798⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3835,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1206,Z5357,Z1206,Z1206⟩,⟨(R u46 (R u34 Z2122 34) 46),Z6276,(R u46 (R u34 Z2122 34) 46),(R u46 (R u34 Z2122 34) 46)⟩,⟨(R u57 Z2952 57),Z7117,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4280,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1396 27),Z5559,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2416,Z6593,Z2416,Z2416⟩,⟨Z3188,Z7392,Z3188,Z3188⟩⟩,⟨⟨Z911,Z4644,Z911,Z911⟩,⟨Z1545,Z5860,Z1545,Z1545⟩,⟨Z2646,Z6805,Z2646,Z2646⟩,⟨Z3318,(R Z7698 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨Z1114,(R Z5152 u36 36),Z1114,Z1114⟩,⟨(R u101 Z1889 101),Z6094,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2829,Z6991,Z2829,Z2829⟩⟩,⟨⟨(R u74 Z492 74),Z3875,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1238,Z5390,Z1238,Z1238⟩,⟨Z2226,Z6386,Z2226,Z2226⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7155 u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4400,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1429 91),(R Z5748 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2447 46),Z6696,(R u46 Z2447 46),(R u46 Z2447 46)⟩,⟨Z3246,Z7520,Z3246,Z3246⟩⟩,⟨⟨Z936,(R Z4712 u120 120),Z936,Z936⟩,⟨(R u27 Z1572 27),Z5954,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2675,(R Z6849 u108 108),Z2675,Z2675⟩,⟨Z3380,Z7728,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,⟨Z1136,Z5175,Z1136,Z1136⟩,⟨(R u37 Z1970 37),Z6125,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2868,Z7031,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z546 91),(R Z4108 u120 120),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1329,Z5432,Z1329,Z1329⟩,⟨(R u101 Z2313 101),(R Z6466 u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3089,Z7315,Z3089,Z3089⟩⟩,⟨⟨Z776,(R Z4500 u120 120),Z776,Z776⟩,⟨Z1502,(R Z5778 u36 36),Z1502,Z1502⟩,⟨(R u34 Z2553 34),Z6728,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3271,Z7562,Z3271,Z3271⟩⟩,⟨⟨Z1002,Z5045,Z1002,Z1002⟩,⟨(R Z1630 u16 16),Z5985,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u37 Z2703 37),Z6880,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3493,(R Z7824 u108 108),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3579,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1031,Z5095,Z1031,Z1031⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z6026,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2764,Z6927,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z261 8),Z3816,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1184,Z5221,Z1184,Z1184⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u120 120),Z6164,(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120)⟩,⟨(R u121 Z2940 121),Z7090,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,Z4200,Z618,Z618⟩,⟨(R u91 Z1382 91),Z5492,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,Z6524,Z2389,Z2389⟩,⟨(R u121 Z3150 121),Z7365,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4596,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1531,Z5822,Z1531,Z1531⟩,⟨Z2601,Z6775,Z2601,Z2601⟩,⟨Z3297,(R Z7671 u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5131,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1815,(R Z6074 u108 108),Z1815,Z1815⟩,⟨(R Z2803 u120 120),(R Z6975 u108 108),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u8 Z356 8),Z3854,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u8 Z1211 8),Z5367,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2170,Z6282,Z2170,Z2170⟩,⟨(R u57 Z2956 57),Z7124,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4304,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1400 27),(R Z5671 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2424,(R Z6642 u108 108),Z2424,Z2424⟩,⟨Z3202,Z7501,Z3202,Z3202⟩⟩,⟨⟨Z922,Z4664,Z922,Z922⟩,⟨Z1550,(R Z5870 u120 120),Z1550,Z1550⟩,⟨Z2651,Z6824,Z2651,Z2651⟩,⟨Z3326,Z7703,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3699,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1123 85),Z5157,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1894 101),Z6100,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2850,Z7006,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z504 74),Z3884,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5401,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2233,Z6393,Z2233,Z2233⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7164,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z744,Z4416,Z744,Z744⟩,⟨(R Z1469 u21 21),Z5752,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u80 Z2471 80),Z6702,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3258,Z7535,Z3258,Z3258⟩⟩,⟨⟨(R u91 Z964 91),Z4728,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1586 91),Z5958,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2682,Z6855,Z2682,Z2682⟩,⟨Z3399,Z7732,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z175,Z3757,Z175,Z175⟩,⟨Z1140,(R Z5179 u120 120),Z1140,Z1140⟩,⟨(R u37 Z1974 37),Z6136,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2877,Z7035,Z2877,Z2877⟩⟩,⟨⟨(R u91 Z555 91),Z4128,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u74 Z1345 74),Z5452,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2322 101),Z6476,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3100,Z7319,Z3100,Z3100⟩⟩,⟨⟨(R u80 Z809 80),Z4520,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1508,(R (R Z5785 u36 36) u120 120),Z1508,Z1508⟩,⟨Z2563,Z6734,Z2563,Z2563⟩,⟨Z3276,Z7634,Z3276,Z3276⟩⟩,⟨⟨Z1011,Z5067,Z1011,Z1011⟩,⟨(R u80 Z1640 80),Z5996,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u37 Z2714 37),Z6885,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3509,(R Z7828 u108 108),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1035,Z5100,Z1035,Z1035⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6031,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R Z2774 u38 38),Z6931,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z3822,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1189 85),(R Z5309 u120 120),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2086 u33 33),Z6245,(R Z2086 u33 33),(R Z2086 u33 33)⟩,⟨(R u121 Z2944 121),Z7094,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z642,Z4244,Z642,Z642⟩,⟨(R u91 Z1387 91),(R Z5499 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2404,Z6530,Z2404,Z2404⟩,⟨(R u46 Z3166 46),(R Z7378 u108 108),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z896,(R Z4608 u120 120),Z896,Z896⟩,⟨Z1536,(R Z5847 u120 120),Z1536,Z1536⟩,⟨Z2626,Z6794,Z2626,Z2626⟩,⟨Z3306,Z7680,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3644,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1106,Z5135,Z1106,Z1106⟩,⟨Z1854,Z6084,Z1854,Z1854⟩,⟨Z2807,Z6980,Z2807,Z2807⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨(R u8 Z1218 8),(R Z5379 u36 36),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2207,Z6353,Z2207,Z2207⟩,⟨(R u121 Z2976 121),(R Z7138 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z4328,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨(R u91 Z1421 91),(R (R Z5713 u36 36) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2431,Z6673,Z2431,Z2431⟩,⟨(R Z3209 u110 110),Z7508,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z927,(R Z4680 u120 120),Z927,Z927⟩,⟨(R u27 Z1558 27),Z5882,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2658,Z6828,Z2658,Z2658⟩,⟨Z3341,(R Z7715 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3727,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1127 85),Z5162,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1899 101),Z6113,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2856 u120 120),(R Z7018 u108 108),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u74 Z509 74),Z3888,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5406,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2242,Z6400,Z2242,Z2242⟩,⟨Z3052,Z7168,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z754 80),Z4440,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u85 Z1481 85),(R Z5760 u36 36),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u57 Z2499 57),Z6715,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3263,(R Z7548 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z973 91),(R Z5020 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1596 91),Z5973,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2689,(R Z6867 u108 108),Z2689,Z2689⟩,⟨Z3441,Z7790,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z182,Z3776,Z182,Z182⟩,⟨Z1158,(R Z5183 u120 120),Z1158,Z1158⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6150,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2916 57),Z7057,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,⟨(R u74 Z1352 74),Z5463,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u46 Z2339 46),Z6486,(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨Z3105,Z7338,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z816 80),Z4536,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1513,Z5789,Z1513,Z1513⟩,⟨Z2578,(R Z6741 u108 108),Z2578,Z2578⟩,⟨Z3280,Z7640,Z3280,Z3280⟩⟩,⟨⟨Z1015,Z5072,Z1015,Z1015⟩,⟨(R u80 Z1644 80),Z6009,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6892,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3531,(R Z7832 u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1039,Z5108,Z1039,Z1039⟩,⟨(R (R Z1788 u33 33) u36 36),Z6046,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R Z2779 u38 38),(R Z6952 u108 108),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u8 Z308 8),Z3829,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1199,Z5324,Z1199,Z1199⟩,⟨(R u121 Z2106 121),Z6260,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2948 57),Z7113,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z660,Z4260,Z660,Z660⟩,⟨(R u91 Z1392 91),Z5516,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2411,Z6584,Z2411,Z2411⟩,⟨(R u46 Z3175 46),(R Z7382 u108 108),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z906,Z4621,Z906,Z906⟩,⟨Z1540,(R Z5853 u120 120),Z1540,Z1540⟩,⟨Z2641,Z6801,Z2641,Z2641⟩,⟨(R Z3314 u120 120),Z7684,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,Z5142,Z1110,Z1110⟩,⟨(R u37 Z1880 37),Z6090,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2815,Z6987,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z443 65),Z3866,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1223,Z5384,Z1223,Z1223⟩,⟨(R Z2220 u108 108),(R Z6376 u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2980 121),Z7143,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4360,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1425 91),Z5736,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2435,Z6690,Z2435,Z2435⟩,⟨Z3232,(R Z7515 u108 108),Z3232,Z3232⟩⟩,⟨⟨Z932,(R Z4696 u120 120),Z932,Z932⟩,⟨(R u27 Z1565 27),Z5918,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2670 u36 36),Z6835,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3373,Z7724,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1131 85),Z5169,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6121,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2861,Z7027,Z2861,Z2861⟩⟩,⟨⟨(R u27 Z522 27),Z4080,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5412 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2276,Z6457,Z2276,Z2276⟩,⟨Z3073,Z7172,Z3073,Z3073⟩⟩,⟨⟨(R u80 Z759 80),Z4460,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u85 Z1493 85),(R Z5773 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2525 121),Z6722,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3267,Z7557,Z3267,Z3267⟩⟩,⟨⟨(R u91 Z982 91),Z5029,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1621,Z5981,Z1621,Z1621⟩,⟨(R Z2696 u120 120),Z6876,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3449,Z7794,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3786,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 Z1175 85),(R Z5187 u120 120),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1998 101),Z6155,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2932 121),Z7064,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z4164,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R u27 Z1364 27),(R (R Z5469 u36 36) u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u46 Z2348 46),Z6500,(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u57 Z3118 57),Z7342,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 (R Z825 u72 72) 80),Z4552,(R u80 (R Z825 u72 72) 80),(R u80 (R Z825 u72 72) 80)⟩,⟨Z1519,Z5796,Z1519,Z1519⟩,⟨(R Z2588 u98 98),Z6746,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3284,Z7655,Z3284,Z3284⟩⟩,⟨⟨Z1021,Z5082,Z1021,Z1021⟩,⟨(R u80 Z1649 80),Z6016,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6898,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3563,Z7846,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1028,Z5087,Z1028,Z1028⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6021,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2758,Z6921,Z2758,Z2758⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3811,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1181,Z5192,Z1181,Z1181⟩,⟨(R (R u104 Z2058 104) u120 120),Z6160,(R (R u104 Z2058 104) u120 120),(R (R u104 Z2058 104) u120 120)⟩,⟨(R u121 Z2937 121),Z7084,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z4184,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨(R u91 Z1379 91),Z5481,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6518,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R u121 Z3142 121),Z7350,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4584 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1527,(R Z5811 u120 120),Z1527,Z1527⟩,⟨(R Z2593 u98 98),Z6770,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3293,(R Z7668 u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1077 85),Z5116,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1812,Z6066,Z1812,Z1812⟩,⟨(R Z2800 u120 120),Z6958,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3839,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u8 Z1207 8),Z5358,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u46 (R u34 Z2128 34) 46),Z6277,(R u46 (R u34 Z2128 34) 46),(R u46 (R u34 Z2128 34) 46)⟩,⟨(R u57 Z2953 57),Z7119,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4292,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1397 27),(R Z5583 u120 120),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2418,(R Z6636 u108 108),Z2418,Z2418⟩,⟨Z3193,Z7393,Z3193,Z3193⟩⟩,⟨⟨Z914,Z4652,Z914,Z914⟩,⟨Z1546,(R Z5863 u120 120),Z1546,Z1546⟩,⟨Z2647,Z6818,Z2647,Z2647⟩,⟨Z3321,Z7700,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1115,(R (R Z5153 u36 36) u120 120),Z1115,Z1115⟩,⟨(R u101 Z1890 101),Z6095,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2830,(R Z7002 u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u74 Z497 74),Z3880,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1248 u72 72),Z5394,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2227,Z6388,Z2227,Z2227⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7156 u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z724,Z4404,Z724,Z724⟩,⟨(R u91 Z1430 91),(R Z5749 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2460 u16 16) u40 40),Z6698,(R (R Z2460 u16 16) u40 40),(R (R Z2460 u16 16) u40 40)⟩,⟨Z3247,Z7521,Z3247,Z3247⟩⟩,⟨⟨(R u27 Z941 27),(R Z4716 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1580 91),Z5955,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2676,Z6851,Z2676,Z2676⟩,⟨Z3382,Z7729,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3753,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1137,Z5176,Z1137,Z1137⟩,⟨(R u37 Z1971 37),Z6128,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2870,Z7032,Z2870,Z2870⟩⟩,⟨⟨(R u91 Z548 91),Z4112,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1330 u10 10),(R Z5439 u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2316 101),(R Z6468 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3093,Z7316,Z3093,Z3093⟩⟩,⟨⟨(R u80 Z804 80),Z4504,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1504,(R Z5782 u36 36),Z1504,Z1504⟩,⟨Z2554,Z6729,Z2554,Z2554⟩,⟨Z3272,Z7563,Z3272,Z3272⟩⟩,⟨⟨Z1004,Z5064,Z1004,Z1004⟩,⟨(R Z1631 u16 16),Z5986,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u37 Z2706 37),Z6881,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3495,(R Z7825 u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1032,Z5096,Z1032,Z1032⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z6028,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2766,Z6928,Z2766,Z2766⟩⟩,⟨⟨(R Z272 u38 38),Z3817,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1186 85),(R Z5271 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u120 120),Z6165,(R (R u104 (R Z2062 u72 72) 104) u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120)⟩,⟨(R u121 Z2941 121),Z7091,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z621,Z4212,Z621,Z621⟩,⟨(R u91 Z1383 91),Z5493,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2392,Z6525,Z2392,Z2392⟩,⟨Z3155,Z7366,Z3155,Z3155⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4600,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1532,(R Z5834 u120 120),Z1532,Z1532⟩,⟨Z2616,Z6776,Z2616,Z2616⟩,⟨Z3300,(R Z7672 u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5132,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1817,(R Z6075 u108 108),Z1817,Z1817⟩,⟨Z2804,Z6977,Z2804,Z2804⟩⟩,⟨⟨(R u8 Z359 8),Z3858,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1213 8),(R Z5373 u36 36),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2171,Z6283,Z2171,Z2171⟩,⟨(R u121 Z2973 121),Z7125,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u46 Z681 46),Z4308,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1401 27),(R Z5698 u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,(R Z6644 u108 108),Z2427,Z2427⟩,⟨(R Z3205 u110 110),Z7503,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z923,Z4668,Z923,Z923⟩,⟨Z1552,(R Z5871 u120 120),Z1552,Z1552⟩,⟨Z2652,Z6825,Z2652,Z2652⟩,⟨Z3327,Z7704,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1124 85),Z5158,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1895 101),Z6105,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2853 u120 120),Z7007,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u74 Z506 74),Z3885,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5403,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2235,Z6394,Z2235,Z2235⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7165,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4420,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1470,(R Z5755 u36 36),Z1470,Z1470⟩,⟨(R u104 (R u80 Z2481 80) 104),Z6710,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨Z3259,Z7536,Z3259,Z3259⟩⟩,⟨⟨(R u91 Z967 91),Z4732,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1590 91),Z5959,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2683,(R Z6864 u108 108),Z2683,Z2683⟩,⟨Z3433,(R Z7779 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z176,Z3762,Z176,Z176⟩,⟨Z1141,Z5180,Z1141,Z1141⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6141 u108 108),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2881,Z7036,Z2881,Z2881⟩⟩,⟨⟨(R u91 Z557 91),Z4136,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u74 Z1347 74),(R Z5454 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2325 u110 110),Z6478,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R Z3101 u108 108),Z7332,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z810 80),Z4524,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1509,(R Z5786 u36 36),Z1509,Z1509⟩,⟨Z2568,Z6736,Z2568,Z2568⟩,⟨Z3277,(R Z7636 u108 108),Z3277,Z3277⟩⟩,⟨⟨Z1012,(R Z5069 u120 120),Z1012,Z1012⟩,⟨Z1641,(R Z6001 u108 108),Z1641,Z1641⟩,⟨(R u101 Z2729 101),Z6887,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3510,(R Z7829 u108 108),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1036,Z5101,Z1036,Z1036⟩,⟨Z1765,Z6032,Z1765,Z1765⟩,⟨(R Z2776 u38 38),Z6947,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z3823,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1190 85),Z5321,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2093 121),Z6252,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),Z7107,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z643,Z4248,Z643,Z643⟩,⟨(R u91 Z1389 91),Z5500,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2406,Z6532,Z2406,Z2406⟩,⟨(R u46 Z3172 46),(R Z7379 u108 108),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z898,Z4612,Z898,Z898⟩,⟨Z1537,(R Z5848 u120 120),Z1537,Z1537⟩,⟨Z2627,Z6795,Z2627,Z2627⟩,⟨Z3309,Z7681,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3645,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1107,Z5136,Z1107,Z1107⟩,⟨(R u104 Z1863 104),Z6086,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2810,Z6981,Z2810,Z2810⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3862,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1219,(R Z5381 u36 36),Z1219,Z1219⟩,⟨Z2209,Z6354,Z2209,Z2209⟩,⟨(R u121 Z2977 121),Z7140,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z699 80),(R Z4332 u36 36),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1422 91),(R Z5716 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2432,Z6676,Z2432,Z2432⟩,⟨(R Z3210 u110 110),Z7509,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z929,Z4684,Z929,Z929⟩,⟨(R u27 Z1559 27),Z5890,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2660,Z6830,Z2660,Z2660⟩,⟨Z3352,(R Z7716 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1128 85),Z5163,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1901 101),Z6114,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2857 u120 120),(R Z7019 u108 108),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u74 Z510 74),Z3891,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5407,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2244 u36 36),Z6449,(R Z2244 u36 36),(R Z2244 u36 36)⟩,⟨Z3066,Z7169,Z3066,Z3066⟩⟩,⟨⟨(R u80 Z755 80),Z4448,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u85 Z1482 85),(R Z5763 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2516 121),Z6717,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3264,(R Z7549 u108 108),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z977 91),Z5021,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1597 91),Z5974,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2693,(R Z6868 u108 108),Z2693,Z2693⟩,⟨Z3443,Z7791,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z183,Z3778,Z183,Z183⟩,⟨(R Z1169 u21 21),Z5184,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1995 101),Z6152,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2929 57),Z7059,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),(R Z4152 u36 36),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R u74 Z1353 74),(R Z5464 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u46 Z2341 46),Z6488,(R u46 Z2341 46),(R u46 Z2341 46)⟩,⟨(R u57 Z3106 57),Z7339,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4540 u120 120),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1514,(R Z5792 u120 120),Z1514,Z1514⟩,⟨Z2580,Z6743,Z2580,Z2580⟩,⟨Z3281,Z7641,Z3281,Z3281⟩⟩,⟨⟨Z1016,(R Z5078 u36 36),Z1016,Z1016⟩,⟨(R u80 Z1646 80),Z6010,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u101 Z2738 101),(R Z6894 u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3539,Z7843,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1040,Z5109,Z1040,Z1040⟩,⟨(R Z1791 u33 33),Z6054,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2784,Z6954,Z2784,Z2784⟩⟩,⟨⟨Z326,Z3830,Z326,Z326⟩,⟨Z1201,Z5326,Z1201,Z1201⟩,⟨(R u121 Z2109 121),(R Z6265 u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2949 57),Z7114,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4264,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1393 91),(R Z5545 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2412,Z6586,Z2412,Z2412⟩,⟨(R u46 Z3178 46),Z7388,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z907,Z4624,Z907,Z907⟩,⟨Z1541,Z5854,Z1541,Z1541⟩,⟨Z2642,Z6802,Z2642,Z2642⟩,⟨(R Z3315 u120 120),Z7685,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3661,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1111,(R Z5144 u120 120),Z1111,Z1111⟩,⟨(R u37 Z1885 37),Z6091,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2817,Z6988,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z450 65),Z3868,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1228,(R Z5386 u120 120),Z1228,Z1228⟩,⟨(R Z2221 u108 108),Z6381,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2981 121),Z7144,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R u74 Z708 74) 80),Z4364,(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨(R u91 Z1426 91),(R Z5739 u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 Z2436 46),Z6692,(R u46 Z2436 46),(R u46 Z2436 46)⟩,⟨Z3233,Z7517,Z3233,Z3233⟩⟩,⟨⟨Z933,Z4700,Z933,Z933⟩,⟨(R u27 Z1566 27),Z5942,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2671 u36 36),Z6836,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3375,Z7725,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1132,Z5171,Z1132,Z1132⟩,⟨(R u101 Z1941 101),Z6122,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2863,Z7028,Z2863,Z2863⟩⟩,⟨⟨(R u27 Z531 27),Z4088,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5413 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6458,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨Z3074,Z7308,Z3074,Z3074⟩⟩,⟨⟨(R u80 Z760 80),Z4464,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1496,(R (R Z5775 u36 36) u120 120),Z1496,Z1496⟩,⟨(R u121 Z2529 121),(R Z6724 u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3268,Z7558,Z3268,Z3268⟩⟩,⟨⟨Z985,Z5033,Z985,Z985⟩,⟨(R Z1627 u16 16),Z5982,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2698 u120 120),Z6877,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3452,Z7795,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3787,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 Z1176 85),(R Z5188 u120 120),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1999 101),Z6156,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2933 121),Z7065,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z4168,(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R u27 Z1365 27),(R Z5470 u36 36),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u46 (R Z2350 u38 38) 46),(R Z6506 u108 108),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨(R u121 Z3132 121),Z7344,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4568 u36 36),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1520,(R Z5798 u120 120),Z1520,Z1520⟩,⟨Z2589,Z6747,Z2589,Z2589⟩,⟨Z3285,Z7656,Z3285,Z3285⟩⟩,⟨⟨Z1022,Z5083,Z1022,Z1022⟩,⟨Z1650,Z6017,Z1650,Z1650⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6899,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3564,Z7847,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1029,Z5090,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6022,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2760,Z6923,Z2760,Z2760⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3813,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1182,Z5214,Z1182,Z1182⟩,⟨(R u104 (R Z2059 u72 72) 104),Z6161,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u121 Z2938 121),Z7086,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4188,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1380 91),Z5487,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,Z6520,Z2382,Z2382⟩,⟨(R u121 Z3143 121),Z7352,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4588 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1528,Z5818,Z1528,Z1528⟩,⟨Z2594,(R Z6772 u108 108),Z2594,Z2594⟩,⟨Z3294,(R Z7669 u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3633,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5123 u120 120),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1813,Z6068,Z1813,Z1813⟩,⟨(R Z2801 u120 120),Z6971,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z352 u69 69),Z3840,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1208,(R Z5359 u120 120),Z1208,Z1208⟩,⟨(R u46 (R u34 Z2134 34) 46),Z6280,(R u46 (R u34 Z2134 34) 46),(R u46 (R u34 Z2134 34) 46)⟩,⟨(R u57 Z2954 57),(R Z7121 u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z671,Z4296,Z671,Z671⟩,⟨(R u27 Z1398 27),(R Z5608 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2420,(R Z6638 u108 108),Z2420,Z2420⟩,⟨Z3197,Z7396,Z3197,Z3197⟩⟩,⟨⟨Z918,(R Z4657 u120 120),Z918,Z918⟩,⟨Z1547,(R Z5865 u120 120),Z1547,Z1547⟩,⟨Z2648,Z6820,Z2648,Z2648⟩,⟨Z3322,Z7701,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1116 u21 21),(R Z5154 u36 36),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u101 Z1891 101),Z6096,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2831,Z7004,Z2831,Z2831⟩⟩,⟨⟨(R u74 Z499 74),Z3881,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5397,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2229,Z6390,Z2229,Z2229⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7157 u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z739,(R Z4408 u120 120),Z739,Z739⟩,⟨Z1446,Z5750,Z1446,Z1446⟩,⟨(R u104 Z2469 104),Z6700,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3251,(R Z7532 u108 108),Z3251,Z3251⟩⟩,⟨⟨(R u27 Z945 27),(R Z4720 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1584 91),Z5956,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2677,Z6853,Z2677,Z2677⟩,⟨Z3384,Z7730,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3754,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1138,Z5177,Z1138,Z1138⟩,⟨(R u37 Z1972 37),Z6133,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2872,Z7033,Z2872,Z2872⟩⟩,⟨⟨(R u91 Z550 91),Z4116,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1331 u10 10),Z5441,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2317 101),Z6473,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3096,Z7317,Z3096,Z3096⟩⟩,⟨⟨(R u80 Z806 80),Z4508,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1506,(R (R Z5783 u36 36) u120 120),Z1506,Z1506⟩,⟨(R u34 Z2557 34),Z6730,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3273,Z7564,Z3273,Z3273⟩⟩,⟨⟨Z1005,Z5065,Z1005,Z1005⟩,⟨(R Z1632 u16 16),Z5988,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u37 Z2708 37),Z6882,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3496,(R Z7826 u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3591,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1033,(R Z5098 u120 120),Z1033,Z1033⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z6029,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2768,Z6929,Z2768,Z2768⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3820,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1187 85),(R Z5276 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u120 120),Z6167,(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120)⟩,⟨(R u121 Z2942 121),Z7092,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z622,Z4236,Z622,Z622⟩,⟨(R u91 Z1384 91),(R Z5495 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,Z6526,Z2401,Z2401⟩,⟨Z3158,Z7367,Z3158,Z3158⟩⟩,⟨⟨Z883,Z4604,Z883,Z883⟩,⟨Z1533,(R Z5839 u120 120),Z1533,Z1533⟩,⟨Z2621,Z6777,Z2621,Z2621⟩,⟨Z3302,Z7678,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3641,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5133,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 Z1850 104),(R Z6076 u108 108),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2805 u120 120),Z6978,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u8 Z365 8),Z3859,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u8 Z1215 8),(R Z5376 u36 36),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2175,Z6284,Z2175,Z2175⟩,⟨(R u121 Z2974 121),Z7126,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u46 Z691 46),Z4312,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1403 27),Z5699,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2429,(R Z6648 u108 108),Z2429,Z2429⟩,⟨(R Z3207 u110 110),(R Z7505 u108 108),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z924,Z4672,Z924,Z924⟩,⟨Z1553,Z5872,Z1553,Z1553⟩,⟨Z2654,Z6826,Z2654,Z2654⟩,⟨Z3337,(R Z7713 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1125 85),Z5159,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1896 101),Z6106,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2854 u120 120),Z7008,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u74 Z507 74),Z3886,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1254,(R Z5404 u120 120),Z1254,Z1254⟩,⟨Z2236,Z6396,Z2236,Z2236⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7166,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z752 80),Z4428,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u85 Z1475 85),(R (R Z5757 u36 36) u120 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u57 Z2490 57),Z6712,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3260,Z7537,Z3260,Z3260⟩⟩,⟨⟨(R u91 Z970 91),Z4920,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1591 91),Z5960,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2687,(R Z6865 u108 108),Z2687,Z2687⟩,⟨Z3434,Z7788,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z177,Z3763,Z177,Z177⟩,⟨Z1147,Z5181,Z1147,Z1147⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6142 u108 108),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R Z2884 u40 40),Z7054,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u91 Z558 91),Z4140,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u74 Z1350 74),(R Z5460 u120 120),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u46 Z2335 46),Z6482,(R u46 Z2335 46),(R u46 Z2335 46)⟩,⟨(R Z3102 u108 108),Z7334,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z813 80),Z4528,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1510,(R Z5787 u36 36),Z1510,Z1510⟩,⟨Z2571,Z6737,Z2571,Z2571⟩,⟨Z3278,Z7638,Z3278,Z3278⟩⟩,⟨⟨Z1013,Z5070,Z1013,Z1013⟩,⟨(R u80 Z1642 80),(R Z6002 u108 108),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u101 Z2732 101),Z6889,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3512,(R Z7830 u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1037,Z5103,Z1037,Z1037⟩,⟨(R (R Z1786 u33 33) u36 36),Z6038,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R Z2777 u38 38),Z6948,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z298 u69 69),Z3824,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1193,Z5322,Z1193,Z1193⟩,⟨(R u121 Z2096 121),Z6257,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,Z7109,Z2946,Z2946⟩⟩,⟨⟨Z644,Z4252,Z644,Z644⟩,⟨(R u91 Z1390 91),(R Z5503 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2407,(R Z6573 u108 108),Z2407,Z2407⟩,⟨Z3173,(R Z7380 u108 108),Z3173,Z3173⟩⟩,⟨⟨Z901,Z4616,Z901,Z901⟩,⟨Z1538,Z5850,Z1538,Z1538⟩,⟨Z2632,Z6797,Z2632,Z2632⟩,⟨(R Z3311 u120 120),Z7682,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z5137,Z1108,Z1108⟩,⟨(R (R Z1868 u98 98) u108 108),Z6088,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2811,Z6983,Z2811,Z2811⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3863,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u8 Z1220 8),Z5382,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2217 u108 108),Z6358,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2978 121),Z7141,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4348,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u91 Z1423 91),(R Z5734 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2433,Z6678,Z2433,Z2433⟩,⟨Z3211,Z7510,Z3211,Z3211⟩⟩,⟨⟨Z930,Z4688,Z930,Z930⟩,⟨(R u27 Z1560 27),Z5906,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2662,(R Z6832 u108 108),Z2662,Z2662⟩,⟨Z3359,(R Z7717 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3742,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1129 85),Z5164,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6115,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2858,(R Z7020 u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u74 Z511 74),Z4060,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5408 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2245 u36 36),Z6450,(R Z2245 u36 36),(R Z2245 u36 36)⟩,⟨Z3069,Z7170,Z3069,Z3069⟩⟩,⟨⟨(R u80 Z757 80),Z4452,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1483,(R (R Z5764 u36 36) u120 120),Z1483,Z1483⟩,⟨(R u121 Z2519 121),Z6719,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3265,(R Z7550 u108 108),Z3265,Z3265⟩⟩,⟨⟨(R u91 Z979 91),Z5022,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1598 91),Z5975,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2694 u120 120),Z6874,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3445,Z7792,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z187,Z3780,Z187,Z187⟩,⟨(R Z1172 u21 21),Z5185,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u101 Z1996 101),Z6153,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2930 121),(R Z7061 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z4156,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1355,(R Z5465 u36 36),Z1355,Z1355⟩,⟨(R u46 Z2342 46),Z6490,(R u46 Z2342 46),(R u46 Z2342 46)⟩,⟨(R u57 Z3110 57),Z7340,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 Z822 80),Z4544,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1515,Z5793,Z1515,Z1515⟩,⟨Z2582,Z6744,Z2582,Z2582⟩,⟨Z3282,Z7642,Z3282,Z3282⟩⟩,⟨⟨Z1018,Z5079,Z1018,Z1018⟩,⟨Z1647,Z6012,Z1647,Z1647⟩,⟨(R u101 Z2740 101),Z6896,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3543,Z7844,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1041,Z5112,Z1041,Z1041⟩,⟨Z1799,Z6056,Z1799,Z1799⟩,⟨Z2796,Z6955,Z2796,Z2796⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3832,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1202,Z5346,Z1202,Z1202⟩,⟨Z2112,(R Z6268 u108 108),Z2112,Z2112⟩,⟨(R u57 Z2950 57),Z7115,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4268,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1394,(R (R Z5547 u36 36) u120 120),Z1394,Z1394⟩,⟨Z2414,Z6588,Z2414,Z2414⟩,⟨Z3180,Z7389,Z3180,Z3180⟩⟩,⟨⟨Z908,(R Z4636 u120 120),Z908,Z908⟩,⟨Z1543,(R Z5857 u120 120),Z1543,Z1543⟩,⟨Z2644,Z6803,Z2644,Z2644⟩,⟨(R Z3316 u120 120),Z7686,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,Z5147,Z1112,Z1112⟩,⟨(R u37 Z1886 37),Z6092,(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2824,Z6989,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z488 74),Z3873,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1229,Z5387,Z1229,Z1229⟩,⟨Z2222,Z6382,Z2222,Z2222⟩,⟨(R u121 Z2982 121),(R Z7153 u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z4380,(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨(R u91 Z1427 91),Z5740,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 Z2438 46),Z6693,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3234,Z7518,Z3234,Z3234⟩⟩,⟨⟨Z934,Z4704,Z934,Z934⟩,⟨(R u27 Z1570 27),Z5946,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2672 u36 36),Z6837,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3376,Z7726,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1133,Z5172,Z1133,Z1133⟩,⟨Z1958,Z6123,Z1958,Z1958⟩,⟨Z2864,Z7029,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z541 91),Z4100,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5414 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6460,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨Z3075,Z7311,Z3075,Z3075⟩⟩,⟨⟨Z768,Z4468,Z768,Z768⟩,⟨Z1500,(R Z5776 u36 36),Z1500,Z1500⟩,⟨Z2537,Z6726,Z2537,Z2537⟩,⟨Z3269,Z7559,Z3269,Z3269⟩⟩,⟨⟨Z989,Z5039,Z989,Z989⟩,⟨Z1628,Z5983,Z1628,Z1628⟩,⟨(R Z2699 u120 120),Z6878,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3456,Z7796,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3794,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1177 85),(R Z5189 u120 120),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2000 101),Z6157,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2934 121),Z7066,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4172,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1372 27),(R Z5472 u36 36),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z6508 u108 108),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨(R u121 Z3136 121),(R Z7346 u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z4572 u36 36),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1521,Z5799,Z1521,Z1521⟩,⟨(R Z2590 u98 98),Z6765,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3288,Z7657,Z3288,Z3288⟩⟩,⟨⟨Z1025,(R Z5084 u120 120),Z1025,Z1025⟩,⟨(R u80 Z1651 80),Z6018,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2753,Z6900,Z2753,Z2753⟩,⟨Z3566,Z7848,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36299 ok36299)
