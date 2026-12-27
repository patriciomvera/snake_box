import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s32982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 57349) (lf 57349)) (node (lf 101716705222821) (lf 1035935129564659776) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794255) (lf 127553281785876) (lf 1794255) (lf 1794255)) (node (lf 9076870068535266394278) (lf 990899676335702084) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5301854223) (lf 3162439) (lf 5301854223) (lf 5301854223)) (node (lf 3288719401) (lf 8486403086197690269736) (lf 3288719401) (lf 3288719401)) (node (lf 14832804037) (lf 129755526299716) (lf 14832804037) (lf 14832804037)) (lf 139104127590573)) (node (node (lf 32437673615379) (lf 3309935) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953526453) (lf 9150621013826612281444) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 999876089399083020) (lf 14698569883) (lf 14698569883)) (lf 16980582645)) (node (node (lf 6509830169) (lf 878300894658461736) (lf 6509830169) (lf 6509830169)) (node (lf 12953575585) (lf 1112496871106445348) (lf 12953575585) (lf 12953575585)) (node (lf 17248821409) (lf 87966299275296) (lf 17248821409) (lf 17248821409)) (lf 17249050845))) (node (node (node (lf 1335429) (lf 3293467) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 1144024264971190339) (lf 1417261) (lf 1417261)) (node (lf 7315496973) (lf 140747824168986) (lf 7315496973) (lf 7315496973)) (node (lf 13282128667113555558440) (lf 1062977062656868432) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5436219405) (lf 3375445) (lf 5436219405) (lf 5436219405)) (node (lf 434227) (lf 8486367059599694495788) (lf 434227) (lf 434227)) (node (lf 14967038163) (lf 122060555403356) (lf 14967038163) (lf 14967038163)) (lf 140203773452463)) (node (node (lf 1269909) (lf 3187075) (lf 1269909) (lf 1269909)) (node (lf 1126004372998078618) (lf 12013830180) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305045) (lf 882783596853936142) (lf 15101305045) (lf 15101305045)) (lf 2089207)) (node (node (lf 2886000675) (lf 878307491996762156) (lf 2886000675) (lf 2886000675)) (node (lf 1728707) (lf 1044943977214443590) (lf 1728707) (lf 1728707)) (node (lf 59930430971941) (lf 882795691481841700) (lf 59930430971941) (lf 59930430971941)) (lf 140204578824383))) (node (node (node (lf 4630683653) (lf 3457325) (lf 4630683653) (lf 4630683653)) (node (lf 15906250925) (lf 1035951072684589152) (lf 15906250925) (lf 15906250925)) (node (lf 7449731087) (lf 108862657576996) (lf 7449731087) (lf 7449731087)) (lf 15638012073)) (node (node (lf 12147957909) (lf 3342685) (lf 12147957909) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 9371846805035894243374) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101239497) (lf 7231763265011608305676) (lf 15101239497) (lf 15101239497)) (lf 140753462165680)) (node (node (lf 1302559) (lf 878294296514854936) (lf 1302559) (lf 1302559)) (node (lf 2072757) (lf 655411) (lf 2072757) (lf 2072757)) (node (lf 105785658228184424395685918) (lf 8117288049742616723476) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9445854497302812360888)) (node (node (lf 125906229469349) (lf 963877534318641198) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687899719) (lf 9395896332) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307766132933) (lf 1044925280483409956) (lf 130307766132933) (lf 130307766132933)) (lf 70926889394241))) (node (node (node (lf 13355901063) (lf 3391803) (lf 13355901063) (lf 13355901063)) (node (lf 97318524477583) (lf 1144050654123114616) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134419) (lf 15972810794) (lf 14430134419) (lf 14430134419)) (lf 68726792429645)) (node (node (lf 1253401) (lf 3408231) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 8486511190180933402696) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 76971182997516) (lf 6376104027) (lf 6376104027)) (lf 2056371)) (node (node (lf 122606218076303) (lf 774706001822973982) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 1112477078286237708) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329681) (lf 1153002877057892372) (lf 70925010329681) (lf 70925010329681)) (lf 16846119099)) (node (node (lf 15503532199) (lf 1144021519816441908) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 120955809267726) (lf 15638012103) (lf 15638012103)) (node (lf 57731273482279) (lf 1153051255569743914) (lf 57731273482279) (lf 57731273482279)) (lf 3162371)))) (node (node (node (node (lf 548869) (lf 3227925) (lf 548869) (lf 548869)) (node (lf 828759099802173604) (lf 1135014321366990912) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925339) (lf 87971265249306) (lf 1925339) (lf 1925339)) (node (lf 1908841) (lf 1153029265336959044) (lf 1908841) (lf 1908841))) (node (node (lf 927828394254614662) (lf 3162443) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362477613) (lf 9298167911833444024360) (lf 4362477613) (lf 4362477613)) (node (lf 14295802005) (lf 120959567364166) (lf 14295802005) (lf 14295802005)) (lf 13503584176538450182222)) (node (node (lf 10404368998033136959498) (lf 3391859) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526441) (lf 16577036300) (lf 12953526441) (lf 12953526441)) (node (lf 53332555817045) (lf 8707854071681992327180) (lf 53332555817045) (lf 53332555817045)) (lf 16980549861)) (node (node (lf 12953329823) (lf 954870334661230632) (lf 12953329823) (lf 12953329823)) (node (lf 12953460897) (lf 12013142058) (lf 12953460897) (lf 12953460897)) (node (lf 7181492323) (lf 792721500716531744) (lf 7181492323) (lf 7181492323)) (lf 16980484317))) (node (node (node (lf 1335431) (lf 3326245) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 1026937276360065108) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906611405) (lf 107762877497376) (lf 15906611405) (lf 15906611405)) (node (lf 136904835916005) (lf 9445795942803289505896) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (node (lf 1466531) (lf 8412616112101741101100) (lf 1466531) (lf 1466531)) (node (lf 14430036119) (lf 140752253354076) (lf 14430036119) (lf 14430036119)) (lf 17248936173)) (node (node (lf 1810587) (lf 3416479) (lf 1810587) (lf 1810587)) (node (lf 12550840493) (lf 974890) (lf 12550840493) (lf 12550840493)) (node (lf 9298167940976811344076) (lf 7305703364793423233038) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70926621024313)) (node (node (lf 1351717) (lf 1008913530458210348) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 129754385449040) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 64328208785445) (lf 7231916400593078714404) (lf 64328208785445) (lf 64328208785445)) (lf 9445881521099733975230))) (node (node (node (lf 13221601413) (lf 3391797) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 1135030264486920288) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 127554355527716) (lf 16040845519) (lf 16040845519)) (lf 7315742763)) (node (node (lf 117110136283269) (lf 3293535) (lf 117110136283269) (lf 117110136283269)) (node (lf 516135) (lf 8412616123096857378880) (lf 516135) (lf 516135)) (node (lf 16711852185) (lf 720652909012058124) (lf 16711852185) (lf 16711852185)) (lf 958547)) (node (node (lf 52229017165839) (lf 878300893584719896) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592315) (lf 14764703795) (lf 4362592315) (lf 4362592315)) (node (lf 122610245099679) (lf 81369229508628) (lf 122610245099679) (lf 122610245099679)) (lf 8389615707)) (node (node (lf 8412526040113757855906) (lf 1116999921649516590) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768159698950) (lf 129751768203276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134706081079493) (lf 107757508788266) (lf 134706081079493) (lf 134706081079493)) (lf 17249067261))) (node (node (node (lf 221195) (lf 3408193) (lf 221195) (lf 221195)) (node (lf 131404458745999) (lf 8265042148516679974936) (lf 131404458745999) (lf 131404458745999)) (node (lf 51132995625029) (lf 11811815472) (lf 51132995625029) (lf 51132995625029)) (lf 13429788191944845590572)) (node (node (lf 1261025489527685140) (lf 3309929) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653869361316282518) (lf 8486529204579442917448) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255168603) (lf 7231916387398939181068) (lf 8255168603) (lf 8255168603)) (lf 9224480056518695862450)) (node (node (lf 8191075032088930599054) (lf 900827138461597726) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819226783) (lf 792711603165724686) (lf 12819226783) (lf 12819226783)) (node (lf 53332555735073) (lf 7231862351899992031258) (lf 53332555735073) (lf 53332555735073)) (lf 70926889558125)) (node (node (lf 15503581351) (lf 1008913531397734458) (lf 15503581351) (lf 15503581351)) (node (lf 876621) (lf 130851414065166) (lf 876621) (lf 876621)) (node (lf 108203214782563847118798886) (lf 8560172052492199690288) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 3408153) (lf 548871) (lf 548871)) (node (lf 1044936280432255142) (lf 963880284506996808) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 6241787981) (lf 107762474844186) (lf 6241787981) (lf 6241787981)) (node (lf 66527500755017) (lf 1044943972181082182) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 2214715405) (lf 3293515) (lf 2214715405) (lf 2214715405)) (node (lf 11879702701) (lf 9298275998224501112872) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 130855172161606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114718443)) (node (node (lf 10671579283) (lf 3252619) (lf 10671579283) (lf 10671579283)) (node (lf 16711622825) (lf 12013699092) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556749) (lf 8781695091172493295628) (lf 68725718556749) (lf 68725718556749)) (lf 16443547829)) (node (node (lf 123708011454623) (lf 1035935127954047016) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695649) (lf 882803945067020336) (lf 141300197695649) (lf 141300197695649)) (node (lf 8634112179769926238370) (lf 891800692518862880) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023726655))) (node (node (node (lf 1597587) (lf 3457321) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 1144030866671910996) (lf 59926672416805) (lf 59926672416805)) (node (lf 6376005711) (lf 122056528871456) (lf 6376005711) (lf 6376005711)) (lf 15638257865)) (node (node (lf 1220629) (lf 3490135) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530132) (lf 8412670155297269645356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14430150857) (lf 140752387571806) (lf 14430150857) (lf 14430150857)) (lf 17248936113)) (node (node (lf 1319053) (lf 3408255) (lf 1319053) (lf 1319053)) (node (lf 16980074669) (lf 11812134960) (lf 16980074669) (lf 16980074669)) (node (lf 53332690001951) (lf 7305793436785970806798) (lf 53332690001951) (lf 53332690001951)) (lf 13872496543863466164280)) (node (node (lf 29139809902597) (lf 1116999921515298860) (lf 29139809902597) (lf 29139809902597)) (node (lf 8412670172896167502018) (lf 81373255860236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 107598678076771388835266596) (lf 8707655926492527198244) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 70927023841401))) (node (node (node (lf 882795696851353733) (lf 3522869) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 26941189349391) (lf 1117018065000661092) (lf 26941189349391) (lf 26941189349391)) (node (lf 6510223433) (lf 11811553322) (lf 6510223433) (lf 6510223433)) (lf 16040960235)) (node (node (lf 5838675991) (lf 3490145) (lf 5838675991) (lf 5838675991)) (node (lf 1564857) (lf 9150593972437638709312) (lf 1564857) (lf 1564857)) (node (lf 16711753881) (lf 6493992581253686394892) (lf 16711753881) (lf 16711753881)) (lf 2056437)) (node (node (lf 122606352326811) (lf 963877532842246168) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341807) (lf 14899634270) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194654) (lf 8117450179329202356244) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 17114833147)) (node (node (lf 8412526040113757855876) (lf 900827139937992756) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486466157489704943750) (lf 84671925010446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229124) (lf 1153030364848504874) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 17249067233))) (node (node (node (lf 1269899) (lf 3522881) (lf 1269899) (lf 1269899)) (node (lf 1071961176731410574) (lf 8486276985408123666472) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 64327135043605) (lf 129754184122416) (lf 64327135043605) (lf 64327135043605)) (lf 13429788191944442740780)) (node (node (lf 1261038684137005076) (lf 3260781) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 3825639449) (lf 9298194951023394340936) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961242) (lf 7305793435686459179020) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8121131093)) (node (node (lf 8191210140077751713934) (lf 1008913529518686238) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862534689) (lf 135799618797588) (lf 70922862534689) (lf 70922862534689)) (node (lf 12987084341976316379168) (lf 882790194729222170) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 14020088513050675347548)) (node (node (lf 10920724719606218145828) (lf 1135014320964337722) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 876635) (lf 90169885884436) (lf 876635) (lf 876635)) (node (lf 128108608643271) (lf 8707755012281399296048) (lf 128108608643271) (lf 128108608643271)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522841) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831877675) (lf 1117002671837872200) (lf 58827831877675) (lf 58827831877675)) (node (lf 7315497029) (lf 122056126218266) (lf 7315497029) (lf 7315497029)) (node (lf 66527500738601) (lf 8707908146763358076998) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436088335) (lf 3244369) (lf 5436088335) (lf 5436088335)) (node (lf 11879686313) (lf 8486313016404165951532) (lf 11879686313) (lf 11879686313)) (node (lf 12618104422856248672326) (lf 15570108496) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17114718383)) (node (node (lf 10805797005) (lf 3449251) (lf 10805797005) (lf 10805797005)) (node (lf 34638576050203) (lf 12013797408) (lf 34638576050203) (lf 34638576050203)) (node (lf 12839492372788973043788) (lf 738668407033200654) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 1040503)) (node (node (lf 123708011454617) (lf 878297596391964716) (lf 123708011454617) (lf 123708011454617)) (node (lf 565315) (lf 107757508788275) (lf 565315) (lf 565315)) (node (lf 59930162520133) (lf 1044923081460154400) (lf 59930162520133) (lf 59930162520133)) (lf 115457101795695841518534718))) (node (node (node (lf 1409392645) (lf 3195179) (lf 1409392645) (lf 1409392645)) (node (lf 11879686309) (lf 1117010368419266646) (lf 11879686309) (lf 11879686309)) (node (lf 7449731143) (lf 140748226822176) (lf 7449731143) (lf 7449731143)) (lf 15638241449)) (node (node (lf 10182981059645083369476) (lf 3195229) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12416622741) (lf 9298276000423524368428) (lf 12416622741) (lf 12416622741)) (node (lf 16711950551) (lf 130857722298476) (lf 16711950551) (lf 16711950551)) (lf 17248886961)) (node (node (lf 14832279693) (lf 3309953) (lf 14832279693) (lf 14832279693)) (node (lf 16980123829) (lf 16577495108) (lf 16980123829) (lf 16980123829)) (node (lf 69825364353055) (lf 891790796914212878) (lf 69825364353055) (lf 69825364353055)) (lf 16712114361)) (node (node (lf 125905424130211) (lf 878300895061114926) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412670172895966150788) (lf 9395585036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497681093) (lf 8191237164420267802660) (lf 130307497681093) (lf 130307497681093)) (lf 70927023808577))) (node (node (node (lf 4765048839) (lf 3473719) (lf 4765048839) (lf 4765048839)) (node (lf 61026049810471) (lf 1135033563021803622) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430150867) (lf 14764703786) (lf 14430150867) (lf 14430150867)) (lf 16846282987)) (node (node (lf 14429642899) (lf 3424613) (lf 14429642899) (lf 14429642899)) (node (lf 1564851) (lf 9372062987713613070400) (lf 1564851) (lf 1564851)) (node (lf 1117010369560772760) (lf 8707601870102859120652) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 2056439)) (node (node (lf 122606352326799) (lf 1116999920173121560) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341871) (lf 15839158380) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 990873288056635412) (lf 1843297) (lf 1843297)) (lf 17114816747)) (node (node (lf 6912598055) (lf 1026927929504596020) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874311) (lf 96766553096206) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074083391570215076) (lf 140746078945322) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 17249018081))) (node (node (node (lf 918828891447050372) (lf 3227973) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189365801) (lf 8265006128515753967656) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804051) (lf 13153992772) (lf 14832804051) (lf 14832804051)) (lf 15906676909)) (node (node (lf 12416393365) (lf 3211631) (lf 12416393365) (lf 12416393365)) (node (lf 8120705081) (lf 9150621006130030886998) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 8781532961585907662860) (lf 14832853147) (lf 14832853147)) (lf 8389566517)) (node (node (lf 4362346527) (lf 1135014319085289502) (lf 4362346527) (lf 4362346527)) (node (lf 11806492703664705568800) (lf 1112496870838009888) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15101321377) (lf 1071941381092147226) (lf 15101321377) (lf 15101321377)) (lf 16980599005)) (node (node (lf 10920940896786848227366) (lf 963877535526600768) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1794253) (lf 108861583835156) (lf 1794253) (lf 1794253)) (node (lf 131407143526567) (lf 1062946276331094064) (lf 131407143526567) (lf 131407143526567)) (lf 3244301))))) (node (node (node (node (node (lf 90117) (lf 3260687) (lf 90117) (lf 90117)) (node (lf 128104984289445) (lf 1116998270033264704) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925327) (lf 129752305074196) (lf 1925327) (lf 1925327)) (node (lf 9076843046387410583718) (lf 1044942872669454404) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044522893318) (lf 3211591) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4362477615) (lf 9150485872852442087464) (lf 4362477615) (lf 4362477615)) (node (lf 16443482325) (lf 130855037943876) (lf 16443482325) (lf 16443482325)) (lf 9298226494919463764140)) (node (node (lf 50031738740763) (lf 3342703) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622761) (lf 9395658764) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 1044912086343876620) (lf 16846119067) (lf 16846119067)) (lf 16712114405)) (node (node (lf 53330676293657) (lf 878304193193394216) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744801) (lf 891802890870874148) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564941984) (lf 999887084515049504) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 139104664527069))) (node (node (node (lf 1597573) (lf 3326235) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1144024269602144328) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 90170691190816) (lf 14832738501) (lf 14832738501)) (node (lf 13282196222757367775272) (lf 1153051255569743952) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5436219425) (lf 3391829) (lf 5436219425) (lf 5436219425)) (node (lf 483379) (lf 9150449846254446313516) (lf 483379) (lf 483379)) (node (lf 14430134471) (lf 127558113624156) (lf 14430134471) (lf 14430134471)) (lf 140203773255855)) (node (node (lf 14832328853) (lf 3219847) (lf 14832328853) (lf 14832328853)) (node (lf 12953542837) (lf 11006828580) (lf 12953542837) (lf 12953542837)) (node (lf 16980386013) (lf 78070694625294) (lf 16980386013) (lf 16980386013)) (lf 2023655)) (node (node (lf 11208532131) (lf 900827139401121836) (lf 11208532131) (lf 11208532131)) (node (lf 1859779) (lf 1112516664597741638) (lf 1859779) (lf 1859779)) (node (lf 57731139018789) (lf 90165322530852) (lf 57731139018789) (lf 57731139018789)) (lf 140203773386943))) (node (node (node (lf 4630814725) (lf 3440943) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577741) (lf 1117015862219309152) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 11006509092) (lf 14966972615) (lf 14966972615)) (lf 9150634525732254580904)) (node (node (lf 14295441557) (lf 3162463) (lf 14295441557) (lf 14295441557)) (node (lf 516153) (lf 9371846808334429126708) (lf 516153) (lf 516153)) (node (lf 16711950549) (lf 7305550241306580729868) (lf 16711950549) (lf 16711950549)) (lf 140753327947952)) (node (node (lf 18144022454295) (lf 774702703288090648) (lf 18144022454295) (lf 18144022454295)) (node (lf 2072749) (lf 1466448) (lf 2072749) (lf 2072749)) (node (lf 140202833862871) (lf 6493992585651732906004) (lf 140202833862871) (lf 140202833862871)) (lf 2056315)) (node (node (lf 125905424130181) (lf 1008913530592428078) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768226848834) (lf 120955675049996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 130307766132901) (lf 882802288551657514) (lf 130307766132901) (lf 130307766132901)) (lf 70926620958785))) (node (node (node (lf 13356032135) (lf 3440955) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155279) (lf 1144050657881211000) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 17180917802) (lf 14698569875) (lf 14698569875)) (lf 68726792429613)) (node (node (lf 18143619768341) (lf 3457383) (lf 18143619768341) (lf 18143619768341)) (node (lf 2023615) (lf 9150593976835685220424) (lf 2023615) (lf 2023615)) (node (lf 8255152219) (lf 999876089398771724) (lf 8255152219) (lf 8255152219)) (lf 1859795)) (node (node (lf 122606218043535) (lf 878296495940796446) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 806234502648332300) (lf 17114341567) (lf 17114341567)) (node (lf 53332689952801) (lf 8191345242015231868948) (lf 53332689952801) (lf 53332689952801)) (lf 9372081034554964132026)) (node (node (lf 11745419427) (lf 878307492936286266) (lf 11745419427) (lf 11745419427)) (node (lf 15638012101) (lf 122055320911886) (lf 15638012101) (lf 15638012101)) (node (lf 61029942616135) (lf 7305793455477668479024) (lf 61029942616135) (lf 61029942616135)) (lf 3227907)))) (node (node (node (node (lf 90119) (lf 3277077) (lf 90119) (lf 90119)) (node (lf 8560118009301034123428) (lf 1144019867797536832) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634058124478226382986) (lf 90170288537626) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 66527500755045) (lf 8707908145663846449220) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927837190347636870) (lf 3195211) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4362477609) (lf 8486529186987256873000) (lf 4362477609) (lf 4362477609)) (node (lf 134705007206597) (lf 122059079008326) (lf 134705007206597) (lf 134705007206597)) (lf 13503516619794991923246)) (node (node (lf 10404369013426501148682) (lf 3424627) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12953526425) (lf 9529876494) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057755) (lf 8781650055176219508748) (lf 68725987057755) (lf 68725987057755)) (lf 16980549845)) (node (node (lf 15100813471) (lf 963877533915988008) (lf 15100813471) (lf 15100813471)) (node (lf 17248559281) (lf 16576544810) (lf 17248559281) (lf 17248559281)) (node (lf 15504023779) (lf 8560081971703559094304) (lf 15504023779) (lf 15504023779)) (lf 9445872513900345131228))) (node (node (node (lf 1597575) (lf 3375401) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 1035944475614822484) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832738445) (lf 108862389141536) (lf 14832738445) (lf 14832738445)) (node (lf 128108608659657) (lf 9445804950002544263272) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10403094675) (lf 3408215) (lf 10403094675) (lf 10403094675)) (node (lf 1466515) (lf 8486403088396713525292) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 127558247841886) (lf 122609976631495) (lf 122609976631495)) (lf 16040960177)) (node (node (lf 10805747853) (lf 3539325) (lf 10805747853) (lf 10805747853)) (node (lf 1532085) (lf 2023466) (lf 1532085) (lf 1532085)) (node (lf 1826911) (lf 792711605111881742) (lf 1826911) (lf 1826911)) (lf 13872528070710259515496)) (node (node (lf 55528894275619) (lf 1026927928967725100) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 1044956071842349148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280644) (lf 7305703376888051138596) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 9445881518900173848766))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (node (lf 15906218125) (lf 1144037459983581280) (lf 15906218125) (lf 15906218125)) (node (lf 14966972559) (lf 129753378816036) (lf 14966972559) (lf 14966972559)) (lf 7449960547)) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 319511) (lf 8486403099391829803072) (lf 319511) (lf 319511)) (node (lf 16711950537) (lf 8191075021639542636556) (lf 16711950537) (lf 16711950537)) (lf 958515)) (node (node (lf 52228882915343) (lf 878307490654584856) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 14765416540) (lf 4362592303) (lf 4362592303)) (node (lf 140202699579551) (lf 999880487445282836) (lf 140202699579551) (lf 140202699579551)) (lf 8389615675)) (node (node (lf 8412490009117514285188) (lf 1135014320159031342) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466157489772093634) (lf 130851279847436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134706081079461) (lf 1071964470836232234) (lf 134706081079461) (lf 134706081079461)) (lf 141304359002337))) (node (node (node (lf 352267) (lf 3440961) (lf 352267) (lf 352267)) (node (lf 855780697969049742) (lf 9371846792941266337816) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 46734814781461) (lf 120958090969136) (lf 46734814781461) (lf 46734814781461)) (lf 13429720636300764741676)) (node (node (lf 10330428900450345598996) (lf 3178861) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515577) (lf 9150611991234194735176) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 7305703363693911605260) (lf 6376087579) (lf 6376087579)) (lf 2007157)) (node (node (lf 8191210140627843104918) (lf 954870333990141982) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325167) (lf 882803942785318926) (lf 17114325167) (lf 17114325167)) (node (lf 70925010313249) (lf 738675006653104154) (lf 70925010313249) (lf 70925010313249)) (lf 70926889492573)) (node (node (lf 8486285992611741450374) (lf 1026927929907249210) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647235) (lf 140747018862606) (lf 647235) (lf 647235)) (node (lf 108203214755541699262988326) (lf 8781532981377116962864) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326211)))) (node (node (node (node (lf 286739) (lf 3424537) (lf 286739) (lf 286739)) (node (lf 1044936280432255140) (lf 1008916280780783688) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 7315529805) (lf 108861986488346) (lf 7315529805) (lf 7315529805)) (node (lf 66527500754985) (lf 1062958370958999622) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288457229) (lf 3342667) (lf 3288457229) (lf 3288457229)) (node (lf 106114751783081) (lf 9372080988917983051816) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 140750776959046) (lf 1761367) (lf 1761367)) (lf 17114718439)) (node (node (lf 12550660251) (lf 3375481) (lf 12550660251) (lf 12550660251)) (node (lf 16711622809) (lf 12013748250) (lf 16711622809) (lf 16711622809)) (node (lf 105181121531399715726983244) (lf 8117234003248553295886) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 16443416757)) (node (node (lf 12953329817) (lf 1116999921246863400) (lf 12953329817) (lf 12953329817)) (node (lf 141300197630113) (lf 1112496871911751728) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 8560181050895361425440) (lf 1876069) (lf 1876069)) (lf 70927023595583))) (node (node (node (lf 1597603) (lf 3506473) (lf 1597603) (lf 1597603)) (node (lf 59926672416781) (lf 1008923977362178134) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 127554087092256) (lf 7449747535) (lf 7449747535)) (lf 15638257833)) (node (node (lf 46732801155093) (lf 3539287) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568007182266614972436) (lf 8486457131592242069548) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711868629) (lf 129757942218856) (lf 16711868629) (lf 16711868629)) (lf 17248919785)) (node (node (lf 14832377997) (lf 3441023) (lf 14832377997) (lf 14832377997)) (node (lf 2072763) (lf 16577331248) (lf 2072763) (lf 2072763)) (node (lf 69825498701855) (lf 882783597659455502) (lf 69825498701855) (lf 69825498701855)) (lf 13872528070710259417144)) (node (node (lf 55528894308389) (lf 1135014320024813612) (lf 55528894308389) (lf 55528894308389)) (node (lf 7822338331541218279556) (lf 84671790792716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307766132963) (lf 7305793448880598712356) (lf 130307766132963) (lf 130307766132963)) (lf 70927023841377))) (node (node (node (lf 1105927) (lf 3359031) (lf 1105927) (lf 1105927)) (node (lf 61026184060971) (lf 1135032463510175844) (lf 61026184060971) (lf 61026184060971)) (node (lf 12396644407632502292552) (lf 13153894442) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 15906726115)) (node (node (lf 5838725143) (lf 3514795) (lf 5838725143) (lf 5838725143)) (node (lf 1515687) (lf 9298167925027583557696) (lf 1515687) (lf 1515687)) (node (lf 1117015867253227720) (lf 7231862344203410636812) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 2007267)) (node (node (lf 88521357582479) (lf 1008913529116033048) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341791) (lf 16577708126) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 8560172037099036901396) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 16980599019)) (node (node (lf 1368103) (lf 954870335466537012) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 87970459942926) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229092) (lf 120952453726250) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 17249067201))) (node (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715618958) (lf 9371720700947792756776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12544308438262509879364) (lf 130853695766576) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 15906726117)) (node (node (lf 10268893333) (lf 3309933) (lf 10268893333) (lf 10268893333)) (node (lf 8120639541) (lf 9371981927318366765128) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 882782498147827724) (lf 14967087323) (lf 14967087323)) (lf 8121131061)) (node (node (lf 1318945) (lf 1026927928028200990) (lf 1318945) (lf 1318945)) (node (lf 70922862469153) (lf 1044933530176258074) (lf 70922862469153) (lf 70922862469153)) (node (lf 15101321437) (lf 891797393983979546) (lf 15101321437) (lf 15101321437)) (lf 17249050875)) (node (node (lf 89464347826477860678582308) (lf 1144021520219095098) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 99740291233317385855844362) (lf 9932455956) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 131407277777095) (lf 990888681219424304) (lf 131407277777095) (lf 131407277777095)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 3162395) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1135017070347386952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5167947789) (lf 127553684439066) (lf 5167947789) (lf 5167947789)) (node (lf 57731139051561) (lf 9445777909713082318918) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5436219407) (lf 3260753) (lf 5436219407) (lf 5436219407)) (node (lf 12953460909) (lf 7379535393577343860780) (lf 12953460909) (lf 12953460909)) (node (lf 12618104422856248672278) (lf 15838576720) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140203773485287)) (node (node (lf 1319067) (lf 3473785) (lf 1319067) (lf 1319067)) (node (lf 67623924883483) (lf 10738393120) (lf 67623924883483) (lf 67623924883483)) (node (lf 12839492374438441812044) (lf 6493992582353198022670) (lf 12839492374438441812044) (lf 12839492374438441812044)) (lf 974951)) (node (node (lf 1008911880453079192) (lf 878300894926897196) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 581699) (lf 1112516664463523908) (lf 581699) (lf 581699)) (node (lf 59930162520101) (lf 8191345248612301635616) (lf 59930162520101) (lf 59930162520101)) (lf 141304358985951))) (node (node (node (lf 2483134469) (lf 3244331) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 1135024766928781398) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302181903) (lf 11006197796) (lf 5302181903) (lf 5302181903)) (lf 136904835899561)) (node (node (lf 10182981059645284720644) (lf 3244381) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 134702591025317) (lf 9372062976718496792620) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101255833) (lf 140753327095916) (lf 15101255833) (lf 15101255833)) (lf 140753462198504)) (node (node (lf 1810581) (lf 107213658325003) (lf 1810581) (lf 1810581)) (node (lf 1581229) (lf 13288128563) (lf 1581229) (lf 1581229)) (node (lf 105785658228184424664186958) (lf 1044913185855504398) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 17249018089)) (node (node (lf 99517413531813) (lf 878307492130979886) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 96766418878476) (lf 1630279) (lf 1630279)) (node (lf 130307497681061) (lf 891802891542118436) (lf 130307497681061) (lf 130307497681061)) (lf 70927023611969))) (node (node (node (lf 10134610055) (lf 3506487) (lf 10134610055) (lf 10134610055)) (node (lf 61027123585067) (lf 1144040762276560998) (lf 61027123585067) (lf 61027123585067)) (node (lf 14698586323) (lf 14898937898) (lf 14698586323) (lf 14698586323)) (lf 1126030764565946594)) (node (node (lf 10671546503) (lf 3457381) (lf 10671546503) (lf 10671546503)) (node (lf 1466535) (lf 9372081002112122585152) (lf 1466535) (lf 1466535)) (node (lf 1117015867253129368) (lf 9445471633052583362572) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 2023603)) (node (node (lf 122608365609119) (lf 1135014318682636312) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341855) (lf 15973376110) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051153) (lf 999880487445594132) (lf 53332690051153) (lf 53332690051153)) (lf 17114816731)) (node (node (lf 11342766243) (lf 1035935128759353396) (lf 11342766243) (lf 11342766243)) (node (lf 57729796874309) (lf 107761669537806) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 999920069864292394) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 17249018049))) (node (node (node (lf 1171471) (lf 3260741) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 9150449844055423057960) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916741) (lf 120959433146436) (lf 14295916741) (lf 14295916741)) (lf 16980484301)) (node (node (lf 12416458905) (lf 3244399) (lf 12416458905) (lf 12416458905)) (node (lf 3825541145) (lf 9298276029010826690656) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 891789697402585100) (lf 14967070931) (lf 14967070931)) (lf 7852564565)) (node (node (lf 6509830175) (lf 1144021518340046878) (lf 6509830175) (lf 6509830175)) (node (lf 11806492703664705503264) (lf 98417028759584) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 141302345490593) (lf 738678302637850656) (lf 141302345490593) (lf 141302345490593)) (lf 17249050869)) (node (node (lf 10920940896786848227364) (lf 1008911878976176192) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1925325) (lf 9932767252) (lf 1925325) (lf 1925325)) (node (lf 127008828350631) (lf 8191345257408394657840) (lf 127008828350631) (lf 127008828350631)) (lf 3260685))))) (node (node (node (node (node (lf 155653) (lf 3326223) (lf 155653) (lf 155653)) (node (lf 128105521160357) (lf 1116999922857476160) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794243) (lf 130851816718356) (lf 1794243) (lf 1794243)) (node (lf 9076870068535266164902) (lf 1062957271447371844) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911367) (lf 3227975) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416605737) (lf 9298059825442386935848) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832803989) (lf 140750642741316) (lf 14832803989) (lf 14832803989)) (lf 1957999)) (node (node (lf 50031738707987) (lf 3482023) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416622745) (lf 12013633548) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 1062926485121794060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16712114389)) (node (node (lf 6510092321) (lf 878307491728326696) (lf 6510092321) (lf 6510092321)) (node (lf 12953526449) (lf 98417297195044) (lf 12953526449) (lf 12953526449)) (node (lf 6913040483) (lf 1062937480237760544) (lf 6913040483) (lf 6913040483)) (lf 16980549869))) (node (node (node (lf 1138823) (lf 3440927) (lf 1138823) (lf 1138823)) (node (lf 26941055131661) (lf 963886881576763476) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906480325) (lf 10737762336) (lf 15906480325) (lf 15906480325)) (node (lf 13282196222757233557544) (lf 1153052355081388112) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1812111379) (lf 3490133) (lf 1812111379) (lf 1812111379)) (node (lf 1482931) (lf 9298023798844391161900) (lf 1482931) (lf 1482931)) (node (lf 14967038151) (lf 129757136912476) (lf 14967038151) (lf 14967038151)) (lf 9372022478413690945710)) (node (node (lf 1269901) (lf 3375485) (lf 1269901) (lf 1269901)) (node (lf 12953542829) (lf 417834) (lf 12953542829) (lf 12953542829)) (node (lf 16980353237) (lf 1071934784022069262) (lf 16980353237) (lf 16980353237)) (lf 2023639)) (node (node (lf 15235063971) (lf 954870334929666092) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 127555362160720) (lf 1613893) (lf 1613893)) (node (lf 64328745918533) (lf 1062939679261016100) (lf 64328745918533) (lf 64328745918533)) (lf 9445881521099734106334))) (node (node (node (lf 10000375941) (lf 3309873) (lf 10000375941) (lf 10000375941)) (node (lf 11611185293) (lf 1117015865977405536) (lf 11611185293) (lf 11611185293)) (node (lf 16040714439) (lf 120957285662756) (lf 16040714439) (lf 16040714439)) (lf 1925227)) (node (node (lf 117110136316053) (lf 3211615) (lf 117110136316053) (lf 117110136316053)) (node (lf 466983) (lf 9371846811632964010042) (lf 466983) (lf 466983)) (node (lf 15101239449) (lf 8117206980551277395980) (lf 15101239449) (lf 15101239449)) (lf 1007733)) (node (node (lf 18144022454287) (lf 878296495538143256) (lf 18144022454287) (lf 18144022454287)) (node (lf 1135012671697354924) (lf 974928) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 123710025162911) (lf 7231862348601457147924) (lf 123710025162911) (lf 123710025162911)) (lf 8523849851)) (node (node (lf 125906229502117) (lf 1026927929101942830) (lf 125906229502117) (lf 125906229502117)) (node (lf 98530627489893313900199942) (lf 122055186694156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 134705812644005) (lf 96762392346666) (lf 134705812644005) (lf 134705812644005)) (lf 14167680482238421467232))) (node (node (node (lf 106507) (lf 3350935) (lf 106507) (lf 106507)) (node (lf 131403519221903) (lf 1144052856904466556) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 107763951239216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 59930162339885)) (node (node (lf 31338296188949) (lf 3539303) (lf 31338296188949) (lf 31338296188949)) (node (lf 1368215) (lf 9298167929425630068808) (lf 1368215) (lf 1368215)) (node (lf 6241869851) (lf 1062926485121482764) (lf 6241869851) (lf 6241869851)) (lf 1859763)) (node (node (lf 122608365592719) (lf 878297595452440606) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 98415686270988) (lf 12819325103) (lf 12819325103)) (node (lf 70925010329633) (lf 8560280123490093989908) (lf 70925010329633) (lf 70925010329633)) (lf 2072701)) (node (node (lf 15503515811) (lf 900827140340645946) (lf 15503515811) (lf 15503515811)) (node (lf 127556839325892) (lf 127552879132686) (lf 127556839325892) (lf 127556839325892)) (node (lf 61029808365639) (lf 882802289357127728) (lf 61029808365639) (lf 61029808365639)) (lf 3260675)))) (node (node (node (node (lf 155655) (lf 3326229) (lf 155655) (lf 155655)) (node (lf 1044931881915957412) (lf 1144021520621748288) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1679437) (lf 10335109146) (lf 1679437) (lf 1679437)) (node (lf 57731273498697) (lf 990900775847329862) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 927837191354310794) (lf 3244363) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11215908654132681343016) (lf 9150611973642008690728) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510330671253) (lf 127556637229126) (lf 121510330671253) (lf 121510330671253)) (lf 13503584176538449985582)) (node (node (lf 10404369013426299748362) (lf 3506547) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 16711688377) (lf 12013649934) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605909) (lf 9445732841830971326476) (lf 68725718605909) (lf 68725718605909)) (lf 16980549813)) (node (node (lf 106113677910169) (lf 1008913530189774888) (lf 106113677910169) (lf 106113677910169)) (node (lf 17248559265) (lf 140749501890602) (lf 17248559265) (lf 17248559265)) (node (lf 15772475619) (lf 882793493264105504) (lf 15772475619) (lf 15772475619)) (lf 2089087))) (node (node (node (lf 1335435) (lf 3408169) (lf 1335435) (lf 1335435)) (node (lf 59926403964941) (lf 1117009268907638868) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906480269) (lf 10738073632) (lf 15906480269) (lf 15906480269)) (lf 128108608659625)) (node (node (lf 14161240211) (lf 3424599) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 9150485875051465343020) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 129757271130206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248936169)) (node (node (lf 1319061) (lf 3359103) (lf 1319061) (lf 1319061)) (node (lf 16980074677) (lf 11811577904) (lf 16980074677) (lf 16980074677)) (node (lf 69825498701915) (lf 8560081961807954444302) (lf 69825498701915) (lf 69825498701915)) (lf 113643749955258445950943288)) (node (node (lf 29140078370853) (lf 1035935128222482476) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943859833552900) (lf 1044957171353976926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 107598678076773038304280612) (lf 792723699739787300) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 9408965512754617893054))) (node (node (node (lf 13221666949) (lf 3473717) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 1144037463741677664) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714383) (lf 130852890460196) (lf 16040714383) (lf 16040714383)) (lf 8255299691)) (node (node (lf 1237015) (lf 3342687) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123072213014) (lf 9150485886046581620800) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101141145) (lf 9445453618654073847820) (lf 15101141145) (lf 15101141145)) (lf 1007699)) (node (node (lf 86441664369572614550765582) (lf 900827138058944536) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362592287) (lf 14764925020) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194702) (lf 7231916391796985692180) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8523833435)) (node (node (lf 8412526037914533249156) (lf 1144021519413788718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7896134315035445444742) (lf 140746884644876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497435301) (lf 1153029265336860714) (lf 130307497435301) (lf 130307497435301)) (lf 17249067257))) (node (node (node (lf 1155211) (lf 3473729) (lf 1155211) (lf 1155211)) (node (lf 1071961176731410598) (lf 9371846796239801221150) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 64327672045637) (lf 122057602613296) (lf 64327672045637) (lf 64327672045637)) (lf 13429788191944845393964)) (node (node (lf 1261038683667218452) (lf 3195245) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543157) (lf 9371972920119112007752) (lf 4362543157) (lf 4362543157)) (node (lf 6107586587) (lf 792710505600253964) (lf 6107586587) (lf 6107586587)) (lf 8389599349)) (node (node (lf 8191210140627843104910) (lf 963877533244899358) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 1112485874916261908) (lf 17114325151) (lf 17114325151)) (node (lf 70925010214945) (lf 84667764391962) (lf 70925010214945) (lf 70925010214945)) (lf 14020102025499227619436)) (node (node (lf 1384489) (lf 1035935129162006586) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 84672327663636) (lf 745551) (lf 745551)) (node (lf 108203214782563847118569510) (lf 891809488611885104) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 3473689) (lf 548883) (lf 548883)) (node (lf 32438747504683) (lf 1026930679290298440) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448781) (lf 10335420442) (lf 5436448781) (lf 5436448781)) (node (lf 57731273269289) (lf 1071965570347958342) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 5435940877) (lf 3178833) (lf 5435940877) (lf 5435940877)) (node (lf 11879702697) (lf 7379481350381815316524) (lf 11879702697) (lf 11879702697)) (node (lf 52232641470535) (lf 14764703824) (lf 52232641470535) (lf 52232641470535)) (lf 16040911023)) (node (node (lf 8043618172539877081226) (lf 3408249) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9150449853405299277976) (lf 16577151002) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839366271999406669900) (lf 720654008523685902) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 9298276040562678857908)) (node (node (lf 15100813465) (lf 1135014319756378152) (lf 15100813465) (lf 15100813465)) (node (lf 9445602264933327044768) (lf 1112510066051481648) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731139264581) (lf 8781541979780278698016) (lf 57731139264581) (lf 57731139264581)) (lf 115457138711704186634747966))) (node (node (node (lf 7158066364012550996100) (lf 3522857) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 1026938375871692886) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465167) (lf 129753110380576) (lf 5436465167) (lf 5436465167)) (lf 16712016101)) (node (node (lf 10182836929063844724740) (lf 3490139) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11363716796102272647188) (lf 9150620983040286703660) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14430150809) (lf 130857453863016) (lf 14430150809) (lf 14430150809)) (lf 15906709681)) (node (node (lf 1810593) (lf 3506559) (lf 1810593) (lf 1810593)) (node (lf 12953493677) (lf 13153894451) (lf 12953493677) (lf 12953493677)) (node (lf 69825364451415) (lf 8560172033800502018062) (lf 69825364451415) (lf 69825364451415)) (lf 17249018101)) (node (node (lf 55528894341157) (lf 1144008871808360492) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 87970325725196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474425541) (lf 882795692287361060) (lf 128108474425541) (lf 128108474425541)) (lf 70927023841345))) (node (node (node (lf 4764852231) (lf 3408183) (lf 4764852231) (lf 4764852231)) (node (lf 61026184060967) (lf 1144039662764933220) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839167571) (lf 13288128554) (lf 5839167571) (lf 5839167571)) (lf 16846266603)) (node (node (lf 10671562903) (lf 3375461) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 9371954901322555981888) (lf 1515671) (lf 1515671)) (node (lf 1008923978503880856) (lf 8117306059743079727116) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2007251)) (node (node (lf 122606352326807) (lf 1026927927625547800) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341883) (lf 15570722920) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918370892693662) (lf 8707745989688981749780) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 16980599003)) (node (node (lf 3154452519) (lf 963877534721294388) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453701) (lf 90169483231246) (lf 44535120453701) (lf 44535120453701)) (node (lf 8707908163813707907236) (lf 122052099571754) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 17249050873))) (node (node (node (lf 3020005381) (lf 3178821) (lf 3020005381) (lf 3020005381)) (node (lf 1071961176664227982) (lf 7379481348182792060968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509879316) (lf 140749300564016) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980484325)) (node (node (lf 10805780631) (lf 3342701) (lf 10805780631) (lf 10805780631)) (node (lf 4362543145) (lf 9372062992111659581512) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 8117450174931155845132) (lf 14832853203) (lf 14832853203)) (lf 8389566565)) (node (node (lf 35736342749209) (lf 1035935127282958366) (lf 35736342749209) (lf 35736342749209)) (node (lf 11806208975238511067168) (lf 135800423792672) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 123710025212065) (lf 8191246166121964421146) (lf 123710025212065) (lf 123710025212065)) (lf 139105067180253)) (node (node (lf 10920940892388331929636) (lf 900827140743299136) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1695949) (lf 96766955749396) (lf 1695949) (lf 1695949)) (node (lf 128108608413863) (lf 999895880608383024) (lf 128108608413863) (lf 128108608413863)) (lf 3178765)))) (node (node (node (node (lf 1138821) (lf 3195163) (lf 1138821) (lf 1138821)) (node (lf 90068884532267570048622602) (lf 1144024264971190283) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7315628109) (lf 129752707727386) (lf 7315628109) (lf 7315628109)) (node (lf 66527500509225) (lf 1071977664975962192) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288604685) (lf 3293521) (lf 3288604685) (lf 3288604685)) (node (lf 12953460905) (lf 8486340038001930223660) (lf 12953460905) (lf 12953460905)) (node (lf 12618104419007622332438) (lf 15972810832) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 131407411994799)) (node (node (lf 14832378011) (lf 3506553) (lf 14832378011) (lf 14832378011)) (node (lf 11585104751532957909034) (lf 16577200160) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16980353243) (lf 7231862345302922264590) (lf 16980353243) (lf 16980353243)) (lf 974935)) (node (node (lf 1335331) (lf 878304193461829676) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 1112519962998456388) (lf 1614019) (lf 1614019)) (node (lf 55531981545509) (lf 9445777888822361391136) (lf 55531981545509) (lf 55531981545509)) (lf 141304358887647))) (node (node (node (lf 4630618117) (lf 3309867) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 1144031966183538774) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 96768029491236) (lf 7449862223) (lf 7449862223)) (lf 16712016073)) (node (node (lf 14295408787) (lf 3277149) (lf 14295408787) (lf 14295408787)) (node (lf 12148056213) (lf 9372080991117006307372) (lf 12148056213) (lf 12148056213)) (node (lf 16711868617) (lf 140753461313646) (lf 16711868617) (lf 16711868617)) (lf 130857723297968)) (node (node (lf 1810573) (lf 107215269134347) (lf 1810573) (lf 1810573)) (node (lf 2072769) (lf 13289021510) (lf 2072769) (lf 2072769)) (node (lf 105784551419033653416149022) (lf 1062927584633421838) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 17249018041)) (node (node (lf 125905692598437) (lf 900827139535339566) (lf 125905692598437) (lf 125905692598437)) (node (lf 56630151028807) (lf 107761535320076) (lf 56630151028807) (lf 56630151028807)) (node (lf 125909316706469) (lf 8560181053094384680996) (lf 125909316706469) (lf 125909316706469)) (lf 70926889590881))) (node (node (node (lf 11208351879) (lf 3522871) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 1135043454868357240) (lf 61026049810447) (lf 61026049810447)) (node (lf 14295916691) (lf 15570108458) (lf 14295916691) (lf 14295916691)) (lf 1941613)) (node (node (lf 14429708439) (lf 3539301) (lf 14429708439) (lf 14429708439)) (node (lf 1466519) (lf 9371900862525073948744) (lf 1466519) (lf 1466519)) (node (lf 1117015867118911640) (lf 792710503452721164) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 2056419)) (node (node (lf 87421577519247) (lf 1144021517937393688) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 16577839214) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329693) (lf 1062930883168305172) (lf 70925010329693) (lf 70925010329693)) (lf 17114816699)) (node (node (lf 11745435815) (lf 1116999922052169780) (lf 11745435815) (lf 11745435815)) (node (lf 13490512069) (lf 108861181181966) (lf 13490512069) (lf 13490512069)) (node (lf 1892455) (lf 1071977664975962154) (lf 1892455) (lf 1892455)) (lf 17248821441))) (node (node (node (lf 2080497671) (lf 3293509) (lf 2080497671) (lf 2080497671)) (node (lf 3288719405) (lf 9371810772940340330536) (lf 3288719405) (lf 3288719405)) (node (lf 121510330785989) (lf 122058944790596) (lf 121510330785989) (lf 121510330785989)) (lf 16980484269)) (node (node (lf 828750302635278484) (lf 3260783) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8120639529) (lf 9372063005305799114848) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 8560181039900245147660) (lf 16846151899) (lf 16846151899)) (lf 7852564533)) (node (node (lf 53330676293663) (lf 878296496611885096) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268019740704) (lf 1112518861070893088) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 17248821469) (lf 7231862355198526914592) (lf 17248821469) (lf 17248821469)) (lf 141304224653533)) (node (node (lf 97318121824421) (lf 1008913531800387648) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679499) (lf 120956211920916) (lf 1679499) (lf 1679499)) (node (lf 131407143297191) (lf 891820483728162884) (lf 131407143297191) (lf 131407143297191)) (lf 3293453))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 286725) (lf 286725)) (node (lf 128105521225897) (lf 1135012668542779456) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925315) (lf 140747421515796) (lf 1925315) (lf 1925315)) (node (lf 9076870067985174806694) (lf 1071964470836330564) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 783713206178758790) (lf 3293511) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3288703017) (lf 9371846801737359360040) (lf 3288703017) (lf 3288703017)) (node (lf 16443416773) (lf 13288210502) (lf 16443416773) (lf 16443416773)) (lf 69826438291503)) (node (node (lf 10404224882845061103626) (lf 3359091) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711622837) (lf 9396215820) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 1152998479011381260) (lf 1810525) (lf 1810525)) (lf 16712114357)) (node (node (lf 10805829785) (lf 900827139132686376) (lf 10805829785) (lf 10805829785)) (node (lf 12953526433) (lf 107764152565802) (lf 12953526433) (lf 12953526433)) (node (lf 7181475939) (lf 1071944679626719264) (lf 7181475939) (lf 7181475939)) (lf 16980549853))) (node (node (node (lf 1204359) (lf 3309861) (lf 1204359) (lf 1204359)) (node (lf 59926672416811) (lf 1008922877850550356) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758931085) (lf 96767761055776) (lf 13758931085) (lf 13758931085)) (node (lf 15638257893) (lf 9445732885811436437596) (lf 15638257893) (lf 15638257893))) (node (node (lf 5570207763) (lf 3539285) (lf 5570207763) (lf 5570207763)) (node (lf 1532083) (lf 9371810775139363586092) (lf 1532083) (lf 1532083)) (node (lf 14967038103) (lf 130856648556636) (lf 14967038103) (lf 14967038103)) (lf 16040960233)) (node (node (lf 14832328845) (lf 3391869) (lf 14832328845) (lf 14832328845)) (node (lf 1581243) (lf 1466410) (lf 1581243) (lf 1581243)) (node (lf 16980353229) (lf 7231916388498450808846) (lf 16980353229) (lf 16980353229)) (lf 2039929)) (node (node (lf 1017911383462019235) (lf 1008900880973979692) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 55531042054213) (lf 135805256138832) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 1153011673150603300) (lf 59930162274341) (lf 59930162274341)) (lf 9445881521099734106302))) (node (node (node (lf 11074117765) (lf 3375413) (lf 11074117765) (lf 11074117765)) (node (lf 15906218149) (lf 1135030260728823904) (lf 15906218149) (lf 15906218149)) (node (lf 13893165199) (lf 122056797306916) (lf 13893165199) (lf 13893165199)) (lf 7449976939)) (node (node (lf 14295670933) (lf 3277151) (lf 14295670933) (lf 14295670933)) (node (lf 466967) (lf 8265042170506912530496) (lf 466967) (lf 466967)) (node (lf 16711852233) (lf 8707502790911056789516) (lf 16711852233) (lf 16711852233)) (lf 958563)) (node (node (lf 52229017165851) (lf 878297595049787416) (lf 52229017165851) (lf 52229017165851)) (node (lf 1564735) (lf 2023504) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 738671708118220820) (lf 140202833862815) (lf 140202833862815)) (lf 8389615723)) (node (node (lf 6641602578041397330052) (lf 1035935128356700206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 127552744914956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 1062946276330831914) (lf 128108474179749) (lf 128108474179749)) (lf 14167680482238421270592))) (node (node (node (lf 122891) (lf 3375425) (lf 122891) (lf 122891)) (node (lf 131403384938639) (lf 8412490000317058220056) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 108863462883376) (lf 1744981) (lf 1744981)) (lf 13429788191944845590604)) (node (node (lf 10330428900450345598996) (lf 3228009) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 2023591) (lf 9371954905720602493000) (lf 2023591) (lf 2023591)) (node (lf 6376087635) (lf 1152998479011069964) (lf 6376087635) (lf 6376087635)) (lf 1728691)) (node (node (lf 7010483411371519295630) (lf 878307491057238046) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114325179) (lf 1044933529236733964) (lf 17114325179) (lf 17114325179)) (node (lf 70925010313297) (lf 8707908119275567382548) (lf 70925010313297) (lf 70925010313297)) (lf 70926889607277)) (node (node (lf 11745419399) (lf 954870335869190202) (lf 11745419399) (lf 11745419399)) (node (lf 647245) (lf 129751902421006) (lf 647245) (lf 647245)) (node (lf 108203214782563847118798918) (lf 8117450194722365145136) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293443)))) (node (node (node (node (lf 286727) (lf 3375385) (lf 286727) (lf 286727)) (node (lf 1044936279962468516) (lf 954873085252239432) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5436448837) (lf 96767358402586) (lf 5436448837) (lf 5436448837)) (node (lf 57731273498665) (lf 999907975236288582) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7600842271574514024582) (lf 3260747) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 106114751783085) (lf 9150620980841263448104) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704470204565) (lf 129755660517446) (lf 134704470204565) (lf 134704470204565)) (lf 13503584176538181550126)) (node (node (lf 85232590957989897410068490) (lf 3539315) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416524441) (lf 9530433550) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057749) (lf 8707908114877520871436) (lf 68725987057749) (lf 68725987057749)) (lf 16443547861)) (node (node (lf 123705863954585) (lf 1026927928699289640) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 140754065293354) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 8191237162221244547104) (lf 15504007331) (lf 15504007331)) (lf 70927023726687))) (node (node (node (lf 1335443) (lf 3424553) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1135023667417153620) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 120957017227296) (lf 5436465223) (lf 5436465223)) (lf 16712016103)) (node (node (lf 7748434236364146507923) (lf 3473751) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11363716797751741530148) (lf 9371846803936382615596) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 15101255893) (lf 130856782774366) (lf 15101255893) (lf 15101255893)) (lf 16040927409)) (node (node (lf 14832378005) (lf 3383707) (lf 14832378005) (lf 14832378005)) (node (lf 1532077) (lf 12013928496) (lf 1532077) (lf 1532077)) (node (lf 69825498701911) (lf 8707655914397899292686) (lf 69825498701911) (lf 69825498701911)) (lf 13872528070710259515448)) (node (node (lf 55528357437477) (lf 1116987273641484332) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713432342661) (lf 78074720927756) (lf 112713432342661) (lf 112713432342661)) (node (lf 107598678058756990325784612) (lf 8117360116132747804708) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 2105473))) (node (node (node (lf 13221798021) (lf 3506485) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 1035953271707844708) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 140748495257636) (lf 5436465225) (lf 5436465225)) (lf 7449960491)) (node (node (lf 2080579607) (lf 3440993) (lf 2080579607) (lf 2080579607)) (node (lf 1515699) (lf 9371846814931498893376) (lf 1515699) (lf 1515699)) (node (lf 16711950489) (lf 738667307521572876) (lf 16711950489) (lf 16711950489)) (lf 111830139851395718072385586)) (node (node (lf 88521357615247) (lf 954870333587488792) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523358271) (lf 16577691740) (lf 8523358271) (lf 8523358271)) (node (lf 8265145767599913156766) (lf 7305793440084505690132) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 8523833403)) (node (node (lf 8412526040113556504708) (lf 878307492533633076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 81373390077966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705543946405) (lf 1044943972181000234) (lf 134705543946405) (lf 134705543946405)) (lf 141304358969537))) (node (node (node (lf 1171595) (lf 3506497) (lf 1171595) (lf 1171595)) (node (lf 1071953480082833550) (lf 7379472340983537303592) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 51132995510293) (lf 127555160834096) (lf 51132995510293) (lf 51132995510293)) (lf 110016824868412175078228012)) (node (node (lf 1261038684137005078) (lf 3244397) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 3825639465) (lf 9150620998433449492552) (lf 3825639465) (lf 3825639465)) (node (lf 8255135771) (lf 8707655913298387664908) (lf 8255135771) (lf 8255135771)) (lf 8121131109)) (node (node (lf 8191210140627843072142) (lf 1008893184392585246) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 882803943187972116) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450596896) (lf 1071941381091835930) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 14020102025499227619420)) (node (node (lf 57727649128485) (lf 1116999922454822970) (lf 57727649128485) (lf 57727649128485)) (node (lf 876623) (lf 87970862596116) (lf 876623) (lf 876623)) (node (lf 131407277777123) (lf 8560181059691454447664) (lf 131407277777123) (lf 131407277777123)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3490073) (lf 548899) (lf 548899)) (node (lf 32438613270563) (lf 1035937878545055816) (lf 32438613270563) (lf 32438613270563)) (node (lf 6241755205) (lf 120956614574106) (lf 6241755205) (lf 6241755205)) (node (lf 66527500738633) (lf 8781650087062056714310) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604687) (lf 3211601) (lf 3288604687) (lf 3288604687)) (node (lf 12953460911) (lf 8412526040109193527340) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 14898937936) (lf 52232641372183) (lf 52232641372183)) (lf 17114718415)) (node (node (lf 10805797013) (lf 3424633) (lf 10805797013) (lf 10805797013)) (node (lf 1531963) (lf 10737836064) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861196) (lf 8560009904213916385294) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 991351)) (node (node (lf 15101075617) (lf 1144021519011135528) (lf 15101075617) (lf 15101075617)) (node (lf 1597507) (lf 1112497972765573188) (lf 1597507) (lf 1597507)) (node (lf 57731139264549) (lf 999887084515360800) (lf 57731139264549) (lf 57731139264549)) (lf 115457138711704186634616894))) (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 11068532859376786243596) (lf 1035945575126450262) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989319) (lf 130852622024736) (lf 6375989319) (lf 6375989319)) (lf 15638241481)) (node (node (lf 10182981044251920580612) (lf 3178845) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416622757) (lf 9371981911925203976236) (lf 12416622757) (lf 12416622757)) (node (lf 15101255881) (lf 140753058660456) (lf 15101255881) (lf 15101255881)) (lf 17248919729)) (node (node (lf 1220749) (lf 3211649) (lf 1220749) (lf 1220749)) (node (lf 1581237) (lf 13154803780) (lf 1581237) (lf 1581237)) (node (lf 69825364418591) (lf 8781532962685419290638) (lf 69825364418591) (lf 69825364418591)) (lf 16712114409)) (node (node (lf 88255274378863047984037892) (lf 1144021519279570988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 90169349013516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425509) (lf 8117450188125295378468) (lf 128108474425509) (lf 128108474425509)) (lf 70927023808609))) (node (node (node (lf 4764917767) (lf 3424567) (lf 4764917767) (lf 4764917767)) (node (lf 61026184060943) (lf 1117019164512288870) (lf 61026184060943) (lf 61026184060943)) (node (lf 6107603027) (lf 655402) (lf 6107603027) (lf 6107603027)) (lf 16040943843)) (node (node (lf 10671546515) (lf 3391845) (lf 10671546515) (lf 10671546515)) (node (lf 2023609) (lf 9298276011418640646208) (lf 2023609) (lf 2023609)) (node (lf 1117015867253227672) (lf 8560027917512914272268) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 2007219)) (node (node (lf 105014166282383) (lf 1035935126880305176) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228243487) (lf 16577790056) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 8117459186528457113620) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 16980598971)) (node (node (lf 6912548903) (lf 1008913530995081268) (lf 6912548903) (lf 6912548903)) (node (lf 57729259987013) (lf 9529802766) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003056068993060733092) (lf 130849266335786) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 17249050849))) (node (node (node (lf 9887797121270128132100) (lf 3195205) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1450033) (lf 7379562412976084877352) (lf 1450033) (lf 1450033)) (node (lf 12544308434414017740820) (lf 108864805060676) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 15906676941)) (node (node (lf 10805780629) (lf 3162479) (lf 10805780629) (lf 10805780629)) (node (lf 4362543129) (lf 9372081006510169096264) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 8560172032700990390284) (lf 16846135515) (lf 16846135515)) (lf 8389566549)) (node (node (lf 53328528793625) (lf 1116999920575774750) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806492703664705568816) (lf 1112485875721568288) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 17248821471) (lf 999883785980477466) (lf 17248821471) (lf 17248821471)) (lf 16980599021)) (node (node (lf 10920940896786378440740) (lf 954870336271843392) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1679555) (lf 107762072190996) (lf 1679555) (lf 1679555)) (node (lf 131407143526599) (lf 1044931877553176624) (lf 131407143526599) (lf 131407143526599)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 1144024265844047944) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241755149) (lf 130852219371546) (lf 6241755149) (lf 6241755149)) (node (lf 13282196222757368004680) (lf 1071978764487606352) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5436088333) (lf 3342673) (lf 5436088333) (lf 5436088333)) (node (lf 864788446912544936) (lf 7379562415175108132908) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12618104422856248573974) (lf 17180917840) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 140203773485231)) (node (node (lf 10403094669) (lf 3539321) (lf 10403094669) (lf 10403094669)) (node (lf 11585104751532957909018) (lf 11006271524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103322218709) (lf 792711602964348942) (lf 139103322218709) (lf 139103322218709)) (lf 2040055)) (node (node (lf 2885984291) (lf 864785690951942188) (lf 2885984291) (lf 2885984291)) (node (lf 1630403) (lf 108863664291910) (lf 1630403) (lf 1630403)) (node (lf 59930430971973) (lf 792723697592254500) (lf 59930430971973) (lf 59930430971973)) (lf 140204578824415))) (node (node (node (lf 2483200005) (lf 3326251) (lf 2483200005) (lf 2483200005)) (node (lf 11879686285) (lf 1026943873429831776) (lf 11879686285) (lf 11879686285)) (node (lf 6375989263) (lf 107763145932836) (lf 6375989263) (lf 6375989263)) (lf 16712016041)) (node (node (lf 117110136283283) (lf 3293533) (lf 117110136283283) (lf 117110136283283)) (node (lf 16443154597) (lf 9150422825756193669166) (lf 16443154597) (lf 16443154597)) (node (lf 16711868569) (lf 639588115719241740) (lf 16711868569) (lf 16711868569)) (lf 140753462198448)) (node (node (lf 990879889287708812) (lf 878288798956634136) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1482925) (lf 16577511494) (lf 1482925) (lf 1482925)) (node (lf 105785658228184424664121374) (lf 720657309608706068) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16712016057)) (node (node (lf 99517145063557) (lf 954870335063883822) (lf 99517145063557) (lf 99517145063557)) (node (lf 43435608825863) (lf 108861046964236) (lf 43435608825863) (lf 43435608825863)) (node (lf 134706081112293) (lf 990882084149657636) (lf 134706081112293) (lf 134706081112293)) (lf 70926889590849))) (node (node (node (lf 13355835527) (lf 3359035) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 1135043458626453624) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698602707) (lf 15838576682) (lf 14698602707) (lf 14698602707)) (lf 59930565189677)) (node (node (lf 7895918115861830975622) (lf 3359079) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 9371909869724328706120) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 882782497342308364) (lf 1794139) (lf 1794139)) (lf 2056403)) (node (node (lf 105014032031887) (lf 878294296917508126) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 17181335680) (lf 12953575599) (lf 12953575599)) (node (lf 53332690051105) (lf 1071938082557263892) (lf 53332690051105) (lf 53332690051105)) (lf 16846250171)) (node (node (lf 11342766215) (lf 1135014320561684532) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147973) (lf 9530114062) (lf 128106595147973) (lf 128106595147973)) (node (lf 61029942616163) (lf 1071978764487606314) (lf 61029942616163) (lf 61029942616163)) (lf 9482770506747171569856))) (node (node (node (lf 3154370575) (lf 3342661) (lf 3154370575) (lf 3154370575)) (node (lf 35737416622121) (lf 8412616109902717845544) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 127556503011396) (lf 117112149942421) (lf 117112149942421)) (lf 15906480301)) (node (node (lf 1269787) (lf 3285391) (lf 1269787) (lf 1269787)) (node (lf 8120639513) (lf 9372081019704308629600) (lf 8120639513) (lf 8120639513)) (node (lf 14967070875) (lf 990868890010124300) (lf 14967070875) (lf 14967070875)) (lf 7852433461)) (node (node (lf 4362346521) (lf 878297596123529256) (lf 4362346521) (lf 4362346521)) (node (lf 11806492703664302850080) (lf 98417296883748) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 15101304993) (lf 738678305187987488) (lf 15101304993) (lf 15101304993)) (lf 17249050861)) (node (node (lf 128104447402149) (lf 1026927930309902400) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695939) (lf 122055723565076) (lf 1695939) (lf 1695939)) (node (lf 9076870068535266394310) (lf 8560181070686570725444) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3326221))))))
set_option maxRecDepth 524288 in
private def p32982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11bc70548379e9a20da7aac6dd0cb2180c3524f538ad6145a484c9090d9d3d4601481ca9e9f1454769c8b9112d23b64768923112d11f6211839d0a52122c23e8ed29013244440448cf922e233a40dc81b1e9b248443a48ad923222b2769c40b1c2b196432b86e8811b01bc0464e0f9c2e385421e8e0e9c2f10cc2188e1691473b4c4514d3999f6024c69c4f4b8f46154a28ec51d08153d261d186e89e8f157428b4f4586d609b27a1c39103353d0673888ea8fff21943ff48b9924622e279fc4f30aa53cf639287210a993cee16d86e50c013b36390873d1d99188631083aa903f23fc40f42bb857607323b9c7730ef61ba279cc73d09b53cde11c829e9e6b23cc45f439187060e441744f3385560aa401a4e479c8e19b2798c5f307be0f3a797c7650cd9211646588449e5b05642a7448d809a108c24683b29e57054c0ab82e89d87075c7164a5d884200e403b8e470cd523ce46588f28aab013c1db45518aaa10042a84697880610242a746918d2e1a442054a438e420d9c76147a98e421ea2501c31104212126501884914ba290a0b8c2d505a205c2449c89307e53ca643b8896913f1ffc432889e9e4f248c4764d9f835a367a497c3630fa60e5218fc2a3063d24b6497892c940721245014f258e3e0c443a04f2389d6052c0844f2185c20e5243bc92310ed3c7e0848e490fe93c763ff886510fd21c643888731255212e48c884a9e3702cc158485f925e217a78cc1dd04d60b441054f1785321b0a78ac29904993b9631c8ee49c0733dc69acd35012a380a789c63303c137a66fb8def07aa37a2788c303042107860f086029e1f21a41ba45b38b661ba2786c0d308aa1272785ca0705613ace38f83111d653c2639085430f520b842564f078e3e18ec3a04f058e3e3aca781c7090cea1e2a523c71705e6291a13ac36b0d32077413a4ef98c7e3b5a530c71f06221c0477c485190a22982780c71f06223be631f87409c9b1c5c3788e410e6222a677c88a894170b34726882a93f72d54174485193f6282a3f8c7f110a10ac615082b09dff1c843a887a49dfb24a44514efb9de203b2429c2cd0e62214c77cc92f12253bb617e87171dd920c648288309def0a9c3ae8320949705cc0774a0b94161f0c5254ef590d6245e48c89169de701fc5e94ef18fde24724fdc7b70f7227ea777c69904dd3bb60fc87311dd720c4482891a9d530bf438b82a10de606b4523c731055e281e76289149093212452387bf13f521263de87c3140d05b604f8ea882cf0db40b3416982d20b840b647ed8fda2122774cc3317ca02445e34ee7835a3122772c7090cea1744771c6dd0f151fb63f6881101d93b863f888709dbf02545fd4edd86ea3ad675a80ee9027246440947f3859a214c3f98edb901e03ba471c90511c53b6638f87031d960b4c3a04ed78e3e1c1c18387409dab0a6c1ca4ed392522042483c7f3120e1b3a768c1350f153b3e76288109d9b0b4c16887a70dba1802765c58b0c053b2630a83c119193b1e4348ec592522122761c75d0f513b063f9885305993afe435882f923220ba46fc92f11bd3af60d9861b18913aee6008bf707ae2fe275cc2cd1c9a203a72ace551c813ade0f486950c093ad6409891910d53ace38087409d6331e4757cc8707ae3262756cc37013e2f2a755c2fb03f203bc418890510293aa604a8bd29d4f052c6044ea5836630fa40bcc6918ce0f5463247ef8fde205a751cc4307aa30fa750c2a70e421d7437442c1854a0b026e3cc650b4e31c266ece9f1b8e08d466e4e9f845208ac6774e9d86a208546d8c74b063b0a8c18e4cd19b6233441168d9e94bb1f0452e4e99849a0cd40e64e9580de01b474a8e9d01423a6274ec06f00da2f6474dc09517753a6604d8bae9d2f0f0463b4e9580de01b45ef8e939782024c6344e91835e07ca747c1f911be24bc4154e8d884208b4324866c9d1724bc4544e898ea21e9a743c22b17713a1604a8bdc84e32f045de83d5177d09be13782df04e129f653e80b69d07068c0f54a7d90f6202e47f880a94f70d2c1be82cd1c9a219a2edc72303ca163c30045d58baa1b4c2ed4a7994fa29e43db8a7a9d030b4416f820e9cff0c3c10848e9894a0f32310c87d0c421fa63f488e89cfb01b4124842d008e01e271cc8ef10f3244443c449f8e3a127a421c0491c71097e12f82cd1086246442b43cf873e0f3a73dc06d0092109c03c4a6194c2290c3dd8a029cf30c24187819a9cef08ec03c421383c21812106c20d05a6084a73ac06f011539ce0f4858b0c01086e035821a9ce3248441b4e6f8832167c3354e6d8a2e39ae3fd8e6991fe22f2733c3990b4e0eaa732c3990832169c02183aa907b1fa441e4e638ca2102a730c87d104f232c4134839924620e272fc4ff0815397632782530435396e02181ef0b4606da72cc50d0cdd395e24d8e558d9e22ac729c9291211220649088809ca319243354e4f859a211c726c92f10a5392e41b89210fe938fe1b687511c7d3926490881a9003207449188009c8f23cc46587fc9c8b168433548d191a62342721c3490546085418e4e4188aa126a71fc7210a8e1f2c3d44e3d8e4607841744e3b889a023a71cc42707691a8639086a11c6f07a43034e3583c21802719c2ed1c630a840da82ae95f31c6c38e8af8957f0d241a58abe9c5f0bb41bb4e2d8b0a17a2395c7170e55) (ReplayFast.packedGroup 6 0x20f40af800f12113fc60b1816505d13d8e1b48f629fdf05040444f8b8abe3e2a7f6c24f1ce93fae1d983b50b6a3e3a7f4c1471fcf13ac0844fe58c9e086a7f1c44d011139de02d805d05d1057e21c8e7682bb057c0ae4fe188aa126c23a8efd11553f7e0268fdd884a12241d94fdb805207327eccec1105607e27ebc0f901e60ba27e2c39f1f893f5603182e89fa7029405b4fd1894211927e7c6511cbf01c472f4fcd83ba09b2707c4451c1d3f2e2ae85129f9317044214fc786320c6c0e84fc58ca23d9a0d5c1ab01713f0e0a589389c8311347204fc18872178c1e14fbf9e3a0eaa7dec6550ca61ba27ddc0a512313d2e114864f033e3d2a7dcce1f0dd219542054fb78c9e22227dac59307553ece44488c49f630e74212840a9f1310e47c44a91884a2a42017c02f03952a462e68a909f5f124c1e24fad8a021ba2549c7830eea387c54986e89f4b105c7d24fab888e39d27d4c3d71f4d0f1e00783c69f4f168c1d54fa588de0ea27d1c2431cf53e8602785cd077116fe1b3875d0f5916ce2df85b29f3f162c3004f9d8112016c1744f9b89120ee27ccc6b50bad3e5e1108e7a9f2b207c1f94f938896154a7c1c4eb1f053e4632a86531f1f11ec24386e89f1b13940864f8b89c214527c4c5a307ae0eac2f1887511020f1a311c623035e187a7c3c467016d3dfe7bf8f809edb01047b6445d88ba02ba7c2c79d0a993e0e1f9881f0211036e06b80db00693e0605281089eff206c7914f7d833e086a2f9c5f307953dee43a84e510b1397e2248e5e900320040414f79883a1dac3364f77894a0f2a7bac649033e3dce3f588929ee3224c41f87eb0436014c12780869eaf3d5c10d4f6f916e14527b6c66b1c723c8a7abc83f112524ce3cb888d12653d561f083ce8b6f06942db4f4b84ba086a434c86110d1042e272810a9e7700e403b4f31809a0ee22e7c5bd0b9e1ba2791c46f07593c7e480868a9d8739242728ec302113c3642a89329d9b3924272810d1d87005442c4e9f89ca02940864e778bc60f1a72ec3c70d1624044434e4184ca39d22f7c4eb127116de2db85ef0b2138be1328e2d889a02320d5c1ab0fc1385e223805f011d383e2f983ce90e7017c4394a5d888e017c04446218732188236cc6d91ea9291e0328a5c927300e478f49298de6291a493c73f1d99248e2248f4a92431c74786491980d23c8a488c71b1d85243e1118e9e91d3110c474490d80da39da10fc06b043d242e38d8e2c8bd71c6c2f545ed8e3617b22f3c71b0bcd17a638d85e887530e641d4421d80d60872484c06b1cb90eb61cc83ac87570e641d544998e3a126224dc71d0935241638e8e408e5f1c5c39747338e2e1cca396c7170e591cc638b8730893b1c7424e47978e321e5a3ccc7190f311e5638c879487930e6c1e4410f80d2043a083c069020d0436034810c821701a408543c387360f0a1e3c39b078d04260348108856b0a8415a42af85420aba159c2a10565020e0338082878b0e6c1e248d9869238ba03bc06500ed234e707842f1c2d21ce2228f30906b21cc41a481990e62062446c9191119215648c885490cb246446c47eb90ca1faa41fc865107d20a6432882890472194411480d90ca2032402c86510092226491888889e3234c27848b191a622c2452c8d31149236e48288da9083241442048f792522422473c929124d235e49488d690c324a443048cb919624e23f1c9110fc5230e48888e6910b24444424859924221623f0c9210fc122d649088f69123248446146cf921e1b3a447c90d0d9d223648586ce89e322d427843f3911e0fca445c88d07e5222644583f290b722441f9485991120fca166c85b0599215e42c82cc90ab215c16647e590aa0b3200cc7e500311fae3f580188fcf1f9c00c47e38fc600623f0c7e100313c4e20c8f5683c31c8c0f04f078e463c4a744c7211d113b661888f068aab0e742aa4eb78e463ada314c6291db13b2e3918eca9ce71c8c73942138e46084a08ac07102290f461cf83d087970e7c1e5408780de021a71dc06f1c75023e037808e8f4b1c843d24321854e0c823d6c7210f591e9e39087a688cb0e8423247418e3e1d021d9c39d07651eae39087aa815f0aac05746038e46180a71bc7231c6d181e39186068bff1c8c2ff4e338dfa38ca71ac7231c69180639186008c0b1c8c30243cd873e0f322c8c3a30b210ec61ce83b087730e741dc43b7873a0eda1dac39d0769069e15481a6811301bc044407980da01e2256c7250959122e1ce848a8117113404546db8db63cea246c39d091929863ea8a6095f31c5c57c4843873a210a7b5c68d1ed314fc47fc8fd118f23fc4634f1f80ca029478f80768917013c211848b0b9e0ee27b3c4450815387e27b8e1e9ecb0e7c1ee848c9ec709841744901919624027b0c423073a12041dc4f5f80ca19241168a5c9ebb1e3c3464f2d889613cc2ba8f2c9eb7191c3464f598bc6187a7abc3ab1ca738e433541d1859a1b3c729885483930814174402183a200840e4408b80de0174133808a82bb05741744e1f89ea1ba2707ce0f086e10e470f4f4d907a208242ec2cd10e6217240ec92310391fde49187f69c1706f41064a938742102a548c39d009e0ed21f6c9fd141a1edc50243eb80820fb41f583e708de14641d488bd917a23fc43d475b8eb61ea2544ca9115121edc5494d679ace)) (q (ReplayFast.packedGroup 6 0x24b43ca4f75807e3dd2845c6ed21151b263a7879689371b2424d4f7386061c440e082c09d7f0bd475f81f28433085c10c8f72a2a308b48a7c42100ed453677a837491ff1924723488b90f2222a347c68f11fe14ea875d0eb0e5924260cf8908a29712942a647878f0e1ba28a4c05f0069451e023824500f1451620386a4a19f0e7c867421d8c9e08728a1c14101194506223805f14ba0f340a084930a7944fe1728208a253017c44e912912020fc43444f7788863dda89ec4a521fd432620890c8a27701540af51398c6e175289bc2651f5544d61148076a0d741ac2294acd8f762b327a8c01b1ea144ce01485db079d240e345883f120544c62c585fea25f03842ac819aa25b0af40e34e0f80be383a881c64f220544ae2e585bb0dd13dae0448e750282093c7b55129888e227444a8901112214fc29d81410926023c1e8824f0bba1a3a893c6471c8d4496219840f22473e947949082a24302645f341f185f607c288fc2a306a6217288ec1d7223716142f5511991da19aa1d4c41b007a0ea288bc3e3090243a288ac26304c203d4795819a8a2722f428951138112066c02d805d0721444607a819aa21f393c84b510d8c4e39ca885c14f14b944260ac8a5c95070e7c1ee88e88efb13cc214877c858f0bc454140f181a62412074c0f1058e03a2883c2f30e5d3f560308fd4a20b109c1d951038f1e1a22880c91f0e6143fe27984430a9943f602483b8a1f707cc7758730a1f3185c39850f788aa11d287ad077056543ce30c8eec9ecf0e7c7b350f18b0a0742877c05f088e0f322f9c4450be543b639890eb91ae24527edc01b1fb5430e21d90c2a1d3108c1d850e78f121e1c2e850e58de21cba871c54706da1eaa870c5cf21af013c1dc504b80d6412a7f0c5311fc133be0628cee8ce32fec64d90d71829097e0ec825e8cd319a41f48670a1bf2d541ed8b36a1bb435463c50a7903e226a74dc4190b3e0f6c1d54e9399e6026c6604d3d904e1ff403b4d2fa14e343e74d8e929a0b1c8c39086a499df1c4c1604cc79a1e33bc663809b1a09343e6878df9012a34ba687c0a1012634f266bccd70b4e343a86dcbdb0136319286cc7f10d9d29ee13f81d514f5435e2108938a1ab0f6c1ec8c769d37026c74d4d33812634ca869c041217140be379902e9d9718ac76550d18c8e10cc42c50cf80be23a2866c4e50211432e2728516a19313842188888a07701ac81d50c79cd2146a862c78f0a7d391e2108e4700ed430e02a83c4a18308b42f750bf89ca3e02460c823118142f63fa8076a1770ea445e8514a173103c1d450b78c92087a855c2f52155406e216901a8fdb1fb415950b583ae183c0fb50b3838e072c31a8ed6a1631bbc39550af8d2a42b60f486009e67187477641e3806a3ccc0f182e8a15707e475fcebf06f91d56067817701dd1d4e3a9875508153f7602683dd1fb942a6305890aa14f2ebc5ec80a117bd429600d8029039d428e134815701190876129821ca1431384208885aa13f0e74211840a8f971d443e5878aa13b1bcc398509b8e9e0c7a7d5c05f1f5542663a28794a12f1bdc17b8f1aa12b1f241b586991d11424e3da834f06f1424634987aaa11f0d341bc46918d221e9a575c0cf150702cc0754a8195d62a0c540860b14fd2bae57586190c262ba2575caef0c1e2baa846c34d21171efc17c872f1dea0de2844c7510f513d1e2708f46a10f13cc224840a8eeb387c3ba8528a0cb013c832503f873640fa842c55b08a5420e2b384528efb15f43be5081875241fe802887ea0fb142c333507b91be17a283cc85911d619b2486c047121941de418884ca0e707cc83985aca0eb05640cd507391ae20b207ac0fb01ea0ba27c2c4491f0941c61f98e690a251f8e0328229033e01dc3f187f8a0df112c0ac8088a0db093c046506b90b222527bac0a509ca3dd2414c82911e940fe0af8647207d41a644a8452a0cf1e742a8477d8efa14a2832c5cd1ec106de0cf81b6a0c7114c44288989da73b4c28d505fa0be3902830c44b0a9d417e02e905a9f0702947c1505d82b238ba7c9c1591f25416e71782651e560e3c100829e9ccf142c2294837808620dc7334f1387323c4a733c4191ccd416678f885aa0af3ecc29e50498462412282ac48907c60eca824c6472092402281ac0690c92224c411883f2069398673081b6a0a7089c7fd4fb788723eda828cf63209f058c044504d903a20e481ad0350211412e32482270cd64126479885aa08f112c044504589fa102a821c0430b4e0eb2820c64910b140fe442888aa07b12a41e6503b8c922222808c489202140e63248227043540de324821aa06b004c10d5033882e11bc7d288bd1f1540c63b5856b0a3540be179872ca05b0b941364f138b3e3c4a815c837075540a625290230c020f42813c419075140961f08e0e8d3713cc252857307a21a6c2a65023873e0f844745021814a3fa280fc75d06ce1e9a7d2c0411f494076473876ca037090c03c50198a06140480bc5b90b921ba280ace6907e5404e240901187ba0eca807c5c70399403602484271219402e21e868aa013169c80150078ae614a2802c7ff00ed400e323866a89c7138c18f500189ca3fa42af8fff9c923dba7fec7090ba53fee3248e6e9ff310f442c4f6381123d8c73a4fbf9f7e01da7fbc177016d3fd6133826905d13fce3fa88810ffa) (ReplayFast.packedGroup 6 0x433272ac0571ca9490e06a82e8a48319241158f7c940f281c88352358c8e394a910c4310ac6114a1b2c36504d937a63278de8a427152c3ef520787aa2cfa8fcc44723f10efe9109207077e21ec734887510fa484c91a8c68a47f058404652398832310c2d38c5711e6394291acc9b11e648e491a8c5708320e6410ec2270c9201ac41e8c87193a10e410e8859062e137c72d923b982a139491e4e5b8896058472d8114a46b326c4698c570c9201ac20c8399192e48048ed9234a47348e462b8eaf1936089c3248c2d245a305491d923d827a325291dc41909ca41e4337922f874e1462916c2270c92113420c816109fe48b40938c9520f248ba91ccc9b08320e6491bcc87192e315c21b806b0c9246248ed8c95246b049c60a52279932414c62b4e51844e3942910cbc1240f0f549039220a41f139428a5207a41e481a905d20b1865364e0518b18877f364c9099227077e2f02919c2530d190efe64d8c69074a321c61683bf1d46410c09e8c9508de483283cc76b0d5a327a1dfcc87193604f41df8c949fef191c83c43bf824a3054122920d008e10641cc804108de3c8c2c98c57014a139403482270c920efc28c85150ed6327c3568c9d0872094c42c9035100e3fda1dfc8b7117639a442c8809077e02e400c82ad033a073a917d22f0a3622fc4798f792452327a917c5590ad6154c3ce8c9ea45b48bc237922ca4630af41a2522f823e2fea916c127192948ae03484eb1f2938ee13481651c7548a63ce85770aa541261cc90489edf4624270855f08de3dba913d21307aa4882912d0d11129488e15b81c6839307fc0e45221a3d2487e0518c668a7b051c275853ca43b01a42758f952041486e39d87dea43313841f98e69242f11bc7c5505789c2157c82b51db80d2476a90ac44700be0f3c2fa919ea427483c6c95211814630d2907c44707a6017c1e785f51c1e467e52e919f1f5537a6129868a9b27483c2238eaf074a0f6c6c980a31bd1483e9078d03a4223aba67dcd0307ae33ea908c3db07aa3232907c3d300be0f3452e8fab01ba0da490391d7178204940b5520d826e2fea903c3db240e482e0518c6ea41322d44755207985a48161ed8c32a407315c1ed8c5c805f007c01745498a920f42735c41b007a432c7358076a09f016c8275201a3a632528ffc027022947f6390872502b2155a8fdc05f14ba054c7b151f98e461c9402f83d0a3ef098c0ab8086a3eb13942708c1890373e9440d90bea3e710cc2178c90a3e3156c2b38cb0a3df10bc2188c8aa3db2fbc6178f1d9f4a3c748db51eb9872159c6174d95886610bc6ca51e987aa30aa079c5470a96135a06fc05b02c6129c05480f301bd479e2d18e61833e39828f2c72307a1364e1ed83d51b253f960cf8fe49f7310a47dc51e39942433c64451e18866114a8efcbfb182a408464b51dd8862476e2758858a3b3048460a51d787a632641eb90cf190d475601090a5052a39d28e9cc57192e32747fcc4e10c9e3fe28e8c2012391389e2b1856d1c4d473e22581610111396e01380889a7b106c01e822f1a7a396a7d6c5031f5910261fc84090d05473622581590119472e0118033038d472615b8020a38f0fd42018682a38b1b4436e85d69f3b3cac7ce51c380a63fb28e0c72501ba0ba2089c113068946fe44e84529ebb10f47ae51bd81aa3d8a8ddc2bd004139860218e6090e31ed44384a7b85ea29ea3f6c2f10fd91f8e01d87e29fd70f8c7f54f7f80823dfa7b6c41d1ed93b360348ecc9d8701a47614eb582ea3ad2881c43d22053f0e2758fc2a1a3104c8684aeb85e22baa846c6ed2119428621890a09f6f01ac7db51b98866420a7c4c0431f1140a622190288d37110c34d517b85e645ea718c6f51c6143e637790f89f53010c7d4500988324022791c0411e4524a61508928a34310b48d0516585e645928adc34f22b51b261aa86c8a23b183c88e5055809a4152821c41920854276179909ca1370d5484d50a3889a428a7e8c4fb1fa140460269010a36f107c79d49118c1e2442729c4191ca60eaa882c049220943f621390fc99df0c1467745b78cae16da76cc7031db146d647c868ca367193c10f51b187ae057a8d7c4e10a7946b61148f56a357157486251a98e221742474c39f11d118b62c5862d1c6944b6025912ca34f171c2aa500984624022803c4f3200d469620784331f52468e7948452a343092c03c519f86d209b28cec5c30395466e43b88f8a333178c3105197922e218a8cac3d51cc9464e21e90588be712941f085f2a04b017c812519189c2145a492c907124a1dba8c7c05f20453d261d08f489fdf014c7f7518d84921a0a8c5c05f150546261cd84e1086e21628c3c5470f513e6e0268f9aa30b170488b51838b820ed27d0c4251f41404e21190129cc339841d55181894a13528bfc4e11ff145f61ec815ea2f74594503902ea127175c21285d28d47129c2a7469f8d3e1a8c20548718e8a21c484951798e961dba8bbc6fd056145d629880f0a2e71bbc30c917185fa1cb2847c0d101dd3ad606782f71d6a423a8b7c0d101d545b642f8846a2a71bcc8a9516b904e1f9a8b4c1d503e5459e37c82b090e321c43b651658de60aba8b1c22d1a31441e3799106a2c3025462b515f8e960c7a8aec36b0f55456e3da91598e8a1e5a8abc365064145561ba8ec7055d454e77a91068f2b))) (q (q (ReplayFast.packedGroup 6 0x111c1e788e9204a17746368c730c8e49348cf52559202420291ec7090bb148ee22c84aca42b0adc18a50818866485243fc10f1efe48ec6389081247a21fc639864700be106c01e83991e2631bc8c7838318da1774926ca5d1f56053c12785c5181d21fe812887f18dd42067bf810f247631c4633924d18de4954639923d083600f41cc90810c8e019403b8e470fea3c7c286925f826a31aa92ad23d083600f483f83a908ce428c5998b2f089a022c7ce873f01ea10bc20d803d00ee1fd43fb8881112e114c2ac84d709260f14029906f0d5a31b42b08c74a49b3dfc0878c7110ff106c01e8e9b10fe1ffc03b923d845a314291dcf7f021e467e04f8c26a3270c041744f7f8142043a796c73f09b5369611782251b49248e2728f7e8b8b01a42759192843b017c22383cf1f5607a48cf410f843a04c408745b7887a476a1c6c78d0b020e3490d42bb88960564047410f821e2f020e4c05d00b600a42bc81590b6e113479684f30942154c491879f05d2072437485c5057548de3239058a45b41e446090bea42b191c345520d9e6a19a2900cc8b204a32aa869cfa5117a41e2842c14114b941e6272904188de14527a1c5811e85043e10e8131021d40d639287210aa13fde129864f033e3d5a7aac38703353cae129864f20b139862d182231cc1043e08783db1e560f4c7aa9215178d3d561d282709e570f4c1d282711c1e2f1a351c06b2081043e0878bba8707111c7aa410f9792043c5db84972499043e10e810f17860e0c5d8812d04390e0e5828b09081e3e9443a8879110222640d08bc5089605642bc906f209e44248e6805300ba2efc2178453078a159c2498bcd0aa20e441b59110834310c4842410f843a04bc5e48b051612103c10e8399176201043518bc50862043c029805d00be2efc08e8bb300d213ac05281a101ea428c5e5864721a2395c1f988951106207c22983c50a6204220d0c10f00ba016c10e857f160a2c240d08f2b05d2066c85183830d7d068610e8bb100821a8c0878bc508622f242078399023a2ecc0d0887523b6125e3248bb8834300a400d80411792103c74d83ab178e164c10282b70399043e10e8bc9176201043518bc5086215fc2078399021e2f2c32381a1049e2ee40358227092e119c85c887d10ea21e448090d111321a347e3c52d08a5125e24b808907ea1004294811d0eca2ecc2758ff6892f093c0a0814f17662ee4275822720690686218840f0732021c0a0814f1f062eca087c04120f22f1c2188b0516062c1c584840f07321134851808b204a39d408e80891f3a2ee45df824f17660504175806b0c92089c27580a523b60fcc92a8f57207621d440f85a50b32003c0d0888321a6043c1e2846b092e3f1a83cce9b10fa23cc8298bb88d4715fc5828b09081e112c0ac8f2d09e61a8c2a98493094a2efc217906f239a006c014805300ba0dac1e282e901ea220c73c819b10ee0c04932488fa3463e921dfc1dd041508761df888f043a49d278fc6470872216272bc647087222221f5c46d08d2395a10ed20d247a21f44798c69193608741f58c9d087a10e464b8c87231e489a1f5c8f3193604dc62b8bfb20a6326409e8c9520f20faa10ed23d10fa21d464d841918d20e64916821d18ae32743238c9723b6305403581272401087664e841907323c7c64c918f043a315a78fc44b24be3c7c9398c86a45b48f443a887d11e6326c634922d08320e6462b90531932409491b522da47a21f44798875193631a461684190732315c035864920a6216464c922d24754836020920ca457325c60a922b23bd48f69068fa5247949d64478bc0a4cf0d8c3d5488f877e499c93a928525124a1a278c4f1111d4a1e6138c73250e04f463552878866103c1cc856908a6225c44a887724b63e949435289a50a49d49448c27252231b42188c510c9201ac2078399251a4882948c05f00de4a446358a5d02820584607881b026e2fd2948c42b0d354a2693a928925094a3e43c8899251d4a266138c67251210bc947c40f027a31ac2b48452a18f3e9423790c710f54a266288c67085e103c1cc8897251240ea946c895112e43248ed8c6b024e303a944c877027a31ac7d29288a5171284374528989ca4a1e5fa811f181d4a1693a8c70a50717f41e8526f8bba49ba940c0ab02d549fe1f083cca4fb06942c8469b873e1a6a93dc649044e19b27fcc06b1ff149e62508f84a4eb028c61a840f073204f46179275186e49ec7d29278a4f7191c219887d10ea21e4480889908a615642ad8c310896496c60484ff02c20234935d26b0aa5496e034925aa4eb30d46128649044e49d493cc13717dd49d661780411f4a3c4c43e8c3311e63de493a52778ab630c293ac6ad18713cbe4798f2ea4e71774938c05f24df12941e8526d8c8e19b2935c78d049e1a3234dc69b210d499e9338bbaa4d301a48ee526781462ed2470c8f711c22442932cfb5039920de41b9240a4c7058452e526180d213ac7d9853ca4bf178c78f525d867e073278fc59f0c8e10641d58e530c4221f413c8f1ea4b7139486852598282206a912d22508a540b6170902ca4af21f44798668a4ab19247288e5311d6001c73890389f0701a47c152538b4e394a928c5a72469493e169826ca49b010c2d382311ca5492e3968eeb03ed492615282a90399491e2f18de89f4f010c7d35245903a) (ReplayFast.packedGroup 6 0x3cdc8e8857f2229197e6918dbf0406144c14788cb007a1f1c324865f1ca50a3e01e841b051e2ade2c98fbe9197144c8938d231b7e080c01e8513246a164c14785a50d0a1ebc465878f047229ce10181a90c1209dc7a891f70f562abc53986310c7a2adc55d8dd383ae352e17e90fa9197348c6df8203007a144c91a865f8b260a3c6508b5316a215fc1c482391e6e474488a428fa0de05642bc91cd257e006c02e903504c60a3c92491108a2736fc1018d23007a106c0328399044208b495f85131bae197c3e384312556225c43b926b21911f1e3578dde8cbf348c11092bf045a376c6918221045a00f420d8065073210c49558897112a21dc1d585930cbe3d448ee8e411ade04746ee45139a4636fc1018221257e08b420d83990d0a453446988cb0ed638e42c980210f8e375415e855d09c2352423785128f8f1dac71c8593045a44943e391bb1a95232e6918221257e08b46ed87c7026a374a3e3c78f0c8e088401e841b0ac24aac44b889d10ee240446583ab1eba198c12787c706de0a7a6edc1351bb54afe83781590af2112c8e6801b0052017481a8263038e0a9492bc0f51f3a41d61c79074a29b191c223910914ba3eac1f0805f079e053c12785dd229a37542e28d6ca29b10cc8408901113a4aac62d4dbf9b7e1dac95f92572299375e3578dd6a29b36fc95f912722994afe6df8d23083601941cc8235045a4af432392bf188e45fc44a91b91b454afe11a906f02b215e48e6805d206a098c1c492c09b7f1abc6df92bd257d4b0e83f8e64a57b08d48a6c6af189936fe95e803d08360e6434286472586234c8a692350b4e311c6b592ab188a225408e85b7181535ae6df811d233235aa8a6d2bd0d0a4b0c46986470c1205cc13b803d083608d41168c470f1e368c9558561112e227443b890111960eac7ae85a50cc61f1c3e2834b05f2453439852c39a4600f483781590af2112c8e6805d206a098c94092350b4e4b041c78b211f394b060cd8b2101e94af6691902525024af495fcc610c924afa289c03d0836144c8134e39807a106c1d58e392545449e3b5803d224d4af696092bc9e6f0e2479b52c19a460a447d552bf807a394c2d38c4ca57b00f491a85a70c8e1ebc691841b221229747d58157049e1eac623878f1eba2abc47c82970c7a3c9c5538abb0f7e49b2955c56108a5096e1d5825b10e94a7e2cf8cb682a305449324f0f9d8a3c3a946c43f10b14a2621e92aaa50b1dac9364d239a464a1401e841b251232648028d249a474a2404a928d1a454a26357929f193a00f49449285253e327c323923b257704d464a529fa56e4a14944803d012a191c7238beb0ed64a7a95cd00520054ade04a8be8a56b02545ea52b387e64ac67348518a55f01942758f951f754aae3b58647083601941cc855d09c245fc83888eb074e4a8a7fdc6df0f15348e01e841b2556167c1d5887d11e64a1469180951a4b4a1c7374d23a5564a1401e841b0b3e0eac43e88f31a4a3fec69152aba55634949565285a5424a127bdcf7b1f4927ee5ab89faa55b025464c52ab9a4a2f92954c647254f1dac33352a58b4e167c6244d238cd6192469152a38c8e199a94dc56721953496692929b254308b48b0529b9a4a04d4096809522c72fec78e8c949a4b34948b18d25007a2f542d3929b1ca5495e2d392571cc934969428d25179e3c7494fc13517c1349610186af007a349494ece530b2646ea94dc64917ad4a6641c821aa37708e48dd489f913e01da944d2890d7232649439295252f00f420d90051cdd4a561168c56a5273f544745291845a3172692c6470c923492944c0952511458e11a9162a51b0f6c5f2507d8c8e478483e90d0a5131ae47fd9285845a2f5a7fdd28510fa23cc5f28ffb17ad4a1601e8e9b17c94a0611a822d187549ae32f83aaa4cb1294221854ea473017c1e64f538ed63d4a913c7190e361a2212dcc5b0b6e303212ccf2923c1074612d825903a146662db90bca3231774321487f8abe4642042c87f010a31a2805c59f021f106c01e83d72331021643f810f083601941cc808524e6442452e8fab1936325c0a7824f0466305427592270c8e10f42db888911d623e480552278466106c01e9227200b401447a500b9cde017c64c8383231e17748058c96815302a49405227993a4094913485b8bba0e0a042c87f021e106c01e806507324994119808524e6321c64e90bd039310e432388b51e3e137c0e48c9722fe16dc64a811d1829072622581590af249ac8e64085821e499443f841b00ca113494280852146022c5a38b4301ea3e746218c87073248e462b887d0c92399482183d31d5e119c39f84dd0afe15e464a8c9709c210dc42d4085a50a04b4942844d021e4994119887f2146022c5a38b4317f63e7407a82d5251a4a240428f43193e0724943c64918ad072616a8c8716862d1c119803d250e0f4c757873f0392325491dc76b1c8d072600d857f039248ea944d1cd25120232943c233083600f41cc8f1d1e26325464c928721794a3683780892513325c0a0814f0ce213ac60a528796862d1c00d811d0392305493a8c96a50b043c43f9272a4eb10dc8ed5273813a30b2932c87f193548ee26e923b09b549361d181a50069419e2d3859f1b813dfe2bb906689d31934274885890ff043c20d839910fe0f4c1ed83d51efe319c6388c6f00be)) (q (ReplayFast.packedGroup 6 0x58c0b28161182a01dc3fa87f91c92202443c83ab204e164c2d2859918ae08e432f91bb00420ba45fd8671055a074c052846b09de041c05a88f70632038c07287e494e70e3c14786250f8e310c101844b16862d1c130826314e6413c04482e9056e00a400d803d08362adc0e64a7384c22d0c5a3803d08363fc403b87f90cbe21e47da47c7807a106c9614625871e4a52302c23922590e3e04f86af021e177c01e8c37246a164c2d38c23071e080c11c8021066e0a7a1c7c10f051e00f42ef92350b26169c61182030c8e106c1cc82610c0a47b458e82390cbe3d441c78089089630c48cc81291811181610191ba8bbf027c116810f1849171635c8c38871f2c640ae8ff118124664618428f871e0a3a289c09f1871139e04a8bea871f043c0b6428f821e07265ef8157812230b2087cd2303923eac0878d031a4607247d5810f02ae1ae412dcc9f07aa324a0e4c1c91a46098c1328261021e055c20d828f04b50c5665b83d719250a3e1e9828f23ae3abc22391f914ba017c1e781530db6180417480f50dba0e3c10087ad193e160439e87df06820c5212dc10f1a464a040e4841b051e315c32492971931072635c8d23021e055c20d8c630c9209941278c9f07a60e641ea8c93197a111c8848a5d00be0f3c658814f0bba1714610410f821e1ac40e48d23021e055c12d8c630c92144a12dc08b044208d41168da7171a2e3c82d41c98d5e043e01e810f0392096c63086491e2632d212dc1c902ae1ae465e41c984b6348c2738fab007a043c274864702ae05cc13b83a50bbe0f941c981c904723cdc54f8a9504260d2c1bd8aab1ca621ac34385a5122e2abc3e68aad05f21cb212dc4e704b6080c79b44e98c8e3c4a273c157021e13a42ef83931a4607240d482610c8e05cc13b803d074a0a4414a8e530b26167c7a8906f09ce18141f28aab14de2a7c0eb8ebf06920d3c54d85bf155d139e69181c90c8e00f427345df8c8e144e01e929f1ca513a612d810f0d72080c32381571a4600f41488e530b263d4483791bb007a106c1cc8cb1180e3c748cc8ca9023a3082273d1f9088e08e4729859323aa474415291fa84b7191c087803d24a6055c35c8c4e821f08b46308d2302ae088411a825b1f56144c11684e7252231540878f3689cf348c12d8fab239a234c0ab8221046a144c323865d007a106c03283991892167c1d58c4710fa21d435d88f312021fa48bf84e910b20e4c951922709ce0a7c0f68621201618942ef8b830dda2492289c389053e1ae41018c4e84b7348c1278513045a00f420d825b2522167c1d5887d1202315462b85e3210114e61a78ebe84b7191c01e841b0732442452e814f18ba167c12d451382ae08b435c8c6287071d941a241c9807a4a9491a4157870607240ab87af1a4619747578fab04ca1aea1c1c15703920e0c3e38d2304ca3eac8e68e2f0282144c01e85390b3e4a1c729453981162e9c5d2823920b5144e1d283e5007a106c83383ab10fa21d447988910cba0e942ea90671552394c334829b07de0fc43248ac90f6a1f0429f8dd4870707246918221046a08b43e3808b1716368c5c4905a8393055c691841b03920a3e1ea83db07a60e941cc90df191a480c465844714ba3eac02f83cf0c9232ac0a7824f04ca177460d85c5196907261478383039214e40ab8d23007a106c5ad8cb511963c4c74d8caf07de144a1c1c28f02ae348c1d287c704ca3eac8e683e523de0e0a3e3c1570cba1ebc35d453982ae348c01e841b0732191c789912716aa328c4658cab023a466460d428f845a08d41108d23051e08b40ab8d23086614e459388ca8393348c0ab803d0472072229cc03d0836317462d8e9b0a273ca495541c9811607243248f1316aa2d5c82d41c981162cac0e44383807a106c32e83a50baa4a941d58aa910fa21e414d88f311322b2433487c108a50a3e630808b165630ec0e4cb2720b5043e2cf81ed021d055e0e481570d5e32720abc1c9051e0f4c3048d2307aa144c1c184310f8e111c81291f914ba3eac91c853916b6055c13091c1040603d41c7873f24291f1e1ea86af192114e669192bd083601941cc902514ba3eac6308c4d029e093c324819f183e13ac7ab45138af2144a1c1d201195d072614781c9070614e494492ba8a730a3c0e483831a4629cc64b43838c8e348c01e841b07aa0e0c3e385388cbf08e48e845399a460f541c1864707a614e21c1c221045a2c9c5958c55088e017c1c1862723a247ea0e4c647051e348c01e841b00ca0e64940865f14e6325c9448d6b0b4e19ac47588b50b6e3d741278fab039235cc08e8e0c94e72d0c465d1cd04c615e40ac903520de017422592568cbf191c691803d0836197c3e3d289217a0f541cc88b50b6e3d741278fab19120474609465f87aa191c1e98d230a7300f409a923b23c5144e1ea906f231e112c8e6904f00ba481c59e826305d203d483a428f8a26232c29c876b1e3a0a3c2ae8e6b0cbe1abc6bc81171abd197e270841b073210c40d0889720761abc630428f8a26348c6df8203051e232c3578cae8a73232c2898dbf0f5e197c3e382391a46080c6eb8649051e00f420d83991ca6164c2d28f511c8229cc70e811d025e01dc6bc8d5f0fea13ac8ed853912711f1e11c803d083610c42b08453112e21dc1d585930406348c7a880211c820a945ae8ca70712) (ReplayFast.packedGroup 6 0x30cc2d18f890bc646947d3800d0ab221f443a887b0fd22204405861f1f821c9c24984db09a603847c34ddd87aa36fe0b186b5186904fe09f8da79886308c04f8bb691db10448dc45a5882646e44768f4c87d3051c81084eb1b7d04fe72c813f0b4a0fa46d38bef176a00fc20a86b518660f6435b91eb23c2225c3fb8b8d00ed369e2d2809f178615a420886b5178e178c1ec8ccda3c2225c44e8895120222047e08493177210e41cd864f1f6e3fe434484df09ca2f143c68bb3089605842ab43e99cb204fc2d28425087237745da84811f2a2f1c2f183d90f1204a48038bb3178a051c2758e0d0d6e22545e68ccd07d2369a6eece59027e169421284390736105404f84811f2a30cc1ec87890252401c6048c3109d6377444b8fb71849377695585b58d6e30e22d2c5a50b6a2ed45e48bc31d0e15a420984391bba114c44b889d1e4e400c2d08f85178d3776209864707360f645e38f85117e3f1c5e2844b0d722f347a68f5311d6137c2728e711bba2eca7e3d0a100d62ee27c2c8f31e9a3ca635c8bcc8b6b2cac01d8647046a027c5f78c2f247635ac61c86b9186516962d28bb517622f24743839b0872108c323841309023e142da8f289f0b401c0948bc5243a2eca794c4130eca1e049368bcd11e615b48df45b58902104c5828b0908460f4c1ec90e907662f1c2c985b5003e400c4758e491e523da68038fd10ef13ca65e2902102522eca6eec1611ed22ee22d2cb2b082a00ec11a80770ffa23cc80185930b42445c2d24b2b813e30d209fce5917823ca47c28b2b1e52326c35a8c991782325420f8c2d17f6019421c839b0d0a46dc3fa87fb110239a46dd813f07a6057c0298c5723a6193c6ee844b10b2093c04784e502c230526ddc41f16862d1c03784671f223e2c64b844b1f62137c35b85150ad6327a09fcbc117f632548db87fd107a1fd420f8f2919361094032839b0d0a0ecc00f813f18ae474c27f81611b760c5c08a4f95884a0f8c2e083b09f0b326c2128bfb185a12043c486b50252326460a85e3200e325c62b90211042240435b9103193d3ca65e08bfb00ca0e6c21082351e761fd478f8f851e5235ac1f18c989f0b137c5fd8bc1084208d479d87fd107a1fd43238065192a45fc7bac4e5192e3054225816118ae3da60cf9241216e093c18b91ff011d3ca65fd82350c8e12048748ebf8b26291a72ccc7918520a3e04f8bbc820b041463c828f08720e6c6168c9b18ae10b4121806b0c9e01e400d804517f604f464a84171ede325c22591cf011230540a08ebe9557315c03284390736193c11480770fea2164554c4e523b10a3e63c810507761a1464d8bc10482315c114828f0d6a0f9464c85a30bc62aa48988aaa851f0eec35a8eae820b310c63c8f29026e169c02184190c8e0e6c5e08065046a041464a907f00ee410c3fe87f511e6396478f410598ae0a3c11a8065008610641cd8123182a01dc3fa8e711e3e3f948e18104851f08d402184190c8e0e6c2258c9700ee1fd42db828e820b36ec08287e29e9b10749424f2998f2310c7948bfb0b4e191c62b822b027a3db464a4f2997f6169c3238bc1046a291a75fc4e51cd73e5485f48fb883a01ac7ba488585fa07ca43fcff9116e21fa1e3c64708721a2c47c88fb107222141e390369c7308ac32485a12232114a713c14f0112100408a4e0d9c9222047068fe89c4301ac327819f2359387601d91989c33104c9104da78ac61e3c6d348cd904623326eec64f0ffa1fd441e88811bb93836006815e9bbf10cc3fe87f50fee240442c88971f8e1a22481c64f12063f926eec21b001e057a6decdbd19a608b46d04dbd846a36f26e0c99b036626aa6b5c5a11ad536f61158cde9b77067c8d94933845606da0f1c06f04c6078a277c4ef1b820f5c6dd44ef87aa0f6c6de44ed8f1a153218cc0a500d610cc43e887510f621e44808e4921a2202c44c8f5b2102041c27784ed016a02dc22985e506321bfc2b689329bb7376c71083d71c25376e1ea83db1c31375e225904e9bab010c9284dbf903a231429f4da79ed21a226bcc04320563f921d6c879075933ee67d83d507b633f2686cf4d1ef9342e21984311a1533362298ccd244215b46864ccd999a4aac6654d73836618644944d6b846a1e1e3238a468ef31de43c34d5f8ad2389a692c33f0195348e3278c5e9a3311e4232420189e649920fec20103fa0ba25f5cfa510f639a4405846f1036029483c8141225e02da0f3c1e303ce0ba25d3cba7255a2faa610d1f1194215846544157812a055a10fc10d0026087a5f5cbe5174f1ad455b4ba5903203aa5c7c57923012ade0b18ac9156d2e36611822918492e2e2e191ba970715b46544b5d8f1210a43414b2b8452315a564c09519352ade0b18be6955b1104275814b21892a7e15282a9038d2a6e0488d18952b02546c04a73a37a02223f2c05302bd1f1e2b590c68ce302445eb462584020e1414f45df854a464a0b1c03d0836058c2ef8c990b3e0eac43e88f3252a34922efc1630bbe043c01e85a51e26027c3248c248b4b027c619438f8aee3e120b1c38f021e30b43128163007a106c2d2916300ee1fd4724812923bd16961c786250f8e310c9438203007a4a72235c6b9193d0a3e0918c1482c70a3c2258a73011a0e3c147810f185a18943e38c4304062d045a28b43168e197401e841b0282)))) (q (q (q (ReplayFast.packedGroup 6 0x39f4072802f020e05ee1ea83d918fd041e0838c8104b23292083c43907360494083856908a6225c44a88771f4a1fe2083c64708720e6c63d8ca318b22d245a68c17008213a423880a5243a3a6c8f08875030205ec7248319042a041a017c00b121a10ac206900d1cfa03941cd802f07aa31ec640812503c730443fc86b909ca22dc7a98c84805f002c0728e7d121a10ac806802f1902329489286b9197500be00580e504762434206842b008e080c1fb83f5201a10e41cd81250d72078c2298897112a21dc3fc8fa5005e31646eb806b0f8d1fe663d925b182100be0208fb5005d078e2b68569195100be7a8802f0cbe39d404481e302822d3c40d8b148f8f191c21c839b1abe114c44b8e5723ea328490e8c168f2f15a444740e581ca002c0828673847e39ea09fc13d001504160828c4281cb002c73e890d201a103421580e503a204fc5fd41d187763ac209fcc7919360e6c62b8c9500d63e9443a8f1f024a139460a40e597f603942c9800b121a10ac206900d1cfa0e6c09f8e051b92380403586b91c124aa44758f1f09ca04946b8413f921a10ac2068e7d193632543cb8f2281cb002c11d804704062a7c486842b081a39f41cd8f510d7204fc6b08b711a7e35646a48d5d0ed621fc0728d5a827f30b41dd800b0406011c037823b005e3d449268685121a0fd473a8e370d72072c0d18089153e103421c839b027e0f4c321871f0e7e3fc40ae8c570c9e48aa09fc00b121a10ac206900d1cfa326c63c8c95193e1dac3e340e58cbe3832005c00b01ca2f02056c0ad1a310396005813f08720e6c1dd868500de03945a38b43185a32642f181d118f20f9420d8eaf02c6326c62b864f0ff210a458185cb0b7644c470f8a17025248ac225867308152c0e35b8c990d0a377464f47f988362fec0328439073632547b78fa5192e21d444088592362139402991cf182907465fd87f9192a41940e880e319351fe664c85e300720eb464d87f907a6038c20f804f00ca0ed42aa83f507f2146c323843907361ff43fa89011e3e45fc34484e5192e1e3460a81610aa612bc2ab47f98072107c03284ed0a37454462b44ed8c8e0e6c3fa84ed22fe112c64b44ed8c8e178c21c839b0ffa1fd448088811e3e45fc345815f09ca325c1278053182a058404743ad883e32642f1806508720e6c3428a911f42315c3278dbb098212c445f88b7120221648e9868909be112c27641d1809e3d82072c00b027e146c6168bfb0d6a326c009c01301c7164c05dcf5f18ad029e1d687f880272fec10186b9193e08e40b18b41168a00f401082ad18ae45443fc88090ffa20f44798647007a08b47468f5f0ed21d9c1d38599017602e407180e50026029c0e8821a8f2f21f447992a908d5188635a8c9a8a3704fc0058c790d6a326c6d38bfb18ae00e48a887fd11e608b464a8f4d08d50d6602784230769002e21c800b081e0f5428d8e67176a2ec45818b07178e01042f18e551792191c2cf8e9b0c4221f443a887911e624043f4888111324a8c344868b0c3e46c470c87b106b21d143cb81d505fa015c7864e5587aa2f1c5838b03081e2ee42388e7123c111c632785e300820f5420784390736225c44e889510ee3edc480888121720eac22b868923623f0423885950e9a14d472a4259881e15a412c8fa49ccf146c00583d5081e04fc21c8bb51762010473386b517923b4c2c983ab10f222647c24ed38c8e080c2078439073608e47a88ed29f0b114c2b68f289da72c14584865f02522ecc90e8e0d1789399e5d88bc3224a3ca2706c44b20a11e1e27f816120c1146e00583a5027e0eec28d83e5013e00f41ea816307761a1461a8c330bc6309432787871c1a2bc661985e307aa103c21c83bb0d0a164c89883ab10fa21e435b86751202226461c8af10d121ecc8f04e0d98661adc61c8ddd847a1e245ae91c70ca647542ff8ed715de2bc454087bf053a2b2a3c3cbef02c630d461785b5a24a16d228dc00b07aa027c6df400b827e1e1c706851b177a2f1c1ec8ddd1792104c1ec8bb100164784910856d0ad22f145e68bc3084612043c090069cb302b47e8400b8c8e178c21c839b112e227444a881d12022204344815f1f821e3400584931cae137c29a8bc5089615342ab8573028205845e190bf176537765828b09047a17347d0842508ce12047c88bc30d0615a42088ddc8a3738343c3813f08720e6c1018bbd009e171c35a8bb9179201ac32784131cb20f4c1da83b70846119c35c8bc3179a15a43b5887f20e2146c5e284e5117e2ecc4798f4d04423d448e74e59977a1ad45e484130b8e013c1f18da7076e1ae45e18467179a15a48dc876b1da538365da8787813e04fc6148bef1c1a30d472c8c331cce30bc211848121ae164c79387869ccf0f6432384390736399c793c22d1849399e01c841500ca46dc72387f50fee216444b8e669cb3191c5f78c25045a00e46d38c2f24761712706cb19163a105411e8fa1152210942e6846707a612047c886b7185e47ac3418ddda3c21d947694da78b8e445a09fcda7027e0e94082813f1bba383472c8f2707aa103c0218bc917622f1c2d38dd51cca3e242f191a50c4206b443d800d0302202c05a4f2787aa010c5e391a51ce315b435b8bcc9cb3377409f83d50d6a2f247438dd49c1b2ed46eec09f027e0f542078043074a0eec5f78ddd07ca) (ReplayFast.packedGroup 6 0xf3c342848121d2189c7cf8e7305be385c094816a81c72fec15a801300162f04643805f1506002c643842102f61fec7348c991ad6310c64b8359192a3e2c23383dd01c615521acc04f20250c6e2c68600856b004c0058bc1190e0f7c223805f079e177415a8c9506362a0c64b431b863611aa15ac00b190e0f7c15a8c43046a2fec3238ebf222d0c6e270843d083a191c3c78f530d1222d445b42b58b8e0d6205dc36d1c2d004e005801301760a3c15a8bb118020f6c0b142b583a201042198647088e017c04f8bc707b63a6c43e8879120222647d58e19049e2f14937868a8177004c00580bb03a3027c5df40bb8866191c02f809f01763eac12781d1113a240442d868a83a338648c78bc48177017c22384330c8e0f4c91c83cf092617748c78bc50ac629747d58141049e1a2c47e88c70a821e3c794401380262fec5e08c791932167c05d40138026191c5fd8bc118f2310c11a85a7148d004e5e0801318f105ee01c851a8027004c5fd415fa0ee0aba005c00b026e02d40058c2d176a05ec619815f184600ec0e88c35027630bc5c683d9082a1adc61c889f2371074601d8415046a168495c415f82be02d400581d1016a0eec005815f027630bc342804d02f608e410982bd035230b46198bb51e4e19741ec85e301621a1413b8a990b4a1aec244838b15662a8437f82ed056a3b1c1bf43198d6e47aa0e8c1e31869057e05a8c2d02f630cc1ec85e3176a105400583bb18520f9401e815f186a074461191a51f52168c2ac887d10ea1fa4440861f1f821adc393849323d6121426941d1816a0eec6168bb51852057c61a800b02f60f94120803d18660f642f18b19163a1a1402582bd0426309432786b715e230e432f90a51bba38348f5858315c105ee05a8bb5185a002c1dd817b185200bc61783bb02f630a40728c230d6a30d411a84150736090c2c9900311d6496c0908c0882f747a46df415fa3d2058a086c42520a902d600581370169041692d8894816b002c08280b507a604341ec815f013e2f1a0afc39b013e12345e18fdf04862f242e38bb71d0e191c1218593082219ac3e388ea821b0f4c246804d178232540868c990bc63f7c2448c9b07660edc1fa8593252a191c20f806508720e6c33588eb116a3c7c8c4868b09ca325c127923f18290436026810d193610948c1410d821a08d40728c42821b123464a841f00ca0e6c12185c7188600ec03b87f515523c7a05ac105001602d4086809f178e178c09d8bc30ad21044666410d813e10e40178bc3082215a4229889708221e5c5dc40b5820a002c5e080b5193204ec64a810d19360eb46218bc10076325420f8aab0015043694a841f00ca13b432385e3087201dc000815f207e221c27084e51202325c60a868b0896058483640b59782041400580b5192a043462186210076107c032839b0c8e08d403b87fd0fea20f478f918909be3dd2086c5c7048502d605a8105820a04340bd81d0821b041418c810d013e2ef45e38bc3081e178c2b48ccc821b041418c800b08720e6c5e08b451682325463c8c9900ca107c01e8c570c9e048460a84e51f6e2164449888310ea208c8d88fc107520eac00680570b2a3fa4086831b07d504161dd85c504e2027c1dd85c504e20c64005810518f200f43fc8c57045a15b23fcc00b192a107c03280770ffe325421c839b18ae193c55488928f2f0e6c7db84e50f2d171618c85c500160a3c21c839b013e103c5e185690d6a2f2422988950f8f496c3cbc121176517160058bc1020a31e40b1856d84062e2c64d447187aa058a18cc13b0015084e10991310bb6072a121c04d09120f8c1db41e38b9a10947cd40e58406171c8dd40b5801600be1f1848c801710e41cd800b01ca02d40178c25186a2fbc035864f048639ec614840f07aa04f40928c2f1ef6302209fc6b5186500be05a802f01ca002c6118c25045608fc73d8c2907aa375205ac02f01ca002c09f81e3063202d42b683d908e115b663f8fa3196511c6339847089d310448648897034111c621c839b18a63204035864f085a090c03c801b027a31ec2b4841123c2225c864888918fa13948e78c10816b0f5402180b5180630048d2856d0d6e301a05ac04307aa103c23885e31f12168c7d491a50302003402b887d10ea21ec2b685630fd22204405861f1f8202d405b910711522412238c40f047e32cc2168079003604f465185692066434c65591cf18350c6621c8c4916462c7c5f88c3b18960c641ec8471081e114c2b686b7189d078e00580e5005e04fc0f185c507b219cc63f41e3827a13a209fc00b03c604fc11f8e7b0d6a320218ccc3f1f46312a09fc1e3063203941ea840f08721e5c09f81e30d6a32920f1c00b005e04fc07284e9047e39ec0928c7b08260e6c0f145c580160394017813f09d2104c21c839b047e049473d8c7b0ff215a483444e987aa17145f884e917e517161ea841308721e5c6228c5909d308ac6ea43198d6a300a083c6b9190900be072800b1cfa2434806840d085600bc0838bef06320f546144319986a0e6c6178c33184a30a458d8b170b3e01ac2388fa510fa21d4479907c820f00bc5f7800b005e2434215900d01ca30bc61483d5224a1712017c00b121a10ac206900d1cfa0394017843907362fdc6018bfd07aa15a4229889524b604945f6402f80162434215840d201a)) (q (ReplayFast.packedGroup 6 0x105401c83d508de42ea700c417153d377607a8f2c802f20e481d8253002e40e20edc1db006921a613d8e4310d20dda6eac399082e3fe26dfc03d1f7d36ee0ee827282cf01bc2268e6280c301840b34da78de640bc6d2d01d1229364e6408c7f0b4230fa6b8c6e30dba14126b5c2ff22dd358636886dd0bb1357e06a854702d535760f2858f034d356e0d98c4892670b7c1688208905324cc4148e5082a315e427f8150919b42fc46691ae959701245658427089234fa6acc483200d35261fc8d3f873a41147f54acb87f62b2a68cc1d504f23a4266ec1d5050207e243fc1dd10fd335e31790ae86ff0a9418182e886f70d4c6d842c386fe0b0c1bd4cd18f9a2382201c40108061d8a666c6f31e1640ba627ccdd19a12fae1ce85b91f712ea620b922c8ff31ee43fc40a78836029a05ac17301692e361cd92749717105c83c4b7b8826400a5b8c41721a52d660509272969f02848cf41a188220682246d1f909192d361cd8fb69247105c49149098446242206bc5bb01ad171618685c488d739f4235456d8dfe15b228dc3550a3502b627a80ac9697112c8fe4b45882e3c8a5a0c0ab16f52c8e1548ba8963f01ac7b84b19887a3daa0d5c03f035508660358218962b01ac7ab468f887a1a3a588c43d22512c1e21c903e8eb31d642054b03918a45022abc4bb0aad2bc627f816108c12bbe04590a31f392b863fa889122812b4e1cd8f1e89db012427640d7834a17dc06b4acb8cb23faa559c1ef082e39822dec5bd1f1d2ac603f90be95571a548864aa98cea3ff254fc04117d52a5e1198da494cf39b48db4a47800a4332493d25d0395238634c836b0f4d232617785b6913f1c2477185d8911f0d7c1b4819a910f0da4139487f86d2470242dc7b315a11fe63d887b715a51f1e67880551981029e01e80a68f2f1e5c66b40a7814e01da3cbc59f0b4633620b8c1711cf10efe14a83be8d3b105c90b41e98d3a07a418d46e7814a4002340c58b1f1d188620f90ca8c3f088c7fb45f5819e447c88045c58fb618d43a045c18f7e45ea2dbc2af20ee07da2b6c2f101660aca22ec71b0b0a2382025c04b057a073a06bc6530b2102f606b8111017a11722a0c39d0846421a29ece7506d2022228dc74f0639123622391fa88c3112491440d988c20364057421f904620fc10f42b5809e080c15a42a98a820254586854101420aa459743ad87fe39d2154c54101562d6459382a9164208a41d6856c85532d6429e8b3701560a9428d90df0b6e0f9402f82a914ba1234025814116262c4440d8135169516de35586db16b60b3c16e82d905b627ec37086d70b4a2cf42f186b716be1d043d3838915de2bcc3dc8aca8b4b017c22383ce8b1b04c4055453d8a7a02ac2b6c12d162114f62a080a116b22cbc59383ad04520eac59043ad815604d40558b4b236e1fec73483ad02362c4a1d6c41501560a9c15280ff071209041a283ad0eca14f22a0c0ab02622c1229ecb4b16264a6c5af451b847a080c2e18020855707bc73042a980de0aa4155839f22910eb615382a504820eb2276c4250b820f7c1da448d854e0aac71344858c061a921d5c04f048e0eaa1f5c6810bb102ae6c980ab161a026458c40ab965e12141f586e505b60b6416e8b1916b2406c00d8e4101562974092902902d5121658c809f16090fae32e8b2f07d62c84235c6e50dae0aa4152823b008e40341ac85d1039d0fae5978b270cba1b9436b81a904560fac59b85d90b4e04f411f8137054a2a5c36b82cf0dce0b7407e8b110922299c0598ab087d719cc59743598476011c1ac43ad8efe0d121d5c2a9054a17340e743a987c63f221acc203153d0ad615482a5201d04162338f9481f310a47e240ab96b602d459e40a989fe396a017c6f922f1000e001802f0027002c0e84003805e004c02f80ab000602a45418bc708262ef41cc83db01f22f0c0908569176604148f040f9960a017c22391f90d0a12942b9848507a243fc70680f9124e135a054c09f005d000e055802f00261a1404f80a90826191c5de8bc5178e0e641ed8e19112e225443b85b71d362ecc001812321922f0a0bdcc7d07b632aa055c05f088e00bc20984330026191c0bd83df091a0f3c2ee809f0156498c5e18bb309ca01a452e8fab0282093c840905911f2005492240ab802600bc0bd809f00be111c1ef83cf0bea17c491c8493091a0e7c037804d082610cc3238bc517860d640558bb282f7017c8118013005e027c5de8bc5073205ec5e183e1088e104c21986472472124c52e8141177201ac82b417b978a158c20984330c8e2ef41cc8bc5088e0f8491c849324c2048c5d9402f8016321c009805f178205ec21086470d0a325c21e83a9005e02a6026805f088e0e7c037848907ba0edc05483ce805f013402f8447073e01bc1ef802f24720f3c64a84930be217d41ac8c15015702ac15a80348753325c21084470c8e31e40b183d32472124c1d4813b19290ea61cc843d00ca421482b417b82f62a0c63c417b80be408c0bd438b883a23ac45b866b0a2a164c23383b686b3157c0a392610a7a005492288c4856b03940d3417ba3ae058a054d1331f3e39cc01a82df0152385a071c2392461004e00580e303a2004c02f8a8301c6004c02f844707ba0f3c2ee8433013e2f142b1817b178613847d59141049e4954464417b888e0f7491c84a900be) (ReplayFast.packedGroup 6 0x1efc56a4aa585aa0b440b74aa395722a943d88aa295731ee43da8ab8954f2af455387bf15752eae11f807897430c0418481cc97131924115866a970b2d7c1258ec696ff0fdc011807896e72d7c1238ec696cf091c0254b6585e633325b1c83503ed2d7e3bb87851e912d56270876b1f9522d645a8f5a8a13088c2844b5185be0b4410846338c6638d25a0c1d90d0e242a59ec6ef21e52cde0ea827f03e51d1e270843d20e1161e37a87470b0e1b3a593c3db1e252a762708a9c964710442ad84e120d52c861488e74962710743b5920d1c1111f670a870908f91f3e3e787a6961b2a545dd45558b8e0f8c2aa440389fa1e6c201855295d7119c2d44217842e3a7a574c3091e192ad61128c24907714f413645bd908616f4882483987ba2a423a6c53d02d517f603185fd079d16a62088f4f08a514b62f1850984a6240a278c5e304a60f1a22bc3d5081e10cc021839900d6094c484864f1206187c6bc883b107a20e42f285a910f2227447c90b908a61a3422b85090a5a1d342784aa1807a139485d4a9d80ce4a32544c2a1069a393c37249fb8e960c7c85f9178926b0be4378817515d623de7678f1a91df0c343a048c38de2115447b47ad86d2490a372c6f9055d1b8622a80b308ed1b6e2b68ecf058d1b3627e854c88eb1b14366847486b714dc1ad80f122b222c449a465b8e0e0c1c16045d38dde1cc22c6c0cf02ee0b1a076c0d101d915d637e81b321ea07da293c6f70562213c3f888a5125611d4366876e8a3b01ac3278439112511ae323844111250e4e101802086b3106c11491e685bb177484042d98aee452a167c14121810ad60c88088854f3d5c15a82cf054e2c8c16e858d05b10b761678b23054e0b745b1822d16fd0b761538b23045608d45b242d9970a08ac5c442cf856a2c8c153846b160a08b459342b58cba3d1a153cf47054e0b6459e42a79eae2a2458682cf056a2d0c2c6841301561ae4323865d07360e2408d82a70522473416e42a78dc21b5c15382a51da20d1216ecb0516422d4470e8b1285b7112c2ba81591e7d0b667ab8b0d059e1ae432e806f16be1b9437086d7054e0a941cf84471f560a5c148865b068a1e2c293851c856b3d5c1678359056a2a2458682db166e043c58242cf96862d7c5868f57059e0a447d582990db62a245aa82d9072608e416e439387b22cf216ec65d0dae1b942e98f6b167a178c57442d98cba3d5c58682cf05360a447d58b5f0d7602ac37082d9239a1eb411f829915120f4c2c0813505ba1f7c3938f6b16f623ac47788c3167a3d645b38b7317550b761a182cf9eae0b3c5a1858d21be2e8216dc00316810b3e16d82d9059e0b744fd8b5f161a2d0c7ba83929533164c5bd43938cba2d7c35d8f5701560e4c0b987af0db62a2413b82a7054a2cf42f18a9d15322a841a482ed06fa21ac1a289170faa441c55a4f758db6356e1ee85a4975b183c6ad4b0d961a2d0a5d0cb3702c62c12586c0ab02622c325adc05522f92a265af8b5a94f329e454487b50f7e1f0457e4b738c8e108403282a717422b4c8c484e5175a02a45b94f718abe46ba7b7c67d0f6228227b5c59305b60b6416782dd13f616842cf8b21166e013c9244f618c2229425afcb5f0d623d5a7a3c2a916852d7e5a18f610dca1b8416d82d9059e0b7405582a908261974361858d161a41742268e411c5e09943d4805f029e180c352864516be2c144fd8b51167a47bc58980650ac20e6c1ec8f46961b2c3404a8b049ec31abc7abcb2f0b1a2d0a7a3c4eb20d52cbe5978b4301422c126f0c54b06da03743d486df095937661ab80cf1d8137468cb87309b9b37346e1822d19d13736113823319bd339e6ec8dd119ce37342388de08ce308543384f318ec63d22796c29d0c720e5416f820a9e4f1a943604f239f32176278fc6c10b861afa786c35f052e0e52785c2fd0c3a1cc218ec21506a20c72775c5d721260eca733c3630f512c060b68b009a2b112c7584d09810a34ba66ac0a11799313e7338d0321b92a2e6848cf50b4e3352118cc4f04622a2a67dc7dd0d852d3e1e08de2919f24543984571a162233c2b84a95969e2d646344a8b844e333a338c6711a2a2a545454cf799f633da54bca97189d3b8e0a58ba89da710fc9574ec787ee101c3414ebf884a0ee2758c05d0111331604e809719890ff61fe83f703b53abe299835b22b13a6e1ff91449b132ed45ac8b4f1b113a4e2128f309b173bac69dc2fd03aa07da696c2790391345e6968d17012e026c6cc4d179a76028c68b4d2d9b1634b404c8df69d2306943744e8797c2026c64a4e7987ea0fe42a94e7384d63f8c13643e18b1e176c1f086069ce30d840b54ce180c6111494146718ce22a2a664c42b1219068e0d181ca839307546a5416d82da072265fc00b18552c065d78bc101322ed2545ca8b19c103c629b80f0951f0e74546c6750ba12a2e6648099197d2a065408a8b0c1a186c30b8a8e95172a2c308861515192a2e545861d160139b65f28095178d399e6818c7e8e572214775872a9cc7017413080869cc33984699ce93014234ca730cce91bca025469341df883a108467a41db83be076a434c34b10d1396e20992249cab124c4664e0589c2156c70249198822139448c855b1ffd39460cf916b036d389e44c81a09c3310748184e178d3209b2706c659081538263b58f469c0b))) (q (q (ReplayFast.packedGroup 6 0x32123d6d0a703411dc60508c9e8edb0e746424735889601bc27e8e0c8daf36c48b68cd88d970b5479043b1884612041ee83b089f301c427c80f88d8b3b64859462b88624aaa2e2cca717c239046354597882e431a200cbc3012a2f8200fc01b003e128c23284010799163627d912a8b0f37ac12b8d3689a71c7c26945758bae08f42e84531887239720f8c30f0f59057e17d86f9035a057c0f8452781663362288c309053a24ba24dc9cb0f7e272223bc2ff1df60cb2159c62b2261039e17886fd0366186c1598575109e0b2c3f780e688eb0a04613445986c20d7c046432d8de21cc2195c0cf069a3b02164c45501da228c23b418d86760632149c83103f1063606481db0319083e1af829307290636186820f0fb62abc06488ef0c1206345358a8705f61714786862f15da2b0457981af1a320cf42c2882d15ee235c37a86630b590ac637c81ad055e41dc73b420f81921f6c4778f010c5e17145438af315da063453582fb032e0cdc5738ac31de206cc40a8831216906360c9818d066e2b0a0c6c20f150e0bbc0c684cf15ce132425f8add15be1bfc158884f114a43dc287833d15ed0636264818d05de2a1c107c0c903b71f6c780418d819206342e28aec831b2b74064818d0fb623ba0c6c18d0c7e2a1a0c6c0b103661bfc18684bf01fa133c56f80d515ce29b48ba82af0fe222ca0bec0d1058d03263828add0e021cd4064817d05922b3a0bec7071586032453582f10e0a2b7405987350e6e0a843818aed0e022bdc1079097108e213c3f88e8b114a0cac25c8ae70a1e1f0429340c98e6a1cdc3838ac30e0a2b7426784bf15ce2b7c0c68a6d22ea22cc77081db159e0bb41a680c902fa0de20edc70515ba0634536870115ee1cd439b84cf15ce12fc56f9175115621840ed8ac106760cb20c6c7350e721c0c576870715861c1456e870115ee116423a8acf06c206341ca849b05de3a4224dce311daa2aba23ac70515ba116425f8adf08aa1c743808af70e6a1cdc2678ae70a1e1c1c56182a10e062bb437582ed01921b947198aaf065e061c562874b030a24942cb8d9c88b3035425f8adf0e022bdc2678ae70a1e1ce4375884f114a43dc058818701f90cb61938f13155d0b2639b81db15821c1c56182a10e062bb457b86f714d602cc17882b1108e213c3f88e8b0fde229449582c9065612e4573850f08ea1dc4331833b155d0cae53586f708ce28745108adf09aa1c7422a80d1120a127487b85590b0e10dc270853f0a223eca164ce8b0e0e2b0c178873705421b4c57e858d15e62b9c25c8adf0e3a24846ec83bb03a6180a107ced71586083c1a6817505922b7438284c309663c945738adf150e14c41958af70f823ad2195c2f106862abc0d6828506ea21ac42588ad09360aba164ced715860bc437f88f7058d083e06780d314d612fc56f41db9dae2b0c38f835f061a23bc36b86d30e0a1c0c56e81db150e0a4c0ee839505d2082c07a8173019a06a436d8a6a83b72bb456181ed0366076c624833b0041076e30790af15e5032618984cf1e0a2b9c3e08af6805f00bc1a18af6805f00bc19f8ac315ea2b3c064832f158903263df902f123e3b8448a88e71226217c2e082f9199a1bcc11083490e9636c446c83791b4e19240bc82831a1a27ea017caf5067e2b0c05f8acf06862bdc3df802f1d9e2bb48a980c8805f2b3c1a18af70f7e281c1978ac506862bdc567802f15ba0d24262908b02fe29aa017c6f3159e0be415782b1007e1efc3a5834905421c5c78d8a6b0976441c56f8913122a247c42f88e711863b846d8802f0eda165c1bb85111051032617c861315e62aac560827f1da1031616481f6817f02fc5578f75067e2b0a05fcaf51eea2b0c05f891f1dc22454473891310be2b3c57387c305f20d0457b86ed06562b141a4874b1b620ddc113876c817f2b3c57387c305f2288c50f90e515ba031453581830e5e1ccc377860915da0cb45438f730606070405f80c903b6083a196c2f90e5e1bbc57686ed15ee1ccc30486cb0d8a1c4c15287170c262bcc3918aab0b162b04554834b04fe29ec0e2837d01a22abc4338adf10be11647218f4f0dd1031656782f915ce1f0c0628a871eb22abc8b98aed05f21cbc39986c50dda184c57b8af3065a2aac56288691581031656782f90f86439456e80c51ee62bb4377872e9eeb2bd45738acf0f86441c5678ae7123e3b8457a87c31eea06141614f7595ea0be448f8ee10f8606141bc8349158a0cbc1448aae9ed73b8479f4f59a1ca45cc56e8aed038a33ba72dc4331cb53d5e06886da9e9f1d5c5624f478dfa0aba79fc28306960df2789ce9d15893bc60c4875514d93b461a583769d9f2bd430c8ac3036624a2748c29d150d39de13c91689c6b1c0c2e24e1d85ea16140eb81b30dfa0abc423884d11be236c41889110bd616bc2d681f3166e191c21c8419050a3d6c904866c9c13075c30a81f69b973f541e84d798e3a0b34458849e99cb39dc0474cd985e2459a5b3c6fd15ff06cc2db4afd8e3607646ec4ad5819e447a553d09d1de203aa54bc34b03aa0bd47ec490f89ba135439b928a8087010c324822b1e2506de02181b684af094412b8dca846308c454b8ce5121e3362118ca9704612a8e5518aa68f5b07743d64abd8eee1e147d085cd08fe3a445b34abb91f23d721e5c7250e460f2a55ccafd15fe) (ReplayFast.packedGroup 6 0xdac7e640c98f8e182408980c9059219f433a83bf07460e740198023073e295c52889b10bfe078434a8993039627240d782791b510efe16482a7022618243e38af30c320efc3908b5e95871a4c2ff43bf8cea19f4153831519821ee45c28ac313220efc74d86c0877f0c2401980230672073c1df4cc187460e7c52d81e1132d2e161d1839f140207844c24af38cea0a9c5278ac38e462d7a164c0c90226182418a83a3073a0e7c1648ac30bfe1a4c5c28af30c3618745284b85873e18241d187c7022603241648ac30bfe1a541ce8679170a27244d882791bc637941ec8a1d14312e161cf86090746044c06482c9158617fc3498315073a18745794ac38c120e741cf8ac28593032408986090f8e0c541648a57140e29644c887b10f7a0c2452d8a4113b7065c49742c987460e7c16485fe8c530e8c1cf8a4f03c2263a164c3a3073e07843498993132a1ec44cb40c98c121f1c18a840707ee0e8c1cf82c90bfe07843018cd70d2618a41698f050e821a0c064833b13b52bb61f28a1a93b728244c289ff141a186c3d989f5099627f2064c6091dae008c01981cd062a0e744ab80c914a6272c13f8da90366277a064c3150f821ed45268a550996186c0644957932a1ed44cb42c98e3e0a9c5af86091dae044c4ed831514b21be45768a5b0f66290426784c30972255c51582c9146d2bb60898a590e3e0a9c30487c7073a00ac1ff8cc1140238d44778b850da233445764cc19dae276c37c8315073a008c01882ed0f82290426784c312ae032c5158f1b0166213c6a687ef06e605f425c8a3695ef1c843a88f488227044c57b860919823b1c7598a1d14d933c6502860b13fd33061238cc099cf2744372c2ed0dc9337e529860d1435336e20383ff199b14441848f0d0d4929b65368f61142929b63068a6c99831f1c304820d15ed32ee507860d14512e6e4ec8a2912aa28d4164c2f105912bde0898609073a0e7c57b867d1736183c65bc61507ca28525cdc609131e183430589871326131c76b89811312265420283f7073a008c01884cb09a214a44c68d251282143c0598d5095ef044c15387c70066008c76381cb15ee2e6c4c7860b13261c7c5af4b9b8c120e74307861314a23b5c78289d9061a06b44ff82851b512bde4d5860f12f9044e30487c7062a0fdc1ce802300560ffc33c867502262b0403c8af7132a264c3d889970d823984590c6991ce92bde304839d073e2bd61f28adc95d302cc6a242c981660b2256ec6130c2a2862089c11315ba3b6433a86790f8e0e7401583ff1cfa2bb41ce869918ca0c541ce802b07fe2bd452f89b114c634cc14487b301122814522819115d12bd63048315073a0e7c3088af387ca2b7a089c609073a0e8c2eb8711238a1f1c56e86750cf2177408986990f8e0e74011802b07fe4684576ce751cc1044e304840700560ffc3528f1903ba0efc1348309068a0c840898e7295bf286450d87b114452b7630487c70d812b3e24d89ba958b28844ca4ac394ae18745574ac187460e74019802321661c0c2eb4aaf87ca285a554c3e5130d29b63058a18925700cc0118ed7106f3b640e347c78d6a0c541ce87c7173620dc3558b9c906f0e741cf8b970e421c7c39185e314ae296c3d887b914b20cf450047c784821ad418a840707ee0e8c1ce802300560ffc1cf82a70d562d7c2ff8683106e175c381892b052a0a7403c8e7514da281c701839d073e1f1c55485e31bfa02546984aa9873a381c04a8d36940f281c52c47c7873a0e7c6788cdf19f21f1c6604a6d87ee008c03c839f074617fc1ce8aaf155229b44d8861113592abe1fb802300f20e741cf8d3519ed24ae1ce839f189e24aa536ca6d19e20f646794aa9873a0e7c6da83d91b6524ae120840707ee0a9c5af8683073a0e8c2eb87030e220e7c35585ff07ca24aa53dc9b1135a184c4be47c78f8e193c12e85318bc614c2536c39d0452348404a8dc89257268c4c38a1913a2285c3098ee6906f090420383f70d6a0a9c5af86830d5600cc0118837216624aa535c39d073e313a495c39f074617fc4954a21930a1efc4c94a0794ae1efc50049fb878237fa495c39d073e0f9462789871432285c3098c7e906f0c541ce839f1db20a74416c3e5189e1db64fa8a190f7e286a18ac39d190a1db465d89fb062a20b435a8a94862b20dc5e6882d062a281c63a4315943a0e7c18a876d125620b45108e29174e1aac0058e2a94430e7c18a876d125620dc41683a314421aac2ff8a170bc6144c7124a218a26388a50ec39f073a0f923b6c76d13f628741cf825b02c5287e5c58fd302ee42fa2abc40507fe155c2a94a1d905a31d44fd8a07813a30e24fdc837179924ae1cf8c92924b00ac1ff8b208a27144c5e64837993e20dc63a83f700462eaa456c72305c60b9c390826b0d49228e1fb8023067601e2434c09b17a520de41680a3187120b61ce8c8502622f3441b882d10d232dc1cf83a30bfe0e741f28a171926178c65e4869993e21a463a802b1c82139a41bc131106e18244348c75105a2e9c5e648378c1220b44348c7502e60fdc1d1839d0066008c01583ff073e41bc29e8e751c821eac12782610c0e228c1488295052e01e46738837039618dc5118987142e27d40eb834f215520de65d810f106e336a451c8690d6a31d23b8c771179921a63b88131179920b61ce839f04b6)) (q (ReplayFast.packedGroup 6 0xe7417686fd19f224dc4ce8a6112fa35446db8da1055e107432488470cda217c478909b1cd2432a49bc3f7073a008c3e2c0790b5518ee1d1839d0ba2176431d91ca8ccb1c04064878b0ea20d044f08343136e00cc393831507460e7401187c5126e320453088b92166265c6de85d9035a049452a8d691b6e19948654dcd8e0203243c5803306861d4418a83f7073a008c3dd89b71902298485980791b7937060bc8ef29b6b0a9c3bc4db1819e2a9e0598aa69b3b06d44944d338406472a67cc39d19010eb61fb80230056390403c8b008227228c19d811319f203241d68d9d062a34cc4d8833d13661ec44db86bf8d321afa67cc02b07fe39d40898cf91b3b00ac1ff82971b2739d458043ad822600ac1ff830d1e1a0ce673a88a31601044e451833901920eb414d8033022618d4011863f1d310ce61c48b7f073a319419c8bbc875b03241ce8c81062a0cec5bf83ac9a670e7468ccdcd190133e61ce8e6095ff033c36d43ad87120e7419d833d032e37344d889b30f7a26a2089c0c9075a1b0c19d8337073a3204451802b07fe0a5c14e8e750226472c6de89b112fa26ac30c8e029587151c52143ad86760eb23e3c0c9062a32043b58c7a875b23bc3818ed7114603241ce80330046073c1d685ab9b7a32021d6ced711de1c0c0198023039e26ac064839d1b250b161d1839f158509464ca8a1b14a63af44ef411387460e7401980230baa174415f81c6819303241ce8c7f0226094467c88a30b55044e08982c50d4e09443e38aff075a0d7c9278f0c99af270c13c89a895ff0c5457f82b517232e4466b8a4d0f62292266bc7b70f7a29925c8ca5f14c61ecc52242b580560ffc15a4aff805641bc93345ab873a34ca19cc0a118f1044e1538251022607b41ce867d0cea367419c8d511a310b16153871f16be1c7c15382c50e6e3d22162c2511c6a101c1fb8683061a1a9c67c87c7080a0e74015832504961d8c497926720de34ca12bc70b09210946089825115fe281417e8717062a36c45c88cd701921f1c32e867d0cf21a9c50489ff0b0e1ef4376896713fa095c0fd88e122ba28043ae854303ae16144f189f90b560a8c1624257873a00ac1ff825713752bfe66b8db104a2044c064867d0cf218bc50489ff1402075c57f8db3867e273a57fc2ef0df22bfa6d8ccf904a2044c6d3c28713413676019802323390b161a988db01a6215a0fdc3a3073e1a5471b41f583f60b140fa4d519b8206b40d789d899f31f1c5cec39d18c92e5e31b86350ed909463e3839d04a231925c9cb6f14ca1eec5244b6f8f821ed452649db86ce3bda4abc7c10f86297a46accf914be1f0c52442518516044e18a8cd704a2044c46a895713b6130c31f8b6b96d626324edcb6f13b618fc4c44b6f8e3e0a945af49db8c7e1c7c011803113022dac4c684cf1282032c05989da96d71eec84a899693b70e745b78b5e92af044c128909512ae2354089825119ae032432e831507460e7c15386a71c6e276c4c98a570c8228645af839d073e1c945cb83c11471053603d814c93b70be43dc8a5514b61bbc2c290ed0b55255e33a811291ab044c12889db19ae032418a89850c7e4254502865d07460e7c50687b70cea190478389fd13fe27d450086ef0b0a16ac46a88d711be24544ab45d385fe174a4abc6ef0e620b1417f911b12960f0425d89f8822709444ed8cd70192197418a83a3073e255c69a863f0d4e18e43208f070eda281c0898a05172227fc504858722ba1bd42c287bd12ce14ac2d589fd11aa150c74589f90782034c24f4113862a335c4ab863f1a6a044c5b58b8794c61ed452f41138f8e09444ab8cd70d4e044a4abc25113b6335c064865d062a0e8c1cf8985132a2b144ab87c10d4226344c886a70c7a18d4871915d130e263c4af852b0a861bd42c2898b0b560f0406988d51d16127a128c9db19ae1f1c18a839d00560ffc128898512fe2e1c4ca89570f82263435390e304ad2e1e18a87c719ae276c1288b930e3e2e1a5c9c97f130a0e7401583ff158a264c3e187b9131a265c71f86a704af023c12b4b91940a3dbc5064b6b8f7e1ee433e8a6484a3276c66b831504a226ec5b5863f159d2dae18a8b6b139a1c845c3c2a716bd2dae3dc863f139109464ed8cd70f8e0c546a882510c7e2e4a128c7c7073a00ac1ff87211b3a2d7c0478b91170e09445b54b9387460e741cf8b93141a0a9c3538f0716be28043438b9c9b3b1a9c6ce4b93873a369c3dc82a70cfa2d7c5c989b09b4f0e74153867d16be26dc5c9c27b172536761b68e889aa3276c66b87c7062a0e7401583ff0d4e18fc12b808f0b0e348452f87c30f7229248718a649a430c5467c87bf0f6a438c5314587862a282450287b10f7a283487189fc84af161c690825704ba370a690cd2104a6349a69bce751a5d276e66b89db067a0cec69ac6391d8d34c61fb802300f234ba4edc39d0066008c4ed82a70cfa19d44be898f03960ce44c081b51a332e045af49db99ae03243e3831507460e7c4ca86a71a32264c3d887bd132e26341b187a721c61d744af89830546276c16982eb06160c0430389411302264484e891315fa09b44bf4d1999ae101c1fb86351a1b0cec3414cf98f7e1f045224cf792b21efc4a54cf391ae245484e4cd781920e7463f43ad80560eb2579cc4f14250efe62789f485931d8c8958b728227) (q (ReplayFast.packedGroup 6 0x1bf41b98a1b075a265412881b30c3618bc52c85850b5e2374239c7f1055d0eb61d681de86e7077c20283f7098e132c294424d83c202740ef8315080a0fdc3e08473049a2dbc29489d706e61824307861b058a131c50b424d873a0784265824d1d4a2742126c31503c202743da81df0c360dcc12689e086e70e740d986e5026a21346be883106e607d2239c1e10dea027418a87c103be141c064839d19021d9c1d68981131a0a8429084b91312262c38e845508e6228445389070fe2166c37243ad819210141fb863f1e021c14294857f0d861aec14c83ac83c302740ef811301920c541d1839d004600c41cf87b703c224d43368a5313b2263c3e08a3f1e0e148426584b9149e133c5148a15146a255406584be926b0e74562889f14a61efc528489f8c7217523dbc3a3073a148c3db923d0f9728fc3e18a508f6f0e8c1d0871f1b69078604e81df062a078452989d90f7e1f0437c8a51147e148425c84cf1735078604e81df01920c5420283f707460e742ec866d0e1e14a40f08b87049b199409a813d1601078618a839d0192175404e866d0c1207b43df89df0c763aa44d9409d8226032418a83a3073a078404e85d91ac2175433687090e2218245028a09139e1ec431c82f3213a28344c2891b11c220c466e89ba813b077c089831507460e844ff82a7013a282429189fd049a26145308a050f6e28343908778849b044c4ff809d141203241ce8c81054e07840ef83a307420d0c49a87791aa22e0204ec0c9073a32040f081df0226198c4d0824d013a2612126c1e103be032414c813d049902761ce8c810cc6268409a813d113e35f466980911a3a249404e8da883c300cc0f08023022627fc064839d190224d44e781cf0dfa08e43e58a05126f1f1c361493586820cfc504866313411f2e4ff81a9074600cc011839f139e07348b28f07109a280446d860b0ed316142d741e18352044c064831503c20d0c19f8239037a28244e789850df20bbc1578ec5122a1b0c5cb87c71e1628120f0c1df027a04a408980c9062a0e8c1ce89a103c228243e582bf038217444c28d1904ee18240d4839d19021f1c3138769140a374c50047cb94120c540198023068a071c76c8a050f62276c50641e1827a0e8c1ce90e7068234cc68c41df82260e74019802303be07845048341068624d43e581c6926b044c0f08a0901920d0c49b89a0913f198c0d98db313411f1e01980230c6a18fc49341df83c2077a334c3c1097228d2271c63f041907861ce87c683bf0e74019802303c2077c1a0834309c619a43e5cee5039d19a6064834306820c541ce802b07fe19a42d589b113361f0c3dc89a9136e38fc3e5909512c6023c3858999134a24d44a286e1832a3702334c34316fd138e0ef80c9068600cc1a081e1062a0e7401181c7113e138c0198023038e24da271c9b1133625f44d582f90f721bcc6a88619136e0abc84a884d133220c459b41df83c2044c0648315073a255c52f8c810dc220b46798239132a08840d4839d0066008c19f832f048a249c4ef89f103be164c8b283490cd2211c478885f1cd20a2c6f38ce90a2e18842714cf38352297c1d1839f037606f478389df14a6281c379860b0b0a33cc2d7482d862a297c3dc8a6501920e7408989b319f2351424d827b105a370c68c821513e204944ed482d873a0e7c101882c9a8b0dac34c8d25852a3f3267cc9b303520c5452f87b914ca1c8417c871702260a9c4ab8a4901920e8c1ce803300460e844ca81cb038e0a1438885d11e923a8430486270e8627c450382a30692075c0f9882b105e217c760886b063e0c741ba8acf02861a64574d0e312f11b86064839d07ee008c37087c58f8a26ca4fdc3a3073a06b40d789df14a61fb638885d88dc30c5452f87b914ca255c524802b07fe18ec14c86e106d61a640ee90e3011209ca370c3150c76126c14c839d0506319231dc31514be1ee453289571492032431d895b032a1994370849b1b8225e41b680d50a8e05ba370c2910d7d199601583ff011239d434c90e28c770c54089863b073a05fc614463b932a255c524839d00560ffc0c5897901120a2c5ed807f18ca0a4456741e18c76199419f86e113be1fb40f08f00897f02cc1e08d4e83c303243368a53073a008c0188705145e07844ad8ae91a4a02cc6aa85a10e6e354a0f0c3a3073a0e7c39b84d1097e078450d8a3b14b218344fd47ed93be03243368a530dfa0e744ca81b31b6e1fb418a8405073a0ffc2678a49097e15742b58db91afa061c2a747ed873a0e844ad8ae909661c142488a3b016203443f64ae992b60e740118031145e3494574466d87460e7433646e181920e8c1ce86e119bf1c0c31a85d08dc306a4019802314a60cfc4ef81cd0dfa337c52484c3145e133c4ad856d109e229425c86e11475337e18a83a3073a0e7c3dd8a650c7e3c0478382990da21c1452c8cd1139633e426884bf1436337c4fd8a3a99f328bc4ef839d004600c44ad80cb01660a0c6a646658066008c3328cf9039e3be40e54cf98c6a24aa336c7030bb1199631d89b3019224da31dc0c9073a00cc01183a10e021e2c3ab83410686373431d81cf0cca19b44ec8a3f1356298426785ab131e255409b81ad092235140598a288cdb0d041a1803300461c0431d81cf07ee0e7433687c5133519b61a083430066008c380863b039e) (ReplayFast.packedGroup 6 0x28fc1b8c6bb06e1127613f831517260e8c1d086090c5e18f45208a130e36077c264870512a63a8406789e905270a8c54b427b8b26263401980231dae0b140e689d7175a29020bac34b062a1f0404883a3073e3b6477c863f1e4a3c1c51f89d70e0a290415082ed144e1c6c0ec83a71426134413d895282df053404883a3073e132c0b7822106e23b1c26181751df218fc78384cf0526198c6ed89bd12d2285c4e8894d0e36076417681b5019e2a22149ca29138a25cc52789d912aa0d2c38d81d905420bb413dd097019e393a0bac14d098605bc1108371099602440ba86090c5e1c5451489c512e628544c78a4f097209ec17a81d5146a034c22a83c1093a0a4c45747158dea198c38a83a70ecd1c564c389bd0e2a285a3b3c9bf131228ac38ac27b05ea07540d7858520e505d60b78221029a0dc42658091073e133c76b84c302ea340c5118987137a274416282f50562183c50b4175945225cc4aa898f13b205d406781ad0db50dc676c8635158105be0a684cb02de0dc235dc6790c750dc604885230d76133c1b846bb80560ffc04780911db2130c2db8dc1138a0e9c4df45b792e60e9c4b5452380560ffc04789bd1b8225a21b8c02b07fe023c1cf8371128e25940ba849b98560f546164371873e3704141893f12be12e40bf896d16362c5c61580d107ae2a5a0b7c14d099600ac1ff808f06de02441cf8195093605bc4b189a306e20a0c03f829f17b1126e265817301220e7c4de894712ca12e41b882f7069a2704847897f0fde0a2c437837482df0534265802b032a05cc1ff808f01220e7c1a5816f12d224fc25c837105ee0a0c4b6908f12be1c74068880f03aa3b0475583d716750dc631f8d0282df053403f82830696132c0ca8173012212e4197816f05460dc44a882f7019e3b721b8c17309960e7c38e80d306e2253468182830c1218fc54b894086e30a0c1a582f706ea21ac409908e86cf0e8c1cf8a171e0e261a0b7c39f13ca05a65ee83d517bd053618a87bf00560ffc064816912ee05344f7875d11c2023c1b78acf01920d9c3ae8321023637020a6c169062a032446a836f0f7e053467b819502de0dc417a82ed158a27740608f73067e294476389b11a8a198c56782151b0905be18a8523054625dc24d816f13620a4401583ff0b370224137416f862a032446a915d0a8628e4069836f073e0e8c3508a0702de0d346a28ac503ae0a1442a886b02f20dd224dc8d5032a25dc1b7802b07fe126a291c8d5032a25dc064836f00560ffc34c849b959e023c6e0414d85460dbc18a87bf11aa03240b7816912ee0d3417b80cf029a21541b686930d32281c0ec8ace86db074c18a83a3073e181c50381d903ae2b3c562836b1a4905be18a83a3073e1c6c38e8a0714721a4c303854305be1eaa0a6c3150f7e05a44bb80cf02ea0bdc1a680c9104a21ac1ba827702de1a648ae826f0a5605320b7c36f05062b3a0b4c315019223541b787bf073e0db40c58d211586151c6f090910d3227bc51c8a0715f22b3c55f82a303b205bc4ac82f701a22154431915f01fe19940b4416f862a2354064854706da0354332816e87db0db40c78d5e83c30db48c341df8122289c31a83a7147d06f6389849083772e4c5068a090f6627f20a1c70d15ed044e2cd83ec81932e1c3df87b914c902763908751054e3d22048c113062a0e8c1d081df013a02440f08143019206ec291859b0e4236d20ddc609035200cc01188d50a4206ec56281cd05ea189c50381d7037a1efc18ec92913bd06f64ee8a2d14be1bdc2db41bb8c120e8c1cf86391e0e281c0dd88dd11ae1fc448a81bd13ba1b9452f41bd8f7e42744ef41bb83761efc5178a530b0a1bc42d741bb94a2297c37a87688193050c0f08091035202740ef811301920c541d1839d03761744368870919021aec4ee8a5f170e0bb43b386e5058a2384423884d140e126c42f88310e2a2b140de89b1063a27bc1b3812906411c561ce839f15ea2cda35dc0c9073a0c540f0811303760e8c2e88709013a1b44375809103521efc3dc882d14ca06f416288e1158a281c24d828b0c2607220ddc0910046050c01981cd039e032478b41438122032401980230376050c49381f387460e748d441438376024415f8142837703241ce831503c202741a08c81012207040dd882d0f7e294433189b082871824064839d062a0784089809d0682320404881a907460e8456282f50cb607143138cf9140e1efc3b3871b03ae2e1c4d88ea1050a27bc0f982a3069220ac417885f1d8221ac721831f06ea2b3c0a186991a4225da32dc0330046249a31dc3a3073a337a0f0c09103c2093411c80c9126d09360198023106e073a0f0c0910f8e3b5a048c1df0122078409d865a83c3024404e80c9062a0fdc1ce802303c21efc1a0833f0f89078604881df01920e7409e833f0b5626c2048c09d03be044c0648315073a078412686bb11aa320431d8a5f13ba2e1c33189b10cca0e7409a813d1e2a28840d98d7d19a6024468e463b849a07842c986bb03be0c5404e88d50a421c5408980c907460e843df87b914ca3a8409e83451e2a18ea35dc315013a09340ef85230b361c841b9459b8b3629343dc8a448b371f0c3dd8a62875b26343e18992849b0eb412644bf931a1eec4cb43ad8e3e077c1b9c3a3074236d2126c1e10b26027412689df05da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175433c89b2833331240dd91ca83230324504831502ea1e341538b91080e10141d08309053a082c0d481910d860e54171835d059106460b98191033225e457f895a856b101c1ff82b5053a077479342b585a600cc01581eb052e3c3415a82fb914634ba163c17514be277c379809107460e741cf8f0703f60b1c4ca89cb0c4e07541408f3315d90b1e1d1839f1e0e26544ef80330046294c0e683a70c3206cc50d86311891094656f817514be1bcc785891b10620bcc70481ad136606ee064833b141105d63c68315080a0fdc01183ff006205d40dd84d1099618f4263895b097a292476b8a2f0a5228ec2a689df019614bc06880b305e224146b188b30ad62e920ddc37102ea294c3c68091080a0ffc1cf8a1b074e094451784730c5e12cc5248a591476153429783c1191505d61b88175062a1ecc0dd8a3f066e133c1b889d9099628542618a29004600c41cf8955019602cc163862f149e19a45fc42c7898628a44aa80b3142a0e741cf8eba83771d1418a87b306e205d438c8091080e10141fb839d004600c437a82c709a2132c31e84c712a612f476b8a270a5228cc4eb80cb08aa02cc0dd8d650ed634346b342c7862a1ecc0ba878d0e3210141ff839f058e0dbc2398a2709921c14259895311de076c519854d0c5e26340688a4105f60f040eb911d1676322c472879310b911ce0ba83370986274c23981a9036a06cc4d289890536138a239c4c3097228940118371074600cc1cf8473131218fc7838a2b0c1a312419d81ce88e7274c0198023073e07b40e68c411d7a0f043178a2a86df284c2618a0e858f1d1418a87b302ea1c6404883a714260b1c317863f142e261c19b89d106de12e4508436f83660bbc04883a70dea1d1422a84730b0a1c6436782a10546274419189e4858f02441d384670dea0dc4153871f073a008c01884cf1dae12e44a689d10196284415080b308aa06ec16388a70d9e43dc2ce85991ace2dcc62442c78fe2149a0ddc2a10b46165486c856c82eb1e340648091062a06ec26189f702d30dc426589ff029b0e9c4fa40c981220c541b7814d0f1a1ed40dd80c90996130c1b88a1b145e0e9c529414d86de0c540a68a6502ea297c0b48a53058e182430582c5140d0b1e0a68a65062a05d41b78a5f05f205a452986ef058e060c46f89130e610b1e0a68a65062a05d446a836f14be0be40b48a53058e1db425b8a3b0dde1c5c871901f12f227c41a682a301a6214c18a83a3073e074c18e8607158a281c32081d90d820a5456742c794be024418a8617074e28bc87c8913123e237c745818321c625e480f89f1058e12bc51d42c78e2e034c88f827f862a0e8c1cf81d30c0e281c0ec83c1159e127c295915c83071a1434c8693159e281c0ec890a82d305a418a836f02ea0534532845d140e235452f82f903060b1c562831d0eda0dac34c88e10f56438c3ae852b0a8625e44f88a3b069a0a8c1e080d31af105a618a836f02ea0534532845d140e235452f82f903060b1c562831d0eda187401583ff159e09fc0fc85e90d0a438c4bc808f02d117a641a891f1056237c2f486c70e6105a6048839f00fe05a222ec62705890c760eb81d5140e07ec56742c7862a0e8c1cf8f07140e0b1c0ec8d45159d0b1e52f83150eda0e8c1cf8f07140e184418e845d058e28ba22ec6110de21cc448988df1d1612ec51d83c10bda24843428ae8863b297c18a876d07460e7c7838a070c221c5c4ad82c7145e0cb448f84d9073e150c6f08a4312f22b544f842c78c720e8c1ce870f0bae06a40e0831c83070e741cf863707c905d61b8814d14a602440ba8a490996286c1d384c3145d05d60a68a6503be2964529809107460e84163863f0c7a265450d83a7145e1324382895b1d42060c0ba89f0858f053453281df14b21c6c76b89df05420bb41288a1b098e28bc13d8f01097a13443688a3b12b63344068818313960b1c1a581d91d7109ee4ef8a530066008c4ca81cd1759094676b8a53012200cc01183d3074e28bc3828f01039a09420efc62f058905d60eb871b06920a8c264895b05ee12cc51d80d11d72423a0b7c70508ba3b5a0a6c31507460e7c3e0814d02de05d45c986a111c20dc452086d1147e3c044c6827b05ea075c307863d1426077c5b389d708bb0c1c06382938f8e0b020bac16f029a02442618371099607ec24e84b906d61a6447090e30f561b443a1875d0a56133c78081750b6e0d3422e89891456253c512829313cd11761d3898f149e255451a89eb05270bd40eb80d107820a8c6bc4175930e283c50a894d1422279450b82f503ae1bdc068871d08aa0a8c1a490f082df0534048816f02ea130c35d829309960dc424e4293812212e456190e303c21d0c26784cb06e21a141498987141e285450889e50d261bdc22a82a308ba285a149c6930e2a0e9c4e2898f149e255451a89eb04fe1c6c30a82928e2b26fc4c48a2b129e32ec51289e704fe1c6c149c0d105251aee0488ed9099612740f086d11e0112765118a55074e28c20bac3150f8202441d1839f1726270c6f0834b14661c740ba8ed91df218fc7928f07147e275c3828a4105420bb451381d9074e284c268895301a2443a0bac3151726263413d82f503aa09fc304862f0c6a18f45208a3f14260f04747911a82df053418a87c102de2e4c4e1897102ea263424e827b84f6) (ReplayFast.packedGroup 6 0x1be41508175141a14ac2a1854713f2259c069814d13c61d2c063894b02de1db40c48905030506260648a0505e622ac7628f1b030713044fb416f8192281415082f3029a278c0698717062a05bc45988b1223e247418e909d0c1218445c2416f81922814069871702ea2834048849f07820f5c50085f50d2609fa0a6c0d30192281438b831502ea28341d183a10eba3a8480f88e10d0a1a4c5678a0706ae076442b82cd11c622c4854890513fe1c3c4fb40c7819205d45068315140a1ef44fe854313f2151c4b380d30a5603044e782f30e2e0a8426289f7120a393445588b30c12230c88f82c50bc2281a060c0c9019e0c540a68a050dda1ef44fe80c9140a0c540ba8a0d018e27dc060876d096e27e40b786d10e2207844ff896701a606241628a07099a33c44a582ff03060cb20c4c0c9140a0c540ba8a0d0c12190456282fd0e62060e72689130a56237c0c187a482df28143b684b713f21c5c152872107460e847a48ea10e86278c1518a1d0c122e5c320863113fe2b14503858505fa230c46740c18192031c4fb8a05062a05d450680910746008c1e983a7018227fc16287111dd6281c0d481c5038218444d08ac51a5a0c744dd8d4b0d3209dc78f40c7873a0e8406385210379030630480c9140a0c541528175141a1c8404883a307420e9c4ff87110c723d247508ac513c60c74785891b106205bc4a580c1060a0cfc16089a1035234b46a589bb04ee1a6481680fc82df0c5431c8ac5063a032450282fd0c121c5c1ce85f503ee259c0d485870d4e35820a6c0c91dae02441b8863d02de05344ff40cf8192033c0c7837113fe02440c48ed702de18f40a6c14d13ed0626064818f019e06244fe819102e604d4073419186e227fc04884c913ee0e9c26889f481cf273c1b889ff0122008c018894b01ce27dc065850f074e02cc4fa863d097a35944fc85a31ead039e1b889ff073a0e8438284c709223c044fa80b101ce26120c4c0c9019e063c25c89f9025a130c4fb819512961bdc0b98189139e0bc447b817c83133b5c18387070525033e0cb81350676063c1c48b7f06e23b1c048802b07fe064c0c48337025a022412682311352266c4d5894512c61be40678191134a02cc28783a7073a0e7c545841b007a01dc3fa88811fc2344c8618d5683230e741d087050921063e0c78389062a06443de80c913fa062c0648191062a1ef44fe81bb1296082c4f182a305fe05d4506818f04ee1c5c0b98967019e0d4c12f836d06a6033c15182ff0e2e0b343f7825084bf1a1434c8693159e281c03f825e841705d4064820b141906ee18a81910f7a03240ca89fc831f0c540c887bd02ea03240dd8a0d13fa063c105c5791485063e18a81910f7a03240dd89fd02ea283438b8173073e278c151820b0b0e37840c786990d2627e44a58acf140e034417f835103b21fca105c0c90376278c18a81910f7a27f40b98967032a082c4a5425185fe03ba105c0cf05fe1c5c76d80cf06a60a8c0ba80c9141a0c54760836d0d321a4c5678afd140d06ee18a81910f7a00ac1ff8327032e2e440c4897101123bbc4f489c300fe082c68f82150375082e13e81bb867626a20c8c0c9140a0cdc0648a0513ba064413b819312b20a6c14b829d136227244c9815f83aa057a0c8c0c9140a277437c8191037625641788cd91e360abc0588a2d0352101c1fb839d0742228c19d813513621244118870f0d0506ee0648193140906460648a050322064c4ac419182ea298c1cf8191019e03444bb8de11471064642787ef13ba0bc4525417581920c543c68175172206443d88a050376065c193833b062a1ec44f7820b0d9627741aa86f905421d1438c83a1073e26c413c89c906be07ec7868a5705a60bac184830b04a209b44c98959108e1a140eb892d0f323b0429580d1095a28e213cc3150f6226c44f7820b13ba0d5437c8745080a0e8c018839f1d3a08544318861109624c4128839506c225dc08a82791e0e336c52b86871b0e1e640a38d6e84f326c44ee80330046264c0e382791b3d09461758309055e06b44c9420b93ba00cc011802b07fe0a6c14b829d1362071c73a88a31392264c0d682151af62a6c66741bb82ea032418a81910f620cdc50241918192282419b81908333101c20282e306ba3cc20c8c17514be032450483150f1a2e441d1839f13be0bcc0dd83091e0e29640c886090c7219045298adf21f2244c46f8b411396065c107419182ea297c18a878d07460e7c0dd8f0714b22e440c88a2f09822b7c30880c914120a7418489df0de60bcc150819903a608420ddc191145e05d452f89df0de60bcc18a878d17220e7c4ca81bb09822b7c30e84af0e6228ec48d8ec9106229640fd8cdd139506ee4ca8191145e05d44ef83150f1a2e440dd84c1132a294c3048a5f05e62b7c32190f903f6246c4e5883119b906ee3048191145e05d452f89df0de60bcc15083150f1a2e44313863714b22b7c0eb81998e321314257873112b628ec48980d10782237c76087910bd906460ba89df062a1e345c882c714b206440cc8995037618dc12841bb932a297c17986f30c121cc448a8ec514a6190c0d984cd0ada256a0ccc31502ea1e3404886390c82294c1d38ade83230b1c4ef80c914120c540ba878d1722066415a819083330b1c52c89df02ea297c1ce899504f6184c0cc81a9035a)) (q (ReplayFast.packedGroup 6 0xe8c1ce839f0d6217fc55740cf87460e7c4ca81f914a609f413f81eb1892183c52c85ff0d62033a0f5c27f03f2294c0f58a5f0e3e2654203840507460e840d781b31366277c15287071dae1ba419487cd0ec509fe0fc8a5303d6297c4ca873b0192282413f81af036626cc19a89de84ff07ac52f863d04fa0e741cf8a1b1d46310213ec1f90066008c13cc239039507e60f58a5f07460e7438181f904f215d42e886b7125509e60f5863514bd07e60f58a5f0e060e8c1ce8f2283d726540fc81eb04f2272c0ea87af04ee0e8c1ce839f0d621adc35c91310ba2175452c86eb035209ee309872a84f307ac0fc839d0066008c35b82910d7207cc0e385d483d70324504829703d509b60d489fa83d70324504817514ca0d8c39081f9132a0bf438b827707460e74019802b1396033c0ea901f0f4e27c436882a306a23c8c14d845d0352472c0f58a590bbe184c0668a0b110907e64ca827714a607e44e581d5167907e64ca81f903ae097e0fd8a5883f3294c4ca861904be1ebc8b9891b10620bf413b81f884bf032414b8a0884b30dac70b42518fa21992126c6f121ed085620e8b5480870f6c021420f87361472105c42d2319080630b85d283cb1ecc75741e186c61f3a0efc6f11e15076e0f283e0839b15cc10041c1888a17f2060c765018106f620b8f7a837700e48cc419980d6187a0cbc4131c71064e20b90ba832300e491d418f883241220c6c41f14cd06261ed8258800705cc001415f883a3d4a0a6c39b1cad033e06080ce81cf2adc5e440cf873a0e7c3578c4f15d9030618a80cf0182039c0a68b910e420a9c0af830b125e228c0c48b0082d319c44e1415f8182033c01583ff031a0304067831501ce05345c8892f06020b4c0b4851106c6385c0af87bd12b2264c4e4818108e9057e4c689d712a626a44e18cd702bd05be11889a882d30cec060414d82de1334060832702ea033c060814d02d205bc0c7833b012227cc1a9833713c2064c1af8f0d03220b4c042826a832726dc4ae89cd042a1b5c26080b31461053606080cf029a05bc07380c1019e05d4531897b031e0d841ca83090602265c4f0819119f6182431b8929036629520c8c1750182033c1ca8309132e0b4c16b80e714c60a9c0b78407080a0fdc019802307420e7c19b89e106760c9c4db81c70ec606b434185b31d9631243098a5a831f00ac1ff818d852e0ce20c4c02b07fe0c2c539416f81ce0304067817501220c541d1839f054e05bc184829d0a223c1c107839514c62b7c52d89cd06c20d740cc87170dda18440ec897b13e6063424e871313c20bcc2fa8188831b0a741848f2d0c72172c361416f8182033c0a6816e8307075c799416f82de039c0608175062a298c56f89970c3a060c4f08ea9067626da0c1c17501ce298c37682a70182033c18087111e1a06644e6839503aa06320b7c2a701ce0304067817501220c540b48a63093a295456f89970dda05bc78689cd03aa060c4f0871303320e540c6c2771e65060e0d98183031313144ae41838c2e362c2e9416f94aa298c30b89970066008c1858301174225744f085d31d7a06cc48d8643106207ec69d89cc82d30304067814c81cf030406781750122039c2618371099612740a6c8a30cca2c0207fcd51131e26040da897c81cf03040678175062a10141fb802307fe00c407380ff055a0534526818d09a2131c4ae84bd0a5228c406580b30a9a143c6a085651ac50536186814c81ff0304186816902ea27840b7863d1dad039e060830d019e3c341fb802300560ffc1e980e701fe05be1b882a70e3e03040ba8091080e101424e89e10e0a0c8c79841698182033c0a6cf0d07ee008c01583ff01fd039e1e980c1061a033c786837102ea02440738467074e12744e2892f0a22077c14d898f149e26ac17786150561039e1e980c1061a033c786837102ea024407384c9093a28a44df892f0a22077c14d898914562694177860f0561039e060830d019e3c340ba814d11de076c073860912ba251c4a0892f05de0ac414d8944829b0ab41e98371054e0c3438f8091074600cc011839f0da21c1424e892f0a22399c14d81cd1312243c6a884ee81cf0bc4060830d019e3c341b8817511de076c304862f029a039c52a89c5125e0ac414d89aa829b0fdc011802b07fe265c07fc92f053601e46c940e785e22d9c063c1d503ae271a060c1750192024450680c1139e031c1b881df032227fc500894b05e2039c1d3860d13ee1c14780898503ae2d9a073c0c9018e03fc4fe81911296030420283f713ea131c294818101cd03fe06380c901a7130c4fb81690121031e06480c1139e1be41508175141a0c541d0839f140a1ef417989fd018e034c4fc8de1095a12ec4b384af05c2252c4fb87ab21223c6c34c8a07108e2bf456740d3862a03240678175141a03044e786f9140a0bcc3de89fd018e290c4f180d30eda1d2c0a6816f0b0e0fb434c869301fe2b3c50383510c22374418f416f829a03245028315019e05d450680c1139e1be417987bd13fa031c069876d0122259c26289f7074e27fc22e8a070782184449088a90e61053618a80c9019e03044e786f9140a0bcc3de89fd018e034c0a689f70a42160a0a6c49308ce1362069c4b70b0627e428384cd0982252c4fb80b31e3643dc452884e818f032418a8a050f7a27f406089cf05e6) (ReplayFast.packedGroup 6 0xe7c0c7cc4f144506060178a1c80ff01fc0bf818113f901fe4a5818512a500be017833b018e34d4698802b07fe39d429e8fcd0d5a0214048402f8c7218fc30480c707ee008c01583ff01921ebc35986ad03e600bc03c8231135626c44d086ef05f21cb448f8ee100fe0774067c83b04dd01fe01183f700f20e7401583ff1cea26647308cc70b4e07fa017c0c90d5a031c01583ff005e39d429e8fcc805f00bc102818f03e6032435687af0c7e031c1d0839f050601fc17682f905ee277452f89c912b233bc0ee827504e60a4c2ab8a2d14c60b844bb84ad06b628e203fc02f040a063c14180c90d5a18fc0638297005e08140c7828303e6032435680c700fe0a944e5407f818e07cc102818f005e0a0c03f80c90d5a1acc3d786390c7e18241d1839f1e0e09ec396891311be24b406782550526271c4e289c103b216141e0878d22b617ac3ef852b03a608240c58aa48527077444341d98d660e7c4e389c5139a27043e883c11386076422885a71c25033e30480c90f5e07cc31f86b304f61cb4489892d018e08140c7802f05061ab4067829304ea25941a6817921150a4e13789cc819f00bc102818f050607cc06486ad018e0e841cf915b0a5609bc4b28537138212b416a913e80ff0324356864104de26f2017c205031e07cc06486ad0d661ebc31c863f0c8218240f680c7073a01fc1b38a1b1432285438d827b05f216143968913123e3b84067818502f205fc5098969129a1f44262829304aa00bc507809914221d1422a8b69120d0a4e6f285a71bf1033e17c82b51e7e0d1c6dd89bc80ff031c1cf8c67040a063c0f980c90d5a1acc3d7863f0c120e8c1cf8f07018e01fc52c8a5704f60be4396891f1dc2033c13789c6819f295c17c80c90f5e3b4203fc39d018e0a4c1e080c90f5e18e431f8609019e0d2c14e807f04aa25dc15882b585f20df443589170e5a1bb43778a52856306140bc817f12e212ec49f429d86961ebc51c8a3b146a1bb417c872d1226247c46f8ee116820df451e81850fa228ca067c0c90d5a1ebc31f8609018e0a7451c8a3b13821bb417c81dd04e61cb41a380ce853b07cc06486ad0f5e18fc30480c704aa24cc6dd89c91396259437682f9069a05e4396829b9dea0df20c7c1f301921ab435986390c7e19041d1839f1e0e031c4ff8a0113ea063c13f829d053626ec152c1dd126609ca14ec39d073e378c2d38df085370e741e089f904aa259c03f82939a4e0f54695425581920e841cf825484ff0e740428c64831f19044fa83a3073e3c1c50080c90d6618fc06383a100560ffc0c78085011207641e089f904ab03742568577242507661ce839f18ed063e31c89ff07460e7c7838a010b0a19044fa863f140a032435687af0c12031c0c789f9078242c448988df1d16179c2f5825503a60b2c4dd849f04ea09cc1b48a0d0a6e259a0c7c64113ea0e8c1cf8f07140218fc502893d0c7227fc50481f301921ab435987af0c12031c1ce893304fe252c2e9891311be36ec4dd81d91682446c50683bd0fa227f422881810ae2142c63c8c9b031e327213fca09080a0fdc25a84bb0a5227dc4fe850f1d0d08160f980c90d661904063827f040a27d41498c4301362f5213fc39d010a30fa102c20503e6032435686b30f5e18fc32080c704fe28641498283052f09bc4e44293873a0e7c6d68dab07aa36a213fc63f04f6182417c872d123e3b8448d88db0b8218e432083a3073e3c1c0ff826f1372271c4e289bd060616142d783a7137e1c4c16081371a5d08160f980c90d5a1acc3d786390c7e18241d1839f1e0e031c52c8a5f14a6161417c86ef0e5a246c48f88db1dc216bc04281ff04de272a0ffc2831e7e36b404c8d1a83e7032435680c703fe07cc10282451a5d08de8a38d2e840b031c01583ff107639d20f9c2050352032435986390c7e190430483a3073e3c1c15380c707ee0e74011802b07fe01e469780851cea0224640887f046e293c50a89ab13fe07cc51a423781921ebc11b89ad136226cc4d085850dda0be487585ae846f0e741cf86631412296450d8a3b03e70a245a740c7818e0a7406486b9018e0a7406486b70f5e008c1fb829900f20ffc01582951cea07b413b839d073e09fc0d483e5189e2c041b389a313ea286c0b982c310d621b4432884b10821b944e881f3142a1bd433185850b622adc11b427f818e0a7406486b700460fdc14c8079052a0ffc0158e75073a227c13ec39d073e0f9462789a3142a16ac55b8796819303240608a0882eb03040ba8a64819f247c7708376818f033c06086b9018d09ee1d1839d0dd61bd437685d914a109e60bf80d11d5503be068817f01dd031e06381f9873a0e7c6278aa8818f033c06086b703f20e7406381a90baa033c060839f124a313c1f28a1503d608fc073c39d073e0f942ea8c4f142a039c9528c7e83f30e7406381a90baa06be1ce839f189e0f9450a81af1345031e0fc80cf01821adc06381f30472472a073c39d073e32046ed80e6818f09e41cf83a3019e030435885ff03f21ebc13b80330046072c14880c704fa293c52886ed04f509f61cf83a3019e030435885ff03f200cc01181cb0522031c13c8277073a1bd40f58c4f07ca352c50c4279819e030435b81f90066008c31d827883f3033c06083a3073a0e7c62481eb0d621adc2ff85d5196e293a0f5c60f0c36))) (q (q (ReplayFast.packedGroup 6 0x12420c7c095179d05d607f8709019319d42ec40c783520e8c1ce89dd036606b452889b10e120faa062c09106e2132c4c783a7130d03065288613149d00be01780c70362032406280c102ea265414086bf139503160d8802f073a0e7c062860903f20f94627828b050227d44de87db03f62b7450b40c5805e03140c78991005e06c40fd897f050626141ff802b1cea031c17d418f805e03140d880c7031e34bc0fc86ad005e031c451898504de0a0c4bf418f87fe00ac04480c7005e06c406480c5132a063c1ce81f9010a1ab439d81c5130a1f4c4cb81d318fa41bc1368c7883a714ac29781ff131507164ca87af030a07140c28995073a264c37682f90e5a2474468856f01422ef40988c28838b14ac0ff898b0a5e265c3e685bf1326260c1a4908a831f24ec3d7839d072e0e841cf898d0fb21f743e88993130a265c376828305f21d141a7872d12fe244c496915b213214ac342826f205a12b44c58535010a063c11b8e971cb5063e38d839d073e37f45cc85e5092a241a062c1b105160a040e280c5031e07ec50087dd1481063e4e187dd137503160d88281038a074c143828b0f5e07dc4dd87d30fb6063c4e689c905fa1bb48b88913123624b441881e512ca0314295852f03fe2702062c7af018a45620fbc7af03f628044d687d30fb6296c52b86ed22e2244c49681e512ea07dc364832f13d907de295852f03fe28da0e9c25f139507160e281b1051628243e98a650fba29240fb87db14be0bf414387af0e66244c49681d283ef14ac299852f12f207fc51d41d393662824364832513e107160d8828b0f5e032406381c50fa21f4c3e689fd140a0bf437691711226246c48a883111ce237c140828b13761a6449e878d073a08dc12c81d313ea18dc4ff8661223a244421c8f5b11f205343a4850b0edd074e0eb8281073a0e7c22881f718f2321c64e9009077a22d447541c583620a2c0e98259243606c414581d304b228343a2871b0f5e0e743ec8a050dda45c448a81c50c6e130425b89ff099a15f44fb89f90b0a252c06888c308ee2cd42378b48838b074c0d8828b0fb2281437687af22e2246c41882fd04b21ab41ce80c7019208dc14389a103ae177401783a3072e0e7c32189f50b2607144e781f70352176438789f70b0215dc54a88d304e209ec20e850d16ca412c2378c5284b30e741cf83e5077d074e0eb87db031e0cdc0e9825884f709ec0428e87026609fc616809717bd09fe051886884f70e7463d8c7904eb04cc136c0a3185109663ed87af1192277417e924a846f32040428258831f06c414380c9035208dc136818f066a26aa136c7dd036206a414380c9018e0fdc1ce8023067601e44d48d512272268c6978451010a31e211bc02f0b260cdc19d80fe819306c4017839d073e197406487af0d6607e41f28c4f05160a1c50d89f513461f4c3ed86791446286450a87450dda36948b940c98cba00bc06080c9132a0a1c14089b313960cd433c81fb13be294c52c82ef03661bf4307858503ae16b45b188dc836306c401780c7080e0fdc1ce839f054a08dc13680c10192286c1f286310c6e18f43048a5914a61a0c52f81d7066a1bbc4ef81b31a9509b60d880c7054a0e8c1ce839f0d661aa41f285ff0582285a11bc99503f21acc06041b1805e031c1ce839f04ea06a40d88237131e44e44c3827f04e60a5a11bc39d018e31c415a8274836309d4063839d18e20ad41ce80c7046e31bc1528c71056209b43d78275035209ec89c866d031e189c4e88b9d142e28640d6902f0362075c72989130b12191c83d427b98de0a9450a86310c7a293c13d829314a10b066378c670bc631ca158c0c704ea06a41588a53073a371a15ac5a718c90ac61ce9139054a286a136c275035200bc063839d073e024406080c9132a09b44d9833513be06cc529913904e6286a11bc609018e0fdc1ce839f18e20a941f28b9d010a167c50a82370ba90a961ce839f102d09d606383f704ea021411b8c3c8303060461341c5838a063a14ec94f02fe27da0e4ca450392270a14bd0db1bc90a4e0eb8eec84eb031c5ce427398ce0f5463442599936095604d8be68413266c8bd89b0819f00ac1ff80ce831f0e8c1ce87ec830302645ec402f8302063c50d839f005e0e7462741f385aa07ca102c9fd138637044b841ff87420e7c06e84ac83e70b9410841f185fe0bdc50241d38df21bb44ee418f805e0e7c1ce83e5031e1e3401780c703e20b5c0e941f1854e00bc0c781f303da031c01583ff14d60d9c4fa81ff0d0a1a1c35e89bd0cba077410281f10b3508164a68a0302fe0bdc50c86ed10e107fe0c781f3018e00bc53589f5069e1e3406087af213224c4762820d03a606a41818ce683e7031c017818f0f1a0c240e941d994da18a450b861714ad074e1d1839f1e0e101c01583ff041a08440ee8e750d4a34bc73e86bc831f0304017839d073e074c3e9818e83a7074c060802f073e07b4063839d03b205cc0f987cd0fa228740ff818515e507fe5c28a0513ea184468b41f382e607b41ce839f141a33040c28d17149a1f64531861107ca288a0ecc1d3005e07641ce839f031f28740c741d9805e0e741cf83e504ea03043e687af005e07b406383f7073a008c1cf8c4f1a5e0d9c4fa89bd143201e4141834b1c1629b415a41d3805e031c01583ff1cea07740c08259073a) (ReplayFast.packedGroup 6 0x273c1d382f313ea12dc266873113f2252c48a80d101663bf47268aa7049a14ac0b985070b0501fe0e280310046034c502807f010218dc4ff86ef0c82261417e863114020a9c0178af7141a01f418a84c1096e133439889f713f2252c48980d111be39343c78910810301fc0e280310046034c5028091005e0e741d089f50102261431c89ff074e27dc28f8491095e131405889f9129603440f88efb040102060e2807f13ea020450080310046034c502802f073a0e840f682fd0c8603240d48e09106620d43f7891f03be27dc28f8491095e131405889f901da252a040c1c50062008c0698a0507460e7c0fd8f070c4e26ec4c289ff050207543778f3280ff071412c407d838a00c401180d3005e0e8c1ce860900fa1c24546407d8c12281467889ff0c322e1203ac02f07462a3a018c02f0fae008e01881c503a6008c1b9802e80630c540178781004700bc1fb802300620d0c03c4033945a28ac3058a288063033c01783a3073e00c403a807d0dd61c24380870d00fe0c5435886b90f9200ca03fc1ed04ee07140178113212a0a7c198807f030a0bd43e18abf13ba031c8aa407f940a27fc6b989ce80fb01d401882a7019e07140178af700fa0c54089837100fe0204304862f0682071404e87bb1402273c0eb82ef16cd02760e2802f0eca283452d8e1d13c102060e28315073a0e7c12c83e5189e1eec511407f93fe1eec52a407d854e00bc57b83a3073a0e7c35886b70d721f542e880338bfe00cc0f580c080670e7c1d186b10d7217fc1ce803300fa075c1f28c4f142d00ce0f68033004624940e581af189101f635c86b70f5e09dc0e2839d073e3ba40b9825907ca313c0738a23035214e203ac2a7019e0714017807515ee01fc4c284bf00f901fe153802f15ee07141d1839d00560ffc1cf829514c23c1c73a8113062a1adc35c85d11d360e741cf83e5189e07645118367137a380c5d386871a2101d606781c5005e0e8c1cf87090e021c3403a8a0513fe26144e782991e0e268450081b519e224a203ac02f0e1a1c043758031019e061403a89dd13021f0c17c872f052a247c7b589b880eb00bc38080cf00ea0eb403ec3150d7207e203ac2ed0062061401787010e12033c13b8299052a01d418a87c30f9626c44e48e3306963c3a03ac033019e0a6414a83ff005639d401787090e1a008c0e786b70d7209f2018c0cf038a00bc01583ff006201d40b9807f01aa0ccc1a080c313d2275c03e898d05320a544d48e7502d101f61538277005e00ac1ff807d01021c7c1898f63160102060e289fd148a02748a988d880fb289c37f87090e02020451f4075838a27f4067802f0412275c03e86eb0e121c0451f8075131a02060d9808080eb0a6414a89a913860d2c03a4081948a09dc30c8ea903920a444d4407d838a27f417682a704ee00bc57b8a4d069e0dd4435884b010201f418a811314c20dc44c68a3f03663d1a040c67d0cea26a47198a3e80fb0a9c57b8a4d069e09dc1d1839d073e1ebc35886b90faa17442ff8a45147e07945204031846200c203ac2ed04ee0e8c1ce8074806307144fe8971069a05e40678277005e0e8c1ce803103360d0c1a080c31352275c51382ed0dfe01d61ba886b109638cc1578a3f03521c2479140318062101408a89e9038a27f44b8817907fe00ac04480cf005e0e741cb8bd3040a302403e8081212a0a4408081030296154c4d48d8f1996366c6c1841700ea0862067c0ff062a05bc01783a3073a0e8415387d50f9207dc0ff81750412033c11881c7035a26c4096877f0ee606c468c8b9516da11bc51641ad82e60be41be886b122e08dc385812d035908de883872f0de2274a118c333005d033e0b9802f0666071c1448283136226dc4ce89990e9e077417c8379019e219c342879484130d0401741e585f20a6c0f241c7869e0d244f94175805e0d040ff802f07460e740198023038e05d407f81ff062a00bc3ea82a70066008c0e3831507460e843bf877304621c8c53d820881930e8c1ce80c883ff0d0c01741f7805e0d0c0e280ff062a00bc1d1839d03fe08dc33a85d10c7218dc0fb82a513e908de0e289a101fe0c54017803300460d043bf81cf046107fe3bd802e81ff0714017803300461ebc07f81130ea20d0415383431e062bdc0e7823703fe268211bc02f038a044c1538af7046e1f0c0ff89b0846f00bc4d481ff8f0a08c207fc02f14c200bc07f81ff068607da07fc7af06e203fa0fbc1c51b4e261207fc02f038a074c0b787af012208dc153812d06860d045af81b101fe08c46d78d4308de26920b7c1c5005e05bc3d781d301220a9c0fb423786e2298432d41ff85060a2c5b5897e82df05bc18a802f054e1f540ff826e82df05bc017825f062a08dc153826f8eca0e8c1ce83a10efe1dcc5bb8b7916c22df45ba8ab5007a23fa12fc727013908de01781c506821ebc11b8185139e441c48a8ec5038a00bc1a1877f22ca26840d48230846f00bc0e2834113fa275c883891f06663b844f488d905120d0c4d4416f805e1dec0b741ff838a28140c28a4482df00bc38081c5062a044c6c4870d0e1200cc01181ff06861e140e7816e83ff00bc01583ff0ad6425473a8cc518d507de5af8d0883cb1bbc305872c813b0714017809d0225074e38f87210225030e06181b0838b0cf401741b18e1606b61ce83a10a4a)) (q (ReplayFast.packedGroup 6 0x1054032842f073602ac6178183184630941168649164630c40b2816103fa302427289390c0a2fba0c1c0ef186a030461980ed184a05f6324817c81d708d4075417d845a00ec07588f50ffe453a060c0e70d5e0246073809101822c020bcc247157a1a0a0bac7230e3e190a011c0230e69036e01180da82cf008c0b3416f80463f3a0b4c0231f71050e011869e822b008c3a9411380461a42081c0231cbd0406011840a806b008c01a40ff8c9249047a080ea8103008c3418753010103c607880ed185211c40508c2681df039c06080ee81e303040738c3501df2c04355809081db03045da40e79b12030661580e70ce60302075c4131c89030606080e7185204f41ea839b086a019c61780eb186a309409b8bef0c9206f406140eb826e2fbc617812518120c6406340c181822f4a073c0c10191034e27085a881932f4c04d8c26818f0f545b840c1818e03240488e2f028208fc09b8e7b0d5e2fbc6148c4f024a0302064c13d185610bc1cd80d3084e032473d8c25044201242268c2f082246848a38137024a30d46118bef181219240cf88fb09ca014c7f68b1481ab0f4c57540d38192309c6158c29081e02141ea8e7d1846309415586a718650346270855b0a2d033e1e9838a8193033c73d80c91b2a30dc615839b018e309c6128413018613940cc82451845033e064865d010a30a2066c22707b213c2064c0cd0191027604e8198819b39ec1108d95184e30dc6158c35184a39f4611852d075230ca064cd95184e2c6c61b8b17185630d46128c29073639f42078c230332088c22b84e5018f04f461740c591f237a2061c125181102b60568e148183206c60440b383fa488a04ec4e51811024665f8c368103072c01081a50e261ba203fc02306d6079a03ec0230eb61d643d44075812a34a2019c05f1f56111c12782dd07a100c635983e4805f1c94269402ba24230d2011c07d054e00c418a8023005e01d401584cb098228b43dc8a311c7e42541288af712d626fc384870d1b8228a44e985791dfe0d0c34989a500663672015c07500fa00c40118559038a00bc1ce839f0056130c2678a6106e212e41b7829d129e26245148a25189e0a2c30d80d10c5e3aac0eb8a2a805701d403e8031062a008c017802b145a1ee45188e3f212a0944063896b137e1b8426c402b80fa0a9c0188091004600bc1ce83a1073e1c2c28f84af098a2bdc24880b100fe0bdc0bf809d010203a42bc812b10321fbc48f886f189e182401580b314c6032484e82bd13c102ce153802f15ee01f40bf82f70c1200ac53185d314a900ae1ce839f04e201f401883150f720d3c51c802b190e02841ba402b80620c5403e87b9012200ac1ff83d50782325c52b878f03f6327473a80b2813b01f401880c5062902060bf849a80ff01f4018809d062901d6233807d0062024418a802300fe020426784bb00ea030424e87b914320e9c52840c180fe00bc011808100fa38fc84a80c1032a148a060c02304a200bc84a8e3f08ce00c4048807f0102133c25d807500fa0e9c2db86e1138902ce3578d2e80eb0a9c017870915ee01d40608a2280eb00bc38480750c4e18e406481a900fa00c418a839f0f7228e450c899314ae115417a828b054a38241e086af10563244745878f0931020603f807d00620c5401180b30972031c04080c3013b25643dc895c8103119c03e803101220c54040809d093a0e9c3dc8a18818f00c4011802f07420e7c3a88f08818701f41538031062a00bc3848af70186031650c87b91445030e0178725054e0e8c1d087090dd21d5c03a86270c72182406481a900fa0bdc018831500460e7c06087190f72264c52b89ef02fe0a2c70481d7054620ac755832b019a25dc2a284ac818300bc38480750c4e18e41538af700fa298c4cb8a5b0de20a2c0c1409d80fa0bdc23382a70062024418a8023005e0e741cf8a51142a05fc3dc8c4f093a182471f8af712e636c404e40b380fe119c03e82a700620244011802f07460e741d0839f09b21c7c3808a6106e21ba457b80c50e861d5c24e82f505161c64040817f0166285451a8c4f0c1218bc13c81d7149d02ce1d386fb13ca28441518455211e203c40a8907106216542ce81f4810325341d3895480ff01f401184cb096e133403f82f705f2256203fc07d00620c54011802f00fe0204384809d14a2255451a82a102fe1ee4068817d14aa2a9c4078e3f212a18244b989c5058a2bf4527408180fa00c418a802f07460e7404087b914a219d431b85d081030a9c0178af7010218dc52a409d8e121c344ec4081854e00bc57b807514a901fe1ce839f00fe18241f2407f8df601f4017807f010202cc4ac83430e62251448a8ec51c65020637d802f01020d044ee408180fa0a9c0188315005e1ee4398891d0fde020404e8a3d0286275204ec0ef00f90206153802f1292050c4ae407f8df601f4153802f00fe0204398891d0fde030457b870d13aa02744a440c180620c5403e87b9147a257404ec17f1ad5020603e82a70062008c01789dd14722564386817f01a22bdc0758a63101e20447458efd120a03c487b852b12ee141c0c5858280ff01f4018802f055a01fc51c895902fe034436d81b5018e26c44c9867d05321904361407f8df61cc448a8ec522ed01f601880910046071401780d3140a01f403f86eb0e161c2438689f713fe) (q (ReplayFast.packedGroup 6 0x1b432884451f8a1aac35381fb0d061ddc282845f07a21a547d580c98302028c064429380be169425b83d0851731941ed8c6e850f056c3d1855084ff017c2228fab14ba1a542a442318ad249da068c41101a104be0978c43046204bc00c8c8684631a9c0978bc104621aac09a8a94846304bc1188bc084fb1a546ad42318d5634bc11884250d5604bc0b384df04fa3254634841f04fe30545ac8a5d028224e40968bfa84ff04bc3558c6922162d6213ec229045e3712118c12f18f204bc5e0812f19321aac634828b18ad04be00c8231188208c40978bb6846300641188bbf0d560a5a118c6a7025e2c24222827d0cba0aa45e3827f07a60f6c118427f8d5634bc097827d0d562eec5e38287177a2c24214865d0552059c27b84f504fd0a1e20782ab177108c61438bbc825f1aac697827d0852197415491f902ce44dc27b84f5025e028413f8c64825f09f4214816709be44dc27c8445073202845868231025d0a1e1d89013090217242dc801d003e05a213fd017076109f600c827d18822edc13f8bb7226e4ad213ec29304fa0a1c34280a1012a171402f8be0850f080413e841505260a6c270913701422c3452e8141029e3144607822912720a1a150c0a118dd0a762a583d0853709f41499137053602848848b0c85370284636427d84fa2f0a14cc4930a7509f6149820104fa40945e3427d8526080402f8e4104b244245e2855b086229740a78bb31776050413e8bbd084a0f7480890ef1caa0942149c2930d56006414bc0a118cd0a5604f8090852700645df429184ee34ba146ce85177d0a2e0cf8d3c85131d34044428388620a062ad88cc84fb0f6c2078fa7055621e47138ce2822b105c08a42099aba0f420f2c099012104565a288bd208101d603a8d391bd901d603a8cc3013633aa03ac0a100e9006600c81151cfa075e3558258822b006435381e50d5609640eb813d0776313c08a41d78d56075a0f2c0190d4e0eec217809101461aac12c8c3d18de0f640eb8c65081e4a3c7d441d7803209640d4c24b1cf5006600c81a903ae09f410480190d56075c35383bb03ca091c1408c4f025a093662b8c79192a2fec1268c688503006473e827d0d5607bc59786a70101079600c8e7d1782075e00c8e7d0ca21974154827d0d5607bc0f286a703ae006435580a118de0f6420a8e7d085e31ac1408c650d5231d4841889710ee3e9414341d784fa197415480191cfa1aac0f7865103ae079621481e4825f04bc12841d78d4e006473e86ab085e0eec1408c4f03ae2ef43548283050f04b412842839786448c5e6428184fa006432e82a91cfa1a9c35581ef048e020213ec01904f739f4100c6ab1a5d064e2378041032500660b986a70776197413d844d2146022c35580190262083462783e5165e07bc7ce82eb070e08040fa8a7704fa0a241418a6f14ea19e433e869914fe2a1454386f510e109f66f28ced1b5a37dc1ac8dc484031a9c00c83bb189e04c413e80a117722f1c5db8201177909f6355813107761a9c00c8c4f18ca30f45dd8c6f18a209e611482788403103c1554019825a00620f7c27d168d006609880191782006413d844d0d56046c6348bfb073604d410040198d5604c413d844d0d4e0e6c217825102360a040508bb7178e2ecc5dc83d9003204d45e14019803205040ac90bf0f5a2f1200cc4110446067c052806903de00fc0468089049e006c02987e70fc200647288845100e225440f8593051a420c85f8ebf1d6a3e1a140c131089a19440378fb109be0e6c118cc0f1776314461e80a5082a08a4118427f814230f213ecb0901422cca13dc6ab026234ba13cc5a3083636fa137c0a11779097e12391c884b32a546c48b0d01462f02128cbf501422ec2118c2510fc5080603282310402310c60a8c57192a46dc0cf80a5083e13943fa87e104a33fbc49c424d844a3c7211bcc69012e30b20d5c809035508c601d80391a8d08660a48ea68413310c5a18b47085219440f2c16709ea13dc89581e4840b15746834201845e08946d141cf83e62d440e741ff844a2a8a0fdd1c503f507f6551828515ae216c56c41fb9ae2141436a85d683f335c408041f780e2406408041f5993231a40f78c42822b32646348c79022a32520f8c03508c602ba08acc571566310a040c06f0ca211347d88fa108b6013c2e684250d06020408a81f316a207c47c7402382ce008c2c641f1834a16442fc81cf86fe073a0f6d18918f906ce24984b3036507ae23d83b282f33e84247847f1f7a10942e6817883cf11e43be41e5848e2d720efc79f0db107667c7879f0d99075e207841119e906b632a81ac83ab194c93e41d38c9e48ca0e4c3e31521057e272815e838f0f8c26e41c597ca232c65540cb8572032a0dad0cd028215420d9d191079106c62c0844d0116428c07a9112835f15a404841838892060a0d6c4fd0201061627f838e830713f432c810081e334541b240ef979e002c5fa40ed8d6a2f92073c7831ab10306233821481572f9c0058cb8812330ac076809517a603bc07380c118660f6404880ed082a019407880ab00de11347208b1d186a009c00d80530306309411686490902108c217839b0772164c33588eb11e6220442c889d078a137c229849302021564232847c8307024422680e704ca02340a080c1186603bc61a8e4100b600a458e83d901da) (ReplayFast.packedGroup 6 0x4bc100844d005a3acc038865107ca2d4484482cd03020b5c18790a50cf6059c73a8eb724fa02ea016c12f0cba006400e8023004219f401680718cba006400e80230cea0082011c2a9173d0086354812f00fa194401081b9011e007409780190045008605f807d089204bc32880f900420c2435586770cfe01c416681590111008607c83f9017e01f409786ab0cee19fc0108f51060238ec1ca81590af202247c940f9803a10b400c80f8817f1aa400e812f0ca202fc1f284250b9a023a05fc12f0ca206fc10586ab017e09620e1c0911b2102fe0e181bf037202fc03e81590d562d44224865108122d2c0eb818106061a6467241d7825e429483741c380fa06e40df80bf0d5604bc328820b0892007400c80211ea23b5c73a8eb70d322a0467e8e1b1b9e07fc6f741bf825e01f40dc801d003219dc011cb3f004506e613d812e81f31aac03a407d8d5201f205dc6e908be116c26c407d803a04bc03e83e50ca202ec212808f848e1a0a03ec12f01761aac03e8247025e1944105801d003206e403a407d80fa03e409786510176082c00e86ab003201d41238651238e023c18483010041023e22c82cd072a0ad43918a81174502261b18721089a1a640478ce506123d4203ec12f0ca202ec10586ab011234bc037844d03720964851867f00f906e6045844d0d3239d48528f111ea102260978247011102fe123812e81131aac05d80f9238e1944097820b003a035c00c808903020adc7a8807503de096429e82b48113471c852807504b202240c580bf0499060618182cc81f33b5c09786510176082c00e86ab003203e403a844d0116280c7ed8b2082e30a8470840f9825e194405d820b003a1aac00c8075089a091c76b81bf00421ce416640d787a62a4462740bb825e39f405d40bf817e035c3fc8acc81771aac05d801d003201d40f78259089a060205dc6790cee006400e86ab025e172c2dd865100ea07bc12c844d02ce428c7d682b501760adc1a240d795ce2b943d88ae281771134521876106420b7c1348484803b1a9c00e40718d962d441848e3d1999007609786ab003a39f4597401d8d560074214812f01ae111432880f902e204bc00e86ab00e2194405d820b04b102ee09780f9017505c674a8a9281f30b8c222865105ce47e468286ab04d502ee2e580d71c3e3a5407c4071826a0076097824701ae194400e86ab02e201c434182a70f0a1ddc05d81dd095613ec6708f6704220b2a05dc651025e091c34187770f0a0a9c06b82d70dd213ec05d41718d5600740978071038605c2038c42d0d5609640388579003901c6355801d025e091c06b865100e206e434182a70f0a1ddc0eb81dd857a1ba20ebc445095613ec2a78f670a9a009414e41b98372070e73e812e837304bc03886ab003a05c65978d2f23f2008a038c42d0d560964355842d003a0fe46978f930d323eaa00ec12f1cfa1aac597817100e2007435484450402017c0dc86cb051106e68fc844503030e1c577401d825e007473e86ab052500760978e7d02e21aac038801d0d52093205dc6511d2a3d9a038c12f048e035c3288071024a3f1415e85010a062cbc7d6912b03010076355812f048e05c4354865101761a0c3c28777037e00747e2850508be33841648e7f005b0d04010401d803a00b442881cb16a2422205dc6750d560afc0b8812f048e1aa40eb8fc50b961aac0ee80bb058607f40e181b903e607c2161ced70e820d141688761064107760ee812e857f04dc102c12d04b1077673e8d2e83af007401686c5109105c633d8170837f3b5c792802082e305c409782b7057e19dc35582a703ae10b412380d7088a077439086990d2608140df8b510422372c1fe80d9050b046c12c42058e4211147a88e8307a212a425182e90f421ba20eec6ab085a096409782470d5605c43288445054e0adc16686771ea20b0421681dc83fb2a8c1618a7905ba07f414287f90f7a2b6a0eec2a7088a0b120b8c6770d5610b40978247088a42940108171061208440ee8d3682e308143288445054e1aac0978677048e0084354834514860b34216817104b10b365a881f3042238f40ee86a4840b1aac216829282e304bc123811b0d520d1452186ab0cee008416690a503ae1094216844502e239d434a85a507a60814161824c85bb0b742ae85671be90b766fd85611be509363b88c74840b3084126820485a73f5481e82e883af10b409681d681771a6405d875a83e301bc02f81f102cd0b365018ce1097a0702149c2931a5d0b2e00e802d03950b2622f845b09ad0b1e06c80348527017c2228e750d2a0a4a162caef1a5d0a76222869305390b0e55c87f915f61ed456842c18e4a479215ec44523f222b213fc27f0b490ad60458f9c85430a845e3420599fe081468042b189ce2f320dbd137160105be2b18c2e825f04bc09e86a702de04bc0db81a918f106de0b7812f026e2fec64c8c951886168c5a2887d104e1aac0fa8c6918ae088c0db42af8b460452155c0af006905be097813d02dd0a96024901284ff12c41e841818f0a1a0a0b7c12f085a006409b86a9030205bc353827f19122fe46498c130ace06a4151cc4f16e231da13fc12f030210b4328806d0892040409886ab04fe032214dc56923d507ee1e988e8830304bc00c813103020244355921e830304bc09291a10036092c73d8131085a))))) (q (q (q (ReplayFast.packedGroup 6 0x124c0c38c05195e0a0c60f4187a212442c52e81410a0e12340968fab05aa02bc2498433030e07e4323824f23ea0f742d285dd210223e447e88c703b22f1462d8c19045a41320fcccad183a0a0460141878a0e44240fc8d5a80c73eac1ee80630b49039633980e482e305c411840e581ca0a9c0ff8187051e02545f38bd70c9208b4358809517ce2c04158812d03222f3a15dc6b105610a3e5808baf1792046c5d986b1179a04b43b58bb1057600945e241c1813230ca012c1c10049061e00c81fe81cb19cc07241718ad205c458e83dd1eee13f41474171888615640978f3d01760f747bb879b051d03961538b0101ca1a1401240e5830e025420881710d6a2f9c17a8bd501ca155435c8bcf17ae119c15882b5845a0ad217ac647007608d472382f38ed60bc20b8c187012a0b945e88be30ab62c042088be502e22f9c32380eb17aa08e40968bcf17ae08b40c881bb056216044d340eb807608d40754171812a0b945e88fdd179e0f74548809517ae193c1208be309c2156c5808389013e1a142088bd50d6e0ac4114878f037617bc0c689b5133e42340b889ae85e31ae41584187854e1a14580802516022ebc5e282e517660f740c382ef825a2ec20c3c14b09c2156c2198411014a42fc4668919103a208c2498467118a2ab45e685810d6e13545e48023030e25ba172c11b16010b7e35b82b084570f2c0fb40bd87ba02f20f5ca5d088e017c03781ea83f33eac885844700de1ad485681e903f107ae0f58288815f111c02f806f21de0f441ef90ad0bb607a43718d71020202bc1d7803483f335c47d841f7884a17240fb41eb85ca03741e88601063607e2031c3dd009a122455583b6804b0094031415b87ba07aa031c3dd08862a0c25285791eee0f2c00d80631f3e18041da86dd07f249942a6815b0f4e4a4c07a8f38804b0f7c2218a83094a15e41e58063004a056c6ee82d281a308ac3b58f4d11e239a406841f79f7a07da05ec5a500be01bc024900d220a357405e8a5c850f0f7487741d98862156c8d74025888615e454184a524ca006c01286971a91070622481c107ba0f2a0e0c3dd038211142bc84a51eee0a1c2fb80f503b22e3a147c8430d024412083c107051e04c42198411185215a416f800b18a631dc3278a5d028204946088ec3112a0b8487782ed87a64782175c2e121dd0b9e2ad8a5d028242fc466881f0926226c12f90ee85c7421476142e1888e017c25484a505110a3e083828f02620b7e5ed809918510a3e64191370032320463b839b085e04c40d78c530c9201ac71784110d5e313c274828f20d507b682f82651a09041e5de81ed054e027c04a8c29187e2f6c0838c810d6a0b7c641803b082231fc17080770452314a170c4330fea1fdc4488897119631f42ad84e103420f4c8a090d4820f0b7c641803b082208d41708c7f00ee1ff44798f4d020d0b8611a864700761044075d00501d50b7e00c86af190231fc0be8c52851f31f42728161182107b60f68bbd013e04b461441ed851e2ef411c82a7012a30a45fb8b3918a62f6c82f8c830c9e07b435a86b91902321416ec22d032107b6153823916722f6c82f8c830c9e019463f81ed19021adc642856705ba31dc06b839b11da13a444a8c7d11021f9483742dda212442c02f844718fa47d43c78b1883db193c01c8065082245447af87f50b26197c2468c77119607b216cc0a50082139408a8b45124605dc53e426b846a496c13542d787b213a2166c6a305971fd48a842c98ab6138406a40bd817a00d2126c7f704990b1e72591b6858b1b0c00c86c0858700ec41442bd87aa449215dc14b217e230406842b7882610bc1ea91a323290ad63b591b703221fec1f892b0853b1a8c475927a84af095c3858ffa8537139405290bf1d3e146405b80b906f60bc443188130ea90a661c3838105d10a5e1e69133058d034e2ad80d2852713942708d7484f700ec117807684d71fd48a7421d87ba087212fc3d30341093644b81a0848f02845e440d59086035487e416f8ab605ba062c49720d5005e21e80170189088e1e983c4842321cc10e420b81422f12100c297177d06f60de8c7283ff4adc5e541fd845242f20f9cc3701322fa20f8c09f1851077e04f8bd283bb193c1298b4d1575075e8428ba883ab111c02f8561087a1e3c44e88951622240444885dd1eba0f441f88298837f0f4c10e8272837b02845e541b98c9e2ee20c0d0c9236905e61ed8bc682e31eac3d282d10da21d0200cc6a70031059e2bb9278825f141c14d40ff882e410207cc4112105039e22481de817f088c296402d80d200b205dc44305b1023e1d58178811308ac07f40818852039a03ec5bb03a901d60208a1e80e301b4565402d873206f2011c06708d5008620f8aa080331aa400c401d851a321a00cc12f1cfa197400c801d0046008401682010cfa04bc355865d0032007401181ef010100b6355802d089201c432e8019003a008c010812f0ca201d4037807d02e219f433d81ad020213ec04481f316a2023c3c286e924fa17e475b837f214a39d2047c2d705ce0842044c3e515023d4412c8eb7057501f67828eb304bd00b60978e7d025e091c03e86ab005a006400e8075089a04bc355865d0032007401180210ca22d44040908905ae0b3203ec65d0032007401180210cfa197400c801d004600843bb87850d56) (ReplayFast.packedGroup 6 0x194697808f18e2191c1428c0f09ca0964057906f221247340ac801b18ce093c1cd814d20b205f447c85e3187a3d6c637878d0b8e15e41f18e79076902be6398bbb1a5e31c41428c0f09ca0964032841118da156c096825100b2319c1cd8ad302fa396c45b8c3d07a60f6428a8c6f08ce469a047c00918ca34bc5dd806518e610cc2088259015e112c837910902b24734758805318ce0e6c0688c0f09ca023c1288039014a314410787ff10461fac10b8f3a811f303c272910918ce0e6c8e6824f16663144710808f187903461b280a8815f002463282591a5e2eec6398433082231b42ad84e101a2303c0578c67073604b41288c510c9e3fe40dd88b70452145461e84671f4102be2ad82590a0e3eac52e814102a63f741288e55015d0346270855b04b210440a78a5d18ce0e6c6288b4d1ff2225c45b81d90a2a041463740c1809e43842e784b1076901de8e680f10151016621882e68077111c02f827d1ce900361ee815b03ee210a004c10701ca19cc0718411054e0024217800d00321134132808d028200ec048809f17922ee4324805917663b0c45b815f0d62144a02cc019013e2f245dc864900d60994226808d082205840fc9189112a1abc02bc09f178e0f64910403b84ca1134046801908224174357814f00b200ec5a98cad1956316c32480eb188e08e482f403b80ca1abc132844d011a053c82e91f5028200641cd803b047207b482f864505ae2d5a01dc065085e0e6c2088057018200ec35186490fea0fcc8a8881f148d00ee2088cb318960f6401d8229049a01da060cc5f1876317401d823507b209348a7405997662f14034855b0369003600480e3001a002c756400d801210bc1cd80e308220a9c08d80c1001a307c27280591972318409686a3045a034c602405989ca10bc2838059189a1ad406b8fa10d6e119c4658c210b51016601d842f0822318411480770fee225c35b86b5197a32d41ec80f8801b038c153800d11960e6c20891f500b23064656925b0fea316c1168f3b025a2ffa02cc39b082203440278239025a061c02c83e30406171c79b81a302ea197c1da826307ea3e7202cc55b00ca0e6c02c83d918ba32cc116821e830f303460e8bed1ff208b4069c7f51e7503462ad80650822034c0688c3b18963fe411687f5043e00dc8a740d1882200ec0be80d118bd05f601d826a81a7302c6068c1d00763fe416540598ab6396c69184e880af302c6068c1b02fa3072006c0e3054e232c032842f0736038c03d8411054e47d400686b5038a0f6462d864f20d61adc8f8400da3ea10bc35a800d01ae3e8423380d2801b156c1cd8411001a3fe43fa889503b2312401d9134801b156c032842f073610445948b25181a317461d85e307b2076401d906b112e227444a864b0c9a1fdc45c881d0fd2220435b80770c4245f47e08c630c461bb4006805700b2125439486cf219a447c7c640d19ff207f2060cbcb1766061c5e4818b07362f2c92d88b7112a10442ad81d9178e2ee40688bb70d7215540608bcc81a3034479441879766061c0c5c8cb1789061e034839b0d6a2f1c1ec8087837213a2004c0e3177e002414a8019191e1044717905d0282053c1498c1318aa08b449c812d17f100265df91f31922061c609829501c60a9c1c48087191e31540c68c41009e08e4004855b1196322a004c22d0c8e019410f8009133e269c723818b032a1dac4b08eb51285087e32384e524b6033c72d418d8c8e104401d823501d6391c646876b0d72324a043c4e518aa193c04386b501ae3e8435b84671926159c2d4408784820e242728b3f0822141c620803b045201dc3fe87f5107a3b0c7668f7d02820c5c1278e63010e04b435b91cd053e016c5fc86b518423a041bf83830319061e5df811b0529038e339818705ca0a3407185670575038e580842f07360064208828f00ca02545e88be709ca0e245eb822d0c921a8c44987f5116e087c79d91510c420c5c5e7803b0eca038c5ea428f975e2ecc03386af036b139400c8bc9085e0e6c2088bc707b203120d9c8b70d462f5a0c3c41123e60b940c381ff0366007404a8bd117ce0a3c2ac856708a2156c1588be3036a1ae45f241b587361394032864707e6207c0a688f91106178c5838fc10d120034249878d03690a3e1cd925b116e225404a841103b218841798be48367061c8f9801d012a2f4435a8be5051e13945858b0f0736019420885e307b2076483585a9112e2254325864d0c9e22e440e88810c4245f41e186f7001a115444690cd1f1a218c1bd4187a3e610445e58baf177e2ecc03384e5030e2f240a6888316b62f1c0d9856705e106ce5d7841100ce13940a6888316b62f1c47c839b004620fc40286471602015472d83d31772097492080830d1a2edc0a0814b0f1a080c2aa85c7178a06cc2bc8550830f2f2c8f98187051f159c16f4187977e2ebc208818705071ad45e341d987b247820c3cb5b07b2418a072c10701ca02f408380e5226e041c07282a703b2061a140cbc900062ed20c3c18707ba0baa0ecc10701ca017c8e780e5054e061c756818704620484219828107ba07640018bb518622fbc61284e100722b848a84281830e08c41ee85a521de177424981f90d6e3eac2708513049e1e3c34741f9978a027c61841d996562f220c3c507221212348858fab14ba0b540a0812d015e)) (q (ReplayFast.packedGroup 6 0x626096818882eb05d40878188831704d400c818b221607fc35b82b1024203c4892840083170e24207818d031600641c4840f1f5604b412786b702fa30840c78195194203446544195a3ea064a0c7cbff01a2301a0c6c389081e44240c5c12d031202545f08bd1153e2f3a0c4cbc317662a7c5d8418788622f8a0becc1f194e38046024175983a32947008c0282e330946118043186503b61188e7d01da30c45f78c2309c20abc09f4161980a002c5fc40ed81322f3c0c480ec815702ac647415b9baa22dc34e4153985e027c5e14143981202645e8411387a6433c648410ba19e2c02083c1631655036e06d8282820b2f140878cac81f34ad45db401d87aa0072078c18f176103ae43a8b4481d3191c207839909ca496c47588b7245e199a05ec10f017903965e1810f1949038e071810f0d722f1a071c6b91965036e04a80ec81ab322c5ff82bd196100c632784e8804300c409e802080630084003803101a70214057405da4b622dc5c54031804202bc00c8007037e01745fa803118da001c0108c6b026240cc613405d804201148d04031804202bc0108007024a303c8d0803100360f4c4748272806331ac01080072342006c022904724b22fd2010c259000e342409a801918e62eec0038c6b1a5e0174636855b09c2008463a878f00620f4c13985a521de3eac2ee8493049e1a3a018cc6b003231cc0038065073213a43278c508043001c1d280210d660a2a010cc6b003231cc02e8c6d09c2156c6978bbb000e00840c982508043006463980b101ee034c0108117181d00862c0855b003231cc0b9800700ca2cc459683a507320084236846909d2192c3268907101e03a40188a6881a713842ad8433000e01945988b2d081e0e6452e8141029e303c010846d08d247842748897112a192c327864d103a2244446810b0a7e218c28d405d9a5e10cc00383a52212205c02e8c75224a04b45fa405d9a5e41bc02e8053000e0e94884881718ce375c0ac844b16660a9c2bd8391222603dc1288fa51c0221d460788811f5e1e1a01dc01923f200ea068c1d50c5501867d5844b0cbe2aac93840378ae613cc932869b00c200da056c05f088e297414480dd0412036a040c76b01f20fbc3334009847a080c81185c31ea1001e004800718d604f40048259000e497a031c22b052d015e39f81c6802701bc27991cd02860b6a004c007001231ec09e8009000e31ec5de813503e10026003800900c604f4003800900c60a9c0098019026a0244068806f089a1abc069839b085e027c7208b0917922f1c5dc805308260f64035864901aa2ec404081f900ae158c90e8895032e41ac5d98881176e137c1e2848b213e124c05640d5803204d404880d3013e2f240688bb90c92104c1cd86af02462ecc04081f900ae49a444a40d3826a07440484013800e002403180d101a602440098eac81a7001c004813500c502f604a8be680c7018c3398019194a104c5e18095013e2f846178e2f20ba05040a78ca1182e3164275822d127202f2031c673194e3224217839b054e2f0c0328415012a027c5f08c2f00c6329462c864f0d6a328c1ec811b182e232c65084eb20d61adc610406399122f0c04f8c2f012a2f8420a8065194e0e6c323806319460f642f18c59045a0f1c12791cd1942377c79d80bd825a2ff2031cca70c8e32245e1809f185e02545f0841507360a9c62c822d1196328408d8c1703762e345fe88eb1532090a004c009000e0a9405e8131003f30bc04c8be08013001c004913701a50026153800700c60354072800901c601bc22391f9003d038e0ef80e280130024072c0e3026a2c041d885931eca039465c8c051ebe3182072cb2b00062fbc7af8c2481c72c245d7806f088e038c00f8bc881c72f2c32e81350501035603d800701a7018c068c1351601023e5d782811795018e031808f226e2f82031cbc3082a018c65280d117fa023c5f08c59013e2974617814102b2053c6508c170bde08a441c8c4481a3018c7ee8ca480c7329c5e1841500c62ff404a8be1000630bc884910b1942316452e82cf182d018e047806317c1023e04a8bc28103108c037818309e611342b98f3d0a82195c24090070ef21e047b484a1004e153471d8112807710a4223806f09e602040e68037035a04047de816503ce1e9a01bc5732279007e80983dd0762120400f85c917d50026240901307ba0ec42bf801f001100be34191c705823ef2004c5b90b921204212802f0eea405a003c41100123194047801918e2001c21380af024a303c03484e5006e319c1cd842f1cf60884628864907e6207c09b914717ea30f40528f81007e067c0a08b1e806f00ec05740078012023c00c8c7108222eec1428c0f09ca34bc12c803722124734633824f073610bc628822d0c921a8c003403780122eec632808f050a303c2728065003231c42088c6d0862156c0688c670736314411686490d4641ac3fa83d3229e00dc1c540d18012023c632803b1a5d001e58a87f5000e453a047c00918ca0a9c639808f009202bc73d8221024a303c03491a118e2034463680d318ce0e6c10f8131035d034e32384e51cf60884219841114ba44240a081711d8603544758a9881a310442198049234231c432380691cf608842ad82c9043e164c1cd8b7b18ce0b8c47540af82620322047c00918e610cc63284111776) (ReplayFast.packedGroup 6 0xe941cc803101223ab401491ef160207e404f808b089a09942b18bc916122efc138808d177201ac32482b720d62edc2758239176618940ae4029803a008401980311d5a0244153803b08922c0404f8e410116375c1328bc91612006c014808d02ca3fc45dc86af178e010c5db8239016500ce01d803304ee02140648131010d00ce0438125010e04f409b801d08661a1401d8399006601ec04c802b003e050c06a8bef0c8e139401688b708a203fa019c087004204f409b801d08661a142078399013a191c02e800b00c2025401980911826058490e8c8a806710cc52e844700be0a2406e803321de24041e991be80c30174030809c80bb0274043813d026e00741cc801f02862f4c5e7856900b901860438021027a04dc00e86850732002c03083d308a2433c6448c1300ba0582030c021003a002c3238087027a04dc2198685016a191c0438021027a04dc153843300c2129405580332336399205acc89182600b40b040619f5629748fc806104c23fc2055cc45181600b45f8409d810e008409e8137003a1a1401d8c3517ce02ac6018ca5183a15a40eb409582de08c4650408780760024684808704ee00c2004c03b0012014613b8d0880770064028808f007604f4653403b803200ec028808f19220f5404a81af026e30140928b71183d025600c80510262023e0de8277003a3ab2028c08f027a0142047c051007604d4043405180a20494028803b011e024404c80a3004204dc04a800b07aa03bc5f08143035e2dc204ac03b074a32246098bf9035e1ad4151408f8262014600c803b081e0e94043800900a209dc0508d2f040209c45e18077178a13840d08897169a2ee203bc14f00ed021e0488259160202d40e8405180761974154840f074a0e640048277014234bc0f7827117862ecc0348051010e2f12028c44b02b2375c0718eb1053100ee00c805100762fa404d801d03e500ee028803b003201ec02f81370262301461b80a3027a29742e28141024a15a45d48c1e80a300ec09e8051012a023c04a8051086600ec2078399014639f40928c23013a309204ac1310075023e0518c2e80a300ec00c8021003a0144047813701da007a047c42d088e017c09282e124fe07aa028c03b026e0074010901b024a006c47483d3011e02640288143003e2f3c272856903250146010803b2036006c47483d3088612941e89023024a04dc00e8433085a01b420783991f5603140f486b70202014426f845320d6225c32788b918b22fcc5c58c0c811f30bc2da8bee807700c413b803b04b101468f5812f170500ee0188277003206f409a803104ee02846978fab14ba2f0c884824f029e2f148fa855b00a20f4c1ed90ef0b4a0a8424985dd0d6600ea028c03104ee02846979109178a2f0c52e814f176601a41cc808680771a3c3c78cd4806300740108007054e00ec0188051011e2c0401e805123f2111c02f809f03f244dc7d5853d184a30d42188c37049e0984324822d02c62c9c1e98c3321de169416985f1094617741c2873f0ef2240c35c8c231872457411c8aa280a32c0400c805117962f142078fab0d6e093c28980d10d6a05e2028cb010032103c04f81f91d5a3eac12786b71872034435a9204806300ec00e8021000e00c4028808f960201ec89b808e80a3007458080070042007401d8031081e0e6404f81f9226e30946178c350862156c270809520760f4c581403180622f0c5808bc509c208c400c8d0b1796103c1cc8bb900d6193c6ea90c9112a23141769140806300c41ed809f027d00c6032801907323ab404f81f9184a00c4617403b803a008400382a700a206dc01d8b0100f6017c04781fb020d00ee01d8b0080a300740108007054e01441e9810a81ab30dc604925b1869014602881b7012b041c5da8099011d014604a81530032129422183a5160201bc8fc805f219e463c06a83d103b63eac6eb8f63215a01843718051055503561208019094a110c20791f900be463c06f83d10bba3ab47d58f630866093c856838505721b7435b91570a2604bc1a288ed0eca225c44e88b91202145c1f8868a812b498c580401d826200260048021000e0a9c09a80d5003a0e2420780e301aa0e2404a812d02362f845e88e01179d03561c4840f1196035407280db020a0f54071812d01b1035606a86b51a05038e08d818881ab1adc465812d184200648f78389081e046c0be80e308a6225c44a80d51942305c2758b4d18b103560ca80d51baa2fca071cc89182638045fc40db977e043c64740d9821e300c7028c8e8013008400382a702620022062c06900d6303205ec435030d002609a80c508a2113c1ed840f074a0e6406c80091cda036c0728105017a2f245d78067025a03c423786af03fe191c179874680130e9406283db089e114406c83d302a223a4096805301e2002407280e3056202f45e48bc717661dac2f980e903fd00261cc80f917862ebc5e38bb308de2e2c033800881f30e64032809517c22f945e8846f1716002600484e5014a22dc45d80f90356045206cc3d3071201bc884910b00be3eac52e848d025a43bc2d28261028203ec24980d902ea081c39f85f1242a069c028803482eb05ec6518c01119a306a062c1350316103c1cc80e5031a0414218855b09c205d455b8bc9175e019c06241758712442c0968174831b0e248848151156e))) (q (q (ReplayFast.packedGroup 6 0x414c03f40c98192033604f81568193032404a808d010e016420c8649019a023c2f984a500ba167c5a2887d11e64a9c01d8f7f030a05044918060819b11bc1cc8419153a21d445b8b45042a167c01d86b900b903260218cc90029031e79a8e8c818308b402c40bf8c92016205ec4930445018e0a280628177027c00a401182963b4c7dd8011100102d639280c0815b01bc05640a38832028a059c439248d01d62378074815f107401140a3873211040338647014502ae04980308147222c82140a184520b1c7a540918432024204fc095021e0232031c14900c5001e00381f4813b001c11b409b800e477a04cc007168d02560038c9a8123001c6cb408f800e325a046c00718f102260038d8c810f001c5fd4081800e327203fc0071be901e60038d6c80c7001c6bb4061800e305202ec0071931016e0038d9880b3001c62b4053800e3722028c0071b01012e0038c868087001c64a403b800e327a019c007185900c60038c688057001c621401f800e35fa00ec00717bd00560038bc0802711bc16c4009809618b489640078026002400a8007026209ba00ac013001209b400340138012001c050802b0012001c0098bc3002a028c09a8090802700ac00a801f1796004c5e284e10ab62efc5dc842f07360074004800704ee104c0358649053a41ac3b583d9179a1ab4150401f8056004c5e28009000e00545df80a301222ee400e864709c210bc1cd8009000e09dc209806b04a60774066829d03022f3415087650719004e00a802b0012001c13b8d2f014602440ac91cd08963ac400f8bc308460b6c0098f44803f005400480070146024413b802b1a5e41bc029801b004e112c0ac8eb1239a375c5df842f07362c140f78e95003a00c42ac8567179a3d0c0d880fb01ee01dc03f825117662ee473c801f11f62eda018c0150012001c051809104ee00ac697906f00362efc217839b003a104c08d8bb300d213945dc82270c921a8c067906a805700540048007014604c4048401f8aa6154427d802a802b00240038277002a34bc004800704ee02ba00ac01d1f56093c00f801510e62f1c5dc8089176e013c0189013178500c6018801f0012001c13b825914ba053c5d98bc500b20bba00ac01f0012001c13b801d0cba2f2c35e8031003e2f1452e8009000e09dc12c814f176613ac03484311f56093c0a0801d08260f7c2d285dd210248dc47c8015103a3f9a00fcfab04fa007a018cfab049e002400380a304ee00748848bb5084e00c49058c250112451c611403187be084200fc009000e09dc00e865d003e1af2015c4fd018100a6240842300de112c2799007213e1d943228e46804313ec0b3401d8012001c00e80210146028404881311791008600e8009000e028c04881310012001c0508bbd005600848328bc2804300240038021014200ac00e8019011e028c048839b23e610440148031178e178c5dc806b1e5500c60048007014207245de402b8012001c01080a1003a006404791f3176e00ac5e380bf177100ae0048007014200ac8c28bbc80570024003802101422edc00e8019011e028c048839b23e62f0c208802903322ee2014c009000e09dc69780a100321384272820b00ee2eca010c009003a31dc0d4801d001200a45df401d8012001c00e8255004206a400e8009000e09dc86d4021803a00241488006803b00240038021003a00ac0999210805700740048007242200740158cad0042329409581191806016460e402b8012001c00e91092421007601082a90056006402484ed003900ae010802b001209d4003402b804239f40048c7b005631f40038019190610cc61f8c531212142441e85dd113a097c2d2402b8012001c884826c80430024003824700420064004800704ee0872014c0a1000d0086004826f000d007e1ef88430c4e169200ec3dd21de128c7ee842500be111c037806307690026014809b005200740f28009027a00c2004c02900f6010c00f8029013600241ed80430052070401086af00650026014809b008600240148435081e026409b8bef1f4a21e444c802b012a114a015c0290132010c0108009026e2fbc7d28879113221f44798091006600ac20780511866167c0408c390f3a02ec01d83f9121901460148099008602442f980328077010c0158029013205c2019c043005201ec01981f2805700a403d803b0056010e014809b00390026014807b00122c02014c043005200ec13b80d2808700ec0288029805204f402e804300520074010803b081e0e941cc809500b62f9c5e98be1017a2f8c2708137179e06cc34e405ba26e390471786af012204dc02d8c4f07ca04940b58e7105a203f43588583158e05fc534405d808600a400e80330076103c1cc8caf186e32e42188137027a31846028ca700d6192490c4043804200a4153801d026e04f4021805d00f22f745f08bcf07aa06bc0304079889204f409b823f00760e9409282651c8238bc357808b00360594073807906420fec68286b11fe20e1414f8303061e0c441a282570f161b4c30180f30d4901760218021005204f409b801d226e2f4c5f0805d179e15a4030cb71024a2f42021c029027a04dc00e8033008630146538125077606bc0638c1e80bb0f6c2f98be4808732445f4811300be04948238137027a307c0a08c051036329a014c2a7003a0084019803b081e) (ReplayFast.packedGroup 6 0x8e09680868043003c00c809500b2018400a80310466007420e8099054e15dc011824f04ce09a401380870912037c7eb8ff50e7a015c26b802102b20962010c03100320254010879d0aee0a9c2308e7909fa3e6c05a85930056001c161402780421e742bb84e50032025420e82a7236e24e43fe8141107a11847bf8e79248213f405a802a8047003c00c809500c2139400a80310466007420e844b0046021c8a189388047003c00e844b01320a9c244804d1c5a022c73a81651fe23f5c01380ca803f003c00a8019012a00c4119801d00862bc454a803b022e021c05f81908037003c00e844b04ca48fc02c800f0086018400e905d0066004400a8019012a1ac401d876b018e057a008c0110ce600c2008c0d1054e0264038805d0032025413b8043002200ac00385a100b2025420e8829007e01b2008c00f054e026400c8095003a01bc213818300b21924113801100763de44788e6902be0184081865701b100460078019012a007402c864900de109c0c18099054e16f4024841d15e2008403085cf21c23e6c2438f8f098e12c40438e1524fa163c2fc8f7f014a3fc40a090cd1742208479780cc80030e6c02484270022023c02184e501320a9c03480810872007c04a841d15a6191c0a68807116e006c1f992b3110623e4907803b103e1d942ac90bf1d3e05040bb83171fa6100c000803f0056008c05e85bc8047003c21c801d089601bc04c82a70aa21a5c3c68d3f0d12178c02e401f801e020421c801d0ce600c40248427089601bc04c82a7035a0ea402e85e300aa0164284802b0b9a435c00f8f8e8023003c00e8043014a14ac0a390212002157c0088ba910420f9c20e8031011a240446680950926006404083a900ba0a1c02580b300b10046339808d010e105c04786e700c1003e008800f027a010a00fc07d034a16ec10985fb039e072a00dc41d09ca40540af400f802204c401b8051001e19cc044400f81c6003c028801b0c8e107403681251812029427280370882019c1cc804108de008c42c80a3101a21d400f80b9168a08ec15685930b3e0e4c02d405180da003c01b80e301b6139405281450212208c00d80af073219cc046400f826e021c0198051024a018c09b809b01c6193c12e84411042207c41e88030106023c007815b04363e5c046405180a2023c09280370abe19cc03c8ee300a501b609b8086808b066402c40378262027200dc09500b201fc0558081002200dc220864f013a406c00d8045010e0374061808d073201b2061c64f0882004401b8089038623a41e9802d01850376019839b0c9e1104046806d882e01b406dc12500c102ae0088fa3006e0272008c011002902867d2887b1cd2202c43a8e49008211bc20b8b71005a193c14d407b875201742f18e7b00ab092402c8509005500de00880da804b13848d54011802201ec043812d02d900460ab8011006e0064040808d00aa00ac09a802480ab00640408a9103920f4c1ee805900ba012c12e864f00aa14c2012c0a10085004607280e301ba00dc0558095011a108400883e3234e1ae402c8467056a00ea008c03701c60254046864708420a9c22080e7004a023c08d80610022097402c40e781c6025402e804b0bc6039c08d806081cf0e6c210844100ce1394011923710462ac2071c07f010100de055810f012a039403d80ab01c62e9c01b8fa510ea220489d844108360e64033804b01ce2164327805881c7038c1d28c4f01ca039c02e80370882106c1cc806700b20974327905910b2183407540e789ca13840308151011d039609a804281c71ad405540dd80560286050805881ab15e417480f502aa129c26d84d50336154439b84910dbe078201bc3a5006e0202001c09500060202005c0810016012a069c9091c9609ea03fc019012a034c01b812d00fe038c07280dd054e010c043802509ca00e402580d500b1038e069812d01c501fe03f806081c7037403f80611dbe037495080dd0842038a072c13501a5038e7e1808e81bb034c06dc131002901fe03d80db00e634bc06d801915921ac406d916101b6034c08e8117008601fc04340db81a6046400a40d99f1e396487040d588420e6c21d82cc80ff01fc01d40d382ae00dc00a8049084e2eac04e409f874e386201bc019006e01cc03d8d2f006e027c0ab80368193412c02c40378192005409580368193023400c80c9013903362bb879d0fbd032600a80cd012a1abc01b813907321064019804300ba01842cf86b10076057c45f88b711e64a9c1f780c8819b005408f8036819313943518058806f006401b40938be61dac356825a806f023404a8037012600dc0668030806f005401b80d0812f04640304037806e025c0184037806e0324068c1310065032609e80430192033e358803a8193021c2b5876b0b2e02463578d0280ff192416e406d80ce13940a28e6a806f00dc039808d1a12023404a803700e601ec0878b00806f01fc00a8087012a023401585a70732106401b8043168a21f44798b8900b100de02c8649026610ac036807b0066049c0308037011e10fc90e406380c6024203fc07f00e60324687407f81920054043813d00860164018808d012a1924113807f0be601742cf8f6c80ff02341cc8095083200c4047807f087e138402e829d0d5a1dac01d407f8c92105c1cc859f168a21f443a88f3153a)) (q (ReplayFast.packedGroup 6 0x4f400a800b011a058c0018011011e0004006812300c100461e9800fa19e0242006c005012a001c0048001027a000c00a80c1007a453c3fa87fd11e6058c1e9842100b219245c68e6f0096383c02e400b800204ec000813d002a001404a80090182021c2108f3b0fea392401c8001005204a404d400782e6096409e8000800b05cc0008005027a0962002c005001200640b9800b00be111c120800108521e240378099054e11e42418169005e162c13f4005800e000409d800108521e240948061003202040438005200e023a004c00f003900163c7843d0aca0fa2000c00f000a025400e8001011a021402180590012021c237800d00222d1443d8e69026200cc009869d1c320184047803b24c61ac40054011801e0074000808d000a021402180590012021c00680950b3e01743578131001e020400e80330016056c8c7808e801b003c046846f012a00740428015017608b401980a70006167c357805c8013003c002809500b21924035801d000202340428043082e002409b80150176058c01e822d00660f4c0018e0f229e012c3fe87f50ff646244798e69011e1ac4049803b013e19ba004c00f012a023400e80850012058c0084009801e02340048033003a0f4c627805f088e433c87784a9001a047c144400d801e0074042913700050026007801d011a021409580ba800b0024011800f000a023c00e8019054e0024465800d00ee0182006c00f00320204000808d008600140478009001a012c21c80a107a6008405284e5008211bc058801d02b215e420b8099054e473468a801701aa223c02c80e1041e203405b401781f63d52006c00f22120072004c00f003a0014047844b003202040218001011a105c1cc806f00660024237800d002e018403484e50026164c12c842d00b2193c125801b0202194c00f856b00761acc02e85a30056011c01084a500be0f44814863303450086046804b189e10e4050401f801e13940348417073200745c58b71116e0f4c42c90cf0872012a00dc00f0032020400e84090eca1dfc95982c50872463c0254017801e010c00e8001011a00140478033001200340928258801b006400590cf07a63e9443a887b1c92202c734807524c60182004c00f003a0014047844b00320004046808700b2003400584a500be433c8c783d107a601740ed8137002a090400482790055003609b8258800b00040218005010e01640088017000e003c035808d07320064040843d082e1384327888911f20fcc463801d004a1ad40a0910300ba29742f1804a800b0064040804309c200040468005002a01646ea87f5116e46dc07f82250aba00c4003c6b70075001673e8001011a010c00c8081087a138420b83990056001400380450061001e0078019010210f4046801d0016016408c86b50c9e0184627802c800b003c00c8081087a105c1cc801d14ba01640a0815b0c9e00cc7c18096800300040188005010e010c003809500320204006804b0036009c00a400d801e000400380950032087400e4001801e00340308007012a001404380430002023c270801d1f46005420f8059003e29741ee8141152224e4114802a803f001c04a80190002023c04080431f46005402c86b500ba107c270804b169a178c35b88f9220600ea006c007012a00040478043003e01640078019003a003408d800a801b003c00c80810c9e003400a843d003a3eac52e83dd050e442c12781411522124c019802b1ee2067c11492991189007e0078007012a00640218005010e007410e80190102003400a80270061003600780190102026400e82a71f460034018801b009500360248425088e0032003c005008600040078087000e005401c8065083a023c270801d00de0164324822d22a21ff43fa883d2312012c02f8fab14ba093c0a09241206e24e4015819d00c2013c0888034800f003c20e808f09c200740248e7b02620914092803300b20314056809b0c92012c411839b086e224a002c00100860164096800f000e0074002809500323f740054005801e00cc0478007026e005420f8489009a138400e865d045a000c002804b07ba0edc2c98b13019d00163248065073610dc16683f3000a207c7f4812100c1001e244808f09c200c40038019012a107400b8015084e43f4808859300960e6c21b80c8802f01cc1024007801e00c404784e1003a0204003805f088e0f748088fdd079e103404a85dd002e0162003c08f0102012c1cd8007012a007c2c982430d79007e20e843d0062138406440078096020401884891fbe078c0868e930056017410680070566178c33c8a71045e004609b80148003003c00e82a70022462c00f82bf001e0a9c00e80112316007c018804b0102010c0438001002a00dc04a86470466064401d85770042096201bc00f010e0a9c00e80112316007c0008015008600c4040802780b2107c025822501a646dc01581c901ae3fcc02e4021801e107c0328439003a08cc8db87fd0fea240456984df1f261e340e98058803f232c0054001801e0124213801d0022462c025844b00de02641538031003e01741f18feb1a7e44143af813108ce02a40008032803f109c02c80810bc610e428491470055006e21c807a8003003c043801d0022462c025800100c100460218019012a004400a801b006208cc00f80590c92008454a803b0322) (q (ReplayFast.packedGroup 1 0xe0038009000a000409e8003012a00540608421001602340b183d3001a021c79d87f51c920044007809a802304a4000400d800a025400380010012) (ReplayFast.packedGroup 0 0xc01981350001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32982 : (runProg 6 (evenMask 217) (s32982,get4 s32982 0) p32982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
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
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h68 h78 h85 h94 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1026,Z4536,Z1026,Z1026⟩,⟨(R u101 Z1895 101),(R (R Z6760 u4 4) u68 68),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2642,(R Z7742 u104 104),Z2642,Z2642⟩⟩,⟨⟨(R u8 Z309 8),Z3642,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u8 Z1207 8),Z5377,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2154 108),(R (R Z6845 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z2797⟩,⟨⟨Z630,Z3824,Z630,Z630⟩,⟨(R u91 Z1421 91),Z5854,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2320 101),(R Z7011 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u8 Z795 8),Z4264,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u94 Z1635 94),Z6364,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u108 Z2480 108),(R (R Z7415 u85 85) u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,(R u94 Z3200 94)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3447,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,Z4587,Z1095,Z1095⟩,⟨(R u37 Z1915 37),(R (R Z6778 u4 4) u68 68),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2670 u56 56),(R Z7812 u104 104),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u8 Z369 8),Z3707,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5459,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2197 108),(R (R Z6869 u4 4) u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z2850⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z3866,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨(R Z1499 u85 85),(R (R Z5974 u4 4) u68 68),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u78 Z2368 78),(R Z7097 u85 85),(R u78 Z2368 78),(R u78 Z2368 78)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u1 Z842 1),Z4328,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6586,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2554,(R Z7491 u85 85),Z2554,Z2554⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 Z1136 94),Z4656,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1974 37),(R (R Z6797 u4 4) u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u120 Z2692 120)⟩,⟨⟨(R u78 Z497 78),Z3749,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1357,Z5550,Z1357,Z1357⟩,⟨(R u108 Z2260 108),Z6891,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u120 (R Z2910 u104 104) 120)⟩,⟨⟨Z724,Z4060,Z724,Z724⟩,⟨(R u94 (R u78 Z1545 78) 94),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u94 (R u78 Z1545 78) 94),(R u94 (R u78 Z1545 78) 94)⟩,⟨Z2407,Z7196,Z2407,Z2407⟩,Z3100⟩,⟨⟨Z924,Z4392,Z924,Z924⟩,⟨Z1773,(R (R (R Z6723 u4 4) u68 68) u104 104),Z1773,Z1773⟩,⟨Z2579,(R Z7542 u104 104),Z2579,Z2579⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1180,Z4726,Z1180,Z1180⟩,⟨(R u121 Z2106 121),(R (R (R Z6816 u4 4) u68 68) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2770⟩,⟨⟨Z565,Z3786,Z565,Z565⟩,⟨(R u91 Z1388 91),Z5769,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),(R (R Z6963 u85 85) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2941 121)⟩,⟨⟨Z765,Z4195,Z765,Z765⟩,⟨(R u91 Z1585 91),Z6044,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2443,(R Z7271 u104 104),Z2443,Z2443⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z971 91),Z4468,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z1852 108),(R (R Z6742 u4 4) u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2598,(R Z7631 u85 85),Z2598,Z2598⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3415,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1036 u68 68),Z4548,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1901 101),(R (R Z6764 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2647,(R Z7747 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R Z348 u72 72),Z3661,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u8 Z1215 8),Z5401,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2158 108),(R (R Z6850 u4 4) u68 68),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R Z2827 u56 56)⟩,⟨⟨(R Z640 u14 14),Z3835,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u91 Z1425 91),(R (R Z5956 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2330,Z7024,Z2330,Z2330⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 Z806 78),Z4280,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u94 Z1646 94),(R (R Z6418 u85 85) u104 104),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u57 Z2499 57),(R Z7426 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R u94 Z3204 94)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3496,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1101,Z4600,Z1101,Z1101⟩,⟨(R u101 Z1939 101),(R (R Z6783 u4 4) u68 68),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2675,Z7850,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z434 65),Z3716,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5467,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2205 108),(R (R Z6873 u4 4) u68 68),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u120 Z2887 120)⟩,⟨⟨(R u94 (R u78 Z707 78) 94),Z3875,(R u94 (R u78 Z707 78) 94),(R u94 (R u78 Z707 78) 94)⟩,⟨(R u94 Z1531 94),(R (R (R Z5979 u4 4) u68 68) u85 85),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2376,Z7109,Z2376,Z2376⟩,Z3070⟩,⟨⟨Z883,Z4344,Z883,Z883⟩,⟨Z1734,(R Z6618 u104 104),Z1734,Z1734⟩,⟨Z2561,Z7502,Z2561,Z2561⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z4668,Z1140,Z1140⟩,⟨(R u101 Z1998 101),(R (R Z6802 u4 4) u68 68),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u37 Z2710 37)⟩,⟨⟨Z505,Z3755,Z505,Z505⟩,⟨(R u27 Z1371 27),Z5711,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2265 108),(R Z6933 u85 85),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z2917 57)⟩,⟨⟨Z733,Z4072,Z733,Z733⟩,⟨(R u27 Z1554 27),(R (R Z6005 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2421,(R (R Z7219 u85 85) u104 104),Z2421,Z2421⟩,(R u57 Z3111 57)⟩,⟨⟨Z931,Z4412,Z931,Z931⟩,⟨Z1791,(R (R Z6728 u4 4) u68 68),Z1791,Z1791⟩,⟨Z2584,(R (R Z7589 u85 85) u104 104),Z2584,Z2584⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3615,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1194,Z5014,Z1194,Z1194⟩,⟨Z2122,(R (R (R Z6821 u4 4) u68 68) u104 104),Z2122,Z2122⟩,(R Z2775 u56 56)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3799,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u91 Z1393 91),Z5774,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2290 37),Z6972,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2945 121)⟩,⟨⟨Z772,Z4216,Z772,Z772⟩,⟨(R u91 Z1596 91),Z6121,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2450,Z7310,Z2450,Z2450⟩,Z3169⟩,⟨⟨(R u91 Z980 91),Z4488,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1876 37),(R (R Z6746 u4 4) u68 68),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2616,Z7648,Z2616,Z2616⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3433,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1040 u68 68),Z4560,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1907 37),(R (R Z6769 u4 4) u68 68),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2655,(R Z7772 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u8 Z355 8),Z3668,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u120 Z1231 120),Z5415,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2168,(R (R Z6854 u4 4) u68 68),Z2168,Z2168⟩,(R u120 Z2834 120)⟩,⟨⟨(R u78 Z645 78),Z3854,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨(R u91 Z1429 91),(R (R Z5962 u4 4) u68 68),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2346,Z7032,Z2346,Z2346⟩,(R u121 Z2981 121)⟩,⟨⟨Z813,Z4296,Z813,Z813⟩,⟨Z1651,Z6454,Z1651,Z1651⟩,⟨Z2537,(R Z7453 u104 104),Z2537,Z2537⟩,Z3220⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z4620,Z1108,Z1108⟩,⟨(R u37 Z1960 37),(R (R Z6788 u4 4) u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u120 Z2679 120)⟩,⟨⟨Z459,Z3722,Z459,Z459⟩,⟨(R Z1330 u30 30),Z5475,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2251 108),(R (R Z6877 u4 4) u68 68),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u120 Z2894 120)⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z3882,(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R u94 Z1535 94),(R (R Z5983 u4 4) u68 68),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2389,Z7128,Z2389,Z2389⟩,(R Z3076 u44 44)⟩,⟨⟨Z897,Z4360,Z897,Z897⟩,⟨Z1759,(R (R Z6714 u4 4) u68 68),Z1759,Z1759⟩,⟨Z2566,Z7509,Z2566,Z2566⟩,Z3265⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3570,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1151,Z4684,Z1151,Z1151⟩,⟨(R u8 Z2029 8),(R (R (R Z6806 u4 4) u68 68) u85 85),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u101 Z2729 101)⟩,⟨⟨(R u27 Z522 27),Z3762,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),Z5735,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2269 108),Z6947,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z2931 121)⟩,⟨⟨Z754,Z4092,Z754,Z754⟩,⟨(R u27 Z1564 27),(R (R Z6010 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2431,Z7251,Z2431,Z2431⟩,(R u121 Z3132 121)⟩,⟨⟨Z935,Z4432,Z935,Z935⟩,⟨Z1817,(R (R Z6732 u4 4) u68 68),Z1817,Z1817⟩,⟨Z2588,(R Z7604 u85 85),Z2588,Z2588⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3619,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1198 u85 85),Z5322,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2137,(R (R Z6826 u4 4) u68 68),Z2137,Z2137⟩,(R Z2779 u56 56)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3814,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1397 27),Z5781,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2299,Z6992,Z2299,Z2299⟩,(R u57 Z2949 57)⟩,⟨⟨Z776,Z4228,Z776,Z776⟩,⟨Z1625,(R Z6204 u104 104),Z1625,Z1625⟩,⟨(R Z2461 u44 44),(R Z7354 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,(R Z3183 u30 30)⟩,⟨⟨(R Z1010 u4 4),Z4508,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u37 Z1885 37),(R (R Z6750 u4 4) u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2623,Z7657,Z2623,Z2623⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3439,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,Z4580,Z1051,Z1051⟩,⟨(R u37 Z1911 37),(R (R Z6774 u4 4) u68 68),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2662,Z7791,Z2662,Z2662⟩⟩,⟨⟨(R u8 Z362 8),Z3691,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u120 Z1240 120),Z5438,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R Z2191 u44 44),(R (R (R Z6859 u4 4) u68 68) u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,(R u120 Z2841 120)⟩,⟨⟨(R u78 Z699 78),Z3861,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1461,(R (R Z5970 u4 4) u68 68),Z1461,Z1461⟩,⟨(R Z2354 u14 14),(R Z7082 u85 85),(R Z2354 u14 14),(R Z2354 u14 14)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z822,Z4316,Z822,Z822⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6537 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2547,(R Z7464 u104 104),Z2547,Z2547⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1132 94),Z4640,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1970 37),(R (R Z6792 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u120 Z2686 120)⟩,⟨⟨(R Z484 u14 14),Z3743,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u94 Z1345 94),Z5506,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2255 108),(R (R Z6881 u4 4) u68 68),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u120 Z2903 120)⟩,⟨⟨(R u78 Z715 78),Z3891,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u94 Z1539 94),(R (R Z5992 u4 4) u68 68),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2402,(R Z7137 u104 104),Z2402,Z2402⟩,(R u108 Z3094 108)⟩,⟨⟨Z913,Z4372,Z913,Z913⟩,⟨Z1763,(R (R (R Z6718 u4 4) u68 68) u85 85),Z1763,Z1763⟩,⟨Z2573,Z7526,Z2573,Z2573⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3577,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1161,Z4704,Z1161,Z1161⟩,⟨(R u121 Z2093 121),(R (R (R Z6812 u4 4) u68 68) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u101 Z2740 101)⟩,⟨⟨(R u91 Z554 91),Z3778,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1383 91),Z5751,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2273 108),Z6956,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z2935 121)⟩,⟨⟨Z759,Z4112,Z759,Z759⟩,⟨(R u27 Z1571 27),(R (R Z6018 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,(R Z7266 u104 104),Z2435,Z2435⟩,(R u121 Z3142 121)⟩,⟨⟨(R u27 Z954 27),Z4448,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1824,(R (R Z6736 u4 4) u68 68),Z1824,Z1824⟩,⟨Z2592,(R (R Z7611 u85 85) u104 104),Z2592,Z2592⟩,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3635,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1202,Z5366,Z1202,Z1202⟩,⟨(R u108 Z2144 108),(R (R (R Z6840 u4 4) u68 68) u104 104),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u120 Z2792 120)⟩,⟨⟨(R u108 Z607 108),Z3820,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1401 27),Z5829,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),Z6999,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u8 Z785 8),Z4248,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R Z1629 u30 30),Z6312,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u108 Z2468 108),(R Z7375 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩,(R u94 Z3194 94)⟩,⟨⟨(R Z1014 u4 4),Z4524,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1891 101),(R (R Z6755 u4 4) u68 68),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2633,(R Z7664 u104 104),Z2633,Z2633⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1028,Z4542,Z1028,Z1028⟩,⟨(R u101 Z1896 101),(R (R Z6761 u4 4) u68 68),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2644,(R Z7744 u104 104),Z2644,Z2644⟩⟩,⟨⟨Z326,Z3644,Z326,Z326⟩,⟨(R u8 Z1209 8),Z5379,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2155 108),(R (R Z6846 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z2804⟩,⟨⟨Z634,Z3825,Z634,Z634⟩,⟨(R u91 Z1422 91),(R (R Z5953 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),(R Z7012 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z796,Z4268,Z796,Z796⟩,⟨Z1642,Z6365,Z1642,Z1642⟩,⟨(R Z2485 u104 104),(R Z7418 u85 85),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3449,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1096,Z4588,Z1096,Z1096⟩,⟨(R u101 Z1936 101),(R (R Z6779 u4 4) u68 68),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2672 u56 56),(R Z7816 u104 104),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u8 Z373 8),Z3708,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5461,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2198 108),(R (R Z6870 u4 4) u68 68),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z2852⟩,⟨⟨(R u78 Z704 78),Z3868,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u94 Z1527 94),(R (R Z5975 u4 4) u68 68),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u78 Z2371 78),(R (R Z7099 u85 85) u104 104),(R u78 Z2371 78),(R u78 Z2371 78)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z859 65),Z4332,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6588,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2557,(R (R Z7493 u85 85) u104 104),Z2557,Z2557⟩,Z3257⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3539,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1137,Z4662,Z1137,Z1137⟩,⟨(R u101 Z1995 101),(R (R (R Z6798 u4 4) u68 68) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2697⟩,⟨⟨(R u78 Z498 78),Z3750,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u27 Z1363 27),Z5616,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2261 108),Z6892,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u120 (R Z2911 u104 104) 120)⟩,⟨⟨Z725,Z4063,Z725,Z725⟩,⟨(R u94 (R u78 Z1546 78) 94),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u94 (R u78 Z1546 78) 94),(R u94 (R u78 Z1546 78) 94)⟩,⟨Z2414,Z7203,Z2414,Z2414⟩,Z3105⟩,⟨⟨Z925,Z4396,Z925,Z925⟩,⟨Z1786,(R (R Z6725 u4 4) u68 68),Z1786,Z1786⟩,⟨Z2580,(R Z7568 u85 85),Z2580,Z2580⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1182,Z4728,Z1182,Z1182⟩,⟨(R u121 Z2109 121),(R (R (R Z6817 u4 4) u68 68) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2771⟩,⟨⟨Z566,Z3789,Z566,Z566⟩,⟨(R u91 Z1389 91),Z5771,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2284 37),(R Z6966 u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2942 121)⟩,⟨⟨Z768,Z4196,Z768,Z768⟩,⟨(R u91 Z1586 91),Z6046,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2444,Z7278,Z2444,Z2444⟩,Z3155⟩,⟨⟨(R u91 Z973 91),Z4472,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z1858 108),(R (R Z6743 u4 4) u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2600,Z7643,Z2600,Z2600⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1037,Z4550,Z1037,Z1037⟩,⟨(R u101 Z1904 101),(R (R Z6765 u4 4) u68 68),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2649,Z7763,Z2649,Z2649⟩⟩,⟨⟨(R Z349 u72 72),Z3663,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u8 Z1218 8),Z5403,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2160,(R (R Z6851 u4 4) u68 68),Z2160,Z2160⟩,(R Z2829 u56 56)⟩,⟨⟨(R Z642 u14 14),Z3837,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u91 Z1426 91),(R (R Z5957 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2332,Z7029,Z2332,Z2332⟩,(R u121 Z2978 121)⟩,⟨⟨(R u78 Z807 78),Z4284,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u94 Z1647 94),(R (R Z6420 u85 85) u104 104),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u121 Z2516 121),Z7430,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,Z4604,Z1102,Z1102⟩,⟨(R u101 Z1940 101),(R (R Z6784 u4 4) u68 68),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2676,Z7851,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z437 65),Z3718,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5468,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2207,(R (R Z6874 u4 4) u68 68),Z2207,Z2207⟩,(R u120 Z2889 120)⟩,⟨⟨(R u78 Z708 78),Z3879,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u94 (R u78 Z1532 78) 94),(R (R (R Z5980 u4 4) u68 68) u85 85),(R u94 (R u78 Z1532 78) 94),(R u94 (R u78 Z1532 78) 94)⟩,⟨Z2382,(R Z7110 u104 104),Z2382,Z2382⟩,(R Z3073 u44 44)⟩,⟨⟨Z892,Z4348,Z892,Z892⟩,⟨Z1735,Z6658,Z1735,Z1735⟩,⟨Z2562,Z7503,Z2562,Z2562⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1141 94),Z4670,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u101 Z1999 101),(R (R Z6803 u4 4) u68 68),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u37 Z2712 37)⟩,⟨⟨Z509,Z3756,Z509,Z509⟩,⟨(R u27 Z1374 27),Z5712,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2266 108),Z6941,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 Z2918 57)⟩,⟨⟨Z739,Z4080,Z739,Z739⟩,⟨(R u27 Z1558 27),(R (R Z6006 u4 4) u68 68),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2427,(R Z7222 u85 85),Z2427,Z2427⟩,(R u57 Z3112 57)⟩,⟨⟨Z932,Z4416,Z932,Z932⟩,⟨Z1812,(R (R Z6729 u4 4) u68 68),Z1812,Z1812⟩,⟨Z2585,(R Z7595 u85 85),Z2585,Z2585⟩,Z3293⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3616,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R Z1195 u85 85),Z5020,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2126,(R (R Z6823 u4 4) u68 68),Z2126,Z2126⟩,(R Z2776 u56 56)⟩,⟨⟨(R Z588 u44 44),Z3810,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1394,Z5776,Z1394,Z1394⟩,⟨(R u37 Z2291 37),Z6973,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z2946⟩,⟨⟨Z773,Z4220,Z773,Z773⟩,⟨(R u91 Z1597 91),Z6130,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2451,(R Z7312 u104 104),Z2451,Z2451⟩,Z3172⟩,⟨⟨Z985,Z4492,Z985,Z985⟩,⟨(R u37 Z1878 37),(R (R Z6747 u4 4) u68 68),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2618,Z7650,Z2618,Z2618⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3434,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1041 u68 68),Z4564,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1908 37),(R (R Z6770 u4 4) u68 68),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2656,(R Z7773 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u8 Z356 8),Z3670,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1232,Z5417,Z1232,Z1232⟩,⟨Z2170,(R (R Z6855 u4 4) u68 68),Z2170,Z2170⟩,(R u120 Z2837 120)⟩,⟨⟨(R u78 Z647 78),Z3858,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u91 Z1430 91),(R (R Z5966 u4 4) u68 68),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2350,Z7047,Z2350,Z2350⟩,(R u121 Z2982 121)⟩,⟨⟨(R u78 Z815 78),Z4304,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1652,Z6456,Z1652,Z1652⟩,⟨Z2541,Z7457,Z2541,Z2541⟩,Z3221⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3514,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1111,Z4624,Z1111,Z1111⟩,⟨(R u37 Z1961 37),(R (R Z6789 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u120 Z2680 120)⟩,⟨⟨Z475,Z3724,Z475,Z475⟩,⟨Z1331,Z5476,Z1331,Z1331⟩,⟨(R u108 Z2252 108),(R (R Z6878 u4 4) u68 68),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u120 Z2896 120)⟩,⟨⟨(R u78 Z712 78),Z3883,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R (R Z5984 u4 4) u68 68),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨Z2392,(R Z7129 u104 104),Z2392,Z2392⟩,(R Z3077 u44 44)⟩,⟨⟨Z898,Z4364,Z898,Z898⟩,⟨Z1760,(R (R Z6715 u4 4) u68 68),Z1760,Z1760⟩,⟨Z2568,Z7522,Z2568,Z2568⟩,Z3267⟩⟩,⟨⟨⟨Z88,Z3572,Z88,Z88⟩,⟨Z1152,Z4688,Z1152,Z1152⟩,⟨(R Z2032 u56 56),(R (R (R Z6808 u4 4) u68 68) u85 85),(R Z2032 u56 56),(R Z2032 u56 56)⟩,(R u101 Z2732 101)⟩,⟨⟨(R u27 Z531 27),Z3763,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1380 91),Z5736,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2270 108),Z6949,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z2932 121)⟩,⟨⟨Z755,Z4096,Z755,Z755⟩,⟨(R u27 Z1565 27),(R (R Z6012 u4 4) u68 68),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,Z7253,Z2432,Z2432⟩,(R u121 Z3136 121)⟩,⟨⟨Z936,Z4436,Z936,Z936⟩,⟨Z1818,(R (R Z6733 u4 4) u68 68),Z1818,Z1818⟩,⟨Z2589,(R (R Z7606 u85 85) u104 104),Z2589,Z2589⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z247,Z3620,Z247,Z247⟩,⟨Z1199,Z5326,Z1199,Z1199⟩,⟨(R Z2138 u44 44),(R (R Z6827 u4 4) u68 68),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u120 Z2780 120)⟩,⟨⟨(R u108 Z595 108),Z3816,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1398 27),Z5782,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),(R Z6993 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z777,Z4232,Z777,Z777⟩,⟨Z1626,Z6278,Z1626,Z1626⟩,⟨(R u108 Z2462 108),(R Z7362 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,(R u94 Z3188 94)⟩,⟨⟨Z1011,Z4512,Z1011,Z1011⟩,⟨(R u37 Z1888 37),(R (R (R Z6751 u4 4) u68 68) u85 85),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2626,(R Z7661 u104 104),Z2626,Z2626⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3441,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1065,Z4584,Z1065,Z1065⟩,⟨(R u37 Z1912 37),(R (R Z6775 u4 4) u68 68),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2663,Z7793,Z2663,Z2663⟩⟩,⟨⟨(R u8 Z363 8),Z3692,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u120 Z1242 120),Z5444,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R Z2193 u44 44),(R (R (R Z6860 u4 4) u68 68) u104 104),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z2843⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z3862,(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1467,(R (R Z5971 u4 4) u68 68),Z1467,Z1467⟩,⟨(R Z2355 u14 14),Z7083,(R Z2355 u14 14),(R Z2355 u14 14)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z828 u72 72),Z4320,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6556,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2548,Z7474,Z2548,Z2548⟩,Z3240⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1133,Z4644,Z1133,Z1133⟩,⟨(R u37 Z1971 37),(R (R (R Z6793 u4 4) u68 68) u85 85),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2688⟩,⟨⟨(R Z485 u14 14),Z3745,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1348,Z5507,Z1348,Z1348⟩,⟨(R u108 Z2256 108),(R (R Z6882 u4 4) u68 68),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u120 (R Z2906 u104 104) 120)⟩,⟨⟨(R u94 (R u78 Z716 78) 94),Z3910,(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨(R u94 (R u78 Z1540 78) 94),(R (R Z5993 u4 4) u68 68),(R u94 (R u78 Z1540 78) 94),(R u94 (R u78 Z1540 78) 94)⟩,⟨Z2403,(R Z7148 u104 104),Z2403,Z2403⟩,(R u108 Z3095 108)⟩,⟨⟨Z920,Z4380,Z920,Z920⟩,⟨Z1765,(R (R Z6719 u4 4) u68 68),Z1765,Z1765⟩,⟨Z2574,(R Z7531 u104 104),Z2574,Z2574⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3578,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1163,Z4708,Z1163,Z1163⟩,⟨(R u121 Z2096 121),(R (R (R Z6813 u4 4) u68 68) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z2748 u85 85)⟩,⟨⟨(R u91 Z555 91),Z3780,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1384 91),Z5752,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2274 108),Z6958,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z760,Z4116,Z760,Z760⟩,⟨(R u27 Z1572 27),(R (R Z6022 u4 4) u68 68),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2437,(R Z7267 u104 104),Z2437,Z2437⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z964 91),Z4452,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1830,(R (R Z6738 u4 4) u68 68),Z1830,Z1830⟩,⟨Z2593,(R Z7618 u85 85),Z2593,Z2593⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨Z300,Z3637,Z300,Z300⟩,⟨Z1203,Z5370,Z1203,Z1203⟩,⟨(R u108 Z2145 108),(R (R Z6842 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u120 Z2793 120)⟩,⟨⟨(R u108 Z610 108),Z3821,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1402 27),Z5850,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),(R Z7001 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u8 Z786 8),Z4252,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R Z1630 u30 30),(R Z6318 u104 104),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2471,(R Z7398 u85 85),Z2471,Z2471⟩,(R u94 Z3197 94)⟩,⟨⟨(R Z1015 u4 4),Z4526,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1892 101),(R (R (R Z6756 u4 4) u68 68) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2636,Z7673,Z2636,Z2636⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3390,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1030,Z4544,Z1030,Z1030⟩,⟨(R u101 Z1898 101),(R (R Z6762 u4 4) u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2645,(R Z7745 u104 104),Z2645,Z2645⟩⟩,⟨⟨Z343,Z3645,Z343,Z343⟩,⟨Z1212,Z5380,Z1212,Z1212⟩,⟨(R u108 Z2156 108),(R (R Z6847 u4 4) u68 68),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z2806⟩,⟨⟨Z637,Z3830,Z637,Z637⟩,⟨(R u91 Z1423 91),(R (R Z5954 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2325,(R Z7013 u104 104),Z2325,Z2325⟩,(R u121 Z2975 121)⟩,⟨⟨(R u8 Z797 8),Z4272,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u94 Z1643 94),(R Z6370 u104 104),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 Z2490 57),(R Z7420 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R u94 Z3202 94)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3463,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,Z4592,Z1098,Z1098⟩,⟨(R u101 Z1937 101),(R (R (R Z6780 u4 4) u68 68) u85 85),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2673 u56 56),(R Z7817 u104 104),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨(R u1 Z411 1),Z3713,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5462,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2201 108),(R (R Z6871 u4 4) u68 68),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z2858⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z3873,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨(R u94 Z1528 94),(R (R (R Z5977 u4 4) u68 68) u85 85),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u78 Z2374 78),(R Z7105 u85 85),(R u78 Z2374 78),(R u78 Z2374 78)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z866 65),Z4336,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1712,(R Z6614 u104 104),Z1712,Z1712⟩,⟨Z2558,(R Z7498 u85 85),Z2558,Z2558⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3550,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 Z1138 94),Z4664,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u101 Z1996 101),(R (R Z6800 u4 4) u68 68),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2700⟩,⟨⟨Z501,Z3752,Z501,Z501⟩,⟨(R u27 Z1364 27),Z5671,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2262 108),Z6895,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u57 Z2915 57)⟩,⟨⟨Z726,Z4064,Z726,Z726⟩,⟨(R u94 Z1548 94),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2415,Z7205,Z2415,Z2415⟩,(R u57 Z3106 57)⟩,⟨⟨Z927,Z4400,Z927,Z927⟩,⟨Z1787,(R (R Z6726 u4 4) u68 68),Z1787,Z1787⟩,⟨Z2582,(R (R Z7570 u85 85) u104 104),Z2582,Z2582⟩,(R Z3285 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3613,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1184,Z4732,Z1184,Z1184⟩,⟨Z2112,(R (R Z6819 u4 4) u68 68),Z2112,Z2112⟩,Z2772⟩,⟨⟨Z577,Z3792,Z577,Z577⟩,⟨(R u91 Z1390 91),Z5772,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2285 37),(R Z6968 u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2943 121)⟩,⟨⟨Z770,Z4200,Z770,Z770⟩,⟨(R u91 Z1590 91),(R Z6050 u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2445,Z7279,Z2445,Z2445⟩,Z3158⟩,⟨⟨(R u91 Z977 91),Z4476,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z6744 u4 4) u68 68),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2606,(R Z7644 u104 104),Z2606,Z2606⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1038 u68 68),Z4552,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1905,(R (R (R Z6766 u4 4) u68 68) u85 85),Z1905,Z1905⟩,⟨Z2650,(R Z7770 u104 104),Z2650,Z2650⟩⟩,⟨⟨(R Z350 u72 72),Z3665,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1223 u56 56),Z5405,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2161,(R (R Z6852 u4 4) u68 68),Z2161,Z2161⟩,(R Z2830 u56 56)⟩,⟨⟨(R Z643 u14 14),Z3840,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1427 91),(R (R Z5958 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2335,Z7030,Z2335,Z2335⟩,(R u121 Z2979 121)⟩,⟨⟨Z809,Z4288,Z809,Z809⟩,⟨(R u94 Z1648 94),(R Z6446 u85 85),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u121 Z2525 121),(R Z7445 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3509,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,Z4612,Z1105,Z1105⟩,⟨(R u101 Z1941 101),(R (R (R Z6785 u4 4) u68 68) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2677⟩,⟨⟨(R u65 Z450 65),Z3719,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1307,Z5470,Z1307,Z1307⟩,⟨Z2222,(R (R Z6875 u4 4) u68 68),Z2222,Z2222⟩,(R u120 Z2890 120)⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z3880,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R u94 Z1533 94),(R (R Z5981 u4 4) u68 68),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2385,Z7114,Z2385,Z2385⟩,Z3074⟩,⟨⟨Z894,Z4352,Z894,Z894⟩,⟨Z1737,Z6674,Z1737,Z1737⟩,⟨Z2563,(R Z7504 u104 104),Z2563,Z2563⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3568,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u85 85),Z4672,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z2000 101),(R (R Z6804 u4 4) u68 68),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u37 Z2714 37)⟩,⟨⟨Z512,Z3757,Z512,Z512⟩,⟨(R u27 Z1377 27),Z5714,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2267 108),Z6945,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 Z2924 57)⟩,⟨⟨Z749,Z4084,Z749,Z749⟩,⟨(R u27 Z1559 27),(R (R Z6007 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2429,Z7228,Z2429,Z2429⟩,(R u57 Z3117 57)⟩,⟨⟨Z933,Z4420,Z933,Z933⟩,⟨Z1813,(R (R Z6730 u4 4) u68 68),Z1813,Z1813⟩,⟨Z2586,(R Z7596 u85 85),Z2586,Z2586⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3617,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1196 u85 85),Z5276,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2134,(R (R Z6824 u4 4) u68 68),Z2134,Z2134⟩,(R Z2777 u56 56)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3811,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1395 27),Z5778,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2294 37),(R Z6974 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z774,Z4224,Z774,Z774⟩,⟨(R u91 Z1598 91),Z6188,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2455,(R (R Z7324 u85 85) u104 104),Z2455,Z2455⟩,(R Z3180 u30 30)⟩,⟨⟨Z989,Z4496,Z989,Z989⟩,⟨(R u37 Z1879 37),(R (R Z6748 u4 4) u68 68),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2619,(R Z7652 u104 104),Z2619,Z2619⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3436,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,Z4568,Z1044,Z1044⟩,⟨(R u37 Z1909 37),(R (R (R Z6771 u4 4) u68 68) u104 104),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2657,(R Z7774 u104 104),Z2657,Z2657⟩⟩,⟨⟨(R u8 Z357 8),Z3689,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u120 Z1234 120),Z5421,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2181,(R (R (R Z6857 u4 4) u68 68) u104 104),Z2181,Z2181⟩,(R u120 Z2839 120)⟩,⟨⟨Z670,Z3859,Z670,Z670⟩,⟨Z1446,(R (R Z5968 u4 4) u68 68),Z1446,Z1446⟩,⟨(R Z2351 u14 14),(R Z7069 u85 85),(R Z2351 u14 14),(R Z2351 u14 14)⟩,Z2998⟩,⟨⟨(R u78 Z816 78),Z4308,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1657,Z6472,Z1657,Z1657⟩,⟨Z2544,Z7459,Z2544,Z2544⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3515,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z4628,Z1114,Z1114⟩,⟨(R u37 Z1962 37),(R (R Z6790 u4 4) u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u120 Z2684 120)⟩,⟨⟨(R Z480 u14 14),Z3739,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1332 u30 30),Z5500,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u108 Z2253 108),(R (R Z6879 u4 4) u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u120 Z2898 120)⟩,⟨⟨(R u94 (R u78 Z713 78) 94),Z3885,(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨(R u94 Z1537 94),(R (R Z5989 u4 4) u68 68),(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2394,Z7133,Z2394,Z2394⟩,(R u108 Z3090 108)⟩,⟨⟨Z901,Z4367,Z901,Z901⟩,⟨Z1761,(R (R Z6716 u4 4) u68 68),Z1761,Z1761⟩,⟨Z2570,(R Z7523 u104 104),Z2570,Z2570⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1155,Z4692,Z1155,Z1155⟩,⟨(R u57 Z2067 57),(R (R (R Z6809 u4 4) u68 68) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u101 Z2734 101)⟩,⟨⟨(R u91 Z544 91),Z3775,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),Z5737,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2271 108),Z6953,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z2933 121)⟩,⟨⟨Z757,Z4100,Z757,Z757⟩,⟨(R u27 Z1566 27),(R (R Z6014 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2433,Z7254,Z2433,Z2433⟩,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z941 27),Z4440,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1819,(R (R Z6734 u4 4) u68 68),Z1819,Z1819⟩,⟨Z2590,(R (R Z7607 u85 85) u104 104),Z2590,Z2590⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u8 Z259 8),Z3632,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R Z1200 u85 85),Z5330,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2140 u44 44),(R (R Z6828 u4 4) u68 68),(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u120 Z2790 120)⟩,⟨⟨(R u108 Z598 108),Z3817,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1399 27),Z5787,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),Z6995,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z783,Z4236,Z783,Z783⟩,⟨(R Z1627 u30 30),(R Z6300 u85 85),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2465,Z7365,Z2465,Z2465⟩,Z3192⟩,⟨⟨(R Z1012 u4 4),Z4516,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1889 101),(R (R Z6752 u4 4) u68 68),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2630,(R Z7662 u104 104),Z2630,Z2630⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3443,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1066,Z4585,Z1066,Z1066⟩,⟨(R u37 Z1913 37),(R (R Z6776 u4 4) u68 68),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2667,(R Z7806 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u8 Z367 8),Z3694,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u120 Z1245 120),Z5449,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R Z2194 u44 44),(R (R (R Z6861 u4 4) u68 68) u104 104),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z2845⟩,⟨⟨(R u78 Z701 78),Z3863,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1469 u30 30),(R (R Z5972 u4 4) u68 68),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u78 Z2365 78),Z7085,(R u78 Z2365 78),(R u78 Z2365 78)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z830,Z4324,Z830,Z830⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6564,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2551,Z7485,Z2551,Z2551⟩,Z3245⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1134,Z4648,Z1134,Z1134⟩,⟨(R u37 Z1972 37),(R (R Z6794 u4 4) u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u120 Z2690 120)⟩,⟨⟨(R u78 Z492 78),Z3746,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u94 Z1350 94),Z5508,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2257 108),(R (R Z6883 u4 4) u68 68),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u120 (R Z2908 u104 104) 120)⟩,⟨⟨(R u94 (R u78 Z717 78) 94),Z3930,(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨(R u94 (R u78 Z1542 78) 94),(R (R Z5994 u4 4) u68 68),(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,⟨Z2404,(R Z7149 u104 104),Z2404,Z2404⟩,(R u108 Z3097 108)⟩,⟨⟨Z922,Z4384,Z922,Z922⟩,⟨Z1771,(R (R Z6721 u4 4) u68 68),Z1771,Z1771⟩,⟨Z2577,Z7535,Z2577,Z2577⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3579,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,Z4722,Z1164,Z1164⟩,⟨(R u121 Z2100 121),(R (R (R Z6814 u4 4) u68 68) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2753⟩,⟨⟨(R u91 Z557 91),Z3783,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1385 91),Z5760,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2275 108),(R Z6959 u85 85),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z761,Z4120,Z761,Z761⟩,⟨(R u91 Z1580 91),(R (R Z6024 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2438,(R Z7269 u104 104),Z2438,Z2438⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z967 91),Z4460,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z1846 108),(R (R Z6739 u4 4) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2594,(R Z7621 u85 85),Z2594,Z2594⟩,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u8 Z305 8),Z3639,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u8 Z1204 8),Z5372,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2148,(R (R Z6843 u4 4) u68 68),Z2148,Z2148⟩,(R u120 Z2794 120)⟩,⟨⟨(R Z612 u68 68),Z3822,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u27 Z1403 27),Z5851,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),Z7005,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z787,Z4256,Z787,Z787⟩,⟨Z1631,Z6340,Z1631,Z1631⟩,⟨(R u108 Z2473 108),Z7401,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3198⟩,⟨⟨Z1016,Z4528,Z1016,Z1016⟩,⟨(R u101 Z1893 101),(R (R Z6758 u4 4) u68 68),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2639,(R Z7733 u104 104),Z2639,Z2639⟩,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1033,Z4546,Z1033,Z1033⟩,⟨(R u101 Z1899 101),(R (R Z6763 u4 4) u68 68),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2646,(R Z7746 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R Z347 u72 72),Z3649,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u8 Z1213 8),Z5381,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u108 Z2157 108),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z2824⟩,⟨⟨(R Z639 u14 14),Z3833,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u91 Z1424 91),(R (R Z5955 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2329,(R Z7015 u104 104),Z2329,Z2329⟩,(R u121 Z2976 121)⟩,⟨⟨(R u78 Z804 78),Z4276,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u94 Z1644 94),(R Z6410 u85 85),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u57 Z2493 57),(R Z7421 u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R u94 Z3203 94)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3495,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1099,Z4596,Z1099,Z1099⟩,⟨(R u101 Z1938 101),(R (R Z6781 u4 4) u68 68),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u120 Z2674 120),Z7836,(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3715,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5463,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2203 108),(R (R Z6872 u4 4) u68 68),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u120 Z2886 120)⟩,⟨⟨(R u78 Z706 78),Z3874,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u94 (R u78 Z1529 78) 94),(R (R (R Z5978 u4 4) u68 68) u85 85),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,⟨(R u78 Z2375 78),Z7108,(R u78 Z2375 78),(R u78 Z2375 78)⟩,Z3052⟩,⟨⟨(R Z878 u85 85),Z4343,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1726,(R Z6616 u104 104),Z1726,Z1726⟩,⟨Z2560,(R Z7500 u85 85),Z2560,Z2560⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u94 Z1139 94),Z4666,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z1997 101),(R (R Z6801 u4 4) u68 68),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u37 Z2703 37)⟩,⟨⟨(R u78 Z504 78),Z3754,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u27 Z1365 27),Z5710,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2263 108),Z6898,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z2916 57)⟩,⟨⟨Z728,Z4068,Z728,Z728⟩,⟨Z1553,(R (R (R Z6000 u4 4) u68 68) u104 104),Z1553,Z1553⟩,⟨Z2418,(R Z7207 u104 104),Z2418,Z2418⟩,(R u57 Z3110 57)⟩,⟨⟨Z930,Z4404,Z930,Z930⟩,⟨Z1788,(R (R Z6727 u4 4) u68 68),Z1788,Z1788⟩,⟨Z2583,(R Z7575 u85 85),Z2583,Z2583⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3614,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1193,Z4960,Z1193,Z1193⟩,⟨Z2117,(R (R Z6820 u4 4) u68 68),Z2117,Z2117⟩,(R Z2774 u56 56)⟩,⟨⟨(R Z586 u4 4),Z3795,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u91 Z1391 91),Z5773,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2287 37),(R Z6970 u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2944 121)⟩,⟨⟨Z771,Z4212,Z771,Z771⟩,⟨(R u91 Z1592 91),Z6086,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2449,Z7287,Z2449,Z2449⟩,Z3160⟩,⟨⟨(R u91 Z979 91),Z4480,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1873 37),(R (R Z6745 u4 4) u68 68),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2615,Z7646,Z2615,Z2615⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3432,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1039 u68 68),Z4556,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1906 37),(R (R Z6767 u4 4) u68 68),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2651,(R Z7771 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z352,Z3666,Z352,Z352⟩,⟨Z1229,Z5409,Z1229,Z1229⟩,⟨Z2163,(R (R Z6853 u4 4) u68 68),Z2163,Z2163⟩,(R Z2831 u56 56)⟩,⟨⟨Z644,Z3841,Z644,Z644⟩,⟨(R u91 Z1428 91),(R (R Z5959 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2341,Z7031,Z2341,Z2341⟩,(R u121 Z2980 121)⟩,⟨⟨Z810,Z4292,Z810,Z810⟩,⟨Z1649,(R Z6448 u85 85),Z1649,Z1649⟩,⟨(R u121 Z2529 121),Z7448,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z4616,Z1107,Z1107⟩,⟨(R u37 Z1959 37),(R (R Z6787 u4 4) u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u120 Z2678 120)⟩,⟨⟨Z455,Z3721,Z455,Z455⟩,⟨(R Z1329 u30 30),Z5472,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2250 108),(R (R Z6876 u4 4) u68 68),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u120 Z2892 120)⟩,⟨⟨(R u78 Z710 78),Z3881,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u94 (R u78 Z1534 78) 94),(R (R Z5982 u4 4) u68 68),(R u94 (R u78 Z1534 78) 94),(R u94 (R u78 Z1534 78) 94)⟩,⟨Z2388,Z7115,Z2388,Z2388⟩,(R Z3075 u44 44)⟩,⟨⟨Z896,Z4359,Z896,Z896⟩,⟨Z1751,(R (R Z6713 u4 4) u68 68),Z1751,Z1751⟩,⟨Z2565,Z7506,Z2565,Z2565⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3569,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1148,Z4676,Z1148,Z1148⟩,⟨(R u8 Z2018 8),(R (R Z6805 u4 4) u68 68),(R u8 Z2018 8),(R u8 Z2018 8)⟩,(R u37 Z2716 37)⟩,⟨⟨(R u27 Z518 27),Z3760,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),Z5716,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2268 108),(R Z6946 u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u57 Z2929 57)⟩,⟨⟨Z752,Z4088,Z752,Z752⟩,⟨(R u27 Z1560 27),(R (R Z6008 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2430,Z7248,Z2430,Z2430⟩,(R u57 Z3118 57)⟩,⟨⟨Z934,Z4428,Z934,Z934⟩,⟨Z1814,(R (R Z6731 u4 4) u68 68),Z1814,Z1814⟩,⟨Z2587,(R Z7601 u85 85),Z2587,Z2587⟩,Z3297⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3618,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1197 u85 85),Z5317,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2135,(R (R Z6825 u4 4) u68 68),Z2135,Z2135⟩,Z2778⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3813,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1396 27),Z5780,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2296 37),Z6979,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z775,Z4227,Z775,Z775⟩,⟨Z1606,Z6194,Z1606,Z1606⟩,⟨(R Z2460 u44 44),(R Z7330 u85 85),(R Z2460 u44 44),(R Z2460 u44 44)⟩,(R Z3181 u30 30)⟩,⟨⟨Z1002,Z4504,Z1002,Z1002⟩,⟨(R u37 Z1880 37),(R (R Z6749 u4 4) u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2621,Z7656,Z2621,Z2621⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3437,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1047,Z4572,Z1047,Z1047⟩,⟨(R u37 Z1910 37),(R (R Z6773 u4 4) u68 68),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2661,Z7789,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z361 8),Z3690,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u120 Z1236 120),Z5437,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2188,(R (R (R Z6858 u4 4) u68 68) u104 104),Z2188,Z2188⟩,(R u120 Z2840 120)⟩,⟨⟨(R u78 Z698 78),Z3860,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1447,(R (R Z5969 u4 4) u68 68),Z1447,Z1447⟩,⟨(R Z2353 u14 14),Z7078,(R Z2353 u14 14),(R Z2353 u14 14)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u78 Z819 78),Z4312,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1659,Z6536,Z1659,Z1659⟩,⟨Z2545,(R Z7463 u104 104),Z2545,Z2545⟩,Z3234⟩⟩,⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨(R Z1121 u30 30),Z4632,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u37 Z1969 37),(R (R Z6791 u4 4) u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u120 Z2685 120)⟩,⟨⟨(R Z481 u14 14),Z3742,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u94 Z1344 94),Z5502,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2254 108),(R (R Z6880 u4 4) u68 68),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u120 Z2900 120)⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z3888,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨(R u94 (R u78 Z1538 78) 94),(R (R Z5990 u4 4) u68 68),(R u94 (R u78 Z1538 78) 94),(R u94 (R u78 Z1538 78) 94)⟩,⟨Z2401,Z7135,Z2401,Z2401⟩,(R u108 Z3092 108)⟩,⟨⟨Z906,Z4368,Z906,Z906⟩,⟨Z1762,(R (R Z6717 u4 4) u68 68),Z1762,Z1762⟩,⟨Z2571,Z7525,Z2571,Z2571⟩,Z3270⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1158,Z4700,Z1158,Z1158⟩,⟨(R u57 Z2070 57),(R (R (R (R Z6810 u4 4) u68 68) u85 85) u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u101 Z2738 101)⟩,⟨⟨(R u91 Z550 91),Z3776,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1382 91),Z5750,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2272 108),Z6955,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z2934 121)⟩,⟨⟨Z758,Z4104,Z758,Z758⟩,⟨(R u27 Z1570 27),(R (R Z6016 u4 4) u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,Z7259,Z2434,Z2434⟩,(R u121 Z3138 121)⟩,⟨⟨(R u27 Z945 27),Z4444,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1821,(R (R (R Z6735 u4 4) u68 68) u85 85),Z1821,Z1821⟩,⟨Z2591,(R (R Z7610 u85 85) u104 104),Z2591,Z2591⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R Z272 u14 14),Z3633,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1201,Z5363,Z1201,Z1201⟩,⟨(R Z2141 u44 44),(R (R Z6839 u4 4) u68 68),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R u120 Z2791 120)⟩,⟨⟨(R u108 Z604 108),Z3818,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u27 Z1400 27),Z5788,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),Z6997,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z784,Z4244,Z784,Z784⟩,⟨(R Z1628 u30 30),Z6304,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u108 Z2467 108),(R Z7372 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,(R u94 Z3193 94)⟩,⟨⟨(R Z1013 u4 4),Z4520,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1890 101),(R (R Z6754 u4 4) u68 68),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2632,(R Z7663 u104 104),Z2632,Z2632⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1067,Z4586,Z1067,Z1067⟩,⟨(R u37 Z1914 37),(R (R Z6777 u4 4) u68 68),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R Z2668 u56 56),(R Z7810 u104 104),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R u8 Z368 8),Z3696,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R Z1248 u72 72),Z5454,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2195 u44 44),(R (R (R Z6862 u4 4) u68 68) u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,Z2847⟩,⟨⟨(R u78 Z702 78),Z3864,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1470 u30 30),(R (R Z5973 u4 4) u68 68),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2367,(R Z7095 u85 85),Z2367,Z2367⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u1 Z836 1),Z4327,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6570 u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2553,(R Z7489 u85 85),Z2553,Z2553⟩,Z3251⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u94 Z1135 94),Z4652,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u37 Z1973 37),(R (R Z6796 u4 4) u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u120 Z2691 120)⟩,⟨⟨Z495,Z3747,Z495,Z495⟩,⟨(R u94 Z1351 94),Z5529,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2259 108),(R Z6888 u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u120 (R Z2909 u104 104) 120)⟩,⟨⟨(R u78 Z719 78),Z4056,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u94 (R u78 Z1543 78) 94),(R (R Z5996 u4 4) u68 68),(R u94 (R u78 Z1543 78) 94),(R u94 (R u78 Z1543 78) 94)⟩,⟨Z2406,(R Z7194 u104 104),Z2406,Z2406⟩,(R u108 Z3098 108)⟩,⟨⟨Z923,Z4388,Z923,Z923⟩,⟨Z1772,(R (R Z6722 u4 4) u68 68),Z1772,Z1772⟩,⟨Z2578,(R Z7540 u104 104),Z2578,Z2578⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3589,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1173,Z4724,Z1173,Z1173⟩,⟨(R u121 Z2102 121),(R (R (R Z6815 u4 4) u68 68) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2760⟩,⟨⟨Z560,Z3784,Z560,Z560⟩,⟨(R u91 Z1387 91),Z5767,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,(R Z6961 u85 85),Z2276,Z2276⟩,(R u121 Z2940 121)⟩,⟨⟨Z764,Z4192,Z764,Z764⟩,⟨(R u91 Z1584 91),(R (R Z6026 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2439,(R Z7270 u104 104),Z2439,Z2439⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z970 91),Z4464,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1847,(R (R (R Z6740 u4 4) u68 68) u104 104),Z1847,Z1847⟩,⟨Z2595,(R Z7625 u85 85),Z2595,Z2595⟩,Z3313⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3641,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1206,Z5376,Z1206,Z1206⟩,⟨Z2152,(R (R Z6844 u4 4) u68 68),Z2152,Z2152⟩,(R u120 Z2795 120)⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,⟨(R u27 Z1404 27),Z5852,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2317 101),(R Z7010 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u8 Z794 8),Z4260,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R Z1632 u30 30),(R Z6350 u85 85),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u108 Z2474 108),(R Z7403 u104 104),(R u108 Z2474 108),(R u108 Z2474 108)⟩,(R u94 Z3199 94)⟩,⟨⟨Z1019,Z4532,Z1019,Z1019⟩,⟨(R u101 Z1894 101),(R (R Z6759 u4 4) u68 68),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2641,Z7737,Z2641,Z2641⟩,Z3380⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32982 ok32982)
