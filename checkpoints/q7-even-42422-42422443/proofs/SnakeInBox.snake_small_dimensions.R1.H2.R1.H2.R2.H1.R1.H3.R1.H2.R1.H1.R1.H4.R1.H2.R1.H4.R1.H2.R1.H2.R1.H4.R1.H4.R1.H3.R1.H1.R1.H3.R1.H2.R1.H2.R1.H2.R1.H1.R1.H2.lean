import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s19600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837753102903230488) (lf 57349) (lf 57349)) (node (lf 2751766537) (lf 8855337980866691924032) (lf 2751766537) (lf 2751766537)) (node (lf 1925339) (lf 96766955749396) (lf 1925339) (lf 1925339)) (lf 132507192107185)) (node (node (lf 10470137994) (lf 1117015862219309152) (lf 10470137994) (lf 10470137994)) (node (lf 132504104607919) (lf 1112492471180820488) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769417) (lf 720976) (lf 66526963769417) (lf 66526963769417)) (lf 17114816747)) (node (node (lf 828750302635278472) (lf 8855392004271011168284) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124059) (lf 16576610384) (lf 4094124059) (lf 4094124059)) (node (lf 70925010329689) (lf 8707854084876131860516) (lf 70925010329689) (lf 70925010329689)) (lf 70926084087873)) (node (node (lf 855771900802187414) (lf 9150548923247225389096) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 96718788228420168508112928) (lf 8707529812508821061644) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 13282196226605658701896) (lf 3162439))) (node (node (node (lf 1335443) (lf 1008893187278503966) (lf 1335443) (lf 1335443)) (node (lf 483375) (lf 9150666034429723279432) (lf 483375) (lf 483375)) (node (lf 16040714439) (lf 120956614574106) (lf 16040714439) (lf 16040714439)) (lf 2023603)) (node (node (lf 14161207443) (lf 1144052853146370172) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 98415686582284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832853203) (lf 130856782774366) (lf 14832853203) (lf 14832853203)) (lf 139105067049149)) (node (node (lf 15944730714125) (lf 8855473069064303984668) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 9445363544462503018504) (lf 4094124061) (lf 4094124061)) (node (lf 141302345490593) (lf 990895278289256508) (lf 141302345490593) (lf 141302345490593)) (lf 141304224555201)) (node (node (lf 106113677910169) (lf 9150539919346505515054) (lf 106113677910169) (lf 106113677910169)) (node (lf 7121298999747529801888) (lf 8781370831999322030092) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8389501029) (lf 3227993))) (node (node (node (lf 1105927) (lf 1116988374428614702) (lf 1105927) (lf 1105927)) (node (lf 7315267621) (lf 9298239993616737894484) (lf 7315267621) (lf 7315267621)) (node (lf 14832804051) (lf 96768029491236) (lf 14832804051) (lf 14832804051)) (lf 16712114357)) (node (node (lf 117110136348821) (lf 8264852999531353325596) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515687) (lf 12013830180) (lf 1515687) (lf 1515687)) (node (lf 105181121517887267174711324) (lf 8707583863400931000346) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 115457101795695841518534718)) (node (node (lf 85837127663781805736280076) (lf 8412724190796216795166) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100905971869) (lf 6936669400828223897608) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443613413) (lf 9445732885811436437596) (lf 16443613413) (lf 16443613413)) (lf 3178773)) (node (node (lf 1017911383462019235) (lf 9150485879449511854132) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 98531217821735768226848834) (lf 8707655913298387664908) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 69826438324271) (lf 3309929))) (node (node (node (lf 110511187370117) (lf 1080969473014235200) (lf 110511187370117) (lf 110511187370117)) (node (lf 1450033) (lf 9372063005305799114848) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 130853695766576) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658034777)) (node (node (lf 18143619751945) (lf 8855220867485170778140) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362543129) (lf 1112485875318915098) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701855) (lf 990879885126402080) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841345)) (node (node (lf 103914386137229) (lf 8486340035802906968104) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575611) (lf 103363488743436) (lf 12953575611) (lf 12953575611)) (lf 8121016421) (lf 3375401)) (node (node (lf 1026919682161262724) (lf 8486457139288823463994) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973286983) (lf 1152998479011381260) (lf 5973286983) (lf 5973286983)) (lf 9372022478413690945710) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 864776899690758172) (lf 548883) (lf 548883)) (node (lf 92919941079177) (lf 9371954901322555981888) (lf 92919941079177) (lf 92919941079177)) (node (lf 6241787981) (lf 9932832788) (lf 6241787981) (lf 6241787981)) (lf 132507124990128)) (node (node (lf 3288604685) (lf 1035953267949748324) (lf 3288604685) (lf 3288604685)) (node (lf 131954281685166) (lf 12013633548) (lf 131954281685166) (lf 131954281685166)) (node (lf 103972048137830297584074776) (lf 15972810832) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2072701)) (node (node (lf 10404368998033204142098) (lf 9150548916650155622428) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 138001394393243) (lf 130853897093200) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332555800657) (lf 891809489148756016) (lf 53332555800657) (lf 53332555800657)) (lf 141304359002353)) (node (node (lf 999903581552459926) (lf 8855464068462118993960) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691323553) (lf 6493947545257412608012) (lf 106115691323553) (lf 106115691323553)) (lf 1925227) (lf 3293511))) (node (node (node (lf 1409392645) (lf 1144001176099864606) (lf 1409392645) (lf 1409392645)) (node (lf 401445) (lf 8412679184486756958292) (lf 401445) (lf 401445)) (node (lf 6510223433) (lf 140747824168986) (lf 6510223433) (lf 6510223433)) (lf 1859795)) (node (node (lf 29139004497941) (lf 9150341748868272947224) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 1062947927746248716) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846151899) (lf 6493974571253223391252) (lf 16846151899) (lf 16846151899)) (lf 139104664527069)) (node (node (lf 51129237069837) (lf 9298239962830412316700) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723839311925) (lf 90169080578056) (lf 68723839311925) (lf 68723839311925)) (node (lf 140752589652128) (lf 1071965570347958342) (lf 140752589652128) (lf 140752589652128)) (lf 9482770506747171700960)) (node (node (lf 123705863938201) (lf 9298167915131978907694) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602264933327044768) (lf 738667310608580620) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104396091621) (lf 3244381))) (node (node (node (lf 10134560903) (lf 1116991672963498036) (lf 10134560903) (lf 10134560903)) (node (lf 4093943821) (lf 8855446079352376918102) (lf 4093943821) (lf 4093943821)) (node (lf 14832803989) (lf 11006574628) (lf 14832803989) (lf 14832803989)) (lf 16443547861)) (node (node (lf 7822230218758660702340) (lf 7379454319987958022172) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1466535) (lf 12616958003) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 8707709964190497603610) (lf 139103322218709) (lf 139103322218709)) (lf 141304358887615)) (node (node (lf 103914654638235) (lf 9372062969021915398174) (lf 103914654638235) (lf 103914654638235)) (node (lf 1135012671898730652) (lf 8707601867903835865096) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1099008066820260004) (lf 3293461)) (node (node (lf 88255274414891845003001860) (lf 9150620987438333214772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118210990497927) (lf 8117414146134136815628) (lf 118210990497927) (lf 118210990497927)) (lf 110620845065368920025317422) (lf 3244399))) (node (node (node (lf 900812293645844612) (lf 1026930675532202056) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3288719401) (lf 9150666049822886068324) (lf 3288719401) (lf 3288719401)) (node (lf 48934106603593) (lf 12617187388) (lf 48934106603593) (lf 48934106603593)) (lf 1153058410315284664)) (node (node (lf 84628054252200188107210760) (lf 7822257242551085383708) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953526453) (lf 98417028759584) (lf 12953526453) (lf 12953526453)) (node (lf 123710025162911) (lf 7305703376888051138596) (lf 123710025162911) (lf 123710025162911)) (lf 70927023743073)) (node (node (lf 6936696433977169445004) (lf 9371783751342576058408) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819325103) (lf 120955675049996) (lf 12819325103) (lf 12819325103)) (lf 7584145449) (lf 3408183)) (node (node (lf 11342766243) (lf 9298122885732774887482) (lf 11342766243) (lf 11342766243)) (node (lf 5436416009) (lf 1071933684510818316) (lf 5436416009) (lf 5436416009)) (lf 8657969263) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 1026906486276390940) (lf 1138821) (lf 1138821)) (node (lf 101716168319113) (lf 9372026958916594040896) (lf 101716168319113) (lf 101716168319113)) (node (lf 6241755149) (lf 130851816718356) (lf 6241755149) (lf 6241755149)) (lf 2023669)) (node (node (lf 5436219401) (lf 1144039659006836836) (lf 5436219401) (lf 5436219401)) (node (lf 483379) (lf 806229005090111500) (lf 483379) (lf 483379)) (node (lf 6241869907) (lf 15838576728) (lf 6241869907) (lf 6241869907)) (lf 70926889492541)) (node (node (lf 8043618172539944263818) (lf 8855446047466539712540) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126003273486450842) (lf 76974940848136) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555735073) (lf 990888681219424304) (lf 53332555735073) (lf 53332555735073)) (lf 141304358904033)) (node (node (lf 6509830175) (lf 9298194933431208296488) (lf 6509830175) (lf 6509830175)) (node (lf 106115557171361) (lf 8117261023746805940236) (lf 106115557171361) (lf 106115557171361)) (lf 876643) (lf 3293515))) (node (node (node (lf 11074084997) (lf 1026913083346157608) (lf 11074084997) (lf 11074084997)) (node (lf 499749) (lf 8486511196778003169364) (lf 499749) (lf 499749)) (node (lf 14698586323) (lf 108862389141536) (lf 14698586323) (lf 14698586323)) (lf 8389599349)) (node (node (lf 83418980840614172431630340) (lf 8855337958876459368472) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 12013699092) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 8117360107336654782484) (lf 1810525) (lf 1810525)) (lf 9445872513900345131228)) (node (node (lf 33537319477261) (lf 6420223629252828135454) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557187765) (lf 9127460872) (lf 106115557187765) (lf 106115557187765)) (node (lf 15369789603) (lf 999920069864292432) (lf 15369789603) (lf 15369789603)) (lf 9482770504547611443392)) (node (node (lf 1008894837821505688) (lf 9298239972726016966702) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15369674953) (lf 8781388846397831544844) (lf 15369674953) (lf 15369674953)) (lf 138554371817700) (lf 3211615))) (node (node (node (lf 13356032135) (lf 1026922978950807610) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 8855464099248444571744) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 140748495257636) (lf 1761367) (lf 1761367)) (lf 1040503)) (node (node (lf 10268893331) (lf 8486258964412544385052) (lf 10268893331) (lf 10268893331)) (node (lf 2023615) (lf 1466448) (lf 2023615) (lf 2023615)) (node (lf 1135030266232520916) (lf 8191345245313766752282) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9445881521099734106302)) (node (node (lf 121506572230797) (lf 8855220874082240544808) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362592315) (lf 8781541966586139164680) (lf 4362592315) (lf 4362592315)) (lf 6912794663) (lf 3162395)) (node (node (lf 99517145063557) (lf 8855301948771138011194) (lf 99517145063557) (lf 99517145063557)) (node (lf 963883583378350214) (lf 891789697939456012) (lf 963883583378350214) (lf 963883583378350214)) (lf 140203907735783) (lf 3359091))) (node (node (node (lf 1155211) (lf 1035944471856726100) (lf 1155211) (lf 1155211)) (node (lf 7583703081) (lf 9372081023002843512934) (lf 7583703081) (lf 7583703081)) (node (lf 66526426882121) (lf 130854501072956) (lf 66526426882121) (lf 66526426882121)) (lf 2056315)) (node (node (lf 88520954912905) (lf 9150422815860589019164) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526441) (lf 98418102501424) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 8117414159328276348964) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889590881)) (node (node (lf 1302559) (lf 7896161319033439420456) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 140746884644876) (lf 17114325167) (lf 17114325167)) (lf 8121098341) (lf 3522875)) (node (node (lf 11745419427) (lf 8855464078357723643962) (lf 11745419427) (lf 11745419427)) (node (lf 876621) (lf 8781641047976964751372) (lf 876621) (lf 876621)) (lf 62129856716849) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 1134992877333479452) (lf 1204359) (lf 1204359)) (node (lf 792726454291169416) (lf 9150548940839411433544) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 103364428267546) (lf 6375989319) (lf 6375989319)) (lf 2007219)) (node (node (lf 10134659219) (lf 1117024657037197379) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 806241099718197260) (lf 1466515) (lf 1466515)) (node (lf 8255168603) (lf 129757136912476) (lf 8255168603) (lf 8255168603)) (lf 114852675792889672121417788)) (node (node (lf 18143888236565) (lf 8486529180390187106332) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362575931) (lf 630578719991365640) (lf 4362575931) (lf 4362575931)) (node (lf 70925010280481) (lf 1062946276331159600) (lf 70925010280481) (lf 70925010280481)) (lf 141304224751841)) (node (node (lf 6510092321) (lf 9372080988917983051816) (lf 6510092321) (lf 6510092321)) (node (lf 106115288670369) (lf 6936696424625011425292) (lf 106115288670369) (lf 106115288670369)) (lf 16040943843) (lf 3244369))) (node (node (node (lf 1155205) (lf 1134999474403246120) (lf 1155205) (lf 1155205)) (node (lf 892989) (lf 8855473099850629562452) (lf 892989) (lf 892989)) (node (lf 1744981) (lf 122056528871456) (lf 1744981) (lf 1744981)) (lf 7852564565)) (node (node (lf 99516339658901) (lf 9150620972045170425880) (lf 99516339658901) (lf 99516339658901)) (node (lf 516153) (lf 10335739930) (lf 516153) (lf 516153)) (node (lf 68725718556701) (lf 6051252716781923729434) (lf 68725718556701) (lf 68725718556701)) (lf 2089087)) (node (node (lf 51129237020685) (lf 9150341752166807830558) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021045) (lf 129751499767816) (lf 139100906021045) (lf 139100906021045)) (node (lf 7315693605) (lf 1153052355081388112) (lf 7315693605) (lf 7315693605)) (lf 3326211)) (node (node (lf 303139) (lf 8855274923874838855732) (lf 303139) (lf 303139)) (node (lf 125358554284164) (lf 792710505600253964) (lf 125358554284164) (lf 125358554284164)) (lf 69826572574827) (lf 3514795))) (node (node (node (lf 79791760605869319544422404) (lf 1144016569262653498) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 104465417232550) (lf 9298194964217533874272) (lf 104465417232550) (lf 104465417232550)) (node (lf 122609976631495) (lf 11811881008) (lf 122609976631495) (lf 122609976631495)) (lf 2023655)) (node (node (lf 14429708439) (lf 9371702679952213475356) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 15839158380) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232471708) (lf 8117360113933724549152) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2105473)) (node (node (lf 121506840682645) (lf 6862999535715749363752) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228341791) (lf 84671790792716) (lf 4228341791) (lf 4228341791)) (lf 1108016365720846502) (lf 3522845)) (node (node (lf 810740302977712260) (lf 9298059835337991585850) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1646665) (lf 76971720179724) (lf 1646665) (lf 1646665)) (lf 9372026984762366017742) (lf 3424633))) (node (node (node (lf 237581) (lf 1026938372113596502) (lf 237581) (lf 237581)) (node (lf 7583703081) (lf 806221308240166920) (lf 7583703081) (lf 7583703081)) (node (lf 53332287332377) (lf 120959567364166) (lf 53332287332377) (lf 53332287332377)) (lf 17114833147)) (node (node (lf 6789122479188201341064) (lf 9150485866255372320796) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622825) (lf 1112518862144634928) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 999889283538616356) (lf 1843297) (lf 1843297)) (lf 70926889394241)) (node (node (lf 105014166282395) (lf 9150539916047970631720) (lf 105014166282395) (lf 105014166282395)) (node (lf 96718788228421268288241712) (lf 6936642381429482881036) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 8121098313) (lf 3440961)) (node (node (lf 15503515783) (lf 9298194943326812946490) (lf 15503515783) (lf 15503515783)) (node (lf 12175328519692063703106) (lf 9445795892225754628108) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 8657969233) (lf 3277185))))) (node (node (node (node (node (lf 155655) (lf 1026904287253135384) (lf 155655) (lf 155655)) (node (lf 3288670217) (lf 8855446067257749012544) (lf 3288670217) (lf 3288670217)) (node (lf 1794187) (lf 103364025614356) (lf 1794187) (lf 1794187)) (lf 141303419363505)) (node (node (lf 2214699017) (lf 1117015860944044099) (lf 2214699017) (lf 2214699017)) (node (lf 132504104607913) (lf 98415418146824) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526963769369) (lf 14764703824) (lf 66526963769369) (lf 66526963769369)) (lf 17114816699)) (node (node (lf 828750302635262088) (lf 9150539909450900865052) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 94905178124558541550665754) (lf 122057803939920) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690018337) (lf 846773492338098224) (lf 53332690018337) (lf 53332690018337)) (lf 116061638510497148659695712)) (node (node (lf 999887088878043286) (lf 9150593959243499175976) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 106115691421873) (lf 8781316788803793485836) (lf 106115691421873) (lf 106115691421873)) (lf 13282160192310947151912) (lf 3211591))) (node (node (node (lf 729663413244969092) (lf 1026907585788018718) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 483363) (lf 9298239987019668127816) (lf 483363) (lf 483363)) (node (lf 16040845519) (lf 122056126218266) (lf 16040845519) (lf 16040845519)) (lf 2056419)) (node (node (lf 14161240211) (lf 6420223625954293252120) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 135799081992204) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846135515) (lf 130857722298476) (lf 16846135515) (lf 16846135515)) (lf 141304224653533)) (node (node (lf 33537051025429) (lf 9150620974244193681436) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107771) (lf 81372987424776) (lf 8389107771) (lf 8389107771)) (node (lf 141302345474209) (lf 108857557385286) (lf 141302345474209) (lf 141302345474209)) (lf 141303956250849)) (node (node (lf 123705863954585) (lf 9298113871936450363438) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933595545776) (lf 6493992581253686394892) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 110016824881924623630630988) (lf 3277145))) (node (node (node (lf 4764803079) (lf 1135002772938129454) (lf 4764803079) (lf 4764803079)) (node (lf 4094042125) (lf 9298276022413756923988) (lf 4094042125) (lf 4094042125)) (node (lf 121510330785941) (lf 103365099356196) (lf 121510330785941) (lf 121510330785941)) (lf 16980549861)) (node (node (lf 6641530511650192507012) (lf 9371657643955939688476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515671) (lf 16577232932) (lf 1515671) (lf 1515671)) (node (lf 105181121531399715324264476) (lf 6493992588950267789338) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 141304358985967)) (node (node (lf 85837127663781805736230924) (lf 9298167906335885885470) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 864795044787683484) (lf 8117261021547782684680) (lf 864795044787683484) (lf 864795044787683484)) (lf 134706081079461) (lf 3195157)) (node (node (lf 1351717) (lf 9150548929844295155764) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 8781442889593360089100) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 69826438291503) (lf 3195245))) (node (node (node (lf 110512261243017) (lf 1116998270033264704) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719401) (lf 9372081019704308629600) (lf 3288719401) (lf 3288719401)) (node (lf 1108003719927611542) (lf 140749300564016) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8120901689)) (node (node (lf 48930482233365) (lf 9150368772665060474908) (lf 48930482233365) (lf 48930482233365)) (node (lf 8120705081) (lf 1112492472388780058) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 990879885126467616) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808625)) (node (node (lf 121506572181645) (lf 8855274917277769089064) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 108861046964236) (lf 12953575599) (lf 12953575599)) (lf 6913040425) (lf 3457321)) (node (node (lf 1026919682362613892) (lf 8855392020763685584954) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4899528713) (lf 990868890010189836) (lf 4899528713) (lf 4899528713)) (lf 1974385) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 900805696709787676) (lf 548899) (lf 548899)) (node (lf 97318121824393) (lf 8855473088855513284672) (lf 97318121824393) (lf 97318121824393)) (node (lf 7315529805) (lf 120956211920916) (lf 7315529805) (lf 7315529805)) (lf 140753663541424)) (node (node (lf 5436088333) (lf 1080989264223535204) (lf 5436088333) (lf 5436088333)) (node (lf 1080969475564880040) (lf 9396215820) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 103972048137830297449857048) (lf 17180917840) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 70926889607261)) (node (node (lf 10404369013426366930962) (lf 9371909845535072895004) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 855787295844221082) (lf 135805658841168) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 70925010313305) (lf 8117459201921619902512) (lf 70925010313305) (lf 70925010313305)) (lf 141304359002337)) (node (node (lf 1318945) (lf 9150611973642008690728) (lf 1318945) (lf 1318945)) (node (lf 141300197744817) (lf 6936669403027247153164) (lf 141300197744817) (lf 141300197744817)) (lf 7449976939) (lf 3162443))) (node (node (node (lf 2483200005) (lf 783718703467708456) (lf 2483200005) (lf 2483200005)) (node (lf 499761) (lf 9150548947436481200212) (lf 499761) (lf 499761)) (node (lf 7584096337) (lf 90170691190816) (lf 7584096337) (lf 7584096337)) (lf 1859763)) (node (node (lf 46731190542357) (lf 9371702677753190219800) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702859460773) (lf 1112518859728715788) (lf 134702859460773) (lf 134702859460773)) (node (lf 14967070875) (lf 7305703368091958116372) (lf 14967070875) (lf 14967070875)) (lf 139104664527037)) (node (node (lf 51131384569883) (lf 9298275991627431346204) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362575901) (lf 96766150443016) (lf 4362575901) (lf 4362575901)) (node (lf 106993846205060452603936802) (lf 8781641079862801956934) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 9482770506747171700928)) (node (node (lf 123708011454621) (lf 9150611976940543574062) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602263833815416992) (lf 8117306059743079727116) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1135039063399416036) (lf 3277149))) (node (node (node (lf 11208302727) (lf 864793392365174842) (lf 11208302727) (lf 11208302727)) (node (lf 7315365925) (lf 8855473100950141190230) (lf 7315365925) (lf 7315365925)) (node (lf 134705007206549) (lf 120957285662756) (lf 134705007206549) (lf 134705007206549)) (lf 16443547829)) (node (node (lf 7822230220957683957892) (lf 7822176177757792567324) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1466519) (lf 12617932860) (lf 1466519) (lf 1466519)) (node (lf 123709890928797) (lf 891797393983979546) (lf 123709890928797) (lf 123709890928797)) (lf 141304358756543)) (node (node (lf 121506840682651) (lf 6862972514117985091624) (lf 121506840682651) (lf 121506840682651)) (node (lf 1135011022429913244) (lf 8117414143935113560072) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 1892455) (lf 3326229)) (node (node (lf 99517145063587) (lf 9150666023434607001652) (lf 99517145063587) (lf 99517145063587)) (node (lf 127007083520135) (lf 8707709956493916209164) (lf 127007083520135) (lf 127007083520135)) (lf 132507192090855) (lf 3285391))) (node (node (node (lf 7379454317793297612932) (lf 1117002668079775816) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4362477615) (lf 9150666050922397696102) (lf 4362477615) (lf 4362477615)) (node (lf 66526426882133) (lf 120958896275516) (lf 66526426882133) (lf 66526426882133)) (lf 1153058410315284664)) (node (node (lf 88520954929301) (lf 8264979100320919928860) (lf 88520954929301) (lf 88520954929301)) (node (lf 12416622761) (lf 806241101328810020) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 792723700276658212) (lf 140202833862815) (lf 140202833862815)) (lf 70927023743041)) (node (node (lf 8117288054694580748428) (lf 8486403086197690269736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819325087) (lf 122055186694156) (lf 12819325087) (lf 12819325087)) (lf 8121016393) (lf 3424567)) (node (node (lf 11745435815) (lf 8486511182484352008250) (lf 11745435815) (lf 11745435815)) (node (lf 5973286921) (lf 1152998479011446796) (lf 5973286921) (lf 5973286921)) (lf 7584211025) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 1035913685531148316) (lf 1204357) (lf 1204357)) (node (lf 101716705222793) (lf 9372062987713613070400) (lf 101716705222793) (lf 101716705222793)) (node (lf 5436465223) (lf 87971265249306) (lf 5436465223) (lf 5436465223)) (lf 2056437)) (node (node (lf 5436219425) (lf 1080990363735162982) (lf 5436219425) (lf 5436219425)) (node (lf 1482931) (lf 1112473779751305228) (lf 1482931) (lf 1482931)) (node (lf 8255152219) (lf 15972810840) (lf 8255152219) (lf 8255152219)) (lf 70926889361469)) (node (node (lf 8043618171440365453450) (lf 9150593952646429409308) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 5903588682303826657288) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 70925010313249) (lf 999895880608383024) (lf 70925010313249) (lf 70925010313249)) (lf 141304358904001)) (node (node (lf 4362346525) (lf 9150666016837537234984) (lf 4362346525) (lf 4362346525)) (node (lf 106115557105825) (lf 8707556834106585333772) (lf 106115557105825) (lf 106115557105825)) (lf 16040960235) (lf 3342667))) (node (node (node (lf 1122437) (lf 1035920282600914984) (lf 1122437) (lf 1122437)) (node (lf 303117) (lf 9150593983432754987092) (lf 303117) (lf 303117)) (node (lf 14295916691) (lf 10738073632) (lf 14295916691) (lf 14295916691)) (lf 8121131093)) (node (node (lf 83418980840616371454885892) (lf 9150485864056349065240) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9002857885867424759956) (lf 16577101844) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057749) (lf 8781442893991406600212) (lf 68725987057749) (lf 68725987057749)) (lf 9445872513900345131196)) (node (node (lf 51129505521677) (lf 6862945487022662680606) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557187741) (lf 9127526408) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504007331) (lf 1153042459476590672) (lf 15504007331) (lf 15504007331)) (lf 9482761497348356702400)) (node (node (lf 1008911880453079196) (lf 9298276001523035996206) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 15302557896) (lf 9445471633052583362572) (lf 15302557896) (lf 15302557896)) (lf 138554573168868) (lf 3277151))) (node (node (node (lf 891803995751907463) (lf 1080966174479351866) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 7449485359) (lf 9298185957018279116896) (lf 7449485359) (lf 7449485359)) (node (lf 48934106587207) (lf 103365904662576) (lf 48934106587207) (lf 48934106587207)) (lf 974951)) (node (node (lf 10671562903) (lf 8855193845887406506012) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 2023504) (lf 1368215) (lf 1368215)) (node (lf 1008927827197329564) (lf 9445723842328297963546) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 9445881521099733975230)) (node (node (lf 121508719730843) (lf 9150368779262130241576) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592303) (lf 74772696924168) (lf 4362592303) (lf 4362592303)) (lf 131407143526599) (lf 3195163)) (node (node (lf 125906229469349) (lf 7822320309438543102010) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035941177416278150) (lf 8117459182130410602508) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 140203907735759) (lf 3391859))) (node (node (node (lf 1269899) (lf 1117009265149542484) (lf 1269899) (lf 1269899)) (node (lf 532529) (lf 9298276037806919712880) (lf 532529) (lf 532529)) (node (lf 66526426882073) (lf 140750105870396) (lf 66526426882073) (lf 66526426882073)) (lf 8523849851)) (node (node (lf 101715631349909) (lf 9297996768450533867548) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526425) (lf 135801497911344) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 8781496945983028166692) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889590849)) (node (node (lf 52229017165851) (lf 8265096200508301541416) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325151) (lf 5682263784414951669772) (lf 17114325151) (lf 17114325151)) (lf 7584129065) (lf 3350935)) (node (node (lf 15503515811) (lf 9150611983537613340730) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 9445723834631716569100) (lf 745551) (lf 745551)) (lf 8657969261) (lf 3408255)))) (node (node (node (node (lf 1335431) (lf 837756401438113822) (lf 1335431) (lf 1335431)) (node (lf 828755251310133384) (lf 8855446071655795523656) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449731143) (lf 108861986488346) (lf 7449731143) (lf 7449731143)) (lf 2056439)) (node (node (lf 10403094675) (lf 1135039056821846128) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 1112485874379390988) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 130856648556636) (lf 6376087579) (lf 6376087579)) (lf 141304224768221)) (node (node (lf 18143888236557) (lf 8855464061865049227292) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723839311931) (lf 630578720528236552) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095537184) (lf 1071953475720118320) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 141304224751809)) (node (node (lf 88521357631641) (lf 9150485876150976970798) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197695665) (lf 720652912099065868) (lf 141300197695665) (lf 141300197695665)) (lf 16846282987) (lf 3260753))) (node (node (node (lf 11074183301) (lf 1008901983371526190) (lf 11074183301) (lf 11074183301)) (node (lf 892941) (lf 9150621005030519259220) (lf 892941) (lf 892941)) (node (lf 48933972369429) (lf 129753110380576) (lf 48933972369429) (lf 48933972369429)) (lf 16980582645)) (node (node (lf 117108525703317) (lf 9150666008041444212760) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123072213014) (lf 16577151002) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 105181121531399715726983244) (lf 6936696432321592819738) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 70927023726687)) (node (node (lf 51131384569877) (lf 8265096195010743402526) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557138589) (lf 130851011411976) (lf 106115557138589) (lf 106115557138589)) (node (lf 15906676963) (lf 1062970465587003480) (lf 15906676963) (lf 15906676963)) (lf 3383707)) (node (node (lf 11208532131) (lf 8265006135112823734324) (lf 11208532131) (lf 11208532131)) (node (lf 15302557828) (lf 792710506137124876) (lf 15302557828) (lf 15302557828)) (lf 69826572574823) (lf 3195235))) (node (node (node (lf 92919001325703) (lf 954868683447631936) (lf 92919001325703) (lf 92919001325703)) (node (lf 130853696299174) (lf 9150666047623862812768) (lf 130853696299174) (lf 130853696299174)) (node (lf 122609976631447) (lf 120958090969136) (lf 122609976631447) (lf 122609976631447)) (lf 2023639)) (node (node (lf 14429642887) (lf 7822203199355556839452) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 16577822828) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 8707655924293503942688) (lf 1826911) (lf 1826911)) (lf 70927023841401)) (node (node (lf 103914654638221) (lf 9150395800859894513704) (lf 103914654638221) (lf 103914654638221)) (node (lf 8523341883) (lf 87970325725196) (lf 8523341883) (lf 8523341883)) (lf 1108012517094375590) (lf 3359007)) (node (node (lf 1026919682362613922) (lf 7896161328929044070458) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 48933703852103) (lf 999876089399083020) (lf 48933703852103) (lf 48933703852103)) (lf 9372026984762366017710) (lf 3449251))) (node (node (node (lf 630797) (lf 1144031962425442390) (lf 630797) (lf 630797)) (node (lf 7583834161) (lf 1112466082901360648) (lf 7583834161) (lf 7583834161)) (node (lf 66526426865737) (lf 122059079008326) (lf 66526426865737) (lf 66526426865737)) (lf 16980599019)) (node (node (lf 720660063086346376) (lf 8265096193911231774748) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 16711622809) (lf 1112510066856788028) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051161) (lf 1062939679261327396) (lf 53332690051161) (lf 53332690051161)) (lf 70926621089889)) (node (node (lf 122606352326811) (lf 9298113868637915480104) (lf 122606352326811) (lf 122606352326811)) (node (lf 96718788228421268288241696) (lf 666609716033650700) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8121098281) (lf 3473729)) (node (node (lf 8486285992611741450374) (lf 9150666026733141884986) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794255) (lf 9445804899425009385484) (lf 1794255) (lf 1794255)) (lf 8657969201) (lf 3309953))))) (node (node (node (node (node (lf 286727) (lf 756690508633669660) (lf 286727) (lf 286727)) (node (lf 89462576903014139050622984) (lf 9150593972437638709312) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1925259) (lf 108861583835156) (lf 1925259) (lf 1925259)) (lf 141303419347121)) (node (node (lf 3288440841) (lf 1135030260728823904) (lf 3288440841) (lf 3288440841)) (node (lf 105564995961000) (lf 1112511162878771208) (lf 105564995961000) (lf 105564995961000)) (node (lf 103972048137830297584173128) (lf 14898937936) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 16846250171)) (node (node (lf 1269787) (lf 9371900838335818137628) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 135804584968272) (lf 105016045559963) (lf 105016045559963)) (node (lf 70925010329681) (lf 846773492874969136) (lf 70925010329681) (lf 70925010329681)) (lf 116061638510494949099438144)) (node (node (lf 999903581619609754) (lf 9298167911833444024360) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 106115691421857) (lf 5903651734897633214476) (lf 106115691421857) (lf 106115691421857)) (lf 13282196226605658472488) (lf 3227975))) (node (node (node (lf 1409359877) (lf 1116979578335592478) (lf 1409359877) (lf 1409359877)) (node (lf 876603) (lf 9372062992111659581512) (lf 876603) (lf 876603)) (node (lf 130856783569094) (lf 129752707727386) (lf 130856783569094) (lf 130856783569094)) (lf 2056403)) (node (node (lf 7748434236364146507923) (lf 7084306412609045069848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 1112510063635562508) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853147) (lf 6936669407425293664276) (lf 14832853147) (lf 14832853147)) (lf 141304224653501)) (node (node (lf 51129237069845) (lf 9298194926834138529820) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860061) (lf 84671522357256) (lf 68723570860061) (lf 68723570860061)) (node (lf 140752589668572) (lf 990900775847329862) (lf 140752589668572) (lf 140752589668572)) (lf 141303956250817)) (node (node (lf 123708011454623) (lf 8855401021365870575662) (lf 123708011454623) (lf 123708011454623)) (node (lf 9445602264933595545760) (lf 7305649320498383061004) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 132507057873125) (lf 3178845))) (node (node (node (lf 4764917767) (lf 900818890849321012) (lf 4764917767) (lf 4764917767)) (node (lf 7315365937) (lf 9372062998708729348180) (lf 7315365937) (lf 7315365937)) (node (lf 14295916693) (lf 108862657576996) (lf 14295916693) (lf 14295916693)) (lf 16980549845)) (node (node (lf 7822122132367603810436) (lf 6420223628153316507676) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2023609) (lf 12013928496) (lf 2023609) (lf 2023609)) (node (lf 123709890978005) (lf 8117360110635189665818) (lf 123709890978005) (lf 123709890978005)) (lf 141304358985951)) (node (node (lf 88521223397525) (lf 9150666011339979096094) (lf 88521223397525) (lf 88521223397525)) (node (lf 1135012671898730676) (lf 6936714436824497684488) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 15906676901) (lf 3227925)) (node (node (lf 3557105701) (lf 9150593965840568942644) (lf 3557105701) (lf 3557105701)) (node (lf 98531217785703672605851654) (lf 7305757406889440149516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826438094895) (lf 3162479))) (node (node (node (lf 756688309476966532) (lf 1135012668542779456) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 401455) (lf 8855473108646722584676) (lf 401455) (lf 401455)) (node (lf 1108007568553853078) (lf 108864268189756) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 113643749955258445950812216)) (node (node (lf 48929945329673) (lf 9297942725255005323292) (lf 48929945329673) (lf 48929945329673)) (node (lf 8120639529) (lf 1112510064575086618) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 8191345248612301635616) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023808609)) (node (node (lf 121508719730837) (lf 9150422822457658785832) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575583) (lf 9395896332) (lf 12953575583) (lf 12953575583)) (lf 8121098343) (lf 3195179)) (node (node (lf 6912548903) (lf 9150539925943575281722) (lf 6912548903) (lf 6912548903)) (node (lf 5973352521) (lf 999876089399148556) (lf 5973352521) (lf 5973352521)) (lf 7584211053) (lf 3375485)))) (node (node (node (node (lf 9518817198302440767492) (lf 954848892238331932) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716705222821) (lf 9150666030031676768320) (lf 101716705222821) (lf 101716705222821)) (node (lf 5436448781) (lf 122055723565076) (lf 5436448781) (lf 5436448781)) (lf 140753663525040)) (node (node (lf 5436219405) (lf 1117018061242564708) (lf 5436219405) (lf 5436219405)) (node (lf 131954281685160) (lf 16577036300) (lf 131954281685160) (lf 131954281685160)) (node (lf 1794139) (lf 14764703832) (lf 1794139) (lf 1794139)) (lf 70926889558109)) (node (node (lf 6862900449933387776138) (lf 8412724189696705167388) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004373065261234) (lf 140749501890640) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332555800609) (lf 8781541988576371720240) (lf 53332555800609) (lf 53332555800609)) (lf 141304358969569)) (node (node (lf 2214846493) (lf 8855473075661373751336) (lf 2214846493) (lf 2214846493)) (node (lf 141300197744801) (lf 693631313797922828) (lf 141300197744801) (lf 141300197744801)) (lf 893035) (lf 3195211))) (node (node (node (lf 9463472261) (lf 954855489308098600) (lf 9463472261) (lf 9463472261)) (node (lf 401421) (lf 9371909876321398472788) (lf 401421) (lf 401421)) (node (lf 101553901350691461298487368) (lf 96767761055776) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 9224480056518695862450)) (node (node (lf 83417800140907063963435012) (lf 9150395792063801491480) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702859460757) (lf 1112519959240359948) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698569883) (lf 792714903646765076) (lf 14698569883) (lf 14698569883)) (lf 139104664395965)) (node (node (lf 18143888187405) (lf 9372062967922403770396) (lf 18143888187405) (lf 18143888187405)) (node (lf 8389140541) (lf 103363220307976) (lf 8389140541) (lf 8389140541)) (node (lf 15504023779) (lf 8781650087062056714310) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171569856)) (node (node (lf 123708011454617) (lf 9298194936729743179822) (lf 123708011454617) (lf 123708011454617)) (node (lf 581699) (lf 8191093036038052151308) (lf 581699) (lf 581699)) (lf 131957302051044) (lf 3342685))) (node (node (node (lf 13355786375) (lf 954865384912748602) (lf 13355786375) (lf 13355786375)) (node (lf 7315169293) (lf 9372081014206750490710) (lf 7315169293) (lf 7315169293)) (node (lf 16443416725) (lf 129753378816036) (lf 16443416725) (lf 16443416725)) (lf 16443416757)) (node (node (lf 7822230220957885309060) (lf 8264898035527627112476) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564839) (lf 13289021510) (lf 1564839) (lf 1564839)) (node (lf 139103322218653) (lf 1153006175592775706) (lf 139103322218653) (lf 139103322218653)) (lf 140203773386943)) (node (node (lf 103914386186389) (lf 7822203205952626606120) (lf 103914386186389) (lf 103914386186389)) (node (lf 1135012671898681500) (lf 891787498379329544) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 6913024071) (lf 3375385)) (node (node (lf 125905424130211) (lf 9298239976024551850036) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023044231) (lf 8781496932788888633356) (lf 127008023044231) (lf 127008023044231)) (lf 140203907735787) (lf 3309935))) (node (node (node (lf 900812294652502150) (lf 1008922874092453972) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7583703087) (lf 9298240003512342544486) (lf 7583703087) (lf 7583703087)) (node (lf 53332287348809) (lf 122058407919676) (lf 53332287348809) (lf 53332287348809)) (lf 136905708437688)) (node (node (lf 84122774184073) (lf 8486340029205837201436) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 98417297195044) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 8117360116132747804708) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70927023611969)) (node (node (lf 8117414157133615939732) (lf 8855337967672552390696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325179) (lf 129751768203276) (lf 17114325179) (lf 17114325179)) (lf 8121016361) (lf 3359035)) (node (node (lf 11342766215) (lf 9150593969139103825978) (lf 11342766215) (lf 11342766215)) (node (lf 13490512009) (lf 8191345237617185357836) (lf 13490512009) (lf 13490512009)) (lf 7584210993) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 1080949681804935196) (lf 1335429) (lf 1335429)) (node (lf 6789194545579406164104) (lf 8855392028460266979400) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6376005711) (lf 90170288537626) (lf 6376005711) (lf 6376005711)) (lf 2007267)) (node (node (lf 1225005489071423496) (lf 1117019160754192486) (lf 1225005489071423496) (lf 1225005489071423496)) (node (lf 1532083) (lf 1112477078286237708) (lf 1532083) (lf 1532083)) (node (lf 6241869851) (lf 17180917848) (lf 6241869851) (lf 6241869851)) (lf 114852675792889672658419772)) (node (node (lf 8043618172539877081226) (lf 9298167905236374257692) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548349) (lf 6051162634893771505672) (lf 1548349) (lf 1548349)) (node (lf 70925010280529) (lf 1071953475720052784) (lf 70925010280529) (lf 70925010280529)) (lf 141304358772929)) (node (node (lf 6509830173) (lf 9298239969427482083368) (lf 6509830173) (lf 6509830173)) (node (lf 141300197728433) (lf 6051252709085342334988) (lf 141300197728433) (lf 141300197728433)) (lf 15906726115) (lf 3178833))) (node (node (node (lf 10000375941) (lf 1080956278874701864) (lf 10000375941) (lf 10000375941)) (node (lf 892965) (lf 9298167936022699835476) (lf 892965) (lf 892965)) (node (lf 14430134419) (lf 10738139168) (lf 14430134419) (lf 14430134419)) (lf 8121131061)) (node (node (lf 83418980840616371656237060) (lf 8412670144302153367576) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 10335182874) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555767837) (lf 8117414150532183326740) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513899808129212)) (node (node (lf 51131384602653) (lf 7822176178857304195102) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472891) (lf 120955406614536) (lf 139101174472891) (lf 139101174472891)) (node (lf 1053968771944571042) (lf 1071978764487606352) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3227907)) (node (node (lf 1008911880453079192) (lf 9372080992216517935150) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14228717700) (lf 6936768482219049484300) (lf 14228717700) (lf 14228717700)) (lf 1957999) (lf 3318163))) (node (node (node (lf 1122313) (lf 1116994971498381370) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 8855473106447699329120) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232775721031) (lf 108863462883376) (lf 52232775721031) (lf 52232775721031)) (lf 2040055)) (node (node (lf 14429659287) (lf 9150341751067296202780) (lf 14429659287) (lf 14429659287)) (node (lf 2023591) (lf 2023512) (lf 2023591) (lf 2023591)) (node (lf 1135030266232520860) (lf 8117306070738196004896) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445881518900173848766)) (node (node (lf 88521223348365) (lf 9297942731852075089960) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592287) (lf 1152996279988191240) (lf 4362592287) (lf 4362592287)) (lf 131407143297191) (lf 3244315)) (node (node (lf 125905424130181) (lf 8855337977568157040698) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575462789254) (lf 8781541968785162420236) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 140203907735727) (lf 3424627))) (node (node (node (lf 1155085) (lf 1135023663659057236) (lf 1155085) (lf 1155085)) (node (lf 925745) (lf 9372063014101892137072) (lf 925745) (lf 925745)) (node (lf 53332287332425) (lf 13288210502) (lf 53332287332425) (lf 53332287332425)) (lf 8389615675)) (node (node (lf 101715094446217) (lf 8486403079600620503068) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711688377) (lf 1112511165563125808) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 891802891542118436) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926889525345)) (node (node (lf 10551816850933027127318) (lf 8486457129393218813992) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 1581121) (lf 5903624713299868942348) (lf 1581121) (lf 1581121)) (lf 8121000009) (lf 3375425)) (node (node (lf 11745419399) (lf 8855473085556978401338) (lf 11745419399) (lf 11745419399)) (node (lf 876623) (lf 8781650055176219508748) (lf 876623) (lf 876623)) (lf 7584194641) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 864777999202385950) (lf 1204363) (lf 1204363)) (node (lf 828759099802173576) (lf 8855473093253559795784) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449862223) (lf 10335420442) (lf 7449862223) (lf 7449862223)) (lf 2023651)) (node (node (lf 14161191059) (lf 1135043454868357240) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 1112492471449255948) (lf 33538661720085) (lf 33538661720085)) (node (lf 8255135771) (lf 140752253354076) (lf 8255135771) (lf 8255135771)) (lf 139105067180253)) (node (node (lf 33537319477275) (lf 9150611967044938924060) (lf 33537319477275) (lf 33537319477275)) (node (lf 4094124085) (lf 8117197971152999383048) (lf 4094124085) (lf 4094124085)) (node (lf 141302345490653) (lf 8707854091473201627184) (lf 141302345490653) (lf 141302345490653)) (lf 141304224686305)) (node (node (lf 106113677910173) (lf 8265096203806836424750) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197695649) (lf 8117288045344570212364) (lf 141300197695649) (lf 141300197695649)) (lf 1941613) (lf 3293521))) (node (node (node (lf 1220741) (lf 1026916381881040942) (lf 1220741) (lf 1220741)) (node (lf 4094042149) (lf 9298194957620464107604) (lf 4094042149) (lf 4094042149)) (node (lf 51133264076821) (lf 130852622024736) (lf 51133264076821) (lf 51133264076821)) (lf 16712114405)) (node (node (lf 99516071190661) (lf 6198817663272125448220) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515699) (lf 12013797408) (lf 1515699) (lf 1515699)) (node (lf 105180088500219139439820828) (lf 720660608680460314) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 115457138711704186634747966)) (node (node (lf 51131384569869) (lf 9150539910550412492830) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472885) (lf 140746616209416) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307497681061) (lf 1153042459476590680) (lf 130307497681061) (lf 130307497681061)) (lf 3227913)) (node (node (lf 15235063971) (lf 8855301945472603127860) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 8117360102938608271372) (lf 1630279) (lf 1630279)) (lf 69826572574767) (lf 3228009))) (node (node (node (lf 110511187370119) (lf 1008911878976176192) (lf 110511187370119) (lf 110511187370119)) (node (lf 130854635831471) (lf 9372026976508780085344) (lf 130854635831471) (lf 130854635831471)) (node (lf 122609976533143) (lf 122057602613296) (lf 122609976533143) (lf 122609976533143)) (lf 2039929)) (node (node (lf 7895918115861830975622) (lf 8264925057125391384604) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 16577839214) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701911) (lf 8117414157129253093408) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841393)) (node (node (lf 121506840682637) (lf 7822257249148155150376) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341871) (lf 90169349013516) (lf 8523341871) (lf 8523341871)) (lf 1108016365720617126) (lf 3490079)) (node (node (lf 1026913085091496068) (lf 8265096210403906191418) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416071) (lf 1062926485121794060) (lf 5436416071) (lf 5436416071)) (lf 9372026984762365821102) (lf 3473785))) (node (node (node (lf 85771370446980) (lf 1026943869671735392) (lf 85771370446980) (lf 85771370446980)) (node (lf 106114751783081) (lf 12013600776) (lf 106114751783081) (lf 106114751783081)) (node (lf 48933972287513) (lf 129755660517446) (lf 48933972287513) (lf 48933972287513)) (lf 16980599003)) (node (node (lf 828750302635278484) (lf 8412670146501176623132) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9150449853405299277976) (lf 135802974306374) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051153) (lf 1071946878650286116) (lf 53332690051153) (lf 53332690051153)) (lf 70926621089857)) (node (node (lf 122606352326807) (lf 9371900844932887904296) (lf 122606352326807) (lf 122606352326807)) (node (lf 96718788228421268288176160) (lf 666609716570521612) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 7583899689) (lf 3506497)) (node (node (lf 1384489) (lf 9298239979323086733370) (lf 1384489) (lf 1384489)) (node (lf 1925327) (lf 84672327663636) (lf 1925327) (lf 1925327)) (lf 7583965233) (lf 125353654517827))))) (node (node (node (node (node (lf 548871) (lf 837755301926486044) (lf 548871) (lf 548871)) (node (lf 97318121824421) (lf 9298167925027583557696) (lf 97318121824421) (lf 97318121824421)) (node (lf 128657491869834) (lf 9932767252) (lf 128657491869834) (lf 128657491869834)) (lf 140753663541484)) (node (node (lf 5435924489) (lf 1144037459983581280) (lf 5435924489) (lf 5435924489)) (node (lf 131953275027624) (lf 9395658764) (lf 131953275027624) (lf 131953275027624)) (node (lf 103971162662587912732344344) (lf 15838576720) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 9372081034554964132026)) (node (node (lf 32437673631771) (lf 8265105201110486532124) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528627387) (lf 129754385449040) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332689952801) (lf 891809488611885104) (lf 53332689952801) (lf 53332689952801)) (lf 116061638501487749844697152)) (node (node (lf 999903581619609750) (lf 8486529186987256873000) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 141300197744829) (lf 6051225687487578062860) (lf 141300197744829) (lf 141300197744829)) (lf 13282196226605524254760) (lf 3260743))) (node (node (node (lf 2483101701) (lf 1134993976845107230) (lf 2483101701) (lf 2483101701)) (node (lf 1342130966965370914) (lf 9372081006510169096264) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 7583965263) (lf 130852219371546) (lf 7583965263) (lf 7583965263)) (lf 2056371)) (node (node (lf 1220629) (lf 8486258962213521129496) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1112511163147206668) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070931) (lf 8117261028144852451348) (lf 14967070931) (lf 14967070931)) (lf 141304224522429)) (node (node (lf 33537051025421) (lf 9150666010240467468316) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362575925) (lf 87970057289736) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668512) (lf 999907975236288582) (lf 140752589668512) (lf 140752589668512)) (lf 141303419248833)) (node (node (lf 106113677893785) (lf 9150593962542034059310) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595480224) (lf 738667310071709708) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 139104396091627) (lf 3195229))) (node (node (node (lf 4765048839) (lf 1026919680415924276) (lf 4765048839) (lf 4765048839)) (node (lf 7315267597) (lf 9372081013107238862932) (lf 7315267597) (lf 7315267597)) (node (lf 16443482325) (lf 11006509092) (lf 16443482325) (lf 16443482325)) (lf 16980549813)) (node (node (lf 7822230220957885309074) (lf 6862945485923151052828) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564851) (lf 16577331248) (lf 1564851) (lf 1564851)) (node (lf 139103322218715) (lf 8117414153830718210074) (lf 139103322218715) (lf 139103322218715)) (lf 141304358887647)) (node (node (lf 88521223397517) (lf 9298275992726942973982) (lf 88521223397517) (lf 88521223397517)) (node (lf 9298023808194401697948) (lf 738665111048454152) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16443547813) (lf 3277077)) (node (node (lf 6778331173) (lf 9298167918430513791028) (lf 6778331173) (lf 6778331173)) (node (lf 127008023060679) (lf 846753701665669132) (lf 127008023060679) (lf 127008023060679)) (lf 110621361578709332567834702) (lf 3211631))) (node (node (node (lf 900803497552822404) (lf 1144019867797536832) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7583703087) (lf 9150621013826612281444) (lf 7583703087) (lf 7583703087)) (node (lf 53332287348821) (lf 12617121852) (lf 53332287348821) (lf 53332287348821)) (lf 140754200477940)) (node (node (lf 84626873552489231146975240) (lf 7379535384781250838556) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8120639513) (lf 1112511164086730778) (lf 8120639513) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 9445723845626832846880) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023808577)) (node (node (lf 121508719730829) (lf 9297996775047603634216) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114341567) (lf 9395961868) (lf 17114341567) (lf 17114341567)) (lf 7584145481) (lf 3424565)) (node (node (lf 6912532487) (lf 9298113878533520130106) (lf 6912532487) (lf 6912532487)) (node (lf 48933703852041) (lf 1062926485121859596) (lf 48933703852041) (lf 48933703852041)) (lf 62129856946257) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 1008892087766876188) (lf 1106053) (lf 1106053)) (node (lf 97318121808009) (lf 9298239982621621616704) (lf 97318121808009) (lf 97318121808009)) (node (lf 7315628109) (lf 129752305074196) (lf 7315628109) (lf 7315628109)) (lf 111830139851395718072385586)) (node (node (lf 5436088329) (lf 1135032459752079460) (lf 5436088329) (lf 5436088329)) (node (lf 434227) (lf 1112470481216372748) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 14898937944) (lf 6376104027) (lf 6376104027)) (lf 70926889492573)) (node (node (lf 8043492070650799079562) (lf 8486511165991677591580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227824150620029082) (lf 135804584968280) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010313297) (lf 96762929479728) (lf 70925010313297) (lf 70925010313297)) (lf 141304358969537)) (node (node (lf 4362346527) (lf 9150620980841263448104) (lf 4362346527) (lf 4362346527)) (node (lf 106115557171377) (lf 693631314334793740) (lf 106115557171377) (lf 106115557171377)) (lf 909419) (lf 3260747))) (node (node (node (lf 10000343173) (lf 1008898684836642856) (lf 10000343173) (lf 10000343173)) (node (lf 892977) (lf 8412724220483030745172) (lf 892977) (lf 892977)) (node (lf 14430150867) (lf 103364830920736) (lf 14430150867) (lf 14430150867)) (lf 2007157)) (node (node (lf 83418980732527781374738436) (lf 9371756720948718764056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6936804533563976614036) (lf 1153057303689166860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16846119067) (lf 792714904183635988) (lf 16846119067) (lf 16846119067)) (lf 139104127525053)) (node (node (lf 51129505521685) (lf 9372080982320913285148) (lf 51129505521685) (lf 51129505521685)) (node (lf 8389107741) (lf 108860778528776) (lf 8389107741) (lf 8389107741)) (node (lf 15772459235) (lf 140746079010896) (lf 15772459235) (lf 15772459235)) (lf 9482770506746634698944)) (node (node (lf 864779649745649816) (lf 9150666020136072118318) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 811075) (lf 8707601870102859120652) (lf 811075) (lf 811075)) (lf 138554573168874) (lf 3162463))) (node (node (node (lf 13355901063) (lf 1008908580441292858) (lf 13355901063) (lf 13355901063)) (node (lf 7315365901) (lf 8486529217773582450784) (lf 7315365901) (lf 7315365901)) (node (lf 1098999269653364884) (lf 130852890460196) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 991351)) (node (node (lf 2080579607) (lf 8412471988117571960860) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 16577511494) (lf 1564823) (lf 1564823)) (node (lf 139103053717661) (lf 990876586591584282) (lf 139103053717661) (lf 139103053717661)) (lf 9445881521099734106334)) (node (node (lf 121506572230805) (lf 8412499016312405999656) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 891787498916200456) (lf 1564735) (lf 1564735)) (lf 7449927751) (lf 3490073)) (node (node (lf 125906229436579) (lf 8265006138411358617658) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575865450695) (lf 891789697402585100) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 132507192090799) (lf 3482023))) (node (node (node (lf 900812294652502148) (lf 1026937272601968724) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 401449) (lf 9298276032309361573990) (lf 401449) (lf 401449)) (node (lf 66526963769431) (lf 129754989428796) (lf 66526963769431) (lf 66526963769431)) (lf 140754200477880)) (node (node (lf 88520954929289) (lf 8855274910680699322396) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622837) (lf 1062947929356861476) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 8707655926492527198244) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889590897)) (node (node (lf 8117414155484147122316) (lf 9150485872852442087464) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819226783) (lf 130851279847436) (lf 12819226783) (lf 12819226783)) (lf 6912811049) (lf 3391803)) (node (node (lf 15503532199) (lf 9298167921729048674362) (lf 15503532199) (lf 15503532199)) (node (lf 13490503816) (lf 8707854071681992327180) (lf 13490503816) (lf 13490503816)) (lf 70926084202577) (lf 3359103)))) (node (node (node (node (lf 1138823) (lf 1116978478823964700) (lf 1138823) (lf 1138823)) (node (lf 828759099802173604) (lf 9371900862525073948744) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7449747535) (lf 96767358402586) (lf 7449747535) (lf 7449747535)) (lf 2007251)) (node (node (lf 1812111379) (lf 1117024658312331376) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 806234502648332300) (lf 1466531) (lf 1466531)) (node (lf 6376087635) (lf 122060555403356) (lf 6376087635) (lf 6376087635)) (lf 114852675792889672658288700)) (node (node (lf 1286173) (lf 9371954881531346681884) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 6493884492663606050824) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332287299617) (lf 990888681219489840) (lf 53332287299617) (lf 53332287299617)) (lf 141304224751857)) (node (node (lf 4362346521) (lf 9298275998224501112872) (lf 4362346521) (lf 4362346521)) (node (lf 141300197728417) (lf 6493974566855176880140) (lf 141300197728417) (lf 141300197728417)) (lf 16846266603) (lf 3211601))) (node (node (node (lf 11074117765) (lf 1116985075893731368) (lf 11074117765) (lf 11074117765)) (node (lf 499725) (lf 9298185950421209350228) (lf 499725) (lf 499725)) (node (lf 981902380739747986) (lf 120957017227296) (lf 981902380739747986) (lf 981902380739747986)) (lf 8389566549)) (node (node (lf 99516071190675) (lf 9150548914451132366872) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 12013748250) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725987057693) (lf 891794095449096212) (lf 68725987057693) (lf 68725987057693)) (lf 9445872510601273245884)) (node (node (lf 33537050976269) (lf 8264898036627138740254) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399665309) (lf 122054918258696) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876069) (lf 1153043558988234832) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 1008911880453062808) (lf 8264979113515059462196) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15302459524) (lf 7305703363693911605260) (lf 15302459524) (lf 15302459524)) (lf 62129856929895) (lf 3375457))) (node (node (node (lf 2751668233) (lf 1135009370007896122) (lf 2751668233) (lf 2751668233)) (node (lf 131404458762415) (lf 9150621011627589025888) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106488855) (lf 11811815472) (lf 48934106488855) (lf 48934106488855)) (lf 2089207)) (node (node (lf 14429642899) (lf 9297915703657241051164) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 16577708126) (lf 2023575) (lf 2023575)) (node (lf 1135028616763703452) (lf 8707601881097975398432) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9408965512754617893054)) (node (node (lf 103914654638229) (lf 9371729708147047514152) (lf 103914654638229) (lf 103914654638229)) (node (lf 8523358271) (lf 81373255860236) (lf 8523358271) (lf 8523358271)) (lf 1108016365720846534) (lf 3391773)) (node (node (lf 125906229436549) (lf 9150485882748046737466) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035945575865442438) (lf 9445624755439914237964) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 140203773452463) (lf 3252619))) (node (node (node (lf 106501) (lf 1008923973604081750) (lf 106501) (lf 106501)) (node (lf 4362477609) (lf 9372081032898448162936) (lf 4362477609) (lf 4362477609)) (node (lf 66526963769429) (lf 13288276038) (lf 66526963769429) (lf 66526963769429)) (lf 8523833403)) (node (node (lf 101715631349897) (lf 8855337961075482624028) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416524441) (lf 1062947930162167856) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 90165859713060) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926889525313)) (node (node (lf 10551960982613844549654) (lf 8855392010868080934952) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 96716463925156082222497824) (lf 6493920523659648335884) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 8120999977) (lf 3408193)) (node (node (lf 15503581351) (lf 9150620990736868098106) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 9445732841830971326476) (lf 876635) (lf 876635)) (lf 70926084186193) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 963857191004717086) (lf 1335435) (lf 1335435)) (node (lf 828759099802157192) (lf 9150620998433449492552) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 14966972615) (lf 10335485978) (lf 14966972615) (lf 14966972615)) (lf 2023635)) (node (node (lf 10403111059) (lf 1144050654123114616) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 1112497969007476748) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967087323) (lf 129757271130206) (lf 14967087323) (lf 14967087323)) (lf 139105067180221)) (node (node (lf 51129505521691) (lf 9298185919634883772444) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860085) (lf 8707493781512778776584) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025212065) (lf 8781641067768174051376) (lf 123710025212065) (lf 123710025212065)) (lf 141304224686273)) (node (node (lf 123705863954589) (lf 8855392014166615818286) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197630113) (lf 8707583855704349605900) (lf 141300197630113) (lf 141300197630113)) (lf 8389533805) (lf 3211609))) (node (node (node (lf 1351813) (lf 1080959577409585198) (lf 1351813) (lf 1351813)) (node (lf 3288637453) (lf 9150666041026793046100) (lf 3288637453) (lf 3288637453)) (node (lf 64327403610133) (lf 140748226822176) (lf 64327403610133) (lf 64327403610133)) (lf 16712114389)) (node (node (lf 117110136316053) (lf 7895918118056491204636) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564857) (lf 16577200160) (lf 1564857) (lf 1564857)) (node (lf 105181121531399715726917660) (lf 8117288053041151606810) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 115457138711704186634616894)) (node (node (lf 85835946946058649289785356) (lf 9298113863140357341214) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139101174472861) (lf 666607517547266056) (lf 139101174472861) (lf 139101174472861)) (node (lf 15369789605) (lf 1153051255569743960) (lf 15369789605) (lf 15369789605)) (lf 3457297)) (node (node (lf 15235080355) (lf 8855337974269622157364) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 8191147079233580695564) (lf 56630687899719) (lf 56630687899719)) (lf 69826438324327) (lf 3260777))) (node (node (node (lf 92919001325701) (lf 1026926277485690944) (lf 92919001325701) (lf 92919001325701)) (node (lf 130854635823270) (lf 9298276029010826690656) (lf 130854635823270) (lf 130854635823270)) (node (lf 1108007568553951430) (lf 129754184122416) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121131097)) (node (node (lf 1253401) (lf 8412499009715336232988) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 98416223453204) (lf 4362543145) (lf 4362543145)) (node (lf 53332690001951) (lf 8707709967489032486944) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841377)) (node (node (lf 121508719763613) (lf 8264979106917989695528) (lf 121508719763613) (lf 121508719763613)) (node (lf 8523341855) (lf 96766418878476) (lf 8523341855) (lf 8523341855)) (lf 7584145509) (lf 3195173)) (node (node (lf 8412526037914533249156) (lf 8412670162993851039802) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 1071933684510752780) (lf 44535120453641) (lf 44535120453641)) (lf 9372026984762097385646) (lf 3506553))) (node (node (node (lf 9463480452) (lf 1080987065200279648) (lf 9463480452) (lf 9463480452)) (node (lf 132503030849705) (lf 16577003528) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526426865689) (lf 130855172161606) (lf 66526426865689) (lf 66526426865689)) (lf 16980598971)) (node (node (lf 828746454143238280) (lf 8486457122796149047324) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1531963) (lf 12013207632) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 1062939679261392932) (lf 53332690018385) (lf 53332690018385)) (lf 70926620958785)) (node (node (lf 122608365609119) (lf 8265105207707556298792) (lf 122608365609119) (lf 122608365609119)) (node (lf 96718788228421268019740704) (lf 8117234002149041668108) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8120770601) (lf 3547567)) (node (node (lf 3288670245) (lf 9298276008120105762874) (lf 3288670245) (lf 3288670245)) (node (lf 1695883) (lf 87970862596116) (lf 1695883) (lf 1695883)) (lf 141303419363565) (lf 136348770959427))))))
set_option maxRecDepth 524288 in
private def p19600 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a436f811701d61e4c0388dbb05ce207441d884f068e0dcc16882ad18c614946da48638dce1bcc4504825888a18b2075c6df0f2603a408b80711b760b9c40e883b109e0d1c154801100e606240758824868f01cc008801d068e030c1b580eb0311213e0388dbb05ce207441d87930dbe045c074807302fe213c30c8613055a0c4c1a3484f909e216632a866c909f01c46dd82e7103a20ec0be817f0f261b7c08b80e9080a004400b83ff003a213c54c885918c61be427581a31776030c6c382a900ca36bc18785e10cc2182c6e2889c90b301c43c9811701d214840db80f11aca2c5a427c2e7108704a462d46f990c6365c37c888090772e5c0948cd8903b045c6dd840309aa207428f8c2c903b100c08b879309aa1b7c0398011002e00740c181a301860aa441d8189059a207241dc011104b005c169881d9b0e085c032479380e21e4c5af481b85860afc0c44801903a209c37988248f270b9c0908c008deb147c26a46ef8f260fe236fc073182e314c038812716bd03a60748c631b8e01c400880171b0e1b7c0d581ad00ca357c5af807918b2198440b46df9b0e0bc407480110dbe1954335863f0c7a0eea36fc0e918c61b7c6cd86ef1b461f7437a88570442210a37ac0e918c61b7c6cd86ef0fba368c378883b109d1b7e0748c63113a220436f86f5113e225c6d187dd10aa0884420473d8fae1cf23efc6551ac51d3e0388b5e81d3371c1cb830b18a603a442b819d80e60c0460b40e99b8e0e5c18580e9033a1c3a074cdc7072e0c2c074870f865e0c8c40342e780e6305a074c39700e606ac0d38c170616100c1ff82e70602213c07488550e4a1c3c42984f310b210ac2708d1281d30c2c173863101d10b9e180881a81d3193c18586d91b7601c4180884f1002033c24182e70cca1f7c3dc874f1aca03a26e4c25903ee17626e3cdbb18590bc6008801705e60bc403240d988060ffc27980d909d91f0e3f187c29a9f0bec6a740d980e60d9406c818081a3007c008801707fe0354068466f85f619ba6e2c89f0dba225a181c291020e0c0a6e1c291060519be32a866e9b8301cc16182bf030136fe32089829b7b0d441ab881b1b4620a23f7c7f10fdd36ee0388db996be022c62b48639b2e218a334c65505f219a26dbc63f0ccd20ee110883a9b6b19ac6ae4db381b210bc2314db18f5e1f843ca47678fb61d9a3b6c7f10ed936be0f58259057e085a6cfc073067235e26ccc36303d609f412c4d8d8caa19a267dc07117ba08cc67d487f8caa353a430c1eb04bd217632a82f91a9d1ace359887f112e1bfc43046b39b1a1acc37d885c8d671bf437f887e8c87190c3594d5d9aba36646cf4dad82762e426d5c6310c6621d26d1c36d1b450a8614782a08d9f195c33c86ce9b5301cc03881ab067605a26d3c293067a0ba432382b29b4b16a435a4da380e60a5434183129b4301946c34d9f90ce1bfc4434d9d8ef21f663ed87d89b37366c44386db1109366e37886e51141226e00f80170ba217540fd46ef8dde21fc378889a8ddf1bbc37d8884856f0a4c15b4d998dca1b9c42e47dd8baa096a185c073052a0c2a3b1c7630f9e1f72359c5a90d65365e6cb88850de621726cbc6f10dfe21926cac08b164d32d6069818586ca06020c1c183059e0612652cca5025232d2185c36106151f4632a864105de19a239dc73b0fa2183a6c9c52d0ab5364634186d29b1f192c15a4d8780e235946c34d8d90c61c0444041c5838e071442342b185260ac215ac293056936260388d89178308cc11a8bc09b17227444f86e110c536260388cef99de08ec5d146f98df222726c3c0711b0b2cc4595808d162109766ba825c9b0719e43684b4984ba2d2411a8b1e969308cc12ec071162a08ec5a4425b84b60b3412e4d8185ee35fe06a80fe9afb06ec0fd47478f961d1a6bdc4a5021d1ade14a830d0c360b62157c293055d1ad635b86130d6935e614a867f062135de32d80d5085e11826b9c295061520be32a8d72810720bc041808f16c920be5ad8087186520b6417883708ee20b26bacb5d010e311a4c1c65513050eae32c81f30a661562081c6130c4a113a07dc103058603ea1d3c3ab057e0e9a6b9c2f90c7e19b252eca0914ba1bf45304d71857e0b3410d4d6f82b211242694d6d82ba00e403e4d6b85ee08726b4c155006b01c401a807c9acf04040bf82d88f830bcc0d081008e6f1cdc3e04d659aca02440438b5e9acb315c0428b6480ff01c401b807e82c700d40b1807c9ac70bd43374d5f8caa357a6b0c071007201fa6afc2f90cdd357644f88810dda218a10fc1ef0ab9086610c82c1043d13be17c866c81a3034c06884ef1ab7100c011498385f619b24bfc9711302260c233897892e325c44bf846b12e525c6237847712e135660fb852d0ab1355e31e86669aab01c403f47ab8f961eaa6a9c4a70c591d963f187649aa312ac2034d4f8c7619aa6a6c2f7042d1f4e3f487d28f031f843c04d4b841e01a26a2c3730cf235126a4c5450b59351e07782d88ea31f843a84d458cae13ac38586d2861f19640f782d883ab0db4341830e839b07340ea802294a30bdc06a84631a8603fc20f804d00c60f4a2b9c2f3034e03f22afc55f14d615cc4c7455f8abe158c4c94a2983de156245ac477090611bc45a8d431451293e6a28a4f0aca29426a2c5710ac229526a1c0d508c1) (ReplayFast.packedGroup 6 0x38c057444b8d52112c26b4e018b2635460398d509bcf379c3164dff8a8a34d26fec5450fb537ee17681009bf300b403e4df78b26372a36ec4551be5082e36e820a9bd711546e28deb1be537d629184d49be7106c2a783c09be3165c6f7c5950c59371e3308dc69bdb00cc2a2820f0776076c0ee864d0036019407880f7056537ae3c287a8878711541e14de98b1e1e2a6f3c09d086d36ce01081dc997f151465f40cd9b660aca063c0cd0026031a6c9c03d1b2534c60198d309bcb1a8c2d547bd87da15142e946dd8c0210842c9804d00660fb469883b500d20f4407b80ef1aee1b7436682570bb9082e026803307da34c42e983b500d203c429d820b0ab21ef26f1c2eb0c9a0aca6f0c03f0a8a0eea36bc36d0d061b5a6efc52d0ab134d62c986010b590e660188601041e0a1c69a828d04aa0e646a3c0f71a8d37162478dc48f7b1ef41ea4ddd8f661e1a6edc5410b6219141dd4dd98b0a071c2c044cf8b62133c1dd4dd7806e01f26eac4330149374e36384ec9b9f025c09281089b8b13ec25e4d51884635426dec3b51b6f19242a44d9388720eea377c04d0045003600686ee9acf1ce43d284bc854f218c03240198032006c43182a703be0ec40644d31809a3712696c1bb004533761cf860305151fde3b887f68fab05143ea45478a7e151c31646c189561b025c2c6c70e5d294607787ce913f1f342e44843806601346e747fb8ea2125408580090e711fe624a809702150a7e2a7829e8fe30a7c2e487cd0f111f9e01887e68fd3083c14647e7841e01923f1c09b021d1f860788b848fb700f422483ba87330e6403247d788420f423eac09b01891f3e105821305b11f2e0698d668f8b19546db47bd885e2942360c423108519962118d308c9f193c33246bf8ca21afa35ec6510d810f1632886bc87830eb41e0429f875a0f12147c28f053d0f0e1d683c28eff33742098d2c8ee7108c44f47718efe1dc23acc77f0eb1183e3ed860e85771f6c15d400d8ee600323a5c7730e9514ae3f1852a8f171f8c3c5475f8fc61d7a39fc7cf0e7d1eee3f487e68edf1fa43b747578fd21d5a3adc7f10eb51ed63da87fa8f5f1f2c3fc47a38f961e8a39ac7d70e691e863eb87bc8f231f5c3d047858fae1e1239cc7e10e711e3e3f087c48f1b1f843d7460f8faa183a295c7bb0a550fe63c783f88f171e341fc476b8f220fe239cc78b07f10aee3b582ba801b1ce400647358e6a00320c1c0730305353e32a8d4e85cf0d74173466d886a19b26c1c6571b0535ee32c8d929ab301cc6bd4d578caa355a277c65509dd350e32c8d58843f196410f411180e60442086c0730219044e0398112822b01cc08a4313852a0c4a188c29506211b5e32b86d68da3195c368410f80e6043a040c0710101199e32a86668dab195c36a40a585320292159c2930565156e32c855a8aaf19642ab4a298cb228a22acc6590ab1157632c855c83830a5c0e0407d80e201f2315c65b1a85117e32d845e88c3196c23044658cb61192310c6210c551c5e38b885c86ab0d546de47b38f961eca6e8c04d0062083c6e7c3ed00d1373601f84470a8e0eea6e5c421080d371e35d8a749a4f128c6934dc587da019a6dac3fb09a51f363da87cc876f0fbc1db415d81e205721ccc39910c536ce01d81dc90c701244314d358712095c145486380960b620aec15d01891f4e03888628ed3153c2c0415d80320192037c07102ba00b403e406d80da003c03741e38576183c3e9876883b7078c00a81da9a4f12843164cdd9a4e106420d8d348ea71f8c3a94cbb99762e645c5811f179132ee65d811b0266331a65dccdd025232ea65fc03f076d075614a81d4932f265c4c286e513312e4621e80ae970b00bc0324135970a04c408e813517212e1665f813d02562e1265fcb9d024e32fa186c2950619118e32d84629b5f10bc3164da181a60dbc0c04ccd860233323dcc01b03b91d763dc875c82c701c40b14d9b96ca02246194d97897a36463d387968e871f8c3a14d8b888e11042cc47c181a61f026b6c03d0775358e32d8db28e8b1f5c3a246f5893e1bd26a0c4070b33166c2cc862c9a5302345b14d279a5a34a420e8d269a5b105c20a8d2c9a6701c46b648438a42210a698c6cd09e52f9607880668f4f1f8c3d3489f893e1b1c28e84f290cf01cc04d8d7a90c7057403e484f8cb6195c27b484b8cb6195c276462b859218ac2ac48438d8e13ca41dc03300d5207602683ed07a50e361c6839d05b1200614c829700451e4e5f6850917c91d3e64b8509191d1b7e36f874f09fe14246a0474f8dbe34cc27d8d368dbf140428a850b1a611b7618782d907a60f540f483ff083e008c21a84608da700f422483b48ba700cc1db44f585ee0402278c4f507f613c22e6c5d30b9a101a336c0d708c119ae32b836d1b210d1e32b86d285cf19cc32886dd0b7a1af2079c29301720bb415940eb9b76004400e81170dbe1e4c07582a5018603cc61640eb868e03ac173811701d236ec20180710cd613540d9883a8cd736ec616852310861d3a1a3c0eb05ce03a463183471002041c3358da31096215c37988548cd7362c43188650db6219a1a3c7930dbe045c008801d0caa19ac156863f019503ae36f879301d2045c0388dbb05ce207441d884f068e0aa40758373059a0b44156889f042e19b40748011002e1cb40d18da0913f)) (q (ReplayFast.packedGroup 6 0x136c275852109d2224443c8723111e1c5c44686e708e63252391c6e10ce61afa2e2c85f10060b841a98273031605c406781af022e1714391852509b605dc3ae877d06ee0c5419686b5111d1c8e00884cb0775171606782e106a613e43fe86d90e461c74388837f111a223c44887750eee18c419686730fde1d6c3dd8e3b1b0a1afc0ba86970d2a17142e0849b081e359a6aec28304e601c400f801103ba015c6c481a71a0b0e4c4088079169325ac5b04057900601c400f8011002e20c40ee806500ae2d2267fc369062513be65e888d0c8213ba65ec46f08ee120c43c886f100602fc0318d8095ab18bc31a8669111909ee130826b04b620f2136c26d04f609e456a4b7d803e00443e88d5f03bd09ce132827304de2b5641e885f1b3220c244ec07118c619845dd489b8eea1fbc1e248138ada204a068c07101a22d9a436c233047633fa432c6a709a9216e33b86be90730bac32581d30569209e11682371a09201e33b84e10d7d1d1e32082ef85de216237cc2ef0c820ac2068c0d1002e3a74116823318b21f9c6244225844a32f40948ce2844b046c0998cce83370cc418540d181a2066c11246b39d42221425c886c8a0f181435285ae844b3a740788c3484470da46b9400d8446089400643998a1e2faa1bdc6af0b5d034606f829b052601cc0388011002e3a74068819b186a30245b38c1f15aa320401480970242023420680ad18b21d1c3cd823b192208dc1198c6918920e4c10783990fd201a464985e307b2105c216419b80e22d9c0458c8081a30bb4008801709f2066c07e80d1191e30d42838c808337066c74e82ed1cde007c5be419b8d6601cc03880b9100e05bc1a081a705da216c0cd88590df21ccc64a419b8d6602e4176818b034e066c403807300e205bc1a0885b056a0cdc18a8e9d191a03bc74e84050526216437c837b192a083c10481d30e5a16c432b8e650c110dee37c837b1b5621cc259889c86f70dec413886510ae227441c835904e60b7c1bb8d9d0c9d216e32583ba86f712cc42d887306aa0dea403c0b908060bb40af82b31c9e193426846b38316100c17682931d3e3a7440384d309aa19347378da7056606cc3538d8d192a1acc6ae865706e6351c6c182091135201e74e8c8d003e0bb44038e6f16fb2df42e9806303b92df60e98809876201a2403cea10c8e367c6d3885905660c545be880d102e201c404863306a21bfc17182731ca236741bb4b7d80e601c403c8b7d024a2e3a750cea1096a12dc43a4ea1901a12cc40c4e9f81e23a760388b671902021c599481f89ba138440f4e9b8d9605fc2794e99805a3a42356c6ad0c59260e4c181b68b33166472542af85da0aba731c4091cc51fee180858f0ff53a5e21e84869c5b364425f47b99c5a10b2007c00f0f713a5629685569d270c04095810a9d23056c03e454385520762064c09901da032229ec5430a7a18b2747c3970726182a746c2ed017e03fa155c1dd03b606f4155862c9d171a242d14e898a761504743cd2709a13a1605184369c571a942d94e05893e147471544ed85ba193a027c04f1c090e9624f841f09d90bce17983a49d070b3c15f81009d0300cc1dd4e1f88fe18cc327416782ce01f2231c4631c3e1182734c54712df00fc1dd496b84722db22bec57d12de15944b54bb79cd22eda73fc15f069139f606981889cdf02fc7374e7b951a02345694e7982be39de35384d89ce739cc5624e758bfe3932739ca89011a2b42738cb59012e2d5a737c64d056939b65b68c5f011a321a3dbc7ef0f6d39ae20a84ff0859287e2b68920931f1db43f2457d8af615a450f45678ace15e42be898e96a710041fd8b4f8cb2195c2ec4b4d8076030a1f5cb4f07d60f841f18b5287d72d3c69183eb16992d3e1ee83e907ca2d3a734cbbf08aa2eea733c58b082e1ce2084c129092a0422732c6c905b1398e24784150f1539860168d549cbf004c03e4e5d85ee086a6e7c3930511371624a8dce854b10f46e240f581ea0a940614e5b8956044272cc023100207c416c4d8586ba0f126b2cd651b09006e007801b03c1395e398872f0c7613ba33cc6790e161ac272ac6771b85394e33983c48e131c241b885d51b0517362e686d09c7718cc23f86e71c76193a728c4770c9d393e32380f286f71bcc171864f1b3a0dea726c5930b5d392e24f8e498846101a713c03f1c4d391e27e842c9c8b143c2f7842c9c871a242684e418b121a242d74e3f880216b271ec4a509a538ee6ce83789c7314746e94825889a20926e9c4231ba51eae094849509790fe61fc87ab097505160a2817b0fc537be2d985ad0cf637ba71bcb2d18ce021c5b04e3589a238ce2cb8595088e38c6220862c9c5f0e7c1464e2d8e721e52715c6a309a138a62a281da9c4f15141db4e258f0a1e62711c4950f153886298852d00460f541e9841f0cd9387e20f83d2830f12ac0c3489f876a0f4422084608ed7227c3b54de9883637a270ec4a9094e385270dc53103e2070270cc58d0f1535062108d4082a300b40a8807c86db1a0c1b686d09c2f1eec34a4e158a7615043164e13883a1ce23d6c2ed05651d2e3a587ac9c23053c04d81128d0b101c08986850619383e0e780229c1b05cc24d8108895b00fc25784ad0a8e0eea14fc41b053d382e6f884069c1303d44314e078b323542701c43d1c05381602882d89c07) (q (ReplayFast.packedGroup 6 0x4fe6cf871c81f71bfc64a846f02ea067c241887910d2200c65e81aa8183015c00684050b5a16c4302827f186a20f406086af186e14a443e85091865030603980bb9af21c7202bc18b001a10142d685b10c0a0a0c42f8199032621f440884cd0a510036038800d00ae03ec42f81a5033603040c781970332064c411880310fa20440c18dc101a603f427484f5017621e4107806310de21a4234886d175103060d2800d00ae0304038801f002207845ca801f0022078409f419b801a015c060801f002207841398d8881f7030400f801101f607841398d8905060e54445819b0fbe223411a807104662f9c3308bf8834b08cc11a81a4833701c41488baf0be62eca07dcd99107a0c2c38e40c1818203ec42f416b8e3a20f207dc19b10a23664110883c8183030440882eb057606a4068807104e601e45cb82a1172a083c15480fb16262dd4072880281830bac15d81a9062a034419b834110a2223c139816b055a02e4060880310de11fc177888c82d719d41a8807300e205ac25882cf10060b841bb87770f76088441e82db111609fc5cb823b19b50b6e2cf86f70d310b3e038807302d60bac06880fb01fa018c06a886910f211b4234887d099621ba15dc18f032e064c41188031022034c111c0b901f906a60398071044606a40cb8193100620440b4c0b902d1088e1968319111e367c42841a980e22e6411d8cde80af00344188073003e00440ee80570352088c65a8822844701c40a081c504660a840c8818d10fa204405c8da8835309cc008801f03ba362402b885f050a06a41118823031e08cc150c07104bb08d45cf422380e636820d4c011003e0774038814185222d7209fc23b19ad0036006888d027e0bec17c8056827f00340d4888c801b050474e800d10fa01c400f8011090611bc23b880310f221bc06a8e8d03c204fc41881c504b904fe006887d0282361c74e8483100611bc43c847710de035474681ab108e01c417b8d81027e02ec42f8811064e01e45b041ab908e18d416e826103160c541c9885f0dfe0e043bc8767051e0a840e280a71b0220c20d4c01110b218fc1dd4175833e21a40318803090611e40ba419f890211d40bac88d105e21ba0a0c00d10fa05d40cf81ab028208ec67d41418356003443e8175033e05040d4883100ae03dc11181c5052308ec6264223802239bc1dd41ab801a21f40ba819f0282217c0d581a91062015c07b80f10446034473782b510de190423b888c844721f42018071108e07141938ba9188614542848bb31756079e0af8864835321f421488690856222c139885f0316084c0d4884705b60c9c13f8063107a200c0da835306ee1de43ba87d90fde0dac4478717111a1bfc241863509d906ae0388ba7046a2f720d4c011002e0344277886900ce11d4737886e833f007c0088177841e07720bac27300e2007c0088d891cda07840ee823b01a22ee4277842910d10506038801f00220bc4139813f1b1239b407481e1047608e419e8bb4827f003443e80731aba0e7c1c9888b061610ac4288c670646333444786fb10fe2232067c07300e22d640438c1c80f716f437586771b0901de0398222801b007c008827308e600340ee80571b1206b4146400d88e6222c139807100ee00340d58d04801b09cc239888b00ee0034144407780e239b411d84f6801b11cc0cf885f06aa208c4458273031607ac00688910dd601dc444807b04be16d42ea82db05c60b84423888d1b7e200a03dc2730316004400b82cf06d2214418c837d0eea1db43f78e5510b6041c26d84e3102221e40d4846508c2200c1e3842f10d2019c437847d1d3901de44588910dd610141ff854b0b76176412f836910a20c6433b889b06f9003642f837104be175c444800d05b60b8c423888d0e1a1f42006c85f1b46214418c8355104611cc445827309f2062c3fe807300e20ddc3ba87770eda1d5c00688030352204403c8107171e04fc0a08b93171a370c21e858d081e167c213849307f100360c5885f1b46214418c835504e60ddc3bc87d90ca60a4441187fd01be033c0d782bb03ce00342cf888f099a19e431d8645111a21bc37e8e1e801b1dd43ad81a518de062c0ab8c8700ee01ec2138c0f02ea05dc04b849b001906960388b6c833f222c139818b00e206940d1819f10be200c40882e1065601e427b828903d60dbc12f85b50baa22446d18d45111e0d242cf8bca8bab01cc1ab86eb06fe1dd43f783c50ce219dc189885089ef01c473685f5177111ce139807108e639b4275c23b16bd11ce139818b00e2007c0088d5d10be11cc41881dd00ae0a1416f81a30352208c1aa8811065601e41bb87750eda1fbc27584db0a4213dc4488723111e353c44686e70b8b2fe411a8bb289ef368c3848851111e041c33a8dc289d713ac44887110baa0dc436a44eb89d6214433b830289d701cc1b483130c4a19fc315888f10f2138c39144739aba217c2018071003e00441ff827f107a11cc0d181a905ee208c408832b00f22d845b6823504422d7442881e10552083c6d18d7f112221e427b84e316d511ce42f835304e6062c40182e10b8a208c0cf881106560ddc3ba87ef08e613ac447836b86d622446d1871d844221421b5c35300e61b8472982210b6a170c428888906d60c4c0f786230ab113ae170871d0e2e3514292888d1122132471d886e88e7) (ReplayFast.packedGroup 6 0x23e2221c443013a0312334c337144228742b6896c826319a4664813119811dd63ae8480830f061c08943af8a2a0eba3b3c8cb11fe15b448140b5841e003c0ed87e7053602d23aec20d040e0b6208ac333022911b60af83930d5e0d34236883905dd1d6e11b8c668e3308dc38c471b846e1c6a39fc2c10e7d1d5e0458c3a812b353c04a81b68e7f0afc12f444b8896135c34e8de68e6316cc3558dee859f127c0ac82ce8e4b2b34567862c8803100426b4723882e328238ec69309851c6e1198b448e3308cc62143398672032a38bc2331a011c4635785b080db00bc0348e0900d91c360458c2e8dbf095436f470b8706218a384c39505191bde149829703b11b7e12b82d88c7b0a4c31e46d5872a0a2235fc6bf16611b060438d948d7f01d404146b387260a1234cc50508591a5e02683d4816b037c05a4679891e12ea2b3cc1d0242301a010c2a90acd0056010801501950576017815c8acf159c15d415d82b20572338c087167919be32a86570e6119b64008d4681a706dc06981b28cd7021c59d46539a8e0a9a328c6510ca6171a076c6cb0e61032622f8617085e03b40648157056119a6093811b19bd19960b28e768c8f06f4011464583ee157228dc6bf0f6e146a31ec2e905b118d601b8e908c4b039409280ae8be7147c24f86648bbf196c32b84f08b07153c2c145db882a391a2ebc7991cd5175606082b30c8e13622d6c04302d515f63a98e0c8acf00845a645598b16106c3c5454b8e4e0e9a2a1c48f1c3114d60de853486af0d5c216452b8d8e147439844f785260a5c0ef44f58586085a263c54f098d03b601780ed01320312277c21104120b620a6c14d0225133622a84cc89db3a5450e44c78b1e131a274c0d3013e35621abc3570f2913360b9849b09cd131e12985c8897b1294708448383ae383a240c0131b6511fe154815708fb0e4c1a64479880216ba23ac4170bde14542164473846608dc679446f882e104c5a8446d8d5e16ca1ebc65907ad11a62d5840109a1109e20b85eb0859103e24d873887fb123c2c78e1287f3105c2098d2a87c733540948cb88787026c0a6803b0552032a1dbc4010b610ebe330848a870319844fd437f87fa16c21bec64b05610de6357815f0de90dde3c7879486e3034c07e436b82561fea1b4c61d1c4104fe367813e86af102c7334355882e39121a9c4951d250d4608b86b28683355c5be433f8a423a6a19bc5670af903d601780f486570ebc29540c9805e0322193c5231cf10c761ad8e54863305ec3604311824a1fe217dc2ed1cdd0be632d866c85eb18f433442f187fa16ba177c3930519033606681da85c712940a584d485bb1abc1474177806205da16dc52d14510b3e28f84d2857700ec2a1414f829e219a156c3ed0ba50a862518e14851f12940a984d680cf0524182817902190126024806714a201a2024c04b0092351c3e7806c84ff05ec2558149021d09ee28184550832139a139c02f17c909b607887e684d700c46a541c5887a12f20d5c0b7004506a62638406834b1cec3f28696833f00f41db4145895605120cec03307da0ed20cdc42f08bd06661ee829e832f0f8c14f418f8bbe0ff42ed4183813604320bac0511a5905ae20c83c2827f1b543358367069104d633a869681f704d465d40c18c9a02fc3d6407b86b6201a03bc40507fe372412d405780e605aa006c073001a015c0608077111a01ec42f80fb027e21440b5cd7306220afc3098858827f04fc2ff827b030504fe20285ab0e3205aa07dc07701f6223203dc077111a003420280950b561c9407d4077801a0304202807b0b56223c02b813f031e217c03b88511b0e0bc40cb85ff0e4e096c43e883d04d220c40ba82531925065e03983a306ce224436d8c73060230a20c7c07710a21bcc13d831b0bfe31ca03bc30b00ee217c135883c827f223c20285ab00e603a442f86f318c617fc0c1825b10a220f46d18d730622224416686230ab231842e1888880f7030402b807b04e604fc42f871f18c62274330882683070674629413f84e601cc6bc88510632314a03dc0731af22144445826d1b7604fc631816b0e421c2c42f889105c60d4433b837f0eea1fbc03d83c5107a16d412d416b911609b443e842b033a340a09fc6d90dfa1b8c42f889106ce0e8c1788d8681f7357c008801701f619bc03240fb80ae361a060c00d080a16c435286ab0182199c44640c184e6015c00684050b621a9463185ad0182217c19f881100f22272060c6e71122368c3ee816a80af0034202801f0022098402b88310b5a16c40ee860501820c5435786ab0cce223417280fb10be0a14384889106ae1b9c64a83790ef21dd43b387ef027e367c428885b09b6149436f887c827f0b9442381c50c6a0a3a07dc07107260cf419f8529038a204443e8079032a2e52060c011003e077441880731af2214407d885f0182211c0e2831d188503ee0398d7910a2004400f81dd10620dd418c828518e61c246218891038a1b9c37c888c81830ba405dc6470561025638d82f510fd015e006840500e616b42d8827f107a02ec202800d0b5a0a0c42f85b10e2e2234171827f107a0d4c3028d350182015c130801f00220c54357869f06ee1de43ba877b0ece1fbc39f80fb10fa149426d813f108e078456a828f030635c402a82330129060e0398d830626224442886e710b5)))) (q (q (ReplayFast.packedGroup 6 0x2fba48bc1870301242e1b28389030603ea47cc52d03e60f2c2ad48c38cb207cc31e83650712060c36980fa90830bb4158855f0ae215cc37d864b056602dc13e82871bae0304110884111c6120c1908079118601740268bc713360f845e248c39342238c420867b05b2269c25a8bc8918323e446a856f12450b6626c8db505b119ee0d6810085b31c7c32185a90d6a128c33d84068447069c111427d8ae2157c158827d03a60b6437dc9f3044226aa16cc55f041e0bb4080855f040e074c141857105620bb414981ad0712069c1cf830f05b2375c52788c10aca1bec48c8079155d23064f8891b117f01e41908a9c90d30fb408047e385da03f22b9c0b90ae504765c9811d173d1ade35b87e316e604ac5bf47e3824636b235bc1370f1d199e33388c70646235a333c32f0642259a309c2b30c2e02922b8c5370ac7157c060896e8abf030415782ed06fa35b227bc8170aee20121dcc0630771137e491856311a9061e0c3810c83e707cc27b42b185da0d8426f866705610f361e6855f14d215c453344f783f206aa26fc36105da0a4c27b84df061a186c35b86128f8312e425b8a308c4b136452c8a3d124a12d40ca80791739184e18582ed06c20c3430982b30c4a06aa066c6031d2a0332365c59f18dd1ade43187c089ef199c07944e389ba2b5a26fc6b706c2137c3f18d7289bf0fec27b44dd89ba137c48384e3122d137e27084df1215137646088bf09ba230a35bc2ed06c20acc333c613061918ee0428b4a8c4b06ec35b459b89060df20d5c0bd035510660f68418885f19d41ad8e530fe608bc70b435788160d5a1e8c025087a189216dc2ad00d210bc1e8869708420b6a2bec8691579140e2cd840682e7140c0b944cd8cce355c31d85aa883307a4011436f88aa1404242427b8d960dbc2794173893605cc1f08419099a09ec3d880030af9261e29881c0910f271c18b8a068517395c14545718ad2262a1e6c3cd0ae226242b0898c8ae315dc2b68a64879b15ec2b28571130d036e17c8023079a036c23244f79ae60c3404d84af09ed21ee70e8e0a90ef11142268dee90a3164c724474b812e1254012874a907f21443a04113886610c408948298cea1a54410c98f1b850b6614982eb05b11a463488c6f0d1e3482348c6910d2634ea40fc81f110e21dc2718820903f207c43d84df105120ae5e08cee84c7098c41582671069098e1388263107d2af602683ed006634c40348d7705b61a5a47bc03311ed2ade21c84ba956300cc1f6804d00d523fe37388fe95270eb46f4487f82b621fa548c6051c5517ce0bf85f294fb219c5744685852a2c1a27bc0730d090aae27b82aa8d031a04203474b887a07143a58624838b102428481c48fab1924227414f894a00f4224814f1ade068c3ea4a5189f63a5a44ec6050d4611e444e46158c5218542274a1d9aae1f146b6490580f22412509c0f102ae06ba2f2c5e50a9e162c20d85c893730f846f5496d86de39f24acc23f048e340247fc6db0dca281a0a6c4af029923de15683ed009a0da429943399a4e112a13dc16b1bba09ea147c339051d22763518df4913721443d2452f8a5e1522448ce33080d21a620f804d07a60b6c03442cf88920b3a0b0c16100691dce2908b848e03362c72546fd8d4a39d2299c2ad1b6e067225ec1f30a66156a19cc16501360ce425e415d8892057200cc02f009203c4136820f0031032606484648dd704a457146e99aea2c52371c6e30dd228143758a608dd31ba43808a128dc71bf437d86e3141100ee01d82a903c11d565e48b79024a2e2a39ac661178d10d624f8dd31ac61dca0aac1551bf1035e21a80d701490d4e39a8ac10dde0d4a39ac24d052b0a5442f8353810e29f20dcc09703720d4a14ac29515b10d4e39a875506a50a5614a8d610dde2a241198ac0852b219c73988691116223c6b482c9057a085c14a829315962b145608ab1156e07fc180829d12b1223e0ad8080911b164c725487f852a0a4c43f488b828e37e2444c25f050921fe1c9834290fb08b41198aea90f308b4554486f80be016c01146f7807e1bda436c329063626e2434c0390ded219e55e808b10bf3584544485b80e200b414c46f7852e0a4c2a281e08ddf083c37b4299852e0a6437748518ea20d4a062c0c505da032a0a6c09b06120532423c51717c520f6284842c906314245cd482782ca135a411c3fb09ad176e2048e630f2e176a2eac2ed0ba9206e1de8e269023151430285b2900f373401f83bb0a6e14fc2d18d271c85200e35184688baf14dc745435588120d52150c4a1054116b61ef85d70b59065e02181968933349c28e84d10e5e1104362862c892f07f402c44878276130a0d2c413081617d421687990f221e543c083ad0f2e38643e1858d1cc6126424b84550782121c244854d087e158433085a304720692400cdf10e211ff66f08545017e076a3fdc6610f3a1cdc2c245b7878216dc73547a18b9237643d087c88ff30f742f585d70db91f7e1d887108dbb0f8436e45d78f0a175a2c1c3dd0b051f7621c8e808f772a4c54882d88def00c437b47b7882e10545fa43e38242331a099c13307c51a662fc86988cdb018433647ad873e148c0db478f994a049c09e8ca68dab181436a477d8c0a1c22356c287050a0e5430346a18d421ab23bdc15705520d0a3bcc81b035d1dde47b88f50aca) (ReplayFast.packedGroup 6 0xe9c11180b902d200d4098836505a2096402780c105260bcc08e84d900a603ec1e583c911ae22f446586f10966064464e838d186d0f262bb891f11be0f2447e43cb920624ac47188d5079312cc1348c5a878f0f1c26f891c878f0f1c467856111a10f1e2b685771231014e11180b902d20e9c060804f05e604742b4803502620d94168876305620bb42b183c7079610dc02e8053079213c42a586670ada23b41918924886f0bb432582b306fa073c0d543cb902e204c40243c78c960a4c6bd852d1bbe0f2c1e385cb0b36100c21b456385da224c1be42f3874e088c05c8169006a0ac406082ed0ac6192c1be81cf03ae0acc17985d5108206aa27bc4f700190e9e0608035044602e40b482ed0176369c02783a70b5235b42eac0bd039e074c079855b035623e41da45a9809e0e9c6d38223017205a4060871f0baa190c2d4867d09a61ad22eac0c11ad90e9e0d68721074d15ce23b8d208a9723c4191892a82db18cc31b892a82d3069c0b440b98ae602e40b1816c8173013c05c83a7034e0202257cc3518b2024c64044ad90aa230205cc223052604c4168838d017202020b6cdd7055d02e605c816c84470bb4111813106ca0b4415880c10526060c0868111055e028c2578e68823b06b42a540fb922624342bb88cc806b04c41b282b105da045c01a81ad01f6060c07e40fb8182013c01a81ad074e1c9c39080fb022e04c46fc8e8281f7045c07d84010b5e047201ac11702620d9402782b1018212b41d385d5030600d407d84d90d46047608e8239045e314a08ec11d18dd1cd639a84b5096e28da39aca2f0972294a2efc1bd0c5900d608b80350ba906360c68195127612e44a145d5895a1f8a1f1c1170baa396c03e83e2895b04c41b282d10562177c08b82af1bae12b2387cc531962048c66244ad822e0abc0608293095a138a386cc53196204dc5de45df8262045c1b2804f0562060c07885df0d6e35a437586fb18a633140938bbc8df702145b446eb96862c740938b4a8d6f03c46b486b68d97314c633809116591ade35b86cb16c204a40428b408d9704f40958b588d6f314c09e812b17111a464b984b9130919a6667866119a5184e23b86f11a79177e0b1855f81e23592098c2ed009e0e8431e8611056603c415881a1034e060c0d683a30ec603042af85df18a62a040988163010a2a722efc6110566177c1158ae08bbf049c098816309b21a8c55582451535157e2ef86550cb613742788b0f15ce0c042af41319ad204c22bfc5df0cb613742b7caa7150a021457a4259809e0d8c12c41f586c607d431e456985da02dc309455b902e156c068455f91d223c423b88ea8ab7203423b880e895b12b408844e3822e17541f144818306043424082ae890706ec0ee41318262120c3758afa890704f40938ae482630b541688aa50f7604ac54e411d826204721f1c6b709061e3c09c83e289071adc3aa42f3902a101417985af0d962062041c08316210cde3868b60865f060c066c1a101990b66080827d8f9e01b2135c6550cae1ca2027c747009d06062b78669066e15ac2bf898c81e703cc0bb88d10aca234a0bbc57b143d03ce46a89270ad2248a066c365122d013e2af80c11bc2030437d81770c9603cc1358895019a156c16c81810abe375c17682b30562120c13e8293009e1d8c35a84e30cc20e24639890b065e18f42b6865b12e1156e26c86430946134a271c6b509c631cc69f824f17d5138e2718691132e15b4492832113f113c627884dd18d9138e637823b0e69013e16a82cd1afa218c02783ee865f138c23b832f1479138e52c832513d50e263b38477121e15b446641818c9603cc17682b30562030432c8181071218f40f9840301a2134c3308c731b4a0bce3878857064220620c0c52d05e60b34434855a819b22542af8177039e192c37d827d05da0e7c0c08869019906060bb864b01e609ac06086fb0e3e1364389839f071622542af8dd705da0acc05b848304fa0ac4080805d030e35f407d81810c7a196c2ef84e290ab21542b5857f11a122562af81771127075c06083b490ab23242b688f484d7157c0bb82ed03ae120c37d80c104d621061da805d0cf520de473856b11d910de21b86870c5909ae39381ad05e60d9c16682ed0abe040413582ed0c960acc05b80c11bc221a42cd86071af60ffc20285e082ef03040bb8833817a0eea3b1c65706ce18f20bbc2ed01fe0bb415986110abe05dc0dd863d071203f237dc48304fa0a1a2b8c2e5040a1d8c327448385b209f42af82b105da0d8c14081f7079a192c15980f3016e375c24181f50c7a15c42bd856d13ea22fc49045718ae2159446888bf12c115c646988bf12c5120e2b886fb0aca20d424146fb9066166a2b8c57b0ada224c2cd42d984fa0b6414081f7079a192c079857083ef0d8c32c81f70c7915c62af8dd705b20a041b1827d0562030417682930c960acc05b85710ade1bec0fa805d0c7a19ec32d8837108215a449188bf13ed210649388bf13f520de46a896512fe0c8403c8bc68df71bec4208569106e120a420c89709051bee44a84828ae3196436f8d428adf19a419b8a6b0ade264a16cc27d0ae2157c15880c105da15cc6eb82870df6192c15980b7108221544788965090601e416c89d70ade230c4fb42d991e221544f2805d0cf60b644f684b517920cbc11c89ff0b52)) (q (ReplayFast.packedGroup 6 0x18403e8b6905da00d419d806300ba0e4c07e800d10d206ac25e8079078d01ee09881ad0a5100de029803506760cc419e82ed00f603f408080bd016e0aa4031807d0396033401b81c7052217145ca8baf0d1e144c0c68914806f1cd401b407b806a0cec17681c11d3201ec03e41c1806a0e4c02981c100c6018441583850726120c31e8af904762a6a0e0c03507260bb407f82a91055041e0988053006a0cec19e82ed04c2041c0d68e8101fe02f4154807d038209bc10c81cb8396074425b84b31195072e4bd8985096a235a083c261030600d419d8331067a0c5417681010752018c1a7836506ce0d8c08341c192b2072a083c26504de255c4a68931118a25544a7894b12a618e436d85a1020d060e0988053006a0bb41cb80fd020202f403181c10305072e5f782411755060e19d807d05520e541cb833d0396060c41581e9045e2eba0f4c26f04822f9c5cf850d03a31a4446641cb80fa03aa038c071173902260448cd9011a33820e0c03505da0e5c07e8387072a1c9c0df83cc80ef03a403b8262837f00d419e865903ee18f40f981bb84c603a20d3c40500450646478822111c5050e12e8b94826304c40d680b91d02050a0c1c22d105505d6149863d10c605a60df802282c7100c26b4143826206b46fd4131806a0cec19e84d91d1a00d419d833d09b20bec0188131026b08242414131806a014c149813107260e146a383970cb219542e980630c1a0f32098c03506760cf405c84d8824f0aa40e081aa81730bb405f80fc80db0aa407e405380a602f405f83ba80a70bb401a805300da0a4c19e833b0ec603f40d6839303420e146a3888f01722b5c32d84dd00f239ec54d406d80a61d8c01a833d067637ec0d6839303420e1444780b90c7a196c2b784dd00f22a32029c2ed00a601b441980fe820f041c414410d962e08045d1406d9d1a014e029806d05f606ec01881dc80db00d419e806d0b2616c2082ca3312f2290c03c826f096e2ef205dcce517da046c668406d806a0b3417682d505260cf42d980531d1e02ec03680fc817701841dd4089811202ea07dc08b011a30b2075cc3700e22ef405dc08b1a2102e61bf83b709e5014e176805300be01ee05e80fe80a70bb402982fb017e01ea029c3b900a501c60448b6880a700d419e85b305060bb410c82a901fd013e02784b7096a279c11089a2809f013c4ee82211339013e25c89ef044226a201bc91f11fa12cc486403585da0ac40278035059a0e840d681a1034e00dc0298071055e01ee10480fe80e3030426c81e903da02f405b818301e21d1c03d86b7004601c407d80ea80a700d401b82ed009e0b341d081a70176369c0e8807d00a501ee2ad841880a70b342af83a0806f0bb40278035059a0e840d381a10562014c01b80bb1b4e02f405c855f0fa601ea05cc2cd074206840d3818301e21adc08281631ac900de02982ed009e00d416683a1034e06840d682b10182136401b86410df20acc0c180f101721adc082cdd701f71bec37540b985da013c01a82cd0742069c0d680c109b20684158807b83061adc05c403785da013c01a82cd0742069c0d680c109b2014c158807b006e03ec4f789ff096a04c207dc05305da013c01a82cd0742069c0d082b10972041407d8964820b014c25c82ed009e00d416683a30db20e840d381a1035a062c158810512be24cc23b80b9021a25a4389827512c5043633984e106be146a082c4b905da013c01a82cd0742069c0d082b101f709bc05ccc5301720414093870f1ad22ef201bc07b05da013c01a82cd0742069c0d680c109b2014c1d186d9034200dc25c8637064a19d407d8c530fca1fb43b68759026a0acc3258143021a15cc49b8577128104360278c5300a60bb401a82cd0742069c0d081ad074624e413c89450e2604344a481050639050e1ac8302826b062c05380f10c76050a01bc2ed009e00d416683a1035a00dc52f8985110a04d40f9856d14b104d617682b30c9615dc529403780f60bb40278035059a0e840d381ad0182136402981a105620c8409a82af056606ec32581dd090200dc2714135896a060c6638d21020e11dc4a3410d8102138a05cccc50306043472f870c80f7014c176804f006a0b341d183a1034206b415880c1017228d44f3893f12f6041c19086d918a609e45208713148e01ec3fb831c81730bb40278035059a0e840d381ad0182136402982b1017225cc4ee832504de314a05cc05305da013c01a82cd07461b641d081a703420ac406084b7017224f44f28359020e0c9433a8dc3198e1dc40c187ed056618bc07d40b980a612dc176804f006a0b341d186d9074206840d682d50562030431880b905ca15dc2b68135064a03ec62987eb03fe080c3ec8cf11696193c01880f10566185c32583e3116904d606082ed109a277c4f0864b03e60aca07dc325026902e649a895d06b2041c1928675104204d2029c74701720bb40278035059a0e840d381ad0746030427b83c703ee03ec6d3871f00a503ee07d84d907960f2446b88cb096604c623b8c8c81730bb40278035059a0e840d381ad0182192c1be81cf03ae0acc05b80f10e8e156c0ba81ab03f20fbc25640538e8e07cc07940358e8e088c05c81690ad200d40278053023b0bb410b8d6b00be016c03181d3039604740988575102e008a098c00d00450476405802280a7) (q (ReplayFast.packedGroup 6 0xd419d833d00b613643a380230ab60d4406c862b103e02ea05cc2930171047632580770526152430e852d0a6218341c180b98c7a218c0fd40718b4a14ba029c03505da00346c780b7067a1d1c02d805f05f602f403880b900ba0a1c70d833b0102192c19e81a700a616bc2a4405386620e0c19d8187067a136430e81750ab616bc02940b98706363c14980b905aa09f205cc11d0c7901c61d482cd06c606ec038805d009a35ec0c04071859a01c202fc00d03a6017c03182fb076901c64c3802280b7016c0d680b9006a0cec19e85290a4e10044118070823b19640c0405380a604cc0a1811f170e08d45c940fd88020dea038c16300e103ce16c80fc8113322c5b8808b187d01de1b18281075101c624f840680b701dc03880f300b612e408e8715006a0e5436c81ad01721d1c19883150b3e02240bb816d12ba15ec4f2416d831e18c4522816d063a28ec3b781f70fe60b9c4d0418f90520d6c522857b12f905de08f8129024a2e5c0b08ca8811309c4133897912fa25744a6863103ee10bc2dd897480ef06b41768101001a20e405b80bd05da00d41c38293061e01c4079805b097204741ca81ad01720cec6fc807710e2106413a8079153618f203bc0350676003441c80b7017a0bb4044838705260c3c03880f300b612e408e87150db206b405c874706620c5403b863d0832159443940779bf212e432d869700ee05dc0b689db13a627941df847115f905de5228a2d120a285c1df847117a105b61ad85bb063a1fdc7294077823e04a454a405b806a0e1c1ca81ad0172003419e82ed00ee21d40b6897b03a620e405e80b7083218f410a861d00b6049a0b6c035067a06b405c80770e8e290c2bd811c80ef047401a874706620cf403b89ff02da15ec4b3416d806a0cf419880770e8e27fc42b8387072a00341768293061e074c41c808913f202f405b89d9083211ec31e82150cb61a5c0df89e880ef047438a8035070e0e5436c81ad0e8e0cf4176807714ee18cc0b6863d0cb619645268a7108d605dc154818f011208545138697037f0efc57e418f933209c457941778e8e00d419e8a77001a0bb46c7883901f2070c4cc805504e207942b8416d85da03f416a8035067a228417680bd016e063411089b480ef047407980710e2a1c9c01a8387072a1b640d6800d06760c541ad867702da0f143f9876f063a047c0948177037e18f403b883903d602f40c7807d174106fe0408a9480ef00d419e87270e2a0e1c1ca8077035a0bb416a80fd006a02dc05e87150e4e06b419d82ed010206340c78ba082ef1c9c01a8387072a06b41768293061e071a0b6c747006a0cf42de85bb02da07f40e889b303ee29ba0b6c00d006a0cec19e82ed02da26b44c8883903d602f431e827500f201f454d416d852607dc1878954823b03cc0388727035a02e43a38035067a047453984b9147d047607980710e4e00d40d680b906620cf4176811d02da07dc0bb84b912ee28e4044856b142905de393899514da02242b58a2282db05b425c89b1044227f20b6c99f0442278a08ec035035a02e439380f300e20e1c1ca82ed03fa03f42b6811d097206fc51c411d83fa1c9c01a8387072a06b40e840f38e4e00d41c3874706760cc4176829303da03cc08e822111c1047601a833b072a1c9c3a380f3124e00340fb817711a620e40f580b7023903ce079829305da00d418a833d06620cec3a381ad01721b641c3872703da05b449581f511ae0c3c04481f282db19d42cf869502da18c448140f385260bb401a833106761d1c1c3872703da07a40fe857b0442238c0fb80f283eb07f43938035070e0e540d6874706760cf40e8892a83d31f943f7829305da00d419e833106761d1c36c83870e4e1c540f681e911ae24bc187835b0cee0f142dd892483d31f943f7829305da00d4198833b0e8e1b641c387270e2a07b40fa88d903d20d6c72981f70b7623420fac2ed006a0cf40d68395001a074c41c80bd016e040413a80e90832261c43741f38af21dda0f6c8ef11e215ec463830f011220da0f4c2211189074601a833d05da15ec2b68a6d038f06fc07e408980c619ea038c1ad05da03f401a833b017a01f4038803505521c9c1c381ad01720034325833b067a0bb4200810106f6022430e8548811300d419e833b02c60aa405b80bd001a192c17681750a9101c60e381ad006a0e540448070838f06b401a839501122ef20e0c1c1175608a45de41c1845a08cc67641ab971208cc6614133846604ca029c1ab00a62eaa041c061010506361b181f51cb104c64808911096624a2006c00d02623a320c1c385026a351a098c00d05f6041c05f864d0262060c09a863c830700d400680bf05da0e1407e41358c3e113a083c031026903360928b88810b297c25a8a4280f7106410b400d801a0eca01bc03718b500363a3800c80c31b0435f4053846a2fba01bc0851669003608381830262014c01a833b067a0bb403d8037019a018c030800d00fa06345f98bbd17c62fbc1c985a101fa2e7415485191756071c4c2418d8262014c01a82ed031a0e4c07e82a9035706ac1268716835708ec680418d84763472066c13100a600d419d82ed01fe040405e82a9072601f46768d1d049a2ef2006c183020e01ec01b813100a600d419d806100fa003468e823b1779003601a833b0262060c083807b006e) (ReplayFast.packedGroup 6 0x1caa0d6c25318ad03be0af80ee82031024080406d8c0601b2074c51d01d106ae092874a80a3108402841a589fe069202ec05d0cd904be0978e02834f147421a41a18bd6160a0cac3e5075d06461d68558831f0dcc6c1418d8952140a0c3c033094e174c3ea83b4830b017c3e7418380e612946fb4181892a04940e2417f8a1e1c720b4c4150d31058e2fc8c6282c30a346b2414388361fc2066c161019a2ef209bc41706ad04b634085cc824f12f4011412192da06ca08fc69f0d5637842a284450bbe00ea04cc47f0ef6026433f844d0d6102560908127012a2c92077c52310c9029631f8982812b047c0b0812d0242304c09b80a7022e10340b1826100d2306455d8393183e00cc077849f0a3e1bd407484d3036e06cc06980951852110407b817f0a2a198435080a510c6351c440816881df029c0c08c250066307c61180ef1836060c60f8c1b07b6308c08b85f51cd61e643c881850f5a30a40a181750cc202ac45d41859846307c60d83db09fe2ae455a80df034903be01983ed009a374469888f701de0ffc44f41838bc613fc1ed84551cd61e643c887f9184e180c61481430cc202ac2444181983e2aec1bc846d0416308c3008c1b0ff2309a0bbc19d0882111c156804d07da00cc1fd8403094604cc14c83690c5905d66ab87c5077505b61cb877282c704840468c1682c304e40908c20828730a4330836e8267196c32c83ce82630a841db4127810e047e0538566823b198428084888237298453186f3141104363008e4c81fb1abc07e4105807a1124147410187ca142421340f99c3a2142075c3bd0a9e3a5453540e9893e079a070c7a70f16390425f40d981c6122a06bc09707a10346255810e817b00cc2be40bb9c66379205cc41718e102766dc8c2c81330aa401e8015019600ec15d809d0132151c3ae8383060e0d0a028c0510aaa0f4a05bc4091b2e10b2042c41308aa13fc273407d8b2618041bd4079813e1dd203bc33718cd01d622a83f707e20fd41ed84ff00ea1ecc27285b90b7e39ac71283c080eb0f6c22a83f107ea1e1c3cd85b680e3105c5b7406d873e1dca034cac500bf2b441a9885e80b701a402d805f0dee21f2034c05f00b601a411d8af680d3017c03a824710f1017e034805f00e2016c16482bd045e2a640368aea80e3016c16482bd15de2aa4036c06d1cc2087202fc0690b3a0a5402f8aa080d3016c034859d052a08a4578406d852e0a4c01f81d880b7189c30c82c9058e0af4165805b00da16743008605052a188458486d11b1a2c34576823304622a846338e6110fe0584541821b14fa2b7c07c820101c2229c45588a90b861b9c4518281114901b66b0805b0d0a01a411d8a9680d308d4342405b8dee016c34286ef1ac208ec53c405b80d2358402d40698d0a358411d8aa080bf01fc576405b810e2a22027cdb109cd00de1ed842c806b150443d400d809e0bb4080800d006a0cec17680370c6a01f405e8d8e806f00d41c9805f009e016c3a3833b067a0bb474680ff017a02dc1548077006e106410a4037809e00d40d0839300b60cec0348079006e195c2bf4037806a0cec02d833d009e3a3402f839300d200dc0e5826f05da03fc154806d046633aa036c03505da013c07f80b7017a0cc41c983970676016c19e8e8d00be01a401b81cb04de318c3a38079055201dc285818d017501a601a833d0676016c1c9804f1d1a017c17680ff05522da40e5826f0219017e027805b006a0cec19e8e8d09b1013e02d8747001a00d419d833d05da0a4c0278393070a0e5c0788d8f1072017c034805d10c6196465f860d030101a626c81d71072202202fc00d05da013c0788d8f03ae20e432580350526017c0c183b1009601a202fc29305da00d4198833b009e06841c280f1001a363c0e781d70e8e016c1c983971d32017c0368839067a01c41378c63010a03445de80790172145468840d198c6142c05c807916ee10f43308104817323ec483846b1225021663182ed1b1e345c6578bbb0272378468c860d1a1e17dc098407185260bb401a83310676013c0d0838501e200346c781cf03ae1d1c02d839300be01b441c833d039625fc646406d8cb6218c01182f91cb6035a02fc839067a005c07480d100d20ec4137882c809f00d4176806d00be00d4027839500b61d1c006833b067a0bb46c782fb017a199403b807100ba0ed203bc55b06a20702038c00d05da363c05b803506760cc419782ed001a363c05b80bd004614c417d83b507da12f4031805b006a013c332805f072a1d1c19d8331067a049c0f880eb039609bc0d58c5902ee0e240c8405f806a0cec6fc404f85da00d4036804e80a72ffc5ab808b180d013e02f805b0e8e0034325803506760cc419e82ed1b1e0bec05e80b700a601dc0408071023a013c1da819d00ba02e41d48601030e3a54042819109b202ec08d822111e60364474411b91ca236c06cc4b30c2502ee475822111b9021626c80bb01b202140ca8ce719c614546704085896e021206cc9ed0442269a05dc4d9017603640e5856d0f8103663348b69023608943308ce681771364312856d039601e45b440b9859a0d9c1c181271af6182c1ff85e0809f00d4198800d05da014c03b833b1b1e020405b80bd05f6017c02d8747067a1874314852d0a620cbc0c280b906ce0e0c05d805d095a136402781c08177))))) (q (q (q (ReplayFast.packedGroup 6 0x2f840728661116505a61de83ef07ba05a4043816b84662ca20b4c16916ae2d9c5b880e50bf222c20b4cb1b164219842fc8a2082bb358400b815d18ce1d6c11886e882bb005c0ae80870e35057600b80e70dd104a67308b6481bb31a41248c4881a308c45ae402f81e21f6c224815902ba074c0634017805e098403486010252373c10b8d3505de084c1de8255130e164c0f482570a0e00cc6ed8017068e17641ff80a11cc22b0c1198a8c8143095c01980a0802f14ec12a82570c02164c21180d1169e007400b86df1c2a351c0be845b01b9028636f8e1510c6028401141298e32398408acb5d01cf08c45b0409b91360602042c2b70c9a1504740402f9cc201540c583ad077a16d40e08e73047e104c019802f0136029c0488b6907ba10245ae8b5f150e2a2c5b381ff0bfa142405587970f3a1e543cc87a70e6e1ed43c68791010a136c0a28b59092a388c2c8811502da2dc433085870a6e0eec21c848508ae114c0734115892a10245b0812b01c202a42ff8b70810b2d9c0788b6b091e02140b8823d16c2055c50981b1072e1492073c4bb09161a34345860f0e761fd43a680e705720b8407ac6bd0e0902a620486931c5a01ea04dc02f047e104c2c98b5d16be2d5c1ee81ff0bfa00ac04d840901561e5c3ca87990f4e1d7c3c0879116ce142421e818116b235445b5845502d60a941e08a51090a00140548561039102ae0fc8b66813700bc5ae8b5f03fe08fc1ee8b57006639cc0e083bd16d22d9c04d86af02be0de407a8b6b02ea2dc422a8661022a26044848a1900c622dc05580a9145607b44e141158336117c25084d681372d7411e8b60805f00cc11f84131ce607041de808d18820f7404d8c010122316c62c85090492314c0ab802f182e12540948169022a05b62ff86a502d904562848c63143a17e43308817022a02da0b4c1570dfa318c50e85250cc2244a04dc23f011a0f7462084130136316c09c824918a607447008c17092a3164284816883a308fc0468c410136316c1248c5302720f742098c5d09fa123c62c8169887a02dc2fc86fd18c5026e11f808d07ba10340198e730382316404d837918ba03d463185f902d219840e8879d0f321cdc3c8858706de14dc3ee40f584820a84077409b811a31041248c5280f7143c2fc842c805f055c078802f00e6026c03380f500f60a9a11fcb6518ae08fc62341b988aa270a048c2cf051d010e1d68d65111e1b2c195830701222cac6208c0118b6305c021802703710246048830e865734cc6b24325813a366c191c093017d0c8615b864d0d52135a18ecc810cc2322a147c03301e2056422184490fb6117c147418d868221aa068c18d01a102ce41f80b2861f2ca411e8b2c861b2d7c1158b60860f315c181c22b18cd05362c98d48803701cc04d826100d200fc154814d0c8e14fc00d42f3841e1aca15dc4490575042e191810a829b053441283c2823f378422684451be2151408f41e38b020cac0f142e7893e01cc70387011d090aee15d816505520052172cb81087a121a120c5ff04810b666e6803f077614d471842998bfe0a62166c1451c462d62165cb591c022daa164c40909fa19e2163c1490612044215ec4411bc10ac628a8b70855f14545f9429f8336292206cc43d01b1078e331865f03c50a6635182410a46150429d83b11d0d0a5e2f585fd178506ee6368c03028a306207ec6af0c0a0e5428380fd037638ca149c6a30a4611e41358e350b5d0a462208e150d861ca4397839d10b10a3e2a0853b06710a1e2ff8e2a850304c426b427d87322f8a13cc40b08122fba076c5210c0a0e2c076427588920c9a138c4a501dd09be62e888d18c1099e2828b5484cb1b342ee42638a2202fa12ec04b0fc1096628484fd191d0636211818c8483164c6f2422388462d4c4254115887203e41dd40d188462d3c6a98406817f30c411180d1022a02fc1118dff046630aa10bc601042d02fe11180bf01a308ec61d40bf822a088c61e840d1ac230d43fc8c3907ba17ac2a781f700662afc43380bf01a2022423a86610f3a1e543cc87370f021e443b48585053e14dc0fe80411d02019421c822581be065210ec033041e07ba068c6051c0a087405dc3b1017502fe08a8223017e07da060c6611bb102fe1ee8c3d082630d42f58c3703f21e543c0829f00821e743e68797081a1fe461c854f0b1e2a4c2e4849504a2304c1198c2b041e38a46f087e70c9a02fc1768285089e10cc060837101a1088e6b08b5a843b181410cc4ed0ba507be6f08545088238cc2d8869d03dd085e34f8e4c823f047c2d841159ac20852068c4ab022a034210ac0fb16b5080e24780b683f7123c27e84be83f3102441e41f79ac2020a0fac49f1c7107ce2a285b283e3052c26b41ef83ba076c0de864d0c5907b632682eb056907a60f78d7a83cf13e430286a304d6167414a85450a76150469384d1089211041d88e331c2a0dec15b81e9085610a44df81e718da13fc63441e794460ca418f8a0113aa0e6c34181e683d309ac24c839b0d8a079e42c872883cb36f42e941d98c9236ba0ebc4cb09920d320e9c2eb03a60df20c3c49f030d07461ee841303fa39ac22a84ff0f2a1e643c0879102d60f04020856d00ca037c24441cf872e1cca0e5c67f06c20cd418641c788e608c45d841c19cf62b1a0dfcd070a9e34520ddc6550cae) (ReplayFast.packedGroup 6 0x23e047821118bd023e6b08216805700ac0478c2c810302046b48c59028e30040d58c1684131f4c62d41c582720712061c04d07da00cc0f282a90412030c3eb83d51bbe174a10dc157036d085e10884ea83cb0ab41f6803311ee07941ff852d103908561f283dd1a11084e2778050842335841178e6c841713fc27e8c8c826b184409a41fb9a660c8a0f8cbd70a462f4a0f4cbfb0a462fc20e7cb710a462da20bcc3d90da60f9459f40a58a46057c1cb8179014a0c9a0dec5230cde06f2061c2f90186032a064c465058603220bcc5230d4e073a088c179060a04420efcc8107c231d2061cd77018503fe17b80fe837b1a9c6e6803f072e03bc19385230946128469387330a8e06f43a3882f03bd06c613080691b9a07a206ac6d9036203520f4c545057a37ba0edce8908d1076615680bd0339074e6b0809c83a315141be41cb8cd62dba0bfc17f08e62f320e4cd61038f2dbc0458c3c8363217414641a5884a101a06ac6e301aa069437f86ed14e9069606a86e314221b94506419f951a021c53f4111829204420b0c1610bd217ec68a40239ab6008c185868683271f146f0402182ae03c4010407b881201ea06cc50d01b1060e2f684c683031bbc10e417f862a071a035cd5700d5047e37b811e82fb12940f84173881a09e209bc3e5034903ae2da80ea8253179c09b4113881205fa05ec3b1017902860508c748167007c0ef4011802201fc0898129016501ae3e88d5f03b50146210804d02d201446a3806a81ef0844151839101ee0bf2094c01100fe04a208bc11713a226f418f8a0e82db318c0468b708237046c47f8a5f0dc228120b4c65b07ad058e0aa8c66825300443de812882ab314c0468b6081f703ec44389ee81f703ec194831f139d03ee4db831b1375027604e8093842a03ec0498b5e826725442bb89ae8253044c6b2411790da273418b89fc822737fc00840d58dc6297452d86e7140503363388b7080fb01f415f83611b1e0d3203ec34b06920ba46c7402b9656024c593401798c6143c28a8d168023358400b8011005635d45a34017819a004601580110dd20044043802b16510046008802b162200ac6b280d5002200ac03e816c80230044043801716c500460158d6501aa060c21080870b3a0a5401585930c0201f45a7808316c22d64100830100222dc42fc81130a8214ec6938df7106a214c6b88d7282272dc45ac8b61060216ac2668b671af20e02008c2410a8214ec0948d27002237da086ce150e21035601580d5165235d406ac23301a903e62848b3281ab2da40158d650226035408684210b2618045a7859d052a2dac7008b6716b206ac5ab8117143a2dc42fc8661112e372c07c8e3e821b13f426d86010b26045c5b885f9021a2d9a08bc5930a0e039a054c495025602a2089c02b1621043633084cd0a4a296a079c2611ac90356015801701432d8c0438b2e813b366c04e402b9cc20284210804d0056005c2c9819d07da043469888430fae04cc300805f05ee03540798d770dbe0992059c017020d0286015801718ea398404bc0bf005b022c5b1402b814201bc015885b022500ae0508df9022e00b4748815500de222c00b816319ea319c6658d25196e348c14e8097005610f40594163814200b4748815500de222c00b809b98ca31dc63c8c1b013630120b0c5fd02c5057614d834c82a301b45b8414d9aee118427a8ab0825309042ff82990a461a8c2a082910769044e156819d07da01343eb853b084204cc0ec82730205028600b80a1021b041c1f68d31108601446a6410798ea03465b1808d18a9028600b805f0c02164c0508b4f0416034204dc097013502861ff8421159e028403b40d181562d8a050c601042e373c1778d3504aa084c4c380a080ef01dc055c233188901de5e282311749005e03b801700fe0ef46ff832480ef005c0fb8017077a01dc730832480ef005c73080d10156164c300837b00ee08c462340d18156005c1de85b5017e024c0688dbb064a09bc0a88df9182e045c0b984ae81a302ac7308017077a02fc04585930c022d741bd823100ed02ae0558c471cc203361198b64815702ac00b83bd017e022c20983ad0b2600cc6aa832516d20f7430085070812144408680890d1217e403d87970f3a1ed406681930e0e19845b340cd8f4e102407081fb092a0b2a055c0ab18ce08dc09480ab9cc2005c1de80bf00bb022c06880768087095c364838b0515005e00b881b0086005c055822d00b902ae03f8b6480bb37fc62b40438086005c03f808d16ce167414a8413197e0f642a28de11bfe00c42c981c10bfa033408f8711050e16c46ed810716ae2da422780ab00ba1e5c5ac87a703010336021801700fe02346ff830c818f123c09d80b68087167414a8413002e32fc1ec8de1087215146ff803100fe164c0e08c590086053408f8711050e16c46ed81070bc63004631844f0a2a01740668c1718b6125405b405d886601cc0a48d510226019c02e8525039606da021c0171bfe314c11b8dff00fe2d7a00bc017018e359404081471ad2010a063c26100d2180400b83bd1ac205a40cf853b02ba0e4c6e78157042e058412a821b1cba0b141758825018d05b61248b2c82d3358430080170b2605741c98dcf0a0e058469a82551cba0bd40b483bd07de0fac0b6817d046635d20bec233168d05b658c8b7b17b2)) (q (ReplayFast.packedGroup 6 0x144304801f003a0234075c0bd111e0326083840d18c231643fc8c5c80a30074008888f047639b2026c16d1802041c62c8c5b01d6305a011c3ed009a1f5c17c803300460142046c08d0179019e0bb80ee80a3019c02840bd803a223c5b2822d18ad01c674a855d024e0eec1698dd480af13f4101401f855a14ec0788ab102aa051a00ecd61003a2d7c11b8c52803b01c402683ed003a007c1818d610022032200fc163003d008e1f6804d0fae0be403981cd0559007e3048016803b0fb42e9819d017a0674220844702ee0134019801700b6108403a881d02d2148c2e585530ba23504316801d003e1a6c343802300ae1cb20b1c21d055a03c40a3853b1076055620f8a29103900c61f6804d0fae108422e8187067e00c205cc20b0e9d01c6038806f0456058a038c303002e06b42f180710456319405c8c6918d6300c1ed8155024a222c60c40718606005c0d685e31ad202345b4810700e202dc5b78b67081214243fc81f916d61e540a2878116b206646f984950082070423581db02a906b66b08011045a2d841228b6c82db104c62a4133802204ca0b0c4150e4504ce351852300b60de474780ef1cfe1b5c25184a1076e1cb432a853c8063013421081690062084a075c3db0249023e1f2812480eb1834008860a802f023c00881d9002d012e24a8b58802f04cc62a808f035a32fc1ec80750db2064c03f816d0022058409980eb18c2316400b854f0cc2316c53583550aba012c0e0c54f00661e743cc87370f221da42c2853703fa0eec032843901be122a0d6cd61035a041c075c08f006601d436c817502da00440b08133158a07046308c590a2a198452d80eb112e147c7408425098a22420d6c10702da023c00880750db205840998c6107ba153c6208c5b06aa1e7439b80c118b105b662b81338266023c03a816d00fe1b640c9801102c202345b78b670cc2096c12989ae82db04cc047801100ea1b640b08033035a01bc0ba8d29011a05b45b38b5d0a9e19840ea41ad8266023c00880750db205840b68d61011a041c5b48b5d016e2d9c2a7835503fe1fea099c08f002201d436c816103d2064c2a2801118ea322418e854f14d229ac12d81ad043e04ca0eac1ff03a907a61148c4683ab29ac10f899282db08a4627412b825601bc736412b9ac208bc27540b787ca0f745e84037882600da052c41516d501d66b080a502da01d40ea8011014a167414a81d9016e14840e08c59020e0f6c63085eb0a9e07a463085eb0066316c2848a550336087c12e855c816f01d429080a503aa167414a80110066076404681c1020e2dbc5b383db0be2153c05b812b03d338143518e3304320ec42d5412b96d2066c2848a54816f2d9c03881d90a42051416781c516b22da40aa8509092a04ac52a80b71d2a364a0efc3e518ed076e09580b683ab085c73641258a1210f424a8125016d0326736824502a9029662b80a518ae03245b241178e5e1ccc0ea8747022d0326064807503b6322c28f80111c0a1a8c13581d9002239cc0838e33191237942f681df0a9e0ec427641db9916076c064801100ea148435283970e6607a4019821d0336041c6418c891902301c21e85ed0a9e282c51c8277105e26320f4c075038a076e1218c66838b0e5c29080e08193032462b415b872e14840a640c981922d920a6c17b029206ca070c0f1043503261238e6c80eb398403a40c789fa031a052cdf902b60c0a03ac08f00220764047859d01c20a540648011029a01d46318bbf15362eec5db85230d460a5c27f81c480eb167414a807517ee2a9c29186a3014a076c6368e331bca151411e8bac80eb12c43db859d052a07a42f8807517ae2a7c5e881f10d4613fc1f280bb83b602ec50d40758be212c41ee8b6700ea153c36e87890f9a1cdc2e385c90d7209a42c2865d02da073c351872883d312c42ce8295155a2fa45fd81e917aa13fc22a86a30bfa071614f81da830710243fc414d81922dac04780c9002203845b7810716ce1fe42048b6881c30324047801103b203820a3c0f1029903865ed801117be10745dc8bd903062f3a064c08f0b3a032414a80e1011a0a4c63140e18192023c008808d042208743bf8c5d042a03846858cab1a12343424781011b220712070c40d075a08fc3fc8d17028e32bc24784fd027203843cb423f9a3632cc68f84ff08aa10f424781c502721e943d480b70f021e441e0856509090846064808d18ba023c00880f1029a041c04780c9011a00442068c610ff231620dfc4ff0421032604780c9037e318c5628292837f023c06481bf1a6e2c0c58285230d4602940ed8c671c6637942a2823d19f106fe047801103b203240478107047e10740df81838dba1e243e68182847f004469c8b0b1612148c35180a503b6319c7198de50a8a08f467e41bf960234bc57f85230d4602940ed8c671c6637942a2823d19ed03260478011045a34546898d0f1a22104424784fb019232b410e8139087a26e468340c99a26004468a841d1a1e03c40a681bf1a0e03241d684550dba1e0c3c3878b0f6613942dc85c1149619144d2421d80660fb40ce82ad009a150416d844e83373a542ab8615077505361f6819d055a2ac43de804d088a14ec51483d508c60b4c0a640c983363784064421188aa0f6c03a83ad091e176c73187830f620f042dd84e4828f345c68d84fd084d) (q (ReplayFast.packedGroup 6 0x2d9c0088b6d0bea067c210849f0a3e17cc11a8d75007e373403680cd02ea198428a888114b616640968459074901b66e6803f093e147c210884b0c0601b41cf81f50d8e1a6c29584591cae151c3a380b30b3102e6357815f0501028e35186050a4602ea013c03f041a07ba009c0150026021c034802716d2020c24f859d0a3e00c40af839301de13540d98b710c0e063c06a403b846a2d72013cb69151a2db401d8027010500ee5ae808306f2039a013c51f007e37842a281ef036238cc2678283040e08340d987cb036d004e0b0801500d2004c2ce840b004e021c041819f03962dac2c585e716ce0f9c73587970f2a1e643e1879100760e4c0af80a316ae039411a8d75017210e40ca80cd039e1a9c3d680d31d1a11f205cc15f16ce162c5b5859d100e0c9c0e7860700d604fc6e340a388920c9c30380a2815b11243ed85d709ad028e5b88b670cc2041450e8b591132103a013c08716d1004e0438083033e072c5b48b6b16da2d9c00983e70726057c357889d00ea0d3409880cd0e8e135c33086bb1c661f7c51240139c6e021c5b581cb033e020c5b383e709fe028c06686bb0cc2009c2f78012804f0af46e68de10a8a064c6f885b10d9e1324530401396ce198471b8b6b010635d410080130892111c3e28b57056e039414e89c5115a256c01384cb09d203fa009c20116ce198405c8b6b0fb60eec5ab801301ca0a7401384a5029638f40be810f06421b3c0d188ae804f2d5c14e802716b239c424d8123015a1d243a087b50ea2042c38140b98a6e161c3df87af0e060cb438240a38d4618140f980a2811b0e5436a808d19fe0d12058c5eb1945028e1cf85230e5e1ccc36b86f901f502862f58b6e813317ac64d408d9072363c39f82848103053c16e8309088e110415a82c51c2a200203cc233189501d636b813f0d4a0d2201ec4f90d4618140f38de504d638cc40140358f2613fc5f14015802a2cac00a802b002a02046b24015802a00d46b0803d009b2c440088074807b00f40e5846f01422c9407c8495075a10242f583dd0b1e1ee201ec0691622020c01e8075033e0132039c3dd084d013611b82331c6e2ca42a2804c807b11bc0e580a1166e06fc5994035802a358401a803d00b701d4588403d8022072a01acd6100d200f45888083033e016c59984170bd601d420f8035164a023c591811f02d500d61c98073095609fc0a48013014600d202dcb1100b601d611d8b3880b717ac59b819f007a105c0b5811f197e378459183d9087204e402b404b8a0e2a442a08df0806b101c01a87311be20eec2d3864d069900f658882371c6d00ee11c8e36803b00f46b680c503a2032a00ac03b1ac2020c00a801d010e00c611c8b60803b0054034808716da2d9c5b08a8d082e102428481010f2e1e543d3836b16b208c45ae8de10872007409d8b57006205143028b6b16e21a4c164401d9bc210e4204811309862dc43448810802b020c00e841700d2012c2c585e7010e0fa45b381010f2e1e9c3e187430a120e4c204823516ba00540538025087a0394028814900ea2dac20f805a80eb176c16480090d1205740584015862a2d5c00d815708fe2d643448495156e0052025c3930b6a01a404383e916da17ac5b381010f2e1e743cc87a70e6e1e4403c8b5d040202345b886610b0e14dc0258b57087a01d2025cb7116ce14245468409096200f40ab83bb0872111422681951be2037c2d881b7035e1a24292817b009612ea046c6051c5e1b546b8886080f32a346f08545023e10e45488b5716e201d60728194803b021c204807507be35845b38509003901d66b08b6280cf35845b6405b82f612ac13f884f009f0b1c0518547009b12ac088807904fd00ee0fb8d6100d2072c043801116da2d9c02680a516d6013c0338b5700222db401d805a809f021c0088b6d0bea0fa40fc87990f221cf43cb848f08120094072843d018e065471b80cd0c06386400384970e1101360438b6700222db4026804f16ae051402d8067846a1ba202dc01116da067c25882391c6e0e4c23f877b00b619fc3018cff0511016e0ab8098809f14241f48087081206ac072843d16b20c6406681950f3e1e8c3d3879b09760fcc03d403b8472006a00ac5a30a6e14e45ae82a9002a00ea026c6890d1e054200dca8d16c2006c5ab40319bc2151443b4023984e0044612401f98fe004463e401d832e38942134017803a223c00b8075009a007c011813316be08a45ae40238256007e00f804d017a005c03a801d111e178c011815b009e087400b85e3003a223c05e804d003e008c03a815b009e016c304803103c9013e05b8b6308262da40288b668047007c02680bd003a223c00b805b0bc6013c10e81e50c12008c5b480a516ce0f94028cb57024a2d62027c01d111e013405e804f00222dbc0838b6916ce060c5b5404f803a223c02680bd002e178c0838b69075a39b45b5858d07ba176a00fc01700ea007413a801700ea00740e2801d02ae03c40278ab10186004400f404f802e02f400e888f00ea013405b83970bc6041c0528b6914262d9c5b580b902e211540fc848f009d013605e801d002e01d444780510c120234026837900ce0322026c01700ea0074075815b024e02340288609017a223c2f1821d009903ae093801700a2182410e808d003a01440754127802e01d400e81c5002e) (ReplayFast.packedGroup 6 0xe4c0af847d0dea0bec3bc82b4803f00ac002cd610059000e0a9830906950006001802b0002001c6358005002e35845b4801f193237b41248c4a803f31ac6b0824f16d1000e0008c9b0046007c0038017111e00ac00083f916d210340018099191a153c1ee80411896083c179877d04a2163c64e85c906ee11d2020c001003e223c5b481c300f1000e003801f111e00040118b69081a005c64c858b0bce0114625820f05e60bbc01082510c0e153c1ee8c8d181617940a187f900521f1c3e487cd0082000c64b87430f0a1e743f3815b1be601cc06f809508ce02ba022c88f049a2da2011c02b000231e200fc0010056001605f808b1ac22da2000c007000a000400f81c9002e37b46b0817e803f0004002859d0056001c0198045002e3a441c98add003e2dbc1ee8413192608cc6278de1041e151408f82ef0206120c1558c110bc6004c21881250222008a022c1c9000300140008007002e01146f68719000a00040038017008a37b46b08114808b00040038017000a00ac1c98045009a011c028810118110146204800701c213e40394047809a011c0158005000201143ca87810f3a1cdc3cb8753000e005c1c98417081217ac2a783dd03320104001805701c2284c3f0817103fa04240d085850a6e2a44292814500a1015e3ce87cd0f2a1e5c1d683931566163c54983fd1c4617242468c0d17fa0944088827f050a027c0c2404d805600140008045000e005c053804d0726001c20483dd00e604041aa8067192a0e4c302850715221a9402b406789f2053412c40578fd2165c0464051983e1984614404d8bd6011c3cb879d0f9a04e4053802b000a000402283ad000e005c1c98417081200cc2c782331c46153c2e4825105e61b54142819b189230546af8c51029219844914047805600140008045075a001c00b83931ac2105c20480a1008e2d5c07084f916ce01cc3fc879716d6163c16640479ac20f741c984170812029c5b387f90202014421e8b6b0f3205240a6852102f61e445b88225035d01166b08acf16c60114602811f0155011600380171ac22d8c63b81010f2e00a409c8743046631146f08545087202d2000c00103a500e66aa809c800300ac05f808b000a01140038e610056098c05f840916c601cc3cb87950e861e040cc80410002000c01c8053008e2d7410787fd0fcd011e0038e6101cd011601580bf011600ac00280bf000e39841318409151a02845b1854f07ba109c3cb87950e861e040cc8001000601145ae811f16ce04bc02940458812001c73084270f3a1cdc02385890a0e0112023c409000e3984213879d0e6e1f3420b85c904a21b54022c08901822d9a002c00519460014015804d017e0114638824f1ac22dba022c88f04762dba002c02b009a02fc0038017000a31f4033804518de04f41248c4d192204043cb87950e861e040cc80410002000c3f3826d01be2e446074045800e00ac02680bf002e001463e841701620f740228c4d041e0bbc01086071922303c0df8125193e056c6124045800a08cc03340059ac200ac02680bf00ae01b40188005049e31a2002c24f0b16105c2f38509081200dc3ce87cd0ca21e543c087370f2e1e9c1d683db025212442498495037e2b240dd854f0332179409c843d0b8e0014023804509860d742d081e280db2d8c02dc24f18c9015e2f3858b082e00ac02680bf000e005c2048057075a016c10782f305de0944303806d0a9e0f743b585db092a323c0ad8c1e80db17941bb810080b708ec01d40578bce105c0038b63049a311410782ef0042181c63b81df180a023c09c843d1836015c0ad8c7a809b062c0e9818b009a072202ccca3046a313a026c04d0bce02c2026cd610056022c5b6858b01162d8c1d684170a2210241ee8073046a1ee43cb879516ba12543a1878116b208e40cc801b0002000c01cc12f16cd00d61c7870a8057076400340279ac2024a012c0250a2220c2012c8471739007601a84fd0f25001e6b080f3000d00563518bfa802700444444007802600e40038015041200aa009cd65000f3584003804d00d200540038b35003a016c0098a7f004a00fc6e68545057a009c6f88801056616c40f0869d0bbd009602d8b3300262c441f28b3b0bd629fc591840d1652016459b80251cd6028c3ce8b3d0f6a198435d82490e0a1c0c59683750d12057c05c807508fa0d243e28081012a24b202cc3790e35009601e84ff04cd004e009801d9b2a2c42009c01d00262ce46fe816a803b020c0ac82cf1622102c05381790fb62cec53f8b33166e17ac2c58e6b0f2e1f0c056824d094612842a38b2880270b3c0ac87db089229ec58f80b90a8214ec00e8d2705f2112a003cd61010e001a005c3930c0606f2003c013002a01a4003808300222db42058b6900162d9c5b58b630bea16b2005c49f0846147c4258b6707ce0fbc11a8d75007e0ed40d38701019a19840c64007810601a40088b6d0bea0fa4205819f08422da45b3806d014a2dac27f8e6b0f2e1e743ca87990eca1cdc39e8791016602ec5ab802501ca163411a8d751b9a001c70c840f091a033c5ac80ef1a8203342208e8508a20472003c39307d2002c003805903fa0bbc142860304a2173c066806b044e198417f87ff110606a473f40bb87d211243ed83270a6e0334330858703fa080415d8d74816738dc008896a80db)))) (q (q (ReplayFast.packedGroup 6 0xb42d883ab0d3a0b62015c17b04c201a4015402d83ba378c0f04009854a1e943d4800907f900ae255804f04fd00263a28009015d005e04e80171ac90006000831c804f0004633402580022b4a011c001183900860008c06803f0004644401d8002321200dc001188d00660008c80802b00045684013800231d2007c001166100360008c86801700046454007800230ca002c0011905000e5b28001800e000c0008011000a002c3ab8007001600040088adb00be00cc0068015189a083c1798013001d00561198004801b0004008800b009a0012005c23b000b00040088d6116da003400a80071ac2002c00c80250bea2d6c5b3858d000a37445b140058002001c0028d6107ca083c008800b02e60c541d68413006e1ee43cc849500261e445ac8b710036198406c4019800e00146b0800b00be00040088033002a083c179801300d6008412b825501ee194c308861b154a04d45478aa3155e1ac421e868f0cc2290a00acd61007500366b0800b16d100166b0800100222db40028d6104720cda002c0010022001c0028dd1084220742a98532800b0014003800d0016222c6b4809a801b2d8c002cd610002002c0088005016e00345b6801d002205cc5b485f508260eb421687970a8608e4636400d800e0004008800b02e6104c02f8015001a00c45f78c6f17ce2fe4054807b0d262e4c3cb81450f4e0b92006c00d04f90056107860306320e7c2908cdd0446010c12a80191a8e05bc0db400d8a120aba005c007001a3744005400f84ae09540ba80f70ca5002e0058d61012e00b4005c007001a083c6e680010386017c13080110b6a01541d684131ac202dc00782bb001602fc0298b6d008e17d42c68a8d16ce2a2c543840b0f72038c21681370f3a1e645b587370f6a1e4400980890cc206542448439087610fc2288e8105ce14dc5ac85870b0212742a685510e76183c3b087f5040a0ae416f80f48027180c384400b801a3584003820f00be000401982f30016095c12a817501ee2a34329400f9ac200040088b48801b35840008011003d0016000801116c22d741258b6c800300040284003802e009a000c00300020014015800d0392001c02f83930046060410782d105aa004a006c0030392003400380051bda000c239400d800e000401780051bda0214730802b00be000c0198aad17d22f345d88b83053a003429d85411a4e003c00a803517f605d42fc8661138a272c424851f0b4a069201ac6a30a46134200ac4f90a2a0054268400f800e017c002800d0a8239840018aad000214ec693802b016e2fa40198e330762012442282bf080e216421280ed138219845fd400d800e0014730800300022fa4556802b00be00cc7408e33001a2fec0ba85150cc22714424851f098a0692006c6051bc900160018001000e00cc0028167038e0014001804500b1001600280030391001600180051946093c63840058002001c0378b6f0007001c0198003002e00e2001c0410002001c01980030302151410782d705a20b540078e2900ca00340094003800e0104730859d052a00141de8001007a1abc01180bf01162a3409880030892209a001c007000201042ce8295007a1abc00283bd004602fc730808b151a016c5b3854f00a6000c071874700ae00d43be86610111016e7408e330b6100d674a8d8f05da22e2001c007000200141de80410b3a0a5401e8023017e39840458b6700a6038c5ae8a8d008e0f742a785eb0d5e105c019858f00b605d4044866100ba00d403182dd00061104719810c80c70e0c3578e6100662d6408c806300ce0ccc18989230c46155a033c58f0696132c7408e9513ee08843d04063910201c452b405d806605d4357834506da046c3d081d704a23a041da82851d2a018c45c405b8d5e141c1ca80fd0daa165c1a2815319fd008e35783790726057c73f834d0102008c16b82c505a218440c48a130569008e35783931cfe057c1a68081012202e4223802280af20e40f68e80807b00141de803d017e001c730805c807b17ac00080070082167414a800507ba00f438c802f010a39841de803316ce2a345ae8b6116ae028c2a7829d02ea2dc43308849138a272428f84bd01b606e45b5403d8082167414a800100ae00f406e851518a20924639405789f2001c7308b6100ae1a8c302839f05c6045a02bc2b116cd010602080519ac2001c00b8092808335840208b490476013611b8c6e8083001c00283bd082e01041078045017e022c2f583dd008e2db4205842d0f3a1f342f282510d59011e28b8b6680830504119823516d9007e01d8b6c800b00ac002801f00fe034200fc0010056001400f80d103f633a41188c52803f001c019816701a1001600f802b000e00047308005008200bc04b404180021124015859d052a1abc0b284d7159e04c2002c007003e39840158001000a06046e6820f058a0b4416a8a9f1c52097c04582b305e602fa002c01f005600040038e6100ee01043578005017e057c1c9847d00fa363c41c82c10025010600380411cc201da020c0071d02110422386af0b62165c2ca8724803f007c000802b008207ec62a4041803e00ac068401f805631f4015801f017e0004020804500b600ac00f80bf005a0002022c007041e00040af839305e60bbc30385230f5a03a41388120808300b41268c44805b001c0378b628047) (ReplayFast.packedGroup 3 0x9400f821d00260eb420d89b9003a002c0078023005600c2007c43d0822125401787a50b1e1ce2005c015004a13e4285800b0096181435286d50efa129c17881eb04f6097a004c00300c2000c01b80350042006400780e5004e000c0148005027210f42088017004a007c01d80230466006c0158009003900ee1c98021027210f4208849501ae1d043a287510f523714188802f098205c417f84f90a161a241a281b500160bb454885451b1d009e01380028073093400d4035800600d401bc23b001900d60138025023e00c6119801a804f08dc01340179ac2005a017c4110f5500b601f85451bc20af46e688011c66)) (q (ReplayFast.packedGroup 2 0x1400180350032002c003850d001200cc0138017003e0874009819b0a9e08cc00d8545152214a4000806b14ad002e00480270006005c0128005003e002c006800f091e125400e8023005600e2007c411049a006c1798dd104a2004c2f281910f8d002e00b8009004e00140018035004204e400c843d0822) (q (ReplayFast.packedGroup 1 0x2c00084490009002e0058003803635841198002801737840034001800200260088007800e0032000c4b10001001e6b0823b000500066b08003006e) (ReplayFast.packedGroup 0 0xb0012001c0008005002a009401680028017))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19600 : (runProg 6 (evenMask 217) (s19600,get4 s19600 0) p19600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [4, 32] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 12] [58] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h22 h52 h71 h85 h98 h102 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u86 := (R u22 Z1095 22)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s19600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4074,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u52 Z1005 52),Z5713,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1901 101),(R (R Z7041 u7 7) u71 71),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2889⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4662,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1236,Z5988,Z1236,Z1236⟩,⟨Z2240,(R (R (R (R Z7145 u7 7) u71 71) u104 104) u108 108),Z2240,Z2240⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z616 u108 108),Z5161,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u21 Z1455 21),(R (R Z6604 u104 104) u108 108),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2441,Z7554,Z2441,Z2441⟩,Z3284⟩,⟨⟨(R Z771 u71 71),Z5394,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1632,Z6914,Z1632,Z1632⟩,(R u52 Z2668 52),Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4226,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 (R u21 Z1044 21) 22),Z5783,(R u22 (R u21 Z1044 21) 22),(R u22 (R u21 Z1044 21) 22)⟩,⟨(R u101 Z1996 101),(R (R Z7062 u7 7) u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z447 65),Z4730,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,(R Z6070 u104 104),Z1330,Z1330⟩,⟨(R u101 Z2307 101),(R (R Z7165 u7 7) u71 71),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3194⟩,⟨⟨Z676,Z5183,Z676,Z676⟩,⟨(R u22 Z1508 22),Z6730,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2471,(R Z7712 u108 108),Z2471,Z2471⟩,Z3306⟩,⟨⟨Z809,Z5556,Z809,Z809⟩,⟨Z1653,Z6944,Z1653,Z1653⟩,(R u22 Z2771 22),Z3727⟩⟩,⟨⟨⟨Z88,Z4410,Z88,Z88⟩,⟨(R u22 Z1108 22),Z5812,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u98 Z2148 98),(R (R Z7083 u7 7) u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z2976 121)⟩,⟨⟨Z504,Z5066,Z504,Z504⟩,⟨(R u91 Z1380 91),(R (R Z6114 u7 7) u71 71),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2354,Z7304,Z2354,Z2354⟩,Z3237⟩,⟨⟨Z695,Z5292,Z695,Z695⟩,⟨Z1545,Z6768,Z1545,Z1545⟩,⟨(R u98 Z2584 98),Z7836,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3412⟩,⟨⟨(R Z878 u85 85),Z5614,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1786,Z6979,Z1786,Z1786⟩,Z2821,Z3799⟩⟩,⟨⟨⟨Z182,Z4538,Z182,Z182⟩,⟨Z1201,Z5851,Z1201,Z1201⟩,⟨(R Z2219 u108 108),(R (R Z7116 u7 7) u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u52 Z3069 52)⟩,⟨⟨Z576,Z5111,Z576,Z576⟩,⟨(R u27 Z1400 27),Z6248,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2392,(R Z7462 u104 104),Z2392,Z2392⟩,Z3268⟩,⟨⟨Z714,Z5358,Z714,Z714⟩,⟨(R u91 Z1580 91),(R (R Z6890 u7 7) u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2649 52),Z3508⟩,⟨⟨(R Z934 u86 86),Z5675,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u52 Z1826 52),(R Z7015 u104 104),(R u52 Z1826 52),(R u52 Z1826 52)⟩,Z2858,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4146,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1018,Z5737,Z1018,Z1018⟩,⟨(R u37 Z1907 37),(R (R (R Z7046 u7 7) u71 71) u108 108),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R (R Z2908 u104 104) u116 116)⟩,⟨⟨(R u8 Z367 8),Z4674,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R (R Z1251 u72 72) u86 86),(R (R Z6030 u7 7) u71 71),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2248,(R (R (R Z7150 u7 7) u71 71) u104 104),Z2248,Z2248⟩,Z3158⟩,⟨⟨(R Z640 u5 5),Z5169,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1483,(R Z6622 u104 104),Z1483,Z1483⟩,⟨Z2446,(R Z7653 u108 108),Z2446,Z2446⟩,Z3292⟩,⟨⟨(R Z776 u71 71),Z5404,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1640,Z6920,Z1640,Z1640⟩,Z2700,Z3649⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4250,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u22 (R u21 Z1096 21) 22),Z5790,(R u22 (R u21 Z1096 21) 22),(R u22 (R u21 Z1096 21) 22)⟩,⟨(R u8 Z2029 8),(R (R Z7067 u7 7) u71 71),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u121 Z2942 121)⟩,⟨⟨Z471,Z4949,Z471,Z471⟩,⟨Z1350,Z6090,Z1350,Z1350⟩,⟨(R u101 Z2316 101),Z7190,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3201⟩,⟨⟨Z680,Z5188,Z680,Z680⟩,⟨Z1513,(R (R Z6734 u7 7) u71 71),Z1513,Z1513⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7774 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3311⟩,⟨⟨Z816,Z5570,Z816,Z816⟩,⟨Z1657,(R Z6952 u108 108),Z1657,Z1657⟩,Z2790,Z3745⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4458,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1112 22),Z5819,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u98 Z2161 98),(R (R (R Z7088 u7 7) u71 71) u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,(R u121 Z2980 121)⟩,⟨⟨Z509,Z5078,Z509,Z509⟩,⟨(R u91 Z1384 91),(R (R Z6125 u7 7) u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,Z7350,Z2367,Z2367⟩,Z3246⟩,⟨⟨Z700,Z5311,Z700,Z700⟩,⟨(R Z1550 u86 86),Z6803,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R Z2589 u116 116),Z3418⟩,⟨⟨Z907,Z5644,Z907,Z907⟩,⟨Z1800,Z6986,Z1800,Z1800⟩,Z2829,Z3821⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4566,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u8 Z1207 8),Z5857,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2225,(R (R (R Z7121 u7 7) u71 71) u108 108),Z2225,Z2225⟩,(R Z3100 u116 116)⟩,⟨⟨Z590,Z5129,Z590,Z590⟩,⟨(R u91 Z1421 91),(R Z6318 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2415,Z7503,Z2415,Z2415⟩,Z3272⟩,⟨⟨Z718,Z5362,Z718,Z718⟩,⟨(R u91 Z1590 91),(R (R Z6895 u7 7) u71 71),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 Z2654 52),Z3574⟩,⟨⟨(R u91 Z964 91),Z5685,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u52 Z1837 52),(R Z7020 u108 108),(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u52 Z2864 52),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4166,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1029,Z5749,Z1029,Z1029⟩,⟨(R u37 Z1914 37),(R (R Z7051 u7 7) u71 71),(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u8 Z372 8),Z4690,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6038,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2281 37),(R (R (R Z7155 u7 7) u71 71) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3173⟩,⟨⟨Z668,Z5174,Z668,Z668⟩,⟨(R Z1498 u85 85),(R (R Z6713 u7 7) u71 71),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2450,(R Z7661 u104 104),Z2450,Z2450⟩,Z3298⟩,⟨⟨(R u8 Z786 8),Z5410,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1644,Z6926,Z1644,Z1644⟩,(R u37 (R u21 Z2719 21) 37),Z3668⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4290,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 (R u21 Z1100 21) 22),Z5797,(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨(R u121 Z2096 121),(R (R Z7073 u7 7) u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z483,Z5017,Z483,Z483⟩,⟨Z1355,(R (R Z6102 u7 7) u71 71),Z1355,Z1355⟩,⟨Z2329,Z7232,Z2329,Z2329⟩,Z3205⟩,⟨⟨Z685,Z5194,Z685,Z685⟩,⟨Z1527,(R (R (R Z6740 u7 7) u71 71) u104 104),Z1527,Z1527⟩,⟨(R u121 Z2523 121),(R Z7803 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3315⟩,⟨⟨(R Z825 u72 72),Z5582,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u98 Z1752 98),Z6957,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R (R Z2804 u86 86) u102 102),Z3752⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4490,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z5839,Z1148,Z1148⟩,⟨Z2170,(R (R Z7094 u7 7) u71 71),Z2170,Z2170⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z541 91),Z5083,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1389 91),(R (R (R Z6138 u7 7) u71 71) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2376 u102 102),Z7383,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3259⟩,⟨⟨Z706,Z5336,Z706,Z706⟩,⟨(R u27 Z1554 27),Z6854,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2604 52),Z3441⟩,⟨⟨Z923,Z5659,Z923,Z923⟩,⟨(R Z1813 u97 97),(R Z7002 u108 108),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2837,Z3833⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4602,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u22 Z1214 22),Z5868,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2231,(R (R Z7126 u7 7) u71 71),Z2231,Z2231⟩,Z3105⟩,⟨⟨Z602,Z5135,Z602,Z602⟩,⟨(R u91 Z1425 91),(R Z6462 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,Z7516,Z2431,Z2431⟩,Z3276⟩,⟨⟨Z724,Z5382,Z724,Z724⟩,⟨(R u91 Z1597 91),(R (R Z6900 u7 7) u71 71),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 Z2658 52),Z3596⟩,⟨⟨(R u91 Z973 91),Z5694,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1876 37),Z7025,(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2869,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4182,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1038 u116 116),Z5765,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1969 37),(R (R Z7057 u7 7) u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z434 65),Z4711,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6054,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2290 37),(R (R Z7160 u7 7) u71 71),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3182⟩,⟨⟨Z672,Z5178,Z672,Z672⟩,⟨(R u22 Z1502 22),(R Z6723 u104 104),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2454,(R Z7670 u108 108),Z2454,Z2454⟩,Z3302⟩,⟨⟨(R u8 Z797 8),Z5417,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1649,Z6935,Z1649,Z1649⟩,(R u101 Z2738 101),Z3691⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4306,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u22 (R u21 Z1104 21) 22),Z5807,(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨Z2117,(R (R Z7077 u7 7) u71 71),Z2117,Z2117⟩,(R u57 Z2954 57)⟩,⟨⟨Z497,Z5048,Z497,Z497⟩,⟨(R u27 Z1363 27),(R (R Z6107 u7 7) u71 71),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2348,Z7293,Z2348,Z2348⟩,Z3211⟩,⟨⟨Z689,Z5205,Z689,Z689⟩,⟨Z1533,(R (R Z6745 u7 7) u71 71),Z1533,Z1533⟩,⟨(R u52 Z2554 52),(R Z7817 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3327⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5594,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6974 u104 104),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,Z2808,Z3763⟩⟩,⟨⟨⟨Z165,Z4510,Z165,Z165⟩,⟨(R (R Z1195 u71 71) u85 85),Z5845,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨Z2207,(R (R (R Z7111 u7 7) u71 71) u108 108),Z2207,Z2207⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z557 91),Z5087,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),(R (R Z6158 u7 7) u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2381 u102 102),Z7428,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3264⟩,⟨⟨Z710,Z5340,Z710,Z710⟩,⟨(R u27 Z1565 27),(R (R Z6885 u7 7) u71 71),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2642 u116 116),Z3458⟩,⟨⟨(R Z930 u86 86),Z5670,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1818,(R (R Z7009 u104 104) u108 108),Z1818,Z1818⟩,Z2853,Z3860⟩⟩,⟨⟨⟨(R u22 (R u8 Z261 8) 22),Z4626,(R u22 (R u8 Z261 8) 22),(R u22 (R u8 Z261 8) 22)⟩,⟨(R u8 Z1220 8),Z5954,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2236,(R (R Z7139 u7 7) u71 71),Z2236,Z2236⟩,(R u121 Z3132 121)⟩,⟨⟨Z612,Z5154,Z612,Z612⟩,⟨(R u91 Z1429 91),Z6484,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,(R Z7541 u104 104),Z2435,Z2435⟩,Z3280⟩,⟨⟨Z753,Z5387,Z753,Z753⟩,⟨Z1628,Z6906,Z1628,Z1628⟩,(R u52 Z2664 52),Z3616⟩,⟨⟨(R u91 Z982 91),Z5700,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z7035,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,(R u52 Z2876 52),Z3890⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4098,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u52 Z1008 52),Z5734,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1902 101),(R (R Z7042 u7 7) u71 71),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2894⟩,⟨⟨(R u8 Z364 8),Z4663,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1245,(R Z5998 u104 104),Z1245,Z1245⟩,⟨Z2242,(R (R (R Z7146 u7 7) u71 71) u104 104),Z2242,Z2242⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z617 u108 108),Z5162,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1470,(R Z6610 u104 104),Z1470,Z1470⟩,⟨Z2442,(R Z7635 u104 104),Z2442,Z2442⟩,Z3285⟩,⟨⟨(R Z772 u71 71),Z5400,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1634,Z6915,Z1634,Z1634⟩,(R u52 Z2670 52),Z3644⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4230,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u22 (R u21 Z1047 21) 22),Z5784,(R u22 (R u21 Z1047 21) 22),(R u22 (R u21 Z1047 21) 22)⟩,⟨(R u101 Z1998 101),(R (R Z7063 u7 7) u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z450 65),Z4938,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1344,(R Z6076 u108 108),Z1344,Z1344⟩,⟨(R u101 Z2310 101),(R (R Z7170 u7 7) u71 71),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3198⟩,⟨⟨Z677,Z5184,Z677,Z677⟩,⟨(R u22 Z1509 22),(R (R Z6731 u7 7) u71 71),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2477,(R (R Z7769 u104 104) u108 108),Z2477,Z2477⟩,Z3307⟩,⟨⟨Z810,Z5557,Z810,Z810⟩,⟨Z1654,Z6947,Z1654,Z1654⟩,Z2774,Z3729⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4414,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1109 22),Z5814,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2150,(R (R Z7084 u7 7) u71 71),Z2150,Z2150⟩,(R u121 Z2977 121)⟩,⟨⟨Z506,Z5072,Z506,Z506⟩,⟨(R u91 Z1381 91),(R (R Z6116 u7 7) u71 71),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2355,Z7308,Z2355,Z2355⟩,Z3239⟩,⟨⟨Z697,Z5296,Z697,Z697⟩,⟨(R Z1547 u86 86),Z6773,(R Z1547 u86 86),(R Z1547 u86 86)⟩,Z2585,Z3413⟩,⟨⟨Z883,Z5629,Z883,Z883⟩,⟨Z1787,Z6980,Z1787,Z1787⟩,Z2824,Z3811⟩⟩,⟨⟨⟨Z187,Z4542,Z187,Z187⟩,⟨(R u22 Z1202 22),Z5852,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R Z2220 u108 108),(R (R Z7117 u7 7) u71 71),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u52 Z3072 52)⟩,⟨⟨Z578,Z5112,Z578,Z578⟩,⟨(R u27 Z1401 27),Z6252,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,(R Z7468 u108 108),Z2401,Z2401⟩,Z3269⟩,⟨⟨Z715,Z5359,Z715,Z715⟩,⟨(R u91 Z1584 91),(R (R Z6892 u7 7) u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 Z2651 52),Z3512⟩,⟨⟨(R Z935 u86 86),Z5676,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u52 Z1828 52),(R Z7016 u108 108),(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2859,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4150,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1021,Z5743,Z1021,Z1021⟩,⟨(R u37 Z1908 37),(R (R Z7047 u7 7) u71 71),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R (R Z2910 u104 104) u116 116)⟩,⟨⟨(R u8 Z368 8),Z4678,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R Z1252 u72 72),(R (R Z6031 u7 7) u71 71),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2249,(R (R (R Z7151 u7 7) u71 71) u104 104),Z2249,Z2249⟩,Z3161⟩,⟨⟨(R Z643 u5 5),Z5171,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1494 u85 85),(R Z6624 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2447,Z7654,Z2447,Z2447⟩,Z3293⟩,⟨⟨Z777,Z5405,Z777,Z777⟩,⟨Z1641,Z6921,Z1641,Z1641⟩,(R u37 Z2703 37),Z3661⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4258,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 (R u21 Z1097 21) 22),Z5793,(R u22 (R u21 Z1097 21) 22),(R u22 (R u21 Z1097 21) 22)⟩,⟨(R u8 Z2031 8),(R (R Z7068 u7 7) u71 71),(R u8 Z2031 8),(R u8 Z2031 8)⟩,(R u121 Z2943 121)⟩,⟨⟨Z472,Z4951,Z472,Z472⟩,⟨Z1351,Z6092,Z1351,Z1351⟩,⟨(R u101 Z2317 101),Z7229,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3202⟩,⟨⟨Z681,Z5190,Z681,Z681⟩,⟨(R u22 Z1514 22),(R (R Z6736 u7 7) u71 71),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2511,Z7785,Z2511,Z2511⟩,Z3312⟩,⟨⟨Z819,Z5574,Z819,Z819⟩,⟨Z1658,Z6953,Z1658,Z1658⟩,(R Z2800 u102 102),Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4470,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1113 22),Z5828,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2162,(R (R Z7089 u7 7) u71 71),Z2162,Z2162⟩,(R u121 Z2981 121)⟩,⟨⟨Z510,Z5079,Z510,Z510⟩,⟨(R u91 Z1385 91),(R (R Z6126 u7 7) u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2368,(R Z7362 u104 104),Z2368,Z2368⟩,Z3247⟩,⟨⟨Z701,Z5328,Z701,Z701⟩,⟨(R Z1551 u86 86),Z6833,(R Z1551 u86 86),(R Z1551 u86 86)⟩,Z2594,Z3420⟩,⟨⟨Z911,Z5647,Z911,Z911⟩,⟨Z1801,Z6989,Z1801,Z1801⟩,Z2833,Z3823⟩⟩,⟨⟨⟨Z191,Z4578,Z191,Z191⟩,⟨(R u8 Z1209 8),Z5863,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2226,(R (R Z7122 u7 7) u71 71),Z2226,Z2226⟩,(R Z3101 u108 108)⟩,⟨⟨Z592,Z5131,Z592,Z592⟩,⟨(R u91 Z1422 91),Z6354,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2418,(R Z7505 u108 108),Z2418,Z2418⟩,Z3273⟩,⟨⟨Z719,Z5377,Z719,Z719⟩,⟨(R u91 Z1591 91),(R (R Z6896 u7 7) u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2655 52),Z3575⟩,⟨⟨(R u91 Z967 91),Z5688,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u52 Z1838 52),(R Z7021 u108 108),(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u52 Z2865 52),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4170,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z5751,Z1032,Z1032⟩,⟨(R u37 Z1959 37),(R (R Z7053 u7 7) u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u8 Z373 8),Z4694,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6040,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2284 37),(R (R (R Z7156 u7 7) u71 71) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3174⟩,⟨⟨Z669,Z5175,Z669,Z669⟩,⟨(R Z1499 u85 85),Z6716,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2451,(R Z7662 u104 104),Z2451,Z2451⟩,Z3299⟩,⟨⟨(R u8 Z791 8),Z5412,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1646,Z6929,Z1646,Z1646⟩,(R u101 Z2729 101),Z3670⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4294,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u22 (R u21 Z1101 21) 22),Z5799,(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨(R u121 Z2100 121),(R (R (R Z7074 u7 7) u71 71) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z2949 57)⟩,⟨⟨Z484,Z5018,Z484,Z484⟩,⟨Z1356,(R (R Z6104 u7 7) u71 71),Z1356,Z1356⟩,⟨Z2341,Z7236,Z2341,Z2341⟩,Z3206⟩,⟨⟨Z686,Z5196,Z686,Z686⟩,⟨Z1529,(R (R (R Z6741 u7 7) u71 71) u108 108),Z1529,Z1529⟩,⟨(R u121 Z2529 121),(R Z7807 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3316⟩,⟨⟨(R Z827 u72 72),Z5584,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6958,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R (R Z2805 u86 86) u102 102),Z3754⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4498,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u21 Z1152 21),Z5841,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2172,(R (R Z7107 u7 7) u71 71),Z2172,Z2172⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z544 91),Z5084,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),(R (R (R Z6140 u7 7) u71 71) u104 104),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2377 u102 102),Z7387,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3260⟩,⟨⟨Z707,Z5337,Z707,Z707⟩,⟨(R u27 Z1558 27),(R (R Z6856 u104 104) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2632,Z3443⟩,⟨⟨Z924,Z5663,Z924,Z924⟩,⟨(R Z1814 u97 97),Z7003,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2840,Z3835⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4610,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u22 (R u8 Z1215 8) 22),Z5869,(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2233,(R (R Z7127 u7 7) u71 71),Z2233,Z2233⟩,(R u57 Z3106 57)⟩,⟨⟨Z603,Z5136,Z603,Z603⟩,⟨(R u91 Z1426 91),(R Z6468 u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,Z7520,Z2432,Z2432⟩,Z3277⟩,⟨⟨Z728,Z5383,Z728,Z728⟩,⟨(R u91 Z1598 91),Z6901,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2660 52),Z3613⟩,⟨⟨(R u91 Z977 91),Z5695,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),Z7026,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u52 Z2870 52),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4206,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1039 u116 116),Z5770,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1970 37),(R (R Z7059 u7 7) u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z437 65),Z4714,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1307,Z6056,Z1307,Z1307⟩,⟨(R u37 Z2291 37),(R (R Z7161 u7 7) u71 71),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3187⟩,⟨⟨Z673,Z5179,Z673,Z673⟩,⟨Z1504,(R Z6724 u108 108),Z1504,Z1504⟩,⟨Z2458,(R Z7671 u108 108),Z2458,Z2458⟩,Z3303⟩,⟨⟨Z804,Z5548,Z804,Z804⟩,⟨Z1650,(R Z6939 u108 108),Z1650,Z1650⟩,(R u101 Z2740 101),Z3692⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4394,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 (R u21 Z1105 21) 22),Z5808,(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨Z2121,(R (R Z7079 u7 7) u71 71),Z2121,Z2121⟩,(R u121 Z2973 121)⟩,⟨⟨Z498,Z5051,Z498,Z498⟩,⟨(R u27 Z1377 27),(R (R Z6108 u7 7) u71 71),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2350,Z7296,Z2350,Z2350⟩,Z3219⟩,⟨⟨Z690,Z5278,Z690,Z690⟩,⟨Z1538,(R (R Z6746 u7 7) u71 71),Z1538,Z1538⟩,⟨(R u98 Z2573 98),(R Z7820 u108 108),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3341⟩,⟨⟨(R u65 Z859 65),Z5601,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z6975 u108 108),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z2811,Z3767⟩⟩,⟨⟨⟨Z175,Z4518,Z175,Z175⟩,⟨(R (R Z1197 u71 71) u85 85),Z5847,(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2209,(R (R Z7112 u7 7) u71 71),Z2209,Z2209⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z558 91),Z5106,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),(R (R Z6160 u7 7) u71 71),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2382,Z7431,Z2382,Z2382⟩,Z3265⟩,⟨⟨Z711,Z5349,Z711,Z711⟩,⟨(R u27 Z1566 27),(R (R Z6886 u7 7) u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R Z2644 u116 116),Z3460⟩,⟨⟨(R Z931 u86 86),Z5672,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1823,(R Z7011 u104 104),Z1823,Z1823⟩,Z2854,Z3861⟩⟩,⟨⟨⟨(R u22 (R u8 Z263 8) 22),Z4646,(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u8 Z1221 8),Z5956,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2237,(R (R Z7140 u7 7) u71 71),Z2237,Z2237⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z613 u108 108),Z5158,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1430 91),Z6512,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2436,(R Z7543 u104 104),Z2436,Z2436⟩,Z3281⟩,⟨⟨Z754,Z5388,Z754,Z754⟩,⟨Z1629,(R Z6909 u104 104),Z1629,Z1629⟩,(R u52 Z2665 52),Z3617⟩,⟨⟨Z985,Z5702,Z985,Z985⟩,⟨(R u101 Z1895 101),Z7036,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u52 Z2877 52),Z3891⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4126,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1010,Z5735,Z1010,Z1010⟩,⟨(R u101 Z1903 101),(R (R Z7044 u7 7) u71 71),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2900⟩,⟨⟨(R u8 Z365 8),Z4666,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R Z1248 u72 72) u86 86),Z6012,(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2244,(R (R (R Z7147 u7 7) u71 71) u104 104),Z2244,Z2244⟩,(R u121 Z3149 121)⟩,⟨⟨Z618,Z5164,Z618,Z618⟩,⟨Z1476,(R Z6612 u104 104),Z1476,Z1476⟩,⟨Z2443,(R Z7636 u108 108),Z2443,Z2443⟩,Z3289⟩,⟨⟨(R Z774 u71 71),Z5401,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1635,Z6917,Z1635,Z1635⟩,(R u52 Z2672 52),Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4242,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 (R u21 Z1051 21) 22),Z5787,(R u22 (R u21 Z1051 21) 22),(R u22 (R u21 Z1051 21) 22)⟩,⟨(R (R Z2009 u71 71) u104 104),(R (R Z7065 u7 7) u71 71),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,(R u121 Z2940 121)⟩,⟨⟨Z455,Z4941,Z455,Z455⟩,⟨Z1345,Z6080,Z1345,Z1345⟩,⟨(R u101 Z2311 101),Z7177,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3199⟩,⟨⟨Z678,Z5185,Z678,Z678⟩,⟨Z1510,(R (R Z6732 u7 7) u71 71),Z1510,Z1510⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7770 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3308⟩,⟨⟨Z813,Z5562,Z813,Z813⟩,⟨Z1655,Z6950,Z1655,Z1655⟩,Z2780,Z3742⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4430,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1110 22),Z5815,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u98 Z2152 98),(R (R Z7086 u7 7) u71 71),(R u98 Z2152 98),(R u98 Z2152 98)⟩,(R u121 Z2978 121)⟩,⟨⟨Z507,Z5074,Z507,Z507⟩,⟨(R u91 Z1382 91),(R (R Z6122 u7 7) u71 71),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2356,Z7337,Z2356,Z2356⟩,Z3240⟩,⟨⟨Z698,Z5307,Z698,Z698⟩,⟨(R Z1548 u86 86),Z6795,(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R u98 Z2586 98),Z3415⟩,⟨⟨(R u22 Z894 22),Z5635,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1788,Z6983,Z1788,Z1788⟩,Z2826,Z3818⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4546,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u22 (R u8 Z1204 8) 22),Z5853,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨(R Z2221 u108 108),(R (R Z7119 u7 7) u71 71),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3075⟩,⟨⟨Z580,Z5113,Z580,Z580⟩,⟨(R u27 Z1403 27),Z6272,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,Z7474,Z2403,Z2403⟩,Z3270⟩,⟨⟨Z716,Z5360,Z716,Z716⟩,⟨(R u91 Z1585 91),(R (R (R Z6893 u7 7) u71 71) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u52 Z2652 52),Z3519⟩,⟨⟨(R u27 Z945 27),Z5677,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u52 Z1835 52),(R Z7017 u108 108),(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u52 Z2860 52),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4154,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1026,Z5747,Z1026,Z1026⟩,⟨(R u37 Z1909 37),(R (R Z7048 u7 7) u71 71),(R u37 Z1909 37),(R u37 Z1909 37)⟩,(R (R Z2911 u104 104) u116 116)⟩,⟨⟨(R u8 Z369 8),Z4682,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z6032 u7 7) u71 71),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2276,(R (R (R Z7152 u7 7) u71 71) u108 108),Z2276,Z2276⟩,Z3170⟩,⟨⟨Z665,Z5172,Z665,Z665⟩,⟨(R Z1495 u85 85),(R Z6626 u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2448,Z7658,Z2448,Z2448⟩,Z3296⟩,⟨⟨(R u8 Z779 8),Z5408,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1642,(R Z6924 u104 104),Z1642,Z1642⟩,(R u37 (R u21 Z2710 21) 37),Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4278,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 (R u21 Z1098 21) 22),Z5795,(R u22 (R u21 Z1098 21) 22),(R u22 (R u21 Z1098 21) 22)⟩,⟨Z2032,(R (R Z7070 u7 7) u71 71),Z2032,Z2032⟩,(R u121 Z2945 121)⟩,⟨⟨Z480,Z4988,Z480,Z480⟩,⟨Z1352,Z6096,Z1352,Z1352⟩,⟨(R u101 Z2320 101),(R Z7230 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3203⟩,⟨⟨Z682,Z5191,Z682,Z682⟩,⟨(R u22 Z1515 22),(R (R Z6737 u7 7) u71 71),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u121 Z2516 121),Z7789,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3313⟩,⟨⟨Z822,Z5579,Z822,Z822⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6954,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z2802 u86 86) u102 102),Z3749⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4478,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1114 22),Z5837,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u98 Z2163 98),(R (R Z7092 u7 7) u71 71),(R u98 Z2163 98),(R u98 Z2163 98)⟩,(R u121 Z2982 121)⟩,⟨⟨Z511,Z5081,Z511,Z511⟩,⟨(R u91 Z1387 91),(R (R Z6134 u7 7) u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2371,(R Z7376 u104 104),Z2371,Z2371⟩,Z3257⟩,⟨⟨Z703,Z5331,Z703,Z703⟩,⟨(R Z1552 u86 86),(R Z6848 u104 104),(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u52 Z2597 52),Z3432⟩,⟨⟨Z913,Z5648,Z913,Z913⟩,⟨Z1811,Z6990,Z1811,Z1811⟩,Z2834,Z3824⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4594,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1211 8),Z5864,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2228,(R (R Z7123 u7 7) u71 71),Z2228,Z2228⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z593,Z5133,Z593,Z593⟩,⟨(R u91 Z1423 91),(R Z6370 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,Z7506,Z2429,Z2429⟩,Z3274⟩,⟨⟨Z720,Z5378,Z720,Z720⟩,⟨(R u91 Z1592 91),(R (R Z6898 u7 7) u71 71),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2656 52),Z3589⟩,⟨⟨(R u91 Z970 91),Z5690,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 Z1848 98),Z7022,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u52 Z2866 52),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4174,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1036,Z5757,Z1036,Z1036⟩,⟨(R u37 Z1960 37),(R (R Z7054 u7 7) u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u8 (R Z374 u7 7) 8),Z4698,(R u8 (R Z374 u7 7) 8),(R u8 (R Z374 u7 7) 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6044,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2285 37),(R (R (R Z7157 u7 7) u71 71) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3180⟩,⟨⟨Z670,Z5176,Z670,Z670⟩,⟨Z1500,Z6717,Z1500,Z1500⟩,⟨Z2452,(R Z7665 u104 104),Z2452,Z2452⟩,Z3300⟩,⟨⟨(R u8 Z792 8),Z5413,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1647,Z6932,Z1647,Z1647⟩,(R u101 Z2732 101),Z3689⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4298,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 (R u21 Z1102 21) 22),Z5800,(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨(R u121 Z2106 121),(R (R (R Z7075 u7 7) u71 71) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2950 57)⟩,⟨⟨Z485,Z5023,Z485,Z485⟩,⟨Z1357,(R (R Z6105 u7 7) u71 71),Z1357,Z1357⟩,⟨Z2342,Z7242,Z2342,Z2342⟩,Z3208⟩,⟨⟨Z687,Z5199,Z687,Z687⟩,⟨Z1530,(R (R Z6742 u7 7) u71 71),Z1530,Z1530⟩,⟨(R Z2537 u97 97),(R Z7810 u104 104),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3321⟩,⟨⟨(R Z828 u72 72),Z5586,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6971,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,Z2806,Z3756⟩⟩,⟨⟨⟨Z141,Z4502,Z141,Z141⟩,⟨Z1181,Z5843,Z1181,Z1181⟩,⟨Z2175,(R (R Z7109 u7 7) u71 71),Z2175,Z2175⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z548 91),Z5085,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),(R (R (R Z6144 u7 7) u71 71) u108 108),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2379 u102 102),Z7405,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3262⟩,⟨⟨Z708,Z5338,Z708,Z708⟩,⟨(R u27 Z1559 27),(R Z6868 u108 108),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2639,Z3445⟩,⟨⟨Z925,Z5668,Z925,Z925⟩,⟨(R Z1815 u97 97),Z7007,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2841,Z3837⟩⟩,⟨⟨⟨Z247,Z4614,Z247,Z247⟩,⟨(R u22 (R u8 Z1217 8) 22),Z5870,(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨Z2234,(R (R (R Z7137 u7 7) u71 71) u104 104),Z2234,Z2234⟩,(R u57 Z3112 57)⟩,⟨⟨Z605,Z5152,Z605,Z605⟩,⟨(R u91 Z1427 91),Z6476,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,(R Z7531 u104 104),Z2433,Z2433⟩,Z3278⟩,⟨⟨(R Z745 u7 7),Z5385,(R Z745 u7 7),(R Z745 u7 7)⟩,⟨Z1606,Z6902,Z1606,Z1606⟩,(R u52 Z2661 52),Z3614⟩,⟨⟨(R u91 Z979 91),Z5698,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1880 37),Z7029,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u52 Z2871 52),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4210,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1040 u116 116),Z5779,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1972 37),(R (R (R Z7060 u7 7) u71 71) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z441 65),Z4722,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1324,Z6060,Z1324,Z1324⟩,⟨(R u37 Z2296 37),(R (R Z7162 u7 7) u71 71),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3192⟩,⟨⟨Z674,Z5180,Z674,Z674⟩,⟨(R u22 Z1505 22),Z6725,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2464,Z7675,Z2464,Z2464⟩,Z3304⟩,⟨⟨Z806,Z5552,Z806,Z806⟩,⟨Z1651,Z6940,Z1651,Z1651⟩,Z2753,Z3694⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4398,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u22 Z1106 22),Z5809,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z2130,(R (R Z7080 u7 7) u71 71),Z2130,Z2130⟩,(R u121 Z2974 121)⟩,⟨⟨Z499,Z5057,Z499,Z499⟩,⟨(R u91 Z1378 91),(R (R Z6110 u7 7) u71 71),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2351,(R Z7300 u108 108),Z2351,Z2351⟩,Z3233⟩,⟨⟨Z691,Z5282,Z691,Z691⟩,⟨Z1539,(R (R Z6747 u7 7) u71 71),Z1539,Z1539⟩,⟨Z2574,(R Z7822 u108 108),Z2574,Z2574⟩,Z3353⟩,⟨⟨(R u65 Z866 65),Z5604,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1765,Z6976,Z1765,Z1765⟩,Z2815,Z3795⟩⟩,⟨⟨⟨Z176,Z4526,Z176,Z176⟩,⟨(R (R Z1198 u71 71) u85 85),Z5849,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2214,(R (R Z7113 u7 7) u71 71),Z2214,Z2214⟩,Z3052⟩,⟨⟨Z560,Z5108,Z560,Z560⟩,⟨(R u27 Z1398 27),(R (R Z6164 u7 7) u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2388,Z7438,Z2388,Z2388⟩,Z3266⟩,⟨⟨Z712,Z5354,Z712,Z712⟩,⟨(R u27 Z1571 27),(R (R Z6887 u7 7) u71 71),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2645 u116 116),Z3465⟩,⟨⟨(R Z932 u86 86),Z5673,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u52 Z1824 52),(R Z7013 u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2856,Z3862⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z4650,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1232,(R (R Z5958 u7 7) u71 71),Z1232,Z1232⟩,⟨Z2238,(R (R Z7142 u7 7) u71 71),Z2238,Z2238⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z614 u108 108),Z5159,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1446,(R Z6576 u108 108),Z1446,Z1446⟩,⟨Z2437,(R Z7544 u104 104),Z2437,Z2437⟩,Z3282⟩,⟨⟨Z757,Z5389,Z757,Z757⟩,⟨Z1630,(R Z6910 u108 108),Z1630,Z1630⟩,(R u52 Z2666 52),Z3618⟩,⟨⟨Z989,Z5703,Z989,Z989⟩,⟨(R u101 Z1896 101),(R (R Z7037 u7 7) u71 71),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u52 Z2878 52),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4142,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1016,Z5736,Z1016,Z1016⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R (R Z7045 u7 7) u71 71) u104 104),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,(R (R Z2906 u104 104) u116 116)⟩,⟨⟨(R u8 Z366 8),Z4670,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1250 u72 72) u86 86),(R (R Z6029 u7 7) u71 71),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨Z2245,(R (R (R Z7149 u7 7) u71 71) u104 104),Z2245,Z2245⟩,Z3155⟩,⟨⟨Z621,Z5165,Z621,Z621⟩,⟨Z1477,(R Z6618 u104 104),Z1477,Z1477⟩,⟨Z2444,(R Z7652 u104 104),Z2444,Z2444⟩,Z3290⟩,⟨⟨(R Z775 u71 71),Z5403,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1636,Z6918,Z1636,Z1636⟩,(R u52 Z2673 52),Z3647⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4246,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5788,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u8 Z2021 8),(R (R Z7066 u7 7) u71 71),(R u8 Z2021 8),(R u8 Z2021 8)⟩,(R u121 Z2941 121)⟩,⟨⟨Z459,Z4947,Z459,Z459⟩,⟨Z1347,Z6084,Z1347,Z1347⟩,⟨(R u101 Z2313 101),Z7182,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3200⟩,⟨⟨Z679,Z5187,Z679,Z679⟩,⟨(R u22 Z1511 22),(R (R Z6733 u7 7) u71 71),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7771 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3310⟩,⟨⟨Z815,Z5569,Z815,Z815⟩,⟨Z1656,(R Z6951 u104 104),Z1656,Z1656⟩,Z2781,Z3743⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4446,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1111 22),Z5816,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u98 Z2160 98),(R (R (R Z7087 u7 7) u71 71) u104 104),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z2979 121)⟩,⟨⟨Z508,Z5076,Z508,Z508⟩,⟨(R u91 Z1383 91),(R (R Z6124 u7 7) u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2358,Z7347,Z2358,Z2358⟩,Z3245⟩,⟨⟨Z699,Z5310,Z699,Z699⟩,⟨Z1549,(R Z6798 u104 104),Z1549,Z1549⟩,(R u98 Z2587 98),Z3417⟩,⟨⟨(R u22 Z896 22),Z5636,(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1799,(R Z6985 u108 108),Z1799,Z1799⟩,Z2827,Z3820⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4550,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u22 Z1205 22),Z5854,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2224,(R (R (R Z7120 u7 7) u71 71) u104 104),Z2224,Z2224⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z586,Z5128,Z586,Z586⟩,⟨(R u27 Z1404 27),Z6276,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2404,Z7478,Z2404,Z2404⟩,Z3271⟩,⟨⟨Z717,Z5361,Z717,Z717⟩,⟨(R u91 Z1586 91),(R (R (R Z6894 u7 7) u71 71) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 Z2653 52),Z3566⟩,⟨⟨(R u27 Z956 27),Z5678,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1836,(R Z7019 u108 108),Z1836,Z1836⟩,Z2862,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4162,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,Z5748,Z1027,Z1027⟩,⟨(R u37 Z1913 37),(R (R Z7050 u7 7) u71 71),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u8 Z371 8),Z4686,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6036,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),(R (R (R Z7153 u7 7) u71 71) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3172⟩,⟨⟨Z666,Z5173,Z666,Z666⟩,⟨Z1496,(R Z6636 u108 108),Z1496,Z1496⟩,⟨Z2449,(R (R Z7660 u104 104) u108 108),Z2449,Z2449⟩,Z3297⟩,⟨⟨(R u8 Z785 8),Z5409,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1643,(R Z6925 u108 108),Z1643,Z1643⟩,(R u37 (R u21 Z2716 21) 37),Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4286,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 (R u21 Z1099 21) 22),Z5796,(R u22 (R u21 Z1099 21) 22),(R u22 (R u21 Z1099 21) 22)⟩,⟨(R u121 Z2093 121),(R (R Z7071 u7 7) u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2946⟩,⟨⟨Z481,Z4990,Z481,Z481⟩,⟨Z1354,Z6100,Z1354,Z1354⟩,⟨(R u101 Z2322 101),(R Z7231 u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3204⟩,⟨⟨Z684,Z5192,Z684,Z684⟩,⟨(R u22 Z1520 22),(R (R Z6739 u7 7) u71 71),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u121 Z2519 121),(R (R Z7802 u104 104) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3314⟩,⟨⟨(R Z824 u72 72),Z5581,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6956,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R (R Z2803 u86 86) u102 102),Z3750⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4486,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1115 22),Z5838,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨(R Z2166 u108 108),(R (R Z7093 u7 7) u71 71),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z518 27),Z5082,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),(R (R Z6136 u7 7) u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2374,(R Z7377 u108 108),Z2374,Z2374⟩,Z3258⟩,⟨⟨Z704,Z5334,Z704,Z704⟩,⟨Z1553,(R Z6849 u108 108),Z1553,Z1553⟩,(R u52 Z2600 52),Z3437⟩,⟨⟨Z918,Z5656,Z918,Z918⟩,⟨(R Z1812 u97 97),(R Z7001 u104 104),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2836,Z3830⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4598,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u22 (R u8 Z1213 8) 22),Z5866,(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2229,(R (R Z7125 u7 7) u71 71),Z2229,Z2229⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨Z596,Z5134,Z596,Z596⟩,⟨(R u91 Z1424 91),Z6390,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,Z7509,Z2430,Z2430⟩,Z3275⟩,⟨⟨Z722,Z5379,Z722,Z722⟩,⟨(R u91 Z1596 91),(R (R Z6899 u7 7) u71 71),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2657 52),Z3591⟩,⟨⟨(R u91 Z971 91),Z5691,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z7024,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,Z2867,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4178,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1037 u116 116),Z5760,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1961 37),(R (R Z7056 u7 7) u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z411 1),Z4710,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6046,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2287 37),(R (R Z7158 u7 7) u71 71),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3181⟩,⟨⟨Z671,Z5177,Z671,Z671⟩,⟨Z1501,Z6719,Z1501,Z1501⟩,⟨Z2453,(R Z7667 u108 108),Z2453,Z2453⟩,Z3301⟩,⟨⟨(R u8 Z794 8),Z5415,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1648,Z6934,Z1648,Z1648⟩,(R u101 Z2734 101),Z3690⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4302,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 (R u21 Z1103 21) 22),Z5805,(R u22 (R u21 Z1103 21) 22),(R u22 (R u21 Z1103 21) 22)⟩,⟨(R Z2112 u97 97),(R (R Z7076 u7 7) u71 71),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u57 Z2952 57)⟩,⟨⟨Z488,Z5033,Z488,Z488⟩,⟨Z1358,(R (R Z6106 u7 7) u71 71),Z1358,Z1358⟩,⟨Z2345,(R Z7257 u104 104),Z2345,Z2345⟩,Z3210⟩,⟨⟨Z688,Z5201,Z688,Z688⟩,⟨Z1532,(R (R Z6743 u7 7) u71 71),Z1532,Z1532⟩,⟨Z2541,(R Z7811 u104 104),Z2541,Z2541⟩,Z3326⟩,⟨⟨(R Z829 u72 72),Z5591,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6973,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,Z2807,Z3758⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4506,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1183,Z5844,Z1183,Z1183⟩,⟨Z2179,(R (R (R Z7110 u7 7) u71 71) u104 104),Z2179,Z2179⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z554 91),Z5086,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),(R (R Z6152 u7 7) u71 71),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2380 u102 102),Z7408,(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3263⟩,⟨⟨Z709,Z5339,Z709,Z709⟩,⟨(R u27 Z1560 27),(R (R Z6884 u7 7) u71 71),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2641 u116 116),Z3452⟩,⟨⟨Z929,Z5669,Z929,Z929⟩,⟨(R Z1817 u97 97),Z7008,(R Z1817 u97 97),(R Z1817 u97 97)⟩,Z2850,Z3854⟩⟩,⟨⟨⟨(R u22 (R u8 Z259 8) 22),Z4622,(R u22 (R u8 Z259 8) 22),(R u22 (R u8 Z259 8) 22)⟩,⟨(R u8 Z1218 8),Z5872,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2235,(R (R (R Z7138 u7 7) u71 71) u108 108),Z2235,Z2235⟩,(R u57 Z3118 57)⟩,⟨⟨Z608,Z5153,Z608,Z608⟩,⟨(R u91 Z1428 91),Z6482,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,(R (R Z7539 u104 104) u108 108),Z2434,Z2434⟩,Z3279⟩,⟨⟨(R Z749 u7 7),Z5386,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1627,Z6905,Z1627,Z1627⟩,(R u52 Z2662 52),Z3615⟩,⟨⟨(R u91 Z980 91),Z5699,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),Z7030,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2873,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4222,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1041 u116 116),Z5780,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1995 101),(R (R (R Z7061 u7 7) u71 71) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z443 65),Z4726,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1329,Z6068,Z1329,Z1329⟩,⟨(R u101 Z2304 101),(R (R Z7164 u7 7) u71 71),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3193⟩,⟨⟨Z675,Z5181,Z675,Z675⟩,⟨Z1507,Z6728,Z1507,Z1507⟩,⟨Z2465,Z7676,Z2465,Z2465⟩,Z3305⟩,⟨⟨Z807,Z5555,Z807,Z807⟩,⟨Z1652,Z6943,Z1652,Z1652⟩,(R u22 Z2768 22),Z3726⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4406,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u22 Z1107 22),Z5811,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2133,(R (R Z7081 u7 7) u71 71),Z2133,Z2133⟩,(R u121 Z2975 121)⟩,⟨⟨Z501,Z5065,Z501,Z501⟩,⟨(R u91 Z1379 91),(R (R Z6112 u7 7) u71 71),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2353,Z7301,Z2353,Z2353⟩,Z3234⟩,⟨⟨Z692,Z5283,Z692,Z692⟩,⟨Z1542,(R Z6757 u108 108),Z1542,Z1542⟩,⟨(R u98 Z2577 98),(R Z7831 u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3395⟩,⟨⟨(R u65 Z872 65),Z5613,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1773,Z6977,Z1773,Z1773⟩,Z2817,Z3797⟩⟩,⟨⟨⟨Z181,Z4530,Z181,Z181⟩,⟨(R (R Z1200 u71 71) u85 85),Z5850,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R Z2217 u108 108),(R (R Z7115 u7 7) u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u52 Z3066 52)⟩,⟨⟨Z565,Z5109,Z565,Z565⟩,⟨(R u27 Z1399 27),(R Z6202 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2389,Z7441,Z2389,Z2389⟩,Z3267⟩,⟨⟨Z713,Z5356,Z713,Z713⟩,⟨(R u27 Z1572 27),(R (R Z6889 u7 7) u71 71),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u52 Z2648 52),Z3489⟩,⟨⟨Z933,Z5674,Z933,Z933⟩,⟨Z1825,(R Z7014 u104 104),Z1825,Z1825⟩,Z2857,Z3863⟩⟩,⟨⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4658,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1234,(R (R Z5960 u7 7) u71 71),Z1234,Z1234⟩,⟨Z2239,(R (R Z7143 u7 7) u71 71),Z2239,Z2239⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z615 u108 108),Z5160,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1447,(R (R Z6602 u104 104) u108 108),Z1447,Z1447⟩,⟨Z2440,(R Z7549 u108 108),Z2440,Z2440⟩,Z3283⟩,⟨⟨Z760,Z5390,Z760,Z760⟩,⟨Z1631,Z6911,Z1631,Z1631⟩,(R u52 Z2667 52),Z3620⟩,⟨⟨(R u52 Z1002 52),Z5705,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1897 101),(R (R Z7038 u7 7) u71 71),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2887,Z3963⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19600 ok19600)
