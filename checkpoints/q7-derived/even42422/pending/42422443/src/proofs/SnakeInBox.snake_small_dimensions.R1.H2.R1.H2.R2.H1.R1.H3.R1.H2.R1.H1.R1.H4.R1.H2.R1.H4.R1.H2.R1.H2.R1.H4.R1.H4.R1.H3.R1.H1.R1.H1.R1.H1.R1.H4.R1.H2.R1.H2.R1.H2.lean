import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s29967 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 1117015865977405536) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197744829) (lf 15972884590) (lf 141300197744829) (lf 141300197744829)) (lf 68727060930605)) (node (node (lf 1171471) (lf 3178821) (lf 1171471) (lf 1171471)) (node (lf 59927477723149) (lf 8264925063722461151272) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698569875) (lf 1153030365788504078) (lf 14698569875) (lf 14698569875)) (lf 1007733)) (node (node (lf 88520954912905) (lf 3383707) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702859460773) (lf 9150422825756193669166) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956933029675162) (lf 140748495257636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599019)) (node (node (lf 105014032031887) (lf 878307492130979886) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311931) (lf 12013633548) (lf 68723839311931) (lf 68723839311931)) (lf 7315693667) (lf 70927023841377))) (node (node (node (lf 1204363) (lf 3326241) (lf 1204363) (lf 1204363)) (node (lf 11745419399) (lf 1117024662070427760) (lf 11745419399) (lf 11745419399)) (node (lf 696325) (lf 1622152) (lf 696325) (lf 696325)) (lf 139104127590573)) (node (node (lf 1204243) (lf 3277149) (lf 1204243) (lf 1204243)) (node (lf 34637904994319) (lf 9371810772940340330536) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761367) (lf 120956211920916) (lf 1761367) (lf 1761367)) (lf 1728691)) (node (node (lf 14698143899) (lf 1135014318682636312) (lf 14698143899) (lf 14698143899)) (node (lf 1515671) (lf 9298023803242437673012) (lf 1515671) (lf 1515671)) (node (lf 53332690034719) (lf 140753058660394) (lf 53332690034719) (lf 53332690034719)) (lf 114852675792889672658419804)) (node (node (lf 1297089473536073758) (lf 1035935128759353396) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 139100906021037) (lf 84665818284058) (lf 139100906021037) (lf 139100906021037)) (lf 1099005867797004452) (lf 70926620958785))) (node (node (node (lf 11074117765) (lf 3408175) (lf 11074117765) (lf 11074117765)) (node (lf 128105521160329) (lf 6641602569237720039448) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925325) (lf 108861046734860) (lf 1925325) (lf 1925325)) (lf 110621361578709332567638062)) (node (node (lf 10182981059645284720658) (lf 3309933) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 35737416622125) (lf 7822203208151649861676) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510272537) (lf 122056126218266) (lf 6510272537) (lf 6510272537)) (lf 16980549845)) (node (node (lf 12684894357) (lf 864783496760524840) (lf 12684894357) (lf 12684894357)) (node (lf 4362543145) (lf 9372026958916594040896) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194654) (lf 15570796604) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 139104664527069)) (node (node (lf 123708011454617) (lf 1008911878976176192) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523358271) (lf 974890) (lf 8523358271) (lf 8523358271)) (lf 136904835916005) (lf 141304224686273))) (node (node (node (lf 756688309476966532) (lf 3522871) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416811) (lf 8855446045267516456984) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449862223) (lf 122055186694156) (lf 7449862223) (lf 7449862223)) (lf 1974385)) (node (node (lf 10671562903) (lf 3252619) (lf 10671562903) (lf 10671562903)) (node (lf 417827) (lf 8855301941074556616748) (lf 417827) (lf 417827)) (node (lf 6376104027) (lf 15570567200) (lf 6376104027) (lf 6376104027)) (lf 141303956283625)) (node (node (lf 18144022454287) (lf 864785695783780396) (lf 18144022454287) (lf 18144022454287)) (node (lf 9150449853405299277976) (lf 9372081019704308629600) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123710025212065) (lf 15571058780) (lf 123710025212065) (lf 123710025212065)) (lf 141304358985951)) (node (node (lf 55528894341157) (lf 1035944475614822484) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 16577790150) (lf 17114325151) (lf 17114325151)) (lf 7449976939) (lf 3514795)))) (node (node (node (node (lf 286727) (lf 3490073) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 1144037459983581280) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197728417) (lf 17180917879) (lf 141300197728417) (lf 141300197728417)) (lf 13429788191944845590572)) (node (node (lf 9961593105864873598986) (lf 3293509) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 130304812884109) (lf 7084360464600666636328) (lf 130304812884109) (lf 130304812884109)) (node (lf 761941) (lf 129751902421006) (lf 761941) (lf 761941)) (lf 2023669)) (node (node (lf 6789122479188201341064) (lf 878294296514854936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9002857885867424759956) (lf 8265096203806836424750) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1567305453124927572) (lf 129749620228138) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 17114816731)) (node (node (lf 7010483411371519295630) (lf 1035935128356700206) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221977645) (lf 78068748468238) (lf 35738221977645) (lf 35738221977645)) (lf 7315693605) (lf 70927023808577))) (node (node (node (lf 1597587) (lf 3326245) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 1135043454868357240) (lf 1384489) (lf 1384489)) (node (lf 963883583311200390) (lf 1900680) (lf 963883583311200390) (lf 963883583311200390)) (lf 8855504637150434525356)) (node (node (lf 5570256915) (lf 3211615) (lf 5570256915) (lf 5570256915)) (node (lf 61026049810447) (lf 9150539916047970631720) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609976533143) (lf 130851816718356) (lf 122609976533143) (lf 122609976533143)) (lf 8121131109)) (node (node (lf 120409073868947) (lf 878307491057238046) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564839) (lf 8855301948771138011194) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 14764703792) (lf 69825364451359) (lf 69825364451359)) (lf 114852675792886373586534460)) (node (node (lf 15100813471) (lf 1144021519816441908) (lf 15100813471) (lf 15100813471)) (node (lf 139101174472885) (lf 846775146974248992) (lf 139101174472885) (lf 139101174472885)) (lf 1612353544697692198) (lf 141304359002337))) (node (node (node (lf 2617368583) (lf 3309873) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468488) (lf 8855211858086892765208) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1925327) (lf 108861046784012) (lf 1925327) (lf 1925327)) (lf 140203907735787)) (node (node (lf 10268876947) (lf 3285391) (lf 10268876947) (lf 10268876947)) (node (lf 62126769446959) (lf 9150368781461153497132) (lf 62126769446959) (lf 62126769446959)) (node (lf 794709) (lf 140747824168986) (lf 794709) (lf 794709)) (lf 16443416757)) (node (node (lf 14832607393) (lf 1008898684836642856) (lf 14832607393) (lf 14832607393)) (node (lf 8120639529) (lf 8265105231896812109908) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 14765572188) (lf 1843297) (lf 1843297)) (lf 9445872513900345131228)) (node (node (lf 2886000675) (lf 1080969473014235200) (lf 2886000675) (lf 2886000675)) (node (lf 4228243487) (lf 417840) (lf 4228243487) (lf 4228243487)) (lf 136904835915945) (lf 141303956119745))) (node (node (node (lf 352267) (lf 3473723) (lf 352267) (lf 352267)) (node (lf 33538124898317) (lf 8855211861385427648542) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714439) (lf 140746884644876) (lf 16040714439) (lf 16040714439)) (lf 70926084186161)) (node (node (lf 14429642899) (lf 3449251) (lf 14429642899) (lf 14429642899)) (node (lf 1466531) (lf 8265096202707324796972) (lf 1466531) (lf 1466531)) (node (lf 6376087635) (lf 90163175047204) (lf 6376087635) (lf 6376087635)) (lf 1153058410315284712)) (node (node (lf 52229017165839) (lf 1008900883859898412) (lf 52229017165839) (lf 52229017165839)) (node (lf 94905178124558541550665754) (lf 9372081032898448162936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709958095008) (lf 15571075166) (lf 123709958095008) (lf 123709958095008)) (lf 141304358756543)) (node (node (lf 99517145063587) (lf 1144030866671910996) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738222010417) (lf 16577691740) (lf 35738222010417) (lf 35738222010417)) (lf 8255299691) (lf 3195149)))) (node (node (node (node (lf 1138821) (lf 3293467) (lf 1138821) (lf 1138821)) (node (lf 3154452519) (lf 1117018065000661092) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933595545760) (lf 10335879194) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 139104127639725)) (node (node (lf 9597722761) (lf 3260747) (lf 9597722761) (lf 9597722761)) (node (lf 129754989961356) (lf 7084387486198430908456) (lf 129754989961356) (lf 129754989961356)) (node (lf 121510330785941) (lf 87970862596116) (lf 121510330785941) (lf 121510330785941)) (lf 2007219)) (node (node (lf 828750302635262088) (lf 878307490654584856) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516147) (lf 9150593962542034059310) (lf 516147) (lf 516147)) (node (lf 14832853205) (lf 129755660517418) (lf 14832853205) (lf 14832853205)) (lf 9372081034554964132026)) (node (node (lf 8191210140627843072142) (lf 1144021519413788718) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11658630518499585720364) (lf 9530433550) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 128108474425509) (lf 70926889590897))) (node (node (node (lf 2483134469) (lf 3457321) (lf 2483134469) (lf 2483134469)) (node (lf 1333096278779019300) (lf 1144052853146370172) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 745551) (lf 891790800940285964) (lf 745551) (lf 745551)) (lf 1957999)) (node (node (lf 10403111059) (lf 3457381) (lf 10403111059) (lf 10403111059)) (node (lf 131403384938639) (lf 8855446054063609479208) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553853078) (lf 90170288537626) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8389566517)) (node (node (lf 12684894363) (lf 1080971123556745246) (lf 12684894363) (lf 12684894363)) (node (lf 2023591) (lf 8265096213702441074752) (lf 2023591) (lf 2023591)) (node (lf 140202833862871) (lf 15972810800) (lf 140202833862871) (lf 140202833862871)) (lf 139105067180253)) (node (node (lf 1319065) (lf 1008913531397734458) (lf 1319065) (lf 1319065)) (node (lf 12685058221) (lf 16577200160) (lf 12685058221) (lf 12685058221)) (lf 131407277777063) (lf 141304358969537))) (node (node (node (lf 13355786375) (lf 3424565) (lf 13355786375) (lf 13355786375)) (node (lf 90068884478223274941366282) (lf 9150395792063801491480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1925339) (lf 891816089708101644) (lf 1925339) (lf 1925339)) (lf 140203907735727)) (node (node (lf 12147957909) (lf 3457393) (lf 12147957909) (lf 12147957909)) (node (lf 62126769446953) (lf 8264952087519248678956) (lf 62126769446953) (lf 62126769446953)) (node (lf 696345) (lf 1062937480237760544) (lf 696345) (lf 696345)) (lf 974951)) (node (node (lf 14832607373) (lf 1116999921246863400) (lf 14832607373) (lf 14832607373)) (node (lf 12416622745) (lf 9150593984532266614870) (lf 12416622745) (lf 12416622745)) (node (lf 8657838175) (lf 15973531758) (lf 8657838175) (lf 8657838175)) (lf 9335178535360133824700)) (node (node (lf 15235080355) (lf 1135012668542779456) (lf 15235080355) (lf 15235080355)) (node (lf 12953575599) (lf 12616958003) (lf 12953575599) (lf 12953575599)) (lf 136905372803241) (lf 9482770506747171569856))) (node (node (node (lf 1155085) (lf 3277117) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 6862963506918730334248) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714383) (lf 87970459942926) (lf 16040714383) (lf 16040714383)) (lf 132507192107241)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 64325524299797) (lf 8855446056262632734764) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832853203) (lf 103365099356196) (lf 14832853203) (lf 14832853203)) (lf 1153058410315186360)) (node (node (lf 88521357615247) (lf 1080971124496269356) (lf 88521357615247) (lf 88521357615247)) (node (lf 855787295844221082) (lf 1114163) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6913040483) (lf 15839592556) (lf 6913040483) (lf 6913040483)) (lf 9445881521099734106334)) (node (node (lf 125906229436579) (lf 1117010368419266646) (lf 125906229436579) (lf 125906229436579)) (node (lf 35737953509409) (lf 1900595) (lf 35737953509409) (lf 35737953509409)) (lf 16846266603) (lf 3326221)))) (node (node (node (node (lf 1138823) (lf 3211553) (lf 1138823) (lf 1138823)) (node (lf 11745435815) (lf 1117019164512288870) (lf 11745435815) (lf 11745435815)) (node (lf 1630403) (lf 1114154) (lf 1630403) (lf 1630403)) (lf 139104396091597)) (node (node (lf 9530605704) (lf 3227993) (lf 9530605704) (lf 9530605704)) (node (lf 34637904994347) (lf 7822284270745919422504) (lf 34637904994347) (lf 34637904994347)) (node (lf 1098999269653364884) (lf 990873288056373268) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056419)) (node (node (lf 10404369013426501148682) (lf 1008913529116033048) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 93696104730989123072213014) (lf 8264979113515059462196) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14832804045) (lf 1900586) (lf 14832804045) (lf 14832804045)) (lf 70926889492541)) (node (node (lf 53330676293663) (lf 954870335466537012) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557187765) (lf 12013699092) (lf 106115557187765) (lf 106115557187765)) (lf 134705812644005) (lf 70926889525313))) (node (node (node (lf 303109) (lf 3244331) (lf 303109) (lf 303109)) (node (lf 128104447402121) (lf 6862945483724127797272) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486246157188972554) (lf 84671790792716) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 69826438291535)) (node (node (lf 1220629) (lf 3539303) (lf 1220629) (lf 1220629)) (node (lf 130853629116558) (lf 9372080988917983051816) (lf 130853629116558) (lf 130853629116558)) (node (lf 8120885333) (lf 103364428267546) (lf 8120885333) (lf 8120885333)) (lf 16712114405)) (node (node (lf 14832328853) (lf 774711504212951080) (lf 14832328853) (lf 14832328853)) (node (lf 4362543157) (lf 9298167925027583557696) (lf 4362543157) (lf 4362543157)) (node (lf 122610245099679) (lf 13289095228) (lf 122610245099679) (lf 122610245099679)) (lf 141304224719037)) (node (node (lf 1843361) (lf 1135009370007896122) (lf 1843361) (lf 1843361)) (node (lf 1564735) (lf 3422945322) (lf 1564735) (lf 1564735)) (lf 9076870068535266394310) (lf 141304224751857))) (node (node (node (lf 13355901063) (lf 3359031) (lf 13355901063) (lf 13355901063)) (node (lf 1417261) (lf 8855392002071987912728) (lf 1417261) (lf 1417261)) (node (lf 15906611405) (lf 999907978323410956) (lf 15906611405) (lf 15906611405)) (lf 9372026984762366017742)) (node (node (lf 7822230218758660702340) (lf 3391859) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11216124835161333678124) (lf 8855274919476792344620) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8120967193) (lf 13288865824) (lf 8120967193) (lf 8120967193)) (lf 2023655)) (node (node (lf 990895282853200012) (lf 810742500255236140) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 16711688377) (lf 9298240000213807661152) (lf 16711688377) (lf 16711688377)) (node (lf 6510321697) (lf 130857454583918) (lf 6510321697) (lf 6510321697)) (lf 115457138711704186634747966)) (node (node (lf 55528894275619) (lf 963886881576763476) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325087) (lf 1622067) (lf 12819325087) (lf 12819325087)) (lf 1117020816129425576) (lf 3162371))) (node (node (node (lf 1206988890263601156) (lf 3408193) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59926672416781) (lf 9297933724652820332584) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 9529851918) (lf 14698586323) (lf 14698586323)) (lf 132507124990184)) (node (node (lf 10330428900450345598996) (lf 3441021) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916265447589) (lf 9298276000423524368428) (lf 103916265447589) (lf 103916265447589)) (node (lf 16846151899) (lf 122056797306916) (lf 16846151899) (lf 16846151899)) (lf 8389615707)) (node (node (lf 105014166282383) (lf 1144021519279570988) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126004372998078618) (lf 98415686270988) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772475619) (lf 140753327095916) (lf 15772475619) (lf 15772475619)) (lf 9408965512754617893054)) (node (node (lf 125906229469349) (lf 1035951072684589152) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241712) (lf 15839158380) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1941613) (lf 3293455))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 1135030260728823904) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744801) (lf 16577839214) (lf 141300197744801) (lf 141300197744801)) (lf 68726792429613)) (node (node (lf 25840603750407) (lf 3195205) (lf 25840603750407) (lf 25840603750407)) (node (lf 103915460010125) (lf 9297942731852075089960) (lf 103915460010125) (lf 103915460010125)) (node (lf 8043744303020015894674) (lf 120955809267726) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 958515)) (node (node (lf 101715631349909) (lf 3408255) (lf 101715631349909) (lf 101715631349909)) (node (lf 134702322458773) (lf 7822284274044454305838) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 103358119936042) (lf 1810525) (lf 1810525)) (lf 16980599003)) (node (node (lf 122606218076303) (lf 954870335063883822) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064504365) (lf 9396215820) (lf 33539064504365) (lf 33539064504365)) (lf 59930162520101) (lf 70927023841345))) (node (node (node (lf 1335435) (lf 3359011) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 1135039056821846128) (lf 15503581351) (lf 15503581351)) (node (lf 178127595274244) (lf 15570878600) (lf 178127595274244) (lf 178127595274244)) (lf 139104127393965)) (node (node (lf 1543675923) (lf 3293533) (lf 1543675923) (lf 1543675923)) (node (lf 61026184060943) (lf 7896161319033439420456) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976631495) (lf 122055723565076) (lf 122609976631495) (lf 122609976631495)) (lf 9224480056518695862450)) (node (node (lf 12550627475) (lf 1144021517937393688) (lf 12550627475) (lf 12550627475)) (node (lf 1564851) (lf 9150593965840568942644) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 12616958000) (lf 69825498701911) (lf 69825498701911)) (lf 114852675792889672658419772)) (node (node (lf 1297089473536073752) (lf 1080971125033140276) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 16980091067) (lf 10335182874) (lf 16980091067) (lf 16980091067)) (lf 1099008066820260004) (lf 70926084087873))) (node (node (node (lf 11074183301) (lf 3457327) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 6862963498122637312024) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679499) (lf 9395585036) (lf 1679499) (lf 1679499)) (lf 110621361578709332299202606)) (node (node (lf 83418980840614172431630340) (lf 3342701) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 62125695688749) (lf 8264925065921484406828) (lf 62125695688749) (lf 62125695688749)) (node (lf 991319) (lf 15570518042) (lf 991319) (lf 991319)) (lf 16980549813)) (node (node (lf 14832378005) (lf 878307491728326696) (lf 14832378005) (lf 14832378005)) (node (lf 4362543129) (lf 9298276011418640646208) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161129118) (lf 129754989428796) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 139104664527037)) (node (node (lf 15101075617) (lf 1008913531800387648) (lf 15101075617) (lf 15101075617)) (node (lf 4228341807) (lf 2023466) (lf 4228341807) (lf 4228341807)) (lf 128108608659625) (lf 141304224555201))) (node (node (node (lf 106507) (lf 3359035) (lf 106507) (lf 106507)) (node (lf 33538124898341) (lf 9150593950447406153752) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989263) (lf 15570403340) (lf 6375989263) (lf 6375989263)) (lf 70926084202605)) (node (node (lf 10268893319) (lf 3375481) (lf 10268893319) (lf 10268893319)) (node (lf 417811) (lf 9150449846254446313516) (lf 417811) (lf 417811)) (node (lf 6241869907) (lf 129753110380576) (lf 6241869907) (lf 6241869907)) (lf 141303956283577)) (node (node (lf 52229017165851) (lf 878307491996762156) (lf 52229017165851) (lf 52229017165851)) (node (lf 1531963) (lf 9298276037806919712880) (lf 1531963) (lf 1531963)) (node (lf 141302345490593) (lf 129757136912476) (lf 141302345490593) (lf 141302345490593)) (lf 141304358985919)) (node (node (lf 88255274378863047984037892) (lf 1080980471888609364) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9371810785588751483038) (lf 14764703795) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 8255283307) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 1144037463741677664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197695649) (lf 9396355084) (lf 141300197695649) (lf 141300197695649)) (lf 13429788193594314358828)) (node (node (lf 81605370723245044522893318) (lf 3342661) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103365704188044) (lf 8264952085320225423400) (lf 103365704188044) (lf 103365704188044)) (node (lf 6241820693) (lf 130851414065166) (lf 6241820693) (lf 6241820693)) (lf 2056437)) (node (node (lf 720660063086346376) (lf 878296495538143256) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 9002839869819446395028) (lf 8855392014166615818286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1567320846489067610) (lf 130849266073642) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 17114816699)) (node (node (lf 8191075032088930599054) (lf 1080971124630487086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311925) (lf 108861181026318) (lf 68723839311925) (lf 68723839311925)) (lf 7852564517) (lf 70927023743073))) (node (node (node (lf 1597603) (lf 3375401) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 1135043458626453624) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035941177349128326) (lf 15838806124) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9298240007368015970476)) (node (node (lf 10134659219) (lf 3277151) (lf 10134659219) (lf 10134659219)) (node (lf 91276186993368266130636814) (lf 9371900844932887904296) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1108007568553951430) (lf 140747421515796) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8121131061)) (node (node (lf 8043618172539877081226) (lf 954870333990141982) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564823) (lf 9298023806540972556346) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 14898937904) (lf 69825364418591) (lf 69825364418591)) (lf 141304224768237)) (node (node (lf 10805829785) (lf 864793392365174842) (lf 10805829785) (lf 10805829785)) (node (lf 12953559213) (lf 10737836064) (lf 12953559213) (lf 12953559213)) (lf 131407277777123) (lf 141304359002305))) (node (node (node (lf 9597689991) (lf 3326257) (lf 9597689991) (lf 9597689991)) (node (lf 1044936279962452104) (lf 9150359763266782461976) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1695883) (lf 9395634188) (lf 1695883) (lf 1695883)) (lf 140203907735783)) (node (node (lf 99516071190675) (lf 3309935) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605737) (lf 9297942734051098345516) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967253) (lf 1153049058291482650) (lf 8120967253) (lf 8120967253)) (lf 9298276040562678857908)) (node (node (lf 12684796045) (lf 1008913530189774888) (lf 12684796045) (lf 12684796045)) (node (lf 8120639513) (lf 9150548947436481200212) (lf 8120639513) (lf 8120639513)) (node (lf 6510338141) (lf 14899789918) (lf 6510338141) (lf 6510338141)) (lf 9445872513900345131196)) (node (node (lf 87650737709102135901454371) (lf 1080971125838446656) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8523341871) (lf 1466416) (lf 8523341871) (lf 8523341871)) (lf 136905372803301) (lf 141303419248833))) (node (node (node (lf 1155211) (lf 3522875) (lf 1155211) (lf 1155211)) (node (lf 59927477723179) (lf 8855301933377975222302) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893165199) (lf 81373390077966) (lf 13893165199) (lf 13893165199)) (lf 1657395039200723052)) (node (node (lf 10671546503) (lf 3473785) (lf 10671546503) (lf 10671546503)) (node (lf 1466515) (lf 8855392013067104190508) (lf 1466515) (lf 1466515)) (node (lf 8255168603) (lf 11006197796) (lf 8255168603) (lf 8255168603)) (lf 9445854497302812360888)) (node (node (lf 52228882915343) (lf 1008913530458210348) (lf 52228882915343) (lf 52228882915343)) (node (lf 94905178124557991190806554) (lf 78074452795406) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1153045214564941984) (lf 129757271130206) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 140204578824415)) (node (node (lf 125905424130211) (lf 1008923977362178134) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738221944865) (lf 14898937907) (lf 35738221944865) (lf 35738221944865)) (lf 7449960491) (lf 3244301)))) (node (node (node (node (lf 1204357) (lf 3326235) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 1135032463510175844) (lf 6912548903) (lf 6912548903)) (node (lf 1153027620231151776) (lf 10738532384) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 139104396091621)) (node (node (lf 10805698701) (lf 3293515) (lf 10805698701) (lf 10805698701)) (node (lf 1062952877763625100) (lf 8264979106917989695528) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134705007206549) (lf 90169885884436) (lf 134705007206549) (lf 134705007206549)) (lf 2056439)) (node (node (lf 1269787) (lf 954870333587488792) (lf 1269787) (lf 1269787)) (node (lf 417831) (lf 9150666020136072118318) (lf 417831) (lf 417831)) (node (lf 139103322218709) (lf 140750776959018) (lf 139103322218709) (lf 139103322218709)) (lf 2072701)) (node (node (lf 8191210140077751713934) (lf 837768496066019380) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11658900736126696767532) (lf 127552878698510) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 130307497681061) (lf 70926889590881))) (node (node (node (lf 106501) (lf 3522857) (lf 106501) (lf 106501)) (node (lf 1333096279248805926) (lf 1144052856904466556) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 876623) (lf 78074720927756) (lf 876623) (lf 876623)) (lf 69826572574823)) (node (node (lf 14161207443) (lf 3359079) (lf 14161207443) (lf 14161207443)) (node (lf 131404458745999) (lf 9150593959243499175976) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076798001593970114710) (lf 10335109146) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 7852564533)) (node (node (lf 14832378011) (lf 1116999920575774750) (lf 14832378011) (lf 14832378011)) (node (lf 2023575) (lf 9150539929242110165056) (lf 2023575) (lf 2023575)) (node (lf 123710025162911) (lf 17180917808) (lf 123710025162911) (lf 123710025162911)) (lf 139105067180221)) (node (node (lf 12953329817) (lf 1026927929907249210) (lf 12953329817) (lf 12953329817)) (node (lf 16980091061) (lf 11006271524) (lf 16980091061) (lf 16980091061)) (lf 128108608413863) (lf 141304358904033))) (node (node (node (lf 10134610055) (lf 3473717) (lf 10134610055) (lf 10134610055)) (node (lf 90068884532267570048622602) (lf 7822284261949826400280) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1794187) (lf 103363488743436) (lf 1794187) (lf 1794187)) (lf 140203773485287)) (node (node (lf 14295441557) (lf 3482023) (lf 14295441557) (lf 14295441557)) (node (lf 11215908654132681343016) (lf 9297969755648862617644) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120868889) (lf 1071944679626719264) (lf 8120868889) (lf 8120868889)) (lf 974935)) (node (node (lf 846764701211852940) (lf 1135014319756378152) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16711622837) (lf 9150621006130030886998) (lf 16711622837) (lf 16711622837)) (node (lf 6510338081) (lf 17181491328) (lf 6510338081) (lf 6510338081)) (lf 9445872510601273245884)) (node (node (lf 1017911383462019235) (lf 1135014321366990912) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575583) (lf 12617932860) (lf 12953575583) (lf 12953575583)) (lf 1117024664621465828) (lf 9482770506746634698944))) (node (node (node (lf 147335430619140) (lf 3309885) (lf 147335430619140) (lf 147335430619140)) (node (lf 59926672416805) (lf 7084324435803647606824) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770998018190) (lf 90169483231246) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 141303419363565)) (node (node (lf 1253401) (lf 3375485) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337380) (lf 9150593961442522431532) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846135515) (lf 13288898596) (lf 16846135515) (lf 16846135515)) (lf 2056315)) (node (node (lf 122606352326811) (lf 1116999921515298860) (lf 122606352326811) (lf 122606352326811)) (node (lf 1126004373065261234) (lf 1466504) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7181475939) (lf 15973810286) (lf 7181475939) (lf 7181475939)) (lf 9445881521099734106302)) (node (node (lf 99517413531813) (lf 1135024766928781398) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862534689) (lf 1900723) (lf 70922862534689) (lf 70922862534689)) (lf 16040943843) (lf 3162383)))) (node (node (node (node (lf 1204359) (lf 3244321) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 1135033563021803622) (lf 15503532199) (lf 15503532199)) (node (lf 1728707) (lf 140746616209450) (lf 1728707) (lf 1728707)) (lf 139104396091565)) (node (node (lf 10738581644) (lf 3178845) (lf 10738581644) (lf 10738581644)) (node (lf 26941189349391) (lf 8265006128515753967656) (lf 26941189349391) (lf 26941189349391)) (node (lf 134154714497172) (lf 103364025614356) (lf 134154714497172) (lf 134154714497172)) (lf 2056403)) (node (node (lf 10404369013426299748362) (lf 1026927927625547800) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1515699) (lf 9297996781644673400884) (lf 1515699) (lf 1515699)) (node (lf 16980353237) (lf 15838576682) (lf 16980353237) (lf 16980353237)) (lf 70926889361469)) (node (node (lf 53330676293657) (lf 1008905281906409524) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953559227) (lf 9933086740) (lf 12953559227) (lf 12953559227)) (lf 134706081079461) (lf 70926889394241))) (node (node (node (lf 9463472261) (lf 3260715) (lf 9463472261) (lf 9463472261)) (node (lf 101716168319113) (lf 7084306412609045069848) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695949) (lf 87970325725196) (lf 1695949) (lf 1695949)) (lf 69826438291503)) (node (node (lf 46732801155093) (lf 3178861) (lf 46732801155093) (lf 46732801155093)) (node (lf 130854635823246) (lf 6641611587432091074604) (lf 130854635823246) (lf 130854635823246)) (node (lf 5839167513) (lf 13288816666) (lf 5839167513) (lf 5839167513)) (lf 16712114389)) (node (node (lf 12684845197) (lf 783718703467708456) (lf 12684845197) (lf 12684845197)) (node (lf 3825639465) (lf 9371954901322555981888) (lf 3825639465) (lf 3825639465)) (node (lf 140202699579551) (lf 1062958376327938108) (lf 140202699579551) (lf 140202699579551)) (lf 141304224653533)) (node (node (lf 15101075617) (lf 1135014320964337722) (lf 15101075617) (lf 15101075617)) (node (lf 4362592315) (lf 103366105989162) (lf 4362592315) (lf 4362592315)) (lf 9076870068535266394278) (lf 141304224751841))) (node (node (node (lf 13356032135) (lf 3408183) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 9150539907251877609496) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738445) (lf 1062958373106712588) (lf 14832738445) (lf 14832738445)) (lf 8855513644349823500462)) (node (node (lf 2080579607) (lf 3424627) (lf 2080579607) (lf 2080579607)) (node (lf 11216124835161333661736) (lf 9150422824656682041388) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 991257) (lf 127556637687840) (lf 991257) (lf 991257)) (lf 2023639)) (node (node (lf 990895282450497676) (lf 878300894926897196) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12416524441) (lf 9372026976508780085344) (lf 12416524441) (lf 12416524441)) (node (lf 70925010313249) (lf 1071986466974711916) (lf 70925010313249) (lf 70925010313249)) (lf 115457138711704186634616894)) (node (node (lf 29140078370853) (lf 1008922874092453972) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 1622195) (lf 17114325179) (lf 17114325179)) (lf 1117024664621465768) (lf 3195139))) (node (node (node (lf 1155205) (lf 3440961) (lf 1155205) (lf 1155205)) (node (lf 33538124849165) (lf 9371720700947792756776) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916691) (lf 103363622961166) (lf 14295916691) (lf 14295916691)) (lf 140753663541484)) (node (node (lf 88520954929301) (lf 3473789) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 9372062976718496792620) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967070875) (lf 15570599972) (lf 14967070875) (lf 14967070875)) (lf 8389615675)) (node (node (lf 122606352326799) (lf 878300895061114926) (lf 122606352326799) (lf 122606352326799)) (node (lf 1548349) (lf 135799081615372) (lf 1548349) (lf 1548349)) (node (lf 15504007331) (lf 140753461313646) (lf 15504007331) (lf 15504007331)) (lf 2105473)) (node (node (lf 125905424130181) (lf 1080987065200279648) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241696) (lf 16577822828) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 68726792478821) (lf 3326223))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 286725) (lf 286725)) (node (lf 8412526040113757855906) (lf 1135030264486920288) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171361) (lf 17180917811) (lf 106115557171361) (lf 106115557171361)) (lf 13429734148749317144620)) (node (node (lf 9961593097067773902854) (lf 3227973) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130304812884133) (lf 9371729708147047514152) (lf 130304812884133) (lf 130304812884133)) (node (lf 1744981) (lf 122055320911886) (lf 1744981) (lf 1744981)) (lf 1007667)) (node (node (lf 101715094446217) (lf 3441023) (lf 101715094446217) (lf 101715094446217)) (node (lf 6936804533563976614036) (lf 8265006131814288850990) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 68725987057755) (lf 13287948330) (lf 68725987057755) (lf 68725987057755)) (lf 16980598971)) (node (node (lf 122606218043535) (lf 1008913530592428078) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860085) (lf 16577036300) (lf 68723570860085) (lf 68723570860085)) (lf 6778806309) (lf 70927023808625))) (node (node (node (lf 1597579) (lf 3227941) (lf 1597579) (lf 1597579)) (node (lf 15503515783) (lf 1135039060579942512) (lf 15503515783) (lf 15503515783)) (node (lf 127008023044231) (lf 14765064284) (lf 127008023044231) (lf 127008023044231)) (lf 9298240007368016167116)) (node (node (lf 1812111379) (lf 3342685) (lf 1812111379) (lf 1812111379)) (node (lf 61026049810471) (lf 8265096200508301541416) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609976631447) (lf 15570468884) (lf 122609976631447) (lf 122609976631447)) (lf 2007157)) (node (node (lf 14698111123) (lf 878294296917508126) (lf 14698111123) (lf 14698111123)) (node (lf 1466535) (lf 9298167918430513791028) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 1622064) (lf 53332690001951) (lf 53332690001951)) (lf 114852675792889672658288700)) (node (node (lf 1319071) (lf 1116999922052169780) (lf 1319071) (lf 1319071)) (node (lf 106115557138605) (lf 12013748250) (lf 106115557138605) (lf 106115557138605)) (lf 1099008067021611172) (lf 141304359002361))) (node (node (node (lf 1105927) (lf 3178801) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468516) (lf 7822194189957278826520) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695939) (lf 1062926485121482764) (lf 1695939) (lf 1695939)) (lf 110621361574202983892762670)) (node (node (lf 10182981059645083369476) (lf 3162479) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737416622121) (lf 8412499018511429255212) (lf 35737416622121) (lf 35737416622121)) (node (lf 712729) (lf 129752707727386) (lf 712729) (lf 712729)) (lf 16443547861)) (node (node (lf 12684894349) (lf 954870334661230632) (lf 12684894349) (lf 12684894349)) (node (lf 8120705081) (lf 9372062987713613070400) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918370892693662) (lf 130854501072956) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 139104664395965)) (node (node (lf 1335331) (lf 1026927930309902400) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 129754385449002) (lf 4228341791) (lf 4228341791)) (lf 136905372803303) (lf 141303956250849))) (node (node (node (lf 122891) (lf 3391803) (lf 122891) (lf 122891)) (node (lf 24741897609229) (lf 9297915704756752678942) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731087) (lf 129751768203276) (lf 7449731087) (lf 7449731087)) (lf 62129856946225)) (node (node (lf 14429659287) (lf 3408249) (lf 14429659287) (lf 14429659287)) (node (lf 1482931) (lf 9298023798844391161900) (lf 1482931) (lf 1482931)) (node (lf 8255152219) (lf 130852622024736) (lf 8255152219) (lf 8255152219)) (lf 136905641238713)) (node (node (lf 18144022421519) (lf 954870334929666092) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064422427) (lf 9372063014101892137072) (lf 33539064422427) (lf 33539064422427)) (node (lf 141302345474209) (lf 130856648556636) (lf 141302345474209) (lf 141302345474209)) (lf 141304358887647)) (node (node (lf 88255274414894044026257412) (lf 1117009268907638868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1581121) (lf 14765416540) (lf 1581121) (lf 1581121)) (lf 7315742763) (lf 3383707)))) (node (node (node (node (lf 9518673074317735018500) (lf 3195163) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 8412526040113757855876) (lf 1035953271707844708) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 869299194305118368) (lf 9530572814) (lf 869299194305118368) (lf 869299194305118368)) (lf 139104396091627)) (node (node (lf 11745353871) (lf 3162443) (lf 11745353871) (lf 11745353871)) (node (lf 129754989961380) (lf 9150395800859894513704) (lf 129754989961380) (lf 129754989961380)) (node (lf 696341) (lf 140747018862606) (lf 696341) (lf 696341)) (lf 2007267)) (node (node (lf 828750302635278484) (lf 878297595049787416) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9002857884217955877012) (lf 9150539919346505515054) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1567320846287716436) (lf 12616957994) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 16846250171)) (node (node (lf 8191210140627843104918) (lf 1116999921649516590) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311917) (lf 9529876494) (lf 68723839311917) (lf 68723839311917)) (lf 13134604257418382426148) (lf 70927023743041))) (node (node (node (lf 7158066364012550996100) (lf 3408169) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061861) (lf 1144050654123114616) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035945575395639430) (lf 15973023854) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9298226494919463764140)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 91277957943850287122169894) (lf 8265105207707556298792) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108007568553951382) (lf 8707854076080038838292) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8389566565)) (node (node (lf 10805797013) (lf 963877533244899358) (lf 10805797013) (lf 10805797013)) (node (lf 2023615) (lf 8265096210403906191418) (lf 2023615) (lf 2023615)) (node (lf 105784551419033653416149022) (lf 1900592) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224768221)) (node (node (lf 123705863954585) (lf 878307492936286266) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472877) (lf 12013797408) (lf 139101174472877) (lf 139101174472877)) (lf 128108608643271) (lf 141304358969585))) (node (node (node (lf 10134560903) (lf 3375413) (lf 10134560903) (lf 10134560903)) (node (lf 32438747504683) (lf 7822203197156533583896) (lf 32438747504683) (lf 32438747504683)) (node (lf 1794243) (lf 127552744456204) (lf 1794243) (lf 1794243)) (lf 132507192058031)) (node (node (lf 12147925139) (lf 3342703) (lf 12147925139) (lf 12147925139)) (node (lf 62125695672361) (lf 6862999537914772619308) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510256153) (lf 90170691190816) (lf 6510256153) (lf 6510256153)) (lf 991351)) (node (node (lf 14832279693) (lf 1026927928699289640) (lf 14832279693) (lf 14832279693)) (node (lf 12953526453) (lf 8855446078252865290324) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 1900742) (lf 70925010329693) (lf 70925010329693)) (lf 9445872513900345000124)) (node (node (lf 11208532131) (lf 1116998270033264704) (lf 11208532131) (lf 11208532131)) (node (lf 8523341855) (lf 974896) (lf 8523341855) (lf 8523341855)) (lf 132506789388457) (lf 9482770506747171700960))) (node (node (node (lf 1171595) (lf 3178813) (lf 1171595) (lf 1171595)) (node (lf 59926403964941) (lf 6420241649148895789096) (lf 59926403964941) (lf 59926403964941)) (node (lf 16040845519) (lf 84671925010446) (lf 16040845519) (lf 16040845519)) (lf 13577380161132323242032)) (node (node (lf 14429708439) (lf 3539321) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 9150539918246993887276) (lf 1482805) (lf 1482805)) (node (lf 6376087579) (lf 1062939679261016100) (lf 6376087579) (lf 6376087579)) (lf 1153058410315284664)) (node (node (lf 52228882882575) (lf 1026927928967725100) (lf 52228882882575) (lf 52228882882575)) (node (lf 138001528627387) (lf 13289021576) (lf 138001528627387) (lf 138001528627387)) (node (lf 140752589668512) (lf 130856782774366) (lf 140752589668512) (lf 140752589668512)) (lf 140204578824383)) (node (node (lf 99517413499043) (lf 1026938375871692886) (lf 99517413499043) (lf 99517413499043)) (node (lf 70922862567473) (lf 14899634270) (lf 70922862567473) (lf 70922862567473)) (lf 16040960235) (lf 3260685)))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 1144039662764933220) (lf 6912598055) (lf 6912598055)) (node (lf 1153027620231119008) (lf 108862658117668) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 132507057823949)) (node (node (lf 10805698697) (lf 3342667) (lf 10805698697) (lf 10805698697)) (node (lf 1062952877763625100) (lf 9150422822457658785832) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134155184283858) (lf 9932455956) (lf 134155184283858) (lf 134155184283858)) (lf 2023635)) (node (node (lf 10404224882845061103626) (lf 963877532842246168) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 516135) (lf 9372026949020989390894) (lf 516135) (lf 516135)) (node (lf 15101305045) (lf 14764703786) (lf 15101305045) (lf 15101305045)) (lf 68727732019293)) (node (node (lf 1318945) (lf 878304193998700596) (lf 1318945) (lf 1318945)) (node (lf 11658900734477227950124) (lf 81367283400724) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 134706081112293) (lf 70926889590849))) (node (node (node (lf 2483200005) (lf 3162411) (lf 2483200005) (lf 2483200005)) (node (lf 92919941079177) (lf 6198817661073102192664) (lf 92919941079177) (lf 92919941079177)) (node (lf 647179) (lf 81373255860236) (lf 647179) (lf 647179)) (lf 62129856897071)) (node (node (lf 14161240211) (lf 3424615) (lf 14161240211) (lf 14161240211)) (node (lf 104465350049934) (lf 9298167911833444024360) (lf 104465350049934) (lf 104465350049934)) (node (lf 6510272597) (lf 1071941381091835930) (lf 6510272597) (lf 6510272597)) (lf 7852433461)) (node (node (lf 10403094669) (lf 1135014319085289502) (lf 10403094669) (lf 10403094669)) (node (lf 9076653869361316282518) (lf 8855446067257749012544) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862815) (lf 130857453862960) (lf 140202833862815) (lf 140202833862815)) (lf 139105067049149)) (node (node (lf 15100813465) (lf 1080971125435793466) (lf 15100813465) (lf 15100813465)) (node (lf 16980091053) (lf 12013830180) (lf 16980091053) (lf 16980091053)) (lf 131407143526599) (lf 141304358904001))) (node (node (node (lf 11208351879) (lf 3506485) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 7896161310237346398232) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1925259) (lf 13288701964) (lf 1925259) (lf 1925259)) (lf 131407411994799)) (node (node (lf 117110136316053) (lf 3539313) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494649641645491191848) (lf 7084387488397454164012) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 991329) (lf 10737811488) (lf 991329) (lf 991329)) (lf 2040055)) (node (node (lf 990879889287708812) (lf 1144021519011135528) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12953526441) (lf 9150612004428334268512) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329633) (lf 999920076843630684) (lf 70925010329633) (lf 70925010329633)) (lf 2089087)) (node (node (lf 1351717) (lf 1144019867797536832) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 12617441340) (lf 17114341567) (lf 17114341567)) (lf 9150666052579048063144) (lf 9482770504547611443392))) (node (node (node (lf 1206988890263601156) (lf 3350935) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 33538393350157) (lf 8264916056523206393896) (lf 33538393350157) (lf 33538393350157)) (node (lf 12470404365078758055954) (lf 9529802766) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 141303419363561)) (node (node (lf 1677910037) (lf 3391869) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337364) (lf 9298167914032467279916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832853147) (lf 1071965573972082724) (lf 14832853147) (lf 14832853147)) (lf 8523849851)) (node (node (lf 88521357582479) (lf 1135001673426501676) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029082) (lf 1114231) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181492323) (lf 17181769856) (lf 7181492323) (lf 7181492323)) (lf 9445881521099733975230)) (node (node (lf 95119098552453) (lf 1144031966183538774) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862469153) (lf 1900663) (lf 70922862469153) (lf 70922862469153)) (lf 16846282987) (lf 3211535)))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 1144040762276560998) (lf 11745419427) (lf 11745419427)) (node (lf 1859779) (lf 1114160) (lf 1859779) (lf 1859779)) (lf 132507057627309)) (node (node (lf 10738581640) (lf 3195229) (lf 10738581640) (lf 10738581640)) (node (lf 61026184060971) (lf 9150449844055423057960) (lf 61026184060971) (lf 61026184060971)) (node (lf 1098999269653364884) (lf 13288767508) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2056371)) (node (node (lf 85232590957989897410068490) (lf 1080971123154092056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564857) (lf 8265006135112823734324) (lf 1564857) (lf 1564857)) (node (lf 9298167940976811344076) (lf 15972810794) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 68727329366109)) (node (node (lf 1297071879269629976) (lf 1008913530995081268) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12685107381) (lf 16577101844) (lf 12685107381) (lf 12685107381)) (lf 1099008067021611234) (lf 70926621089889))) (node (node (node (lf 10000343173) (lf 3309867) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160357) (lf 7822176175558769311768) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679555) (lf 90169349013516) (lf 1679555) (lf 1679555)) (lf 110621361578709332567834670)) (node (node (lf 10182836929063844724740) (lf 3195245) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1071961176664227982) (lf 6862972516317008347180) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 794711) (lf 990900780008177690) (lf 794711) (lf 794711)) (lf 16712114357)) (node (node (lf 14832328845) (lf 878297596123529256) (lf 14832328845) (lf 14832328845)) (node (lf 3825639449) (lf 9150666030031676768320) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161194702) (lf 120958896275516) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224653501)) (node (node (lf 12953329817) (lf 954870336271843392) (lf 12953329817) (lf 12953329817)) (node (lf 4362592303) (lf 417834) (lf 4362592303) (lf 4362592303)) (lf 9076843046387410583718) (lf 141304224751809))) (node (node (node (lf 10268778631) (lf 3424567) (lf 10268778631) (lf 10268778631)) (node (lf 33538393350187) (lf 8265105198911463276568) (lf 33538393350187) (lf 33538393350187)) (node (lf 15906480269) (lf 1153030365654286348) (lf 15906480269) (lf 15906480269)) (lf 9372026984762365821102)) (node (node (lf 5838675991) (lf 3473779) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 9297996777246626889772) (lf 434227) (lf 434227)) (node (lf 12691900407449786155032) (lf 120957017227296) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 2039929)) (node (node (lf 990895282853150860) (lf 837764098019508268) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 16711622825) (lf 9298276029010826690656) (lf 16711622825) (lf 16711622825)) (node (lf 8657838113) (lf 1153052359779156078) (lf 8657838113) (lf 8657838113)) (lf 115457101795695841518534718)) (node (node (lf 55528357437477) (lf 1008922877850550356) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 1622135) (lf 12819226783) (lf 12819226783)) (lf 1117024664621449384) (lf 3227907))) (node (node (node (lf 1417357) (lf 3522881) (lf 1417357) (lf 1417357)) (node (lf 59927477723173) (lf 7084333443002902364200) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698602707) (lf 13288718350) (lf 14698602707) (lf 14698602707)) (lf 140753663541480)) (node (node (lf 84122774184073) (lf 3539325) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702591025317) (lf 9372080991117006307372) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569883) (lf 129753378816036) (lf 14698569883) (lf 14698569883)) (lf 8523833403)) (node (node (lf 122608365609119) (lf 878304193596047406) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738222026805) (lf 846775145632071692) (lf 35738222026805) (lf 35738222026805)) (lf 8634112179769926238370) (lf 70927023841401)) (node (node (lf 99517413499013) (lf 1080987068958376032) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268019740704) (lf 15972810803) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 68727060930661) (lf 3178773))))) (node (node (node (node (node (lf 155655) (lf 3326229) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 1144037459110920203) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197728441) (lf 17181335680) (lf 141300197728441) (lf 141300197728441)) (lf 13429788193594314407980)) (node (node (lf 9961593105863866925062) (lf 3260741) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130303739076749) (lf 6862999535715749363752) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 15570419726) (lf 696403) (lf 696403)) (lf 111830139851395718072385586)) (node (node (lf 101715631349897) (lf 3539327) (lf 101715631349897) (lf 101715631349897)) (node (lf 9002857885867424759972) (lf 8855301942174068244526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 68725987057749) (lf 393258) (lf 68725987057749) (lf 68725987057749)) (lf 17114816747)) (node (node (lf 122608365592719) (lf 1026927929101942830) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860077) (lf 1062947927746248716) (lf 68723570860077) (lf 68723570860077)) (lf 7852630117) (lf 70927023808609))) (node (node (node (lf 1335443) (lf 3309861) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 1144046259834699888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575865442498) (lf 14899282014) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 9298240007368016167084)) (node (node (lf 5570207763) (lf 3162463) (lf 5570207763) (lf 5570207763)) (node (lf 61027123585067) (lf 8486457129393218813992) (lf 61027123585067) (lf 61027123585067)) (node (lf 118211661586583) (lf 129752305074196) (lf 118211661586583) (lf 118211661586583)) (lf 8389599349)) (node (node (lf 14698373275) (lf 783713205909569566) (lf 14698373275) (lf 14698373275)) (node (lf 1466519) (lf 8265006138411358617658) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 130855172161584) (lf 69825498701855) (lf 69825498701855)) (lf 114852675792889672121417788)) (node (node (lf 12953329823) (lf 1135014320561684532) (lf 12953329823) (lf 12953329823)) (node (lf 12953559221) (lf 10335739930) (lf 12953559221) (lf 12953559221)) (lf 1892455) (lf 141304359002353))) (node (node (node (lf 1543626759) (lf 3211569) (lf 1543626759) (lf 1543626759)) (node (lf 1044928033423917192) (lf 8264916047727113371672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1794255) (lf 1152998479011069964) (lf 1794255) (lf 1794255)) (lf 132507192090855)) (node (node (lf 10182981059645284720644) (lf 3211631) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 62125695688745) (lf 8855220876281263800364) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120885273) (lf 130852219371546) (lf 8120885273) (lf 8120885273)) (lf 16443547829)) (node (node (lf 14832377997) (lf 963877533915988008) (lf 14832377997) (lf 14832377997)) (node (lf 3825541145) (lf 9372081002112122585152) (lf 3825541145) (lf 3825541145)) (node (lf 9371950412022486253726) (lf 140750105870396) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 139104127525053)) (node (node (lf 2885984291) (lf 1035935129564659776) (lf 2885984291) (lf 2885984291)) (node (lf 8523341883) (lf 103358119960624) (lf 8523341883) (lf 8523341883)) (lf 132506789404841) (lf 141303956250817))) (node (node (node (lf 221195) (lf 3440955) (lf 221195) (lf 221195)) (node (lf 59926403964965) (lf 6420241643651337650206) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972615) (lf 130851279847436) (lf 14966972615) (lf 14966972615)) (lf 70926084202545)) (node (node (lf 10671546515) (lf 3424633) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 9371810775139363586092) (lf 1532083) (lf 1532083)) (node (lf 6241869851) (lf 140748226822176) (lf 6241869851) (lf 6241869851)) (lf 141303956185273)) (node (node (lf 34636831121423) (lf 963877534184423468) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665770) (lf 9372081028500401651824) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 140752589668572) (lf 140752253354076) (lf 140752589668572) (lf 140752589668572)) (lf 141304358887615)) (node (node (lf 95119098552483) (lf 1135023667417153620) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862583857) (lf 14764925020) (lf 70922862583857) (lf 70922862583857)) (lf 7449960547) (lf 3178765)))) (node (node (node (node (lf 1106053) (lf 3277083) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1080989267981631588) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151800) (lf 9933226004) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 132507057873069)) (node (node (lf 7600842271574514024582) (lf 3195211) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 129753983254668) (lf 9297969753449839362088) (lf 129753983254668) (lf 129753983254668)) (node (lf 6241820693) (lf 84672327663636) (lf 6241820693) (lf 6241820693)) (lf 2007251)) (node (node (lf 828750302635278472) (lf 878300893584719896) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516153) (lf 8855446057362144362542) (lf 516153) (lf 516153)) (node (lf 1567320846489067604) (lf 1622058) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 16846119099)) (node (node (lf 8191210140627843104910) (lf 1135014320159031342) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570810925) (lf 12013649934) (lf 68723570810925) (lf 68723570810925)) (lf 130307766132963) (lf 70927023611969))) (node (node (node (lf 1409392645) (lf 3424553) (lf 1409392645) (lf 1409392645)) (node (lf 10920724719606218145828) (lf 1144050657881211000) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8486466157489704943750) (lf 17180983424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9298240007367613317292)) (node (node (lf 14161191059) (lf 3391845) (lf 14161191059) (lf 14161191059)) (node (lf 91277957943850287122137102) (lf 9150548923247225389096) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1108003719927611542) (lf 87971265249306) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389566549)) (node (node (lf 10805797005) (lf 1008913529518686238) (lf 10805797005) (lf 10805797005)) (node (lf 1368215) (lf 9298167921729048674362) (lf 1368215) (lf 1368215)) (node (lf 105785658228184424664121374) (lf 15838576688) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304224768189)) (node (node (lf 12953329823) (lf 954870335869190202) (lf 12953329823) (lf 12953329823)) (node (lf 16980123837) (lf 10738393120) (lf 16980123837) (lf 16980123837)) (lf 131407277777095) (lf 141304358969569))) (node (node (node (lf 11208302727) (lf 3391797) (lf 11208302727) (lf 11208302727)) (node (lf 90067113590792198824411146) (lf 8855220865286147522584) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1925315) (lf 1062926485121531916) (lf 1925315) (lf 1925315)) (lf 140203907735759)) (node (node (lf 10268876933) (lf 3441009) (lf 10268876933) (lf 10268876933)) (node (lf 62126769446957) (lf 7084360466799689891884) (lf 62126769446957) (lf 62126769446957)) (node (lf 991317) (lf 10737762336) (lf 991317) (lf 991317)) (lf 1040503)) (node (node (lf 14832607381) (lf 1080971124227833896) (lf 14832607381) (lf 14832607381)) (node (lf 12416622761) (lf 9150593983432754987092) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051105) (lf 15839314028) (lf 53332690051105) (lf 53332690051105)) (lf 9445872513899808129212)) (node (node (lf 15235063971) (lf 1116999922857476160) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 2023472) (lf 12953575611) (lf 12953575611)) (lf 136904835899561) (lf 9482770506747171700928))) (node (node (node (lf 1269899) (lf 3244349) (lf 1269899) (lf 1269899)) (node (lf 33538393350181) (lf 6641602578033813061672) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966972559) (lf 891800696679301134) (lf 14966972559) (lf 14966972559)) (lf 1657395039200722992)) (node (node (lf 14429642887) (lf 3187075) (lf 14429642887) (lf 14429642887)) (node (lf 33538661720085) (lf 8855401020266358947884) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967087323) (lf 11006246948) (lf 14967087323) (lf 14967087323)) (lf 1121531563521933496)) (node (node (lf 86441664369572614550765582) (lf 1035935128222482476) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 138001528610971) (lf 16577511560) (lf 138001528610971) (lf 138001528610971)) (node (lf 140752589652128) (lf 140752387571806) (lf 140752589652128) (lf 140752589652128)) (lf 140203773386943)) (node (node (lf 125905692565667) (lf 1080981571400237142) (lf 125905692565667) (lf 125905692565667)) (node (lf 70922862567457) (lf 14899142750) (lf 70922862567457) (lf 70922862567457)) (lf 15906726115) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3178785) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 1080990367493259366) (lf 11342766243) (lf 11342766243)) (node (lf 1153027620096901280) (lf 11006967844) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 132507057823917)) (node (node (lf 10805682313) (lf 3277139) (lf 10805682313) (lf 10805682313)) (node (lf 1433647) (lf 9297996775047603634216) (lf 1433647) (lf 1433647)) (node (lf 120960574963860) (lf 9932505108) (lf 120960574963860) (lf 120960574963860)) (lf 2023603)) (node (node (lf 10404368998033136959498) (lf 1008889888743620632) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 319511) (lf 7084387492795500675124) (lf 319511) (lf 319511)) (node (lf 16980386013) (lf 14898937898) (lf 16980386013) (lf 16980386013)) (lf 70926889492573)) (node (node (lf 35736342749209) (lf 878307492533633076) (lf 35736342749209) (lf 35736342749209)) (node (lf 11658900736126696718380) (lf 9932529684) (lf 11658900736126696718380) (lf 11658900736126696718380)) (lf 130307766132901) (lf 70926889525345))) (node (node (node (lf 172037) (lf 3195179) (lf 172037) (lf 172037)) (node (lf 128104447402149) (lf 6641584554839210524696) (lf 128104447402149) (lf 128104447402149)) (node (lf 876635) (lf 891797398010150924) (lf 876635) (lf 876635)) (lf 69826572574767)) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130854635823270) (lf 9298275998224501112872) (lf 130854635823270) (lf 130854635823270)) (node (lf 712789) (lf 10335158298) (lf 712789) (lf 712789)) (lf 16980582645)) (node (node (lf 12684845205) (lf 1144021518340046878) (lf 12684845205) (lf 12684845205)) (node (lf 1515577) (lf 9150593972437638709312) (lf 1515577) (lf 1515577)) (node (lf 140202699612375) (lf 1071986461069115440) (lf 140202699612375) (lf 140202699612375)) (lf 141304224719085)) (node (node (lf 1581217) (lf 1116999922454822970) (lf 1581217) (lf 1581217)) (node (lf 9298023808194401697964) (lf 11006828580) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 131407143297191) (lf 141304358772929))) (node (node (node (lf 13355835527) (lf 3522869) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532267569981440010) (lf 8265096191712208519192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634058124478226382986) (lf 990900779068653580) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 140203773452463)) (node (node (lf 14295670933) (lf 3359091) (lf 14295670933) (lf 14295670933)) (node (lf 11216124826914795126824) (lf 8264979109117012951084) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 794649) (lf 103364830920736) (lf 794649) (lf 794649)) (lf 2089207)) (node (node (lf 990895282853200020) (lf 783720902490964012) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953526425) (lf 9150666047623862812768) (lf 12953526425) (lf 12953526425)) (node (lf 8657838173) (lf 129757942956140) (lf 8657838173) (lf 8657838173)) (lf 70927023726687)) (node (node (lf 55528088969251) (lf 1144021520621748288) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325103) (lf 16577429564) (lf 12819325103) (lf 12819325103)) (lf 1080992019110461608) (lf 9482761497348356702400))) (node (node (node (lf 147337511018506) (lf 3375425) (lf 147337511018506) (lf 147337511018506)) (node (lf 59927477755949) (lf 9150359772062875484200) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430150867) (lf 108861181001742) (lf 14430150867) (lf 14430150867)) (lf 141303419347177)) (node (node (lf 2214797333) (lf 3416479) (lf 2214797333) (lf 2214797333)) (node (lf 93091568007182266614972436) (lf 9372026947921477763116) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967070931) (lf 120957285662756) (lf 14967070931) (lf 14967070931)) (lf 8389615723)) (node (node (lf 122606352326807) (lf 1135014320024813612) (lf 122606352326807) (lf 122606352326807)) (node (lf 1126003273486450842) (lf 2023560) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15504023779) (lf 130857722298476) (lf 15504023779) (lf 15504023779)) (lf 9445881518900173848766)) (node (node (lf 125905692598437) (lf 1026943873429831776) (lf 125905692598437) (lf 125905692598437)) (node (lf 96716463925156082222497824) (lf 2023656) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1126030764565946594) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3293473) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 1117024658312331376) (lf 15503515811) (lf 15503515811)) (node (lf 827477) (lf 12617580604) (lf 827477) (lf 827477)) (lf 139104127590605)) (node (node (lf 10738565256) (lf 3244381) (lf 10738565256) (lf 10738565256)) (node (lf 26941189316623) (lf 9298023796645367906344) (lf 26941189316623) (lf 26941189316623)) (node (lf 134155184283796) (lf 990900779605524500) (lf 134155184283796) (lf 134155184283796)) (lf 1859763)) (node (node (lf 12550660251) (lf 1116999920173121560) (lf 12550660251) (lf 12550660251)) (node (lf 1515687) (lf 8855301945472603127860) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 17180917802) (lf 1826911) (lf 1826911)) (lf 68726792364093)) (node (node (lf 1297089471455674392) (lf 1026927929504596020) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 12685107373) (lf 990890334245060628) (lf 12685107373) (lf 12685107373)) (lf 1062977070778040484) (lf 70926621089857))) (node (node (node (lf 11074084997) (lf 3326251) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 6420241640352802766872) (lf 128104447385737) (lf 128104447385737)) (node (lf 1794253) (lf 846753699786473484) (lf 1794253) (lf 1794253)) (lf 110620845065368920025317422)) (node (node (lf 10182981044251920580612) (lf 3244397) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 26941189365801) (lf 7084333445201925619756) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967255) (lf 120956614574106) (lf 8120967255) (lf 8120967255)) (lf 16980549861)) (node (node (lf 14832607387) (lf 878300894658461736) (lf 14832607387) (lf 14832607387)) (node (lf 8120639541) (lf 9298239982621621616704) (lf 8120639541) (lf 8120639541)) (node (lf 8265145767599913156766) (lf 122058407919676) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224522429)) (node (node (lf 15100813465) (lf 963877535526600768) (lf 15100813465) (lf 15100813465)) (node (lf 4362592287) (lf 1466410) (lf 4362592287) (lf 4362592287)) (lf 9076870067985174806694) (lf 141304224686305))) (node (node (node (lf 11342651529) (lf 3473719) (lf 11342651529) (lf 11342651529)) (node (lf 26941055131661) (lf 9150548914451132366872) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 120955675049996) (lf 1695823) (lf 1695823)) (lf 9372022478413690945710)) (node (node (lf 10268893331) (lf 3539315) (lf 10268893331) (lf 10268893331)) (node (lf 483379) (lf 8265006130714777223212) (lf 483379) (lf 483379)) (node (lf 1794139) (lf 122056528871456) (lf 1794139) (lf 1794139)) (lf 13872528070710259515448)) (node (node (lf 1302559) (lf 878304193461829676) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 9372063005305799114848) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490653) (lf 122060555403356) (lf 141302345490653) (lf 141302345490653)) (lf 141304358985967)) (node (node (lf 55528894308389) (lf 1026937276360065108) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 2023622) (lf 17114325167) (lf 17114325167)) (lf 1925227) (lf 3318163))) (node (node (node (lf 1679501) (lf 3547567) (lf 1679501) (lf 1679501)) (node (lf 59926403915789) (lf 7822203205952626606120) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 990900779202871310) (lf 14430134419) (lf 14430134419)) (lf 140753663525096)) (node (node (lf 88520954929289) (lf 3359103) (lf 88520954929289) (lf 88520954929289)) (node (lf 103915996881045) (lf 7822230230848925761582) (lf 103915996881045) (lf 103915996881045)) (node (lf 16846119067) (lf 130852890460196) (lf 16846119067) (lf 16846119067)) (lf 17114833147)) (node (node (lf 87421577519247) (lf 864786795295408174) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026797) (lf 9395658764) (lf 35738222026797) (lf 35738222026797)) (lf 1876069) (lf 70927023841393)) (node (node (lf 125906229502117) (lf 1117015862219309152) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691421857) (lf 15973376110) (lf 106115691421857) (lf 106115691421857)) (lf 62129722662957) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p29967 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19726cacd4f1b2a315273cc70506e5230620e86a2917b34444608cd9117a31f414d8d0e917b0fac21982d9108e23c445e8e789d0f23bc4058e309d0b2a5c1be8a8e9d070d5c2064e818a9a142a737c435086639ba73fc835117539f608283349c6310d42188e309cf702546104e638aa60682460cd3b118136560198e629a77024461048c1886a10cc4608d3b18a209e46ca48c198aa316c21a843300ee1fbc45688c11cf3181c6a74871919221c262dc27704ea316a3f8c8750fe139de21a8076903b232440e4e75908e0b62739c8f1113922d645a88e9120939c636d84ae9cdf0d941294e6d89de150a735c08f1cd3012c04f4e6589de1d947324e6789de39962af85429a2309dc12e8d109cc710cc6fa4e618db61b5c29e4e5f864a1a7c2dd4e5d84760182372c6e50d45396e17682089cb305e40528e2a901f23244074e578eca150a397c72f0e721a8a72ac0510855394e15a865e9beb37d403a42818e3e0a046cac6071b2a01da728c5451145102e201840b0669393e21e84431c770bac174802c9beb3654303417582ea362a6edc5af0855363e079819b00c208a416d4a31915a21222a8c5511ace152c6b745518aa2155c6af42178832363c19a842b085a085c2258467005a11fc2564a2d84820414030417980c600bc039417582ea05e419a4545915a2302087c35b021d15062a284470a8128a607484ac94471b5c1ed8df48eeb1b5c3ba4a1f85ca03441a8830893ab05240a0849893a328b450f89d10efa275250fc7890f2a28c24e6ca23139a28a43cc8a1e831f38ec0c78ddb13fd225644a84388ddb1b5437646f18daa1bc2726c2b504461962725c06b013539263fa8e4791e222f26d5c6d51b5539161af8daa99d3076c6744e438ba238e2720c3d50f6a105271fc0d302190da616f83689c7b0c8418e818891ff240447f4e3b831e273271cc6d506ba1baa71bc4ed02d6045a71ac32b082906ee0dd84129c6706dc2094e31814a045a717ce2300e938b6035806d0135220e47888829c57045c714cd9b0fcd389e0768e2588ee12ba711c7f110ea222a43ec87d10fe23f2428c8e910a102ee05d82f490c724044314e2187ba0ad270fc5c71c3b086c2de4e1b90f20fda707c3d11c1d38662c786a29c2f380c17a4df38daa0d746f94e158daa173c3754e0f84320ad2704c69b0e9937b61ef865a939337b44fd8a1f0f4227226f6cded1c121e744e04e098f3e1e844fd485787aa103a324c6491c12383a3f1c7e310ad0bd616e82f49c271b5c37f87709447288c3ca87911391288e511879f13a123ae47582329063234c4184e118c361d3a707c9d50f422822706c87b11cf23a44734e0b8d7e1d32186c2e5061938263c387891381381e32882b891d720c446988ea9c0b0b941a683089c07213c472418f831e280c3ca89c0831f1e4c3d089d08317062c195818e9c03067c6ffc7e91bfb23c440c4dfb8d861d326fcc7e310f922de46988b69bef1b5435c8df7063e1baa46bc6d50d7a0d4c37547e58fca235c3434df78aee16f2427c8f7109d37d6385877490b31f9442c8318905f23a441748b3920222ca6f9c6b70dd5234646988d09be31a7419a4def90ee0fda6f6c9cd0f4627fa6f5c2030b45202607883348fc31f844044de985ce1b5c38586a29bcf1b442b885a8860f0b94183430b85ca0c2a6f2c2ff0411378e1328267189d28b65148a2d0f0627326f0c2811a05377e1e1824d1bbb1bec1b3c2df06cd376e3cd8a289bb309b42f2860685771bfc3b942b985720ca415d4a4b9496132c5224227839a089a401c8c910051d4e23b849a860b0b94182474f8ea61a2c3a74dd785ce1c141bb4aad8db6039423b84ac86e30b9c1b845a58daa375a2cfc6d51559105e36c821f0af616ea088c59f0d1a1692085c1110642042a209c417063a104a6ebc35d0d761bba6eacb3b16b61e7c5af4b63967a2d8c3c18b649ba71b142ce4dd18f6e0f543ba4dcf917e221647088849b9b0ca4207442b883210aa6e5c6d506ba1bc2324ca2d13fe1e3c4e6424b84960cac3bb449f8db6192422b847d0a6e1c24256832b0ee9125e24b868f093d3726345869b0929210e469884284971b5c256869b0ee1091e123831f049537161ae86ee94b7371452d8a5f096a298a6e3c0d509352abe1af86f0955b0d7c3774aa395462abc55984b515512a8e5518aad09722a92551c4bf09962a8a6e2ca5514ba12e452b4a55897e132c52a4dc38d721ba26e0c03104e201d46dfc2d71b7b1fa4478884684a301a4128483591de20d26ddc34d082136e63f68db7919222823efc7df107936d62f68456904f22b44134db389ee1a8a41bc8f1106d36c615180869b2f365c41b4daf89f6115a03ac06300e936b62f5829d04a136ae35b86ec810f01940434da986ae10526d3c8f711b1369633286049b4717943024da18632213448088589b3f20d447787e68fe723bc3f94d9d81fe0cd26cdc8ef101536664068d9791e21fd26cac8c1115a1fba6c9c7eb104b23844124d918a0e1abc39240cf8192033c0164d8f8db2086c19a4d8d87b61c2c1ba4d8b88e2023a0fdc1eb03f600b26c4c357036604326c3c6d70cae361611185be9b07086c2dd4d8180fa35fe0d8815c83c30ce416e81e107120bca6bec0e509592d4e36886d316a52c061dd83bd160107d60f381f50059294619c834314a1) (ReplayFast.packedGroup 6 0x3b9e2a585089b5f11b46d74ee580a200b2771c29b1dc21fd40434ee180ca179442f4edf84a220fc44a4edd911e35022c8c1cf0b213b6e15482509db311ac02b8297011d3b5e0e6802c9dab139c08c4ed390d6241a768c02f00e9237627d88dc9d9f123c2114ecd8eca1f4a752c8cb0c7d241641189049d17139c42d4e7989ce3996052811a9cbf16bc32d4e5989da01e2081c27900ed03ee07d81030669395e23484288b2316442d5857c9c6f11ac02b808e9bc70a6c1294ddb847e01826e3c70b07b60dca6d6c16b11b230fe003808494ab178415186409203015c44748f78b4e10aa47ac48d084523c604a8c7a91df021c00482508c9f0a6c686449f8c9e127a474c0671cb101e6017807891c309dc61f48df88e23a9246ec46d1cad2126238884891b711b474548d980ce38da469c25b1bc523263648dc684971b5c12548c589b22952127c069049d095603482548b531b442d4425780d2095a129c06904a51b7e0348dac86d70b7c1b546cd8d9a1b7a3adc6cf0eb51d76367875c8eb31b3c3ac411d80ce047208ac0670229046e033811a8233019c08c411780ce045a044c06501110bce16e82f285ef0b7417b408b80ca022a042c065010901ce031807280ef018c03b48b185ce39e2447c4691bb521fe2368e6490d721fc435483390fe20ca43ac8e9111d208e4748822907f21d441f482990ea20a2409c8751025201e43a88068ff721d43fd485f91e2217a006c8f1001922be46988b0915b23dc46c48a791ee23d244cc8f7115d219647b8864839724040e54873915a21ca23ac8c908e91f7647087dc912f238444c485b91de216a3ecc8ef0fb1224e47788c4912323bc453468791be1a1a447c8db0d0d223646e868688eb225c23a4439912210e242fc88f08712176449843890b7223421c431990be0c62411c85d06311f6e42d83188397208c0e5400d8fb600323eec7dd00191f663ec800c9c8b1b547224e1d8db2387270fc6d91c3d28a623f8a2885771b5c15d4e1586ba38526fbc5c11bed374636b8dd0955f1b545574dc38daa370a6e2c6d51b8904ae037812a885f106421744278832109a6c5c06d1b15023e036808e8ee31b5c3b84a51868a29421bcc2e706f10dde17383768ef31b5c3bc47738dae1dca241c41b09051bbe36a86ee8dd71b5437546e98daa1ba23bbc6d70eed02de17580b686130b9418445bd8db216f26c2c6d91b0916fe36c85be8b731b642dc41e18d6607826c1c6d91b0516ee36c85ba885b10642164429883210a22bec41d0af9074e17481d29afb1b6c6be44ab8db612aa259c6db096512b636d84ac89631b6c25846978d2e397a5a9c6cd16a538ae04b8c1e91572324455407980c6029471580789d8f3b1c6a14ecb88d2115a75fc4f31d7d20064708801017d232e45688ca809f1d5c320404d809a013c19a4ec988da13bc2b0853e9d8f09b46864ec58e3e142a516c03d1459369e18c86871b4e216a761c4890a11083611e8334840b083400a82049d8305fc19a4ebf89e21a8a44ec89d11e220640d04ebd84820cd2408c7df1021218618c887f10c12036478880c9d77009c06c4eb986aa10326fecdfd11393ade2ee85db0aee16fa75ac22905a53ace2bf85dc9d6300fc11f820c987f09e461f47e991e21fa2123c1f7048d3abe20d8456987f098461f4d8d85ce3632756c9c313ae1e1c4e748a1914223244434eab8e121dd2754c71f0c0d3a9e6de82d89d4b1d9c159865c86eb0b9c1ec8374895f1b6c34784ae9d470b9c1ba4ea187d60b62425c87510953a7e23b86a29d3719d474d4e9d8122307a74dc6e70f9d236646c86869d3330441b28c189d2f33241b28d1e9d2b124462d4e9382be10d2748c5590a113a3e3b586a282eb05d469c47ff91e21ffa746c32b081939de07b80be9c4f1f4c3e68359081934ee36d80ed095d22f6062888191c22002405c80b11de220241ec219056d0dce173837282eb22f438981751a9e20f438c8e271a96118c69d8c7c9cd7202c47788169c4f354c22d84ef0abe147469d855f09de2f7c22f8c7d08ca354473287651c4d38961af8334904321d44104d958db6389262dc5f50be61a8a0bac8bd02ea20f2424c17b1cad20f66a7871f1a9110d60368e6a88670fac0d0417598b622f46ca8433109234446a78c551a96118c63e806d0e32354c2b2843508a205d221ac713086a10c428e81430266121441e484998b61c4c21a843109de158428e81430266121462a883d993a32ec03b802f014a1f9c3f588ef11c2202c400811b070a0312219cd9518b622f422184411cee34446a78c551a961c642318d5318fa15940bac7191aa600cc5ed8bdf0e26117c03a87ef115a212441e8d4d0cea10cc32e865b0ece16c473d832100a605d273dc40b066a1b9c3eb4433886a10cc14b82d91a1e0e041294e779b2a22f46a787191aa6158421f871308be353473d8c7d08ca354472b87650cea06bc3e94d9598b639dc6a5846318fa01b46ca4e7798b6315466c8e7707d61fbc3f488ad11e2212440c82d905b60a5c1148cd908be026c04f806d0096023c0af8183033a054c079803d00c1389e713853c9b2b026c04f804b08be10d462a8cd91a9601dc1f587ef0fd222b4478884910320b6414b808f02be398a688cd5108c2352a45ecd391a22365445e80971841395e2b18e569d171dbc2a14e898eca)) (q (ReplayFast.packedGroup 6 0x360068e9d019133c6795852c99af1c147514c7b84e631ea478c85b11e131ee2f08c7b1ead32e62bb86a299371794130860518f7151442e4c1f89c23a425eac0390b12108a5e8c4e71d2123c644d8e908c9f36dc748400d98f603240068c1f0c9e04d465c48ab886e3a42327c8f119ae05845e88d3f09da118c32787f50fee203445588d9000e154c7ac84c50a59193e6918bd11a7e193c79d4bd19a722f4469e84e711e2335c0b0805108ce3a4444d87f31b36045c0038f4d08552f46064814d00192416197819087e307fc183400d8192307c04880c900fe31ec60f8c9b11e2335c69c80511a46003469f846302d20fc469e848f1df2153c270889b0fe62244044852d0546128472b8d4487e3348c6a18edd1971003663d8d391a46350c65c8c1f00a210640648c9b00d623c466b8bd117aa147c27d846708ae10ac2ef85a7091a35044478d451dba34f41f8807d00190fc62ac82a308ca03dc0328037000e01240238f53100a1ff444088cb10b6206c31f864509ca068c33383c10eb60fc4482400d80ca326c01b8db10fea1ffc41b8883001a108c0058cf09dbb04f40644d4391e2335c0b08c9b014a307c02880371ea635043fe888f0fe6366c6a28e311a1b0a8c0444cf18afe326c24780c9183e00ec01b8edd19e216246a18eff1a8a343412d86de9dbb08fc102820705da007476e80c69f371794130825083b31794128400d8192307c01d8c9b006e1ffc441800d018a108c0e282ed03b215fc6788f99847e08227cac00b04a136c62328db09f230cfc366482f905e08ca7c3c32f056d3e160528f6a9ecb229c3914f499b6e10e2629cef91e922f5e3fd88a48193314c06480311a4601cc3f787df17ad3a462448e9083a7087c2bd81d297af2f5c6864f578b1236925ebc0c918a609c469c8f5718f6307c02581c717ad3bc607684b09b4b17846d24edd81e6018275ec10d00c12f4e11c8ebc8193314c7ab8c7b183e33c469c8bd31a4603240568d0d04be00fc20c806d009600b40e280770fde1f7c5ebc6df1dba35125e9cc9b1eca3d5c63d8c1f009634e42358cf1007e2f4c6918c53005e032420c806d17ae13d40bc87ef0fd61f7c4408f9100c203cc7c28d431de211647a284571a8a3e1c05a8f810b363ce27c2cc1f19e200fc7ab8c7b00963e4403080f31a72314c0bc87eb11021fbc3ef85451a4600bc20c806d04f235044478d450cca1784302857f1f023e127c8cc1f1f3233c2064cc5301921fb4761c03300e503260648d3d11e2335c2ac8cb909ce36dc76140c998a623c466b8cb9006601cc3f6881d1f3603cc0648d3f02c6154c0cf40c99f363d5c63d8d3918a633c420c8c1f1f22348c7ca8d431de2116401980730fde1f7c01f806d09de3d146a280c91f0d3e6e7ab8c7b183e012c678803f00c23e6611f8d409f2b314c5eb8bd31eae31ec60f8cf11a7211ac7c88d23197200cc03987ef14621f9c025842b007e018c13c8d41111e08fc51685b31a8a018433285e101fa0cd47ca8d3f09da3e5e230885a9f2b23c466b8f5718f6307c0258187011e0a5c1ef82d91cce3e4e1fa8d469f23314c4788cd71972326c7c7c0a51eff00bc7bf81789f1b120c3514f8b86a20c22403c80711493e2620f89c49f0f3d5c63d8c1f009601b47c2c02d1a1a3e0e0e286de9f03009c050820905da02f27bfc7eb11023d4a7bec2b105660cd27bdc4911e713de60b181a09eef06147bac18706693be62a78ef89ee7001c05f4f7182be023a7b7c0af1edb128c241486b83e200b2343c36910d61a1a7b5c16309da045a7b4c5eb04a1014e029805506693b060c08ec09ecf139c0b081171cd6067a7b2c8f102b93d8e00e82089ec3216441582329ebf179413682551b3e01da73bc48b1ced3d7625384829eb7108c26484d1033d3d1620c8f449eb305a42a98f49033e20743fb4f5791e23d56040809a9ea7123473b4f5181fa0cd27a7c05b06693d360428d4108ca16bc6a24f4988c63d227a5c0a5017d3d260b480849e8f17b46d7c06f1b5d3d162f68eca9e87388c7674f4190061fb279fc27100e93ca635e8f2880f305ac03c4f3d86aa091279dc46302d6022279cc5f11e6f17bc3514f358d920c1a799c0a511b13cc61328edb8bd6071c76d4f2f8fe22252796cebf0d4617c422b4f2580da11c433885ed0b2e3c92795c85f1151397e2f684690ce2397a794c3530dd93c9e01382069e4b164478f4f2382e2023a790c4fd0d453c7e22c86251d5f1d043988ebf1d5e1a8a78bc3d7116123c660f809711e138ae3f4807491e3307c68688f118a638ac69c8d231e2e351460f80511db93c7639b86a29e37116478cc73b0c493c5e14d85eb08ca00cc477c0750fde1f9c3ef87f311dd3c5600480869e2700c40e380751b3e1b7a788c7790fa53c3e3f380749e1b06940474f0b87b61c2c3bc4e198b2a3862784c5770b7522be2c688af11193c1e3d2874c916f10ec2248628863322dc18c4f059b3e0942779c7130a1938ae7158ef29e07203c21c4f018afe18a277fc5ed0ce218a2779cef318a53bf623785429df7139c08d4ef989c214226cec1071b393bde25480f09dcf1384773488b91163bd63f880729de7348c778c25f1a193bbe360874c9017202c0754eed8fbe0942075c0a5022d039e07380eb00593bae11482d68bf717ec286480b90163b3a774c1c704a1) (ReplayFast.packedGroup 6 0x1ae470a50c3889218aa860c2df05c217ac12a4f3f80663cfa82ac45920a9367e6cf8254a03b1fbc2f5901ca17f0b7c170826904a922364468bc8917b00cc17182dd117a3b0a446cbbd006622346cf900ca17b0fd416c50bb87a20af285cc68f0dd942be332863e9e7f3cfc13887ef104e42ba85bc15f0255193e3278ec2a16b224429750ad84ea42b2859c6c70b3938a67618e2905c60b7c77d4ded9bda1962858c03305c60b740bc848f1179406602190189e8700cc7a18178a15f0b8416e803103c9223616f82e10536223245ec8bd0fd5206e440881aa15b0b7c16e83eb07213d5e1398f56a157001c40c87ff017d42a62468bd49b830a8c6e050a786be1bb246cc0a505462362852c0e50851428e2448ee6a143032c016509f8fca23cc392509d88ae230620d88c0a1371f944795099850e18b284bc6bb0dd1425629a8774a0fb139c7fa4f1788ee12aa1d0c3a11e2d3b4e1e386fd06ce3b4c3ac4e03a0fa380c6cc4ed78832016c76b509381ca0432848c6fb0e49423e35982f4a0c31ab483040d58d9203547c5508d88ee2322845c38d0c061c8a830c6030df60e1c3914e4d878e4182225c455089601b472682b8a113065404d50878e4623e447386cca10b0f5c15a50838d4e1b32117c211045d420635882f490fb0d1435383810df60fec43e8722a0ff17446e5507d8d560bca83dc7bd06b236aa46acdf911a941e628b856e905f20bc43d507781c2062283ac6b70dd141ce0379058a0e30f7c3bb506f8dea1d6a836c3d706f126e61eb865c9357008c0088f291b9608224c9c9931355249e0b589269327264c1c589b8a0d720d46cd8253049e10dc005811a9b27364c0f2506985fe0552833c6fd0eb541963648752a0c70d3c36381f90615418637e85270eb5417635e905ca0bf0d4c184505d86a61bba438c8710fd9416e36480d71c0941661eb8370a0af3d0403a50558e8e18aa829c41908363f7a828c7a51b55215e1ac87b110ad413e16c8dbd00e9413609e818aa097088c15e50498ed205f42a1504789ce0d9480d88111f5141161d584129d3b022474e82d8a08700fc17c823b0405410616b834105b140fe0e386dea07b00c479f47458e8a1a8a81dc4f70a7940e602b802ca06f16dc19a50359d3a0b5a819c29b05ad40c6227865e9f5317ac7d4502f86b6090a816c32f04853f4602b846b1fa140ae07b819e9cbb00fc72e502981e6068a813c44f0059409635e8a1e803b007420b842aa04718fc810c83f1199407e1518dbf00ed40763ef8254a0370d9408d501985fe080a80bc235039a080a80ac0ab01fa0362809c29b010d40462cd85930d453d3621f8f4ca01f084c6f3500d84be01d2457c5e10bd222ba805c5ed08b23dc47558456a013165c22e82871dfd401e03385e504d60d9421c885d101e1f7c08d800b106140162a784e11d89400e13c80749fcb0fd47f2500181da12b27ffc5970881142e2858ef511493ff627d84a3016a120a7fdcfbb00e93fe671480729fef1cf42204edd89de157c76e4ff59f7601da7f9c4591db93d3e02c8f4e9fe3017c1ad81089fdf36b43f34fed812e30aa7f5c18302553fa61f68b339666133c2648b3696672cc426a8b32802b009c00a80d89d77010c75d820a9fcf2bcc2698ae89fcb15740d14fe3905a0bda765c4191d953f8602b846b08513f7e0728e709fbb07740ef8396801f003c7b14fdb833a057c6c54fd9808603647ebc02704113f5613d80749fa714d41f087769a1312b44624add8b5e196c15a8057095a10ba569c26904ea37846844acd959a2b94569837d15b92b365668ad5070a2b3a566c38107162b3264dc069193537861368de081c7038c06f802c9fa319342154dad9b361fcc2318dac9f9f19cc7cf4fcd8b1e3afa7e5cf3b11b21fd40018e2a96a303a40164a5f8dea1abc39288a7120529767e58b5114ba135452f4b5189b6135c5a84fcb897a130c2628a629f23114421f86730c4936663558f90969f1f8c47e48cf91ce233a5a5c451088e2d2636c86d70cb1296e05288d99e76366446c48c594b623145a484c109762d3a5a4cb4b099a2d42462c4d3118a131c5a44fc9809a01827e3c23f01313f162458fbc9f8709e433286068c9f193c3f64fc1814a3ef47dfc4d7017d30fe61f81169f7b05e47ddcdb90a113ee602884289f6f13ec0b9853e81d7139c0754fb589163b9a7d9c8a10a193ec640988a49f5f0d9444a883f04a5223612f824e9063179412a462f90622232313c203040e172c46b44418c4e11043174dd18a62374434d8d7c843b00b471d821d06691c06380870308ad3eb60d5808d03213eae1e587589f530a741294fa780a2223a6e2c7d50fa61adc6e246af8dea1d6205dc6af06860e2c05d4fa58c961dda7d1c3bf07f53e861d98a1e86eb047c1ba4f9f8bda18aa7cec6ff0ee93a062708e809ee313bc236845690a7216c45d8606905b20c4429458d845e20b42c64ea589de3a927a6c4510c51226639d87d6905b22644164f498daa175279bc62f0c521c0479b4e5b9dce13847a440c39cb6030a77ec161010920a641488c29dbb1cec28e41e3838e078a752c46f0a7d3a8e0bd8efc9d3b1fcc4224e5d820a39726a2c29b0fe620d46d880091f35350e2d983348037006c0304d418afe396a69fc5ed0cb934f63ef86de87e31b1c1f84d239d4a2172064c2971ee1))) (q (q (ReplayFast.packedGroup 6 0x3dd2881cdb717a144061d882089f0f0cac7c350ff8a8a182a87ec8bb000a43ee41a8f9aa1f30e2c70150f7838a076287ac0b1005943ce17282e904110c160f9834f07620c12469c1c711a61b7a878c23b046a0cd2877c261104e1b7c2bf81c521db081c10482ff05212a0616582c1150143ae07083349d4309dc75050e982c610ca803c4e7200d439e5168d43085543960368183015a04ac71b8ed721b30f5c15b4cf184ba33c2861c46b0852039421585b3083201b42f28261104e181c2bf87132182043419a81871c6e0a5c7cd81c5005a032c10450c1863a0d7c1ab82b70bba38dc33d85330a761f4285fc2d91db3057c76c5037885210ac72e84a9206d42c60c38b77856638da03fc07f21622dda5c5c46b171542c603f86d90db6012c2168bde83c709cc2a285e503c6209a82bc2771d5140760e28f3f945200b26d1cc171eae30b2413c2611b45078e3ef882703c60b1c7744f0389ce142203fc07f17022dcc036804b007638ee71d85f788322f6a03fc07f0bee3082414c5e503c620a43044e7f834637f4287486f817a220443748538bc2199442945f780fe17da274c2730bca13a2718c3f50aaa06825c1c2ed018d17de0488c54841b08dc10644e98bee42b2113c5b1044d01fe79f84e9013e30745c1890100ae30b46158c1308d610ac2d985ad083201fc3328c191822098414e8cf1001a348c60b804102a20a0c61284890ab2139c28488a30a8a28c43ef8da505ae3e6c2bf82292039348e14e82611a4517de73f8ee880ff01b40c184fb011e04d415b831d07a20f5c03f813b00fa115c00685f704ee1a2c380830915992e0e5c18c2a9bcb09741b28fa910220b8a296c16309da14b269ec06709da3c0c7c24b83983a11ac02b842b0b4e2e0c5b8cb71184d33c61f5836505b241ac4224b75880e43325b8cb7116ea072460c4b83920230b25bfc48f1df118be270854f19e113a679f809109d231921cac067072913a6480846b0122319c2f08c4b0cca2dfc5c18057085616cc2d384290832310c130829d0392318425484a309d218fc31e87550c5e30f4691c7d91cfe3d5a317c4310122312c6338c43053a09843328c3b00da00fc11f80610c5e10d415b831d07ae04344668c391a46211c16c83f518d2399c62f80cf1d22071469e88a29a470a7413085e10cca391c41b86050dbe39bc2bf81c51bca0032466c4fb21b118be01f806d02be060c0c3905718720cd40168e5d038a30d436f88111c6113a614e82610bc2199461d88c7119a391c41b884b1eae181436f82d905ae30f42bf81c507d608a401f800d00c208241a882ff0219072614e826100d2178433284611a4618fc27484eb118e2334723883710963d5c30286df20820b5c2c38581039218bc11850ad8b1209cc30250578306061c05b8e5d0669297e2478a5ea03b07141034f9787a610327b4c54f200a37f42194f3f98c602446144f2d8c7e224c45d4f27891a32a26cfc06d009600fc71d486b840221aa5fec0131e4d2f1e17282e904152ee668e8365198d2e860ae90d902b12e7e6dc8074972b33dc6b287d91a292e4e21f84510c552e2e36c86db00ae10ba5c4c47709292dae0198365203a01d2446c489091a2e7a438c6d9085d1f660e38f688e431164796468588b21894228851c8d0710ec861439589da216a189c4e10bd63e5a188c4e709c23302171c4ed02c60462170c2e117420964446803300ea1fbc3ef8b8921822e4c5fe8b6b1f4e2e2a170c7d91742096417182df006601d43f787e70fbe366c1708871001a415c5d1811b086e2f1a170c7d9172a2e8412c803300ea0b843f788730fbe1f6479f8503111a0c4c18882df0bf22ee412790c1055e210445386850d060b7c16e8bab001a0e541c883ef0e411f6679f8bc91742096417182df05c200cc03180750fde1f9c3ef8d9b0fb201145de8d9f049e430421b8297027e0b8c16f8bfd1746362c0af811c9e7f3cfc5e490e510e1415e17182dd006604b45cb848d20ae031279fc09516e13c86362849a9c5313fc7904ba1974215fc5e48f3f1766165c5f84ba18066439c7148459215a2e54006827500ea1fbc3ef8873174218b42ef8bc7a17e2ef25d0c27505be0b743898394972b0b8c16f8033178e2e545d080730fde1f9c3ef8d9b023610dc85f8bb8972b044c8748b949c5342b45f18e2921622e8c0968b96a15b439c5e48871801a2eac7618871215943a624688bca1cf439422c87470c5a177c5e48bbd1b3f0b7c170803304be367c80650e597c638a48588ba3026e2e5a871c43f21c311443164b95974204b45ca50df802e00ac10150dd88de023a86dc2f904094366056812aa1af10ec224862ca1ab1b1c18350d380ae11ac21550d18db603b419a50cf8d161a642d050cd823e0eda865c73d1f393d2636c8f48809f118402750c981c20432405c03710153a2e0338e8aa1171ab4845504784ba411a43ec79510f901e627680789ea700dc7a94f1384be3c4a52ac66514a90a0603182809c070cfc701501b89ce406a4d5cdc3135541262b190489f5b1e448414ad386f62b4a6f0c2791bc13bde1ee8fac80b3016477b41cb85c2072a767c0371d9d405601e9014a02f00fc80b5067878e419a46ec17311b9431e237818707be023a82dc3a720b543163dd8e449f431b0c7d045f381ca36522c8c5f30b2128a636d8a289c2b) (ReplayFast.packedGroup 6 0x4544025807100da33ac147825319fe13ae7d38cf284a7179401e803320061fbc3ef8a310a8a09e4332829d0dbe3ea47e18ea105b20b5c0e283630e26003467983e5045210641db90a100c107266718589199902a603f803301523a5413c81c904a6400c3f787eb0fda1514442881d1b4a108c24484d109923c9c6b281a307d60a660a7800c84a709e4019915a8393094c6678e9504a6338411f80a919ca19945d78bab17622eb403f803f009600cc0308cd908d610ac80185a70fde07242a287df2186337a061c00b038a030a129c29900fe00cc74a90030fda36dc3f787df146215143f3857f04f202a401f804b00e2094c72e8687047e43b403082e9039a03f42758d1d1786343c2f08665066a22f468a8139029e39640068187220d22f677c8d171d22137c27390e5196513ae03890ed039a0ba40e282790dbe07646018d51052e0cd471b81871ada3be427546879ff235cc68c829d090f3bac8774253853201fc0198e9520061fb440e87ef0fbe28c42a287e70b02161c2bf8279015200fc0388489090e094c11f84eb1a3a34542f08665029e0034750829702723964882846f1d2513ae87681c50dbe20c46b2814f02722ee4006425384f23fe46b98bf517e2094c68c429980fe02a474a8687047e00cc80187ef0fbe151413c803f009601b4030829917322e746548c95193a199436f841908d610a4861901c853303cc03f841f0066400c3f588810fde15143f385810b0e15fc0ea807100c622f47a98b83018e029c0e682ed040a0a441bd82991a3a343c5e085e108d610a47e180e50e26043419b90c105e6345c426846109d50a6601990030fd622047a9800b117a1fb440e87ef0fbe151413c86df03b235446008297053238dc88b815f05920672129c29d1bb23a8412946879ff2329424686871a993a5603f803319c63a548a48bfb17f200fc02580330fd61fb4442881d0846123424484d10992353c6b88ca71ac611ac09c823f198a018407e8f5b0346439c0af816307ea38dc6b58d7907be399a74ac07f229601fc0548ce31ae208fc2bf8d77007e00cc03880750fde1f7c74a8ca71a363e0c8764e95806601d43f588810fde1f7c7a9800b0fcb1b7c68d40a980fe44240548c5b0066400c3f587ed110a2074211848d0912134426487e51f4e2f7c5ed91231a923dd46a5819f02c62fde09c8cba8fcb2fdc5f98d4d194a35843f281391ad2330c0b1819e815302a462dcce11f4e3362054d1090afe01fc13c8471007e012c019807120061fbc3f587ed0fbe22046db841f015219843348ed91f4e08fc2ee8bdf17b6354c03085d70dc21b9c68785b11ebe3dd407e8d4b066a12c477c88df18b63a546a44f5f81e601c464e810d017e0384005911508693b6680187ed1b6e20743f787df04f211c401f804b00da2fdc5f98d4d083210a476c8ca50fca35a451485531df234640168d61038a04e40ec8cc305923de276cd0030fda20743f588810fde1f7c13c804b01ee02fc0058d1903b20a5c1648fda8153107c03f80332212400c3f68db7103a1fbc5188545007e012c0548fa7047e2f7c5ec8bdd17b6018468780f31bb23d7c0068299193a3dd46a58ef9029e352214cc03320061fac44087ef0fbe16042c38279017e448400580a7053102a601990030fda36dc40e87ef0fbe15142c0858704f211c401f804b00da2fdc5f98bf517e2353420c84290d0e32943f28d6914523be468c802d1ac217946ec81c50272095466186fb06ca3dac0b18e310152427a343cbf117ea00cc80187ed103a1fac44087ef0fbe28c42a285810b0e09e407b80bf1db2448400580a70d0e3462129c5e5217a426c12951099a9e24046b84c5b8bba175c37085b1066a442446f802708a2120c62d5115852e07627afc3eb222a3a82343cdd9053307647af82990df61a1a81bc36520d51f96235804b216240da275c4eb0fc9457e09c8cb6a2bb09b46834e599a2e0e546594171a282023c613815f02e239646084b838afe107c5c18208a1ef0a5c87b515b99ca36948acc8c30fe2400a8abcec11c6d453e2a2914e9ff319946b94f6b9ff23daa8aac41d039e00b28a9c2e501b145462c48cfaa29f16247ab81e31a3942f633490bc89d717a4275885a91a7234c68d514d89ea04aa8a5c25f1a3545268068d1a9b7f36fc80148af87020b622f3c5e7115d451e2e38678a137424437d909a99db09c412f8cec80ff01fc0499146911f308402b888f1851202e273880aa28f01fc04a8c0a872b11841ca51458ac213bc46d514386ca3ea28a0c46f02f6023a89fc6510cae17527d8d13b1f6203aa89ecdc906f144ee2739139891e142289bce710a8d150636d86d70a8144d613b871f0c1544ce14e85eb038e3b7a42fc85f118d1b9619a820d0dca1752898c3d1081d44be1e882b6a25b1794683512b87da339a73fc71f1cfd44a61718e6b9cd643a2893c665221544963628494a247123464e5121891a3d2a88fc0f70345214e13b871f10a544761ea87768e1b1c341bb511b82c613b429751198b6e10ba171c36505c53b661f58ea11db2067288bc5e504c2181a88ac2971fb50c4e0348312a2270a74678511184520822887c5e10c0d44363b58710a2170a7412e82d88a6714cc2b65109808643b2883ce37052e3a82882c3eb086613340ce4f75807e08fc02580611cba03f47be8d8b044e)) (q (ReplayFast.packedGroup 6 0x1c73b518d8fe636c28c5ca3105b14626019806309ce216c3f38072a0af17843329056a30f199475051858d761bba8c1c1830a853b362b18ecc997313dc27c845108da1d943398fcf0c52196439b8cb8a3030a2486ec73d1f9d3b7622c8edca0d7012c86e486d86ca41ac43683908af7087c2bd85bca267096c899517f86b21ae43e486eca1f31e5487c4fa3832e3e8a849c1c106ae424a8bec2f3105a08c28bdc5cb1b851a563448694a2f31a843488494a2ef45dc8bc8b370f1a2d7a681c27b04ca340a8bcc78b0f462d128bbc79f0f3a1e1459d51758bde15f2136c26d0c793d8e01f8f6300c143d637e8366809b00fc103834f21e2013487a517388b21cec7e7483f84ea01d2074c47f01d202da409c6bb0dd9046e409883f023545ae1ea83cf0e2101ee192831b22d601ec2cb8248a2e3001436f516f88da3a2203dc2e905ca0a1c03d820aa2db1bb42ea516b85d20b940208287040545a612f863ca07301b417482eb083240e28b3c5ed08b23dc272cc1011cb13e6617482e50b2e3e625bcc26116f12f165c3825f1789459614283b6a2c7126c28e4e698ef21f325ddce691b150486090815896fb2df412f827517752df6192832306360c9c5bc825d16f9458614285971d61457e11f859ca2bb0a6c274515b886e14328acc06b22b1079601a81e4a2b300ec772515384d218f28a7c4591e89440e88187ec9dcb0ba417584191dc9452620c82e905d600f477251238d62424280dc11302a92dae019826900ea2dac3f3800b1b36406a711c2691c453cfe2ca872082e3015c235841900da05c400e8f3ea22b1f9c761510989ba1e540d151078fae1f4c37387690669441605f800b03b115e62bc85baa1ff1b1c35150f79ace153c6b750ef82be0df40ce50ed9faa36e42874fcd8b2a3f32872c2631dd143360c1808e9c1338243f546858e761a12861c73b0881426e0b18f8509da426a466c1831199430638f850ea0473b445bdcb7b0fd93f560188fd49ccb20447324e8b9d16226a3ecc5eb20461f6285ec03505de02f2850c0e50961079617781e49b270bbc6c98074906309ac418509f902204525bdcdb71f692de65bd8b790669426e40688a90a5d382644284229be343340aa47458d1e382239ac7350e89156e2ad8d5e8d271a4c6f8509789ea054a80ec3570219046608a8119001610dc12a4fdb82d20fbc7c1c55d034132b6246848919593de6197831f0219087610e822106693dd639d85650d09046e08d800b04a92e7e0198b9f1d031c6c7404f5f82c631b2797c297049d18f62f5863c9e4f155c78ac71b0a1d3c3e27b85469dd71cac3514ed98e8e116431646958d2a125274ac35f02193a4e79486ed0d7208223edc0490fb5399e1ea865c9cb30bac8a94e318db21b542ed463d806618f2717c2e505d2080a113d09706c1015602a822690630d94418800b0229388e1898f0e8cc71c643314e1b865216fa6ecced11c463b3a6d1c5e11e5d327e4278e1a9803118c42d4bcda1fe1fba5e4c6c71f1510e621c8db70a192ee6028842c975f3d3c254842e97571c643054b838912327a5b8c83704a1198e331910e91a71a6c24d48bd8daa1b5c3ea48b18e26223e3aa87d28c7b119415488ee8c0b38a4095458780ea1fbc3f387df0fe63c540ec45779162371c3e942a5854a1afc2ee42a789123452152c5dd0bb615dc2d142538bca31d20c3c36520d63c3a0b8c057085102a60b18e3080ff02a403f8d2e81470bb4101407f815201fc01980a319de09fc0b88c971c5e42a20b8c07f0152028c677827f183a012c5e78bcb006602546928d2d19aa11ac4808429085628b469885b300ea17843f387eb110a2f5424481711a520cd4868813901fa02ac02c8252814702a403f818722ba028a129cd2b072a32da051cc97091a307401f804b17922f3401980951a4a34b466a846b120210a411f8d3100c201cc2f080e50fde1fac08685450fbe2204442833706be3d4c211800b0146029c2bf85870b02177468386611062076430386fb054e0a946d34187815230745e78bcb012a00fc025807f1a4a34b4235823f00c203f4873915d015234b469289011a62178466a807f006601c403a87ef0fce1fac3f687df110a36dc0b884230afe061c6958ef9072a457c6944187830e341c87690f71c6d05c601980750fda20743f588850fde15143f38d2d1a4a240469885e108d6107c24486051a52198c09c8d33196e0e547ad8d2b02be431c73340a984a630ac129807f015205c2243cdd919d505c6447803322b2368a054c253111e01fc13c8253015200cc2438c2d0bc219946108c29181e015c235842b0b4e400c0b887ef052e151451888cb05b23f0c31f863d07ca1c4c23087550f06309c61785630fa617143e8448784a63084616805708d610ac2d38b710cca094c6108057008601fc13c80a9006601c48a08297200630643f7854514621f7c2434687872a3c3a129c095015301fc05481c980e2027a054c07f00e202a40e4868719fa40f43f787df2212094a343c03320061fbc34384eb03c634647d38d0e89d713ac67d46878066400c13c87ef0a8a36948a78cfe83930724884807f0152072467e903d0fde1f7c038825391a635da0e4c07f0152072401982790b12454480187ef0fd61f7c440825319263d4c0058cf3120233fc36f8cea84a701fc05481c90b12) (ReplayFast.packedGroup 6 0x29b43308a7d001a06cc16a82e785d6054417342eb975a1a4418d86a1064e2f94173814b1732043424c80f7091628f2173cb81203e01fc5c742d58d221a840a4814513aa05045f28b811732122c8118aa50ac62fb20d9c1a723d62a1433c8bf903661a7419191eb14da15241f287130fa21de453e800d0d220c6c35083270a0a0b9c4ea810d05aa14ec52e42e794fa00341f282e70e2614145cc85490fa20bac55185370a7604ac5d280a505aa05240a28be51702141c0178ed115521fac26c880085ab0c6c1938bad021a066c0cc8a34836729f400691eb17fe29b43d685c503660b54282c141029e2eb42ac8be485ab29f400685e117320b540a4814517ca2e04282850700c63b445538aab0fce18e442d42d586360c9c5d6810d0336132451e41b394fa003434886a113aa2eb42ac8be5029e126a0d3ca6d0d220c6c3508327034e00340d987c70f8a2a6c26484d7153238fc51d41b3836600348f58bff0ef6198434886a105ce0b943e08a8915222a7437d833f1b322d9c47188e50172229c7d1850305aa2a843d98a9b1b22126454c42d591fe218c7d590f520ce0b5418988448f831dec17284090f6a1f2c5d687c1075629ba3e0c2e70f820eac53b47c19b32238c47288ff114e1f041d58a708f833e8c1d58a7b14ea153c1e3906e836700340d987c1075629e20d9c00d14e60ed454f41a794da06cc0d387c70f722a7a0d3ca6d150a06cc1bd869d0d22069c54f8a9d0f7e1d4454d851b09962a620d3c37b0ef60c8c18d82e705ca1ed43e087cb081a2ae454b8a8f156e2ad46cc88e3034e23fc7268a6483670dec191831b150e1f1c3e5840d05ce0b9451c8a8b151a13640d98a3694730e145498a950366136451c4a8785ce0b94544838515212a16536867717e52a0e17382e51d0a29f617382e507020e2c5434a6da3d61a74192832306361dcc33d8bff1796301c15b8bbf053a2a0c5368bb5050a103c53e800c950747ac330832506460a7481f82b714da2a1441a861b108a2a0c3c182d494fb0fb453e51f1904e39248094ba987da0fd45d451efa2b22f6a8f5d1eb17e538fe4ea8e3e9fd70b9c17584df09ce3fac5d251eba3d62dca8f6cb8f05362efa8f5cfa717b547a629d83e101da1dd434d84b287930f2406d8858965b2cb41268b08a39309848e451e7840207c436382e510d6409c8e891e58e2223028f1c3290489478633e85970cf5477e21e862b0b453b4e1e8841491d73eb41a488ea878718ec7694367849a0f0c1b351dd8d8e168a8edc3d50ee947661ea87b10829473e01f91cea3af1fcc3fe51d580fe026a7a0c02f1e81474e20090f0a04f115481351d188a611340164ac5958a107c56051cf846a470a02ec09b00ba023a084c09f02960422870c44308aa18b286bc43d089e18b2818d0d7233243842a14f4182f23d0406348d1888a40c2335c8d10cd5313e0688156988b0034627825d1889473622e8624a39717e414651c98cca0a7456351c7839e1a8a8e2c07f0139466621d843f0a85061e134818681970d440659198a233016c2349118a38707341034bb9977210a42348416a3831b5436b87cca37f10646a651bd8b2e17722ddced70b7546ee0688d88a29b05748a68152a3330c2434780b6a05b0864046919886b70d6c7f8805f20593eae37e886311fe43d414e8faa9083219442051b98c221d3a8dbc651056d42ae2fa84569eb305a47ac90ab205546d66f68f9ca36705a468651b18d521b32778cef1145212ac23e812aa35f1c1c3b8427f8b1209fa8d6c6771dd546ae10c82bc9b6b01b42388db49ecb1da41ee85428d571aac6cc8f6511c93bae7758f390e6e16542204eeb8c5218ac2ca858f1dd546a6592837d1671469e1ac86eea34b1a2c34c85a29a43038429a818c8cdf19bc3664425945200b421280ef0961332e6a38ccb06ca34828cac1df19f54276194831d048520460b5829b1021046e08d88a48c1b1cc4306874121393b566d691149c03058c7008ec29b17099c76d427f84fe3822467c2b31b15204676a8811049d19be467866e8e53077c87c47278d321a6c259832f0b7d1a0639386810e512c5e1c78387162d385e0e1840c96cf1aac70b8d9896370dfc1c6838916352d8e5a18b6316ce2d028a0c0572282027a763c05100c12b4e5698ec696871d545a151238f1246527d1c3852245340e1a18fa2846f09c46814055846e015243ec3bb10f929562328a54a07f096c81f51758b2645d287ac3c721e93e6601f8f989cb300f472c518188ba46027b7c4f71edd45160be9144a3471aec5c44fad86923eb277bc0e11ded2b762348adc842f3d3c10b4edf80d23b7a7c0c0131f01439e02890e69e5f0d8c7978bba9e7f163c79f5175839e16d48ba51a19bda0ad2755c6591bda3aaa7e1c5e11f85112622486249a1b11946864b83891a2e0a8cfc48f1f763b42880d101040d467632883df0ee5466e244855715d145e6270846300ca31ea34ac69522f243c28cbcb6716c62da65b38b6896872d0c5b18b67232d2d0e3c2878d0efe2d0a8ccc3dd05792da63cc8b6896cf1e7c3c48b66a32f1e143be8b3e96cf1e545b351958efa1e1c59c5193864e1a842564e098066382403a488b8066222c2115035a06a021a815c55320553bd64408f5296f72dec0bc4c539df2314c45280011de9161e13c829b0b0d464603f8098a31f)))) (q (q (q (ReplayFast.packedGroup 6 0x3b4c32f4a6d94da260290ad21512a5189e20e802b002e189c35c85a0a427484c50d521592861e544a8521394321e544e3520da41a289c5108789139545ae227844d06b245ac208520ba41628945108795139548469088a01140a1e444fe5211a42228943ce8a2aa4231e5c3c98a20a41b48343c6879f145d483e907878d0f3228ca907ca270f062892906c9d70f0a273a905d20b13a61e444e7520b8f3e1e6451552098f3e2802623c25d188d481e4068837106148161b28118a4070d5476952018ed640428ffc4d5097a27c28bec44d22f947f6226844520a6151a8fdc21b0b7d344e31e8d12861b1b2418651f9932e0e144d651f79f1226f24b1c51501a6125a1bfc96306fe0e044bb496392c60e1c4e951f5a3ea258c1c18996a3eb0dfc1be895a9ca7394c4af838f1375394e1c1838512ed1b66227844506631b6419683310dae394a8f9c6c9093547be20c8d52a3d7097c68f519793ba27947efc41b0832136425f89131fbe2762855c4bb123d20a6237806d09f242aa133c2671051460e07e805883fb07b40fe802c9c6b0c8471a514f80de13d48a7517d80520e7c095517181ae1472888ce150c4d43d664a825f192d43ae6318d611e8632927d9cfb31d9d430e27b9010a10313e48085067891a328282fc03f15b3165c6144ad59a8e09d46994a7195b229c41688ad4a06b097c6ec4ee3885211f47a245a5a0ba169406c4dbf88c6138477141b38cca09e40d982a3000236fa3dcc61b0f721d3a087c05f021d1d2e37f86b70f4a1d2a80fc51b1ddd406e1aa8e40a01b3834754500187a22bb60de8e829497292c26684d915d929b64c787951319215627d846f23051ace07083e10a6a063409c856a862f0394070854685ef0d5c1e88a6d066a03942a340f9867a1acc0ef82f70d3e215418b80f8905b036c1df8858845f1ac40ed82f3105a08ba702c3a71c093fae64b81431a513f8e3e38e429f571e6416883f89f33047c1bc4f2b9e5614ba7cbc5170f7e38427b3c07d051d3c060ca901a9d530ef41fc43a5869a0e94206422f857e08ba744cf4f085d014e029808e85ab077c16a4da19b42420271fc3ab1c7d3a1635981df22f91f86030809e81f31f8407c43c98da208541e44da9837a36a2726c67d0c2e176271fc7b51c65088e36c82230669381e71e8f968b7b1964111865c8af715ec2de841d0059365e1de821106823d8266bc5ed0ce21962637c6772185301e33b872b0c49161e13c829b0b0e1794002800104a2365c8094ab78df61aaa555cab71555300645d889314a92f162f6845908e22d244608ebf1b692ed62238db4970f1fbc81e4b79850a11025bac1c522212d9e23e842896b32d5c5ac879516692d867d38cc696bf06fc0304b518c961f425a3c4091d9918e6242863895ff231c0274afd8bc2216a213c6db0db2109a57dc463010d2be65af8b610f2a2cea571c73d0cee110255cd0c906a22dd471e4ab7956e2b943be8ae2956f1e243c18af895572bf4573879515f5111e2788453088e3cfa554c34d06aa0822553c41918dd2a9619f8b6695431cac39b88c0953f1ccc3a188c0953b1b0c1844a8584b62a1229cc53920012a661e98190952f0fb413782d8952b123c284889b113e216c44285df1e023b3a548c2791b4a22ec46187f30fe236c400090028a6f11f429b850084870d5410c8242951f02347034a8d8d4602d43024a8b894610ba544c25f199d2a1e035803b084916de23182a30eae190a02dc05b0b6e10aa542c29d0fb1038e071810c950717941358ea894fb097c8b8900c94f71ccc3514a798bda15a42b78a7788da19cc7444a7580ca3002539c7a51f3929be1ac86ea80bb017404f4a6d87ba43aa532c6b107160bca52ec6bb214d28ee0cd83fa947313e429e4a37876637ea51ac5150ad520061ad81d51c051f0603e815c8d7b1af482f40ef81de2d423a8c6bb0ea51a7e35981df1fc608c21d1c3a319ad1a5e8d78e130c5518e62bf8e088b8f145424a45138d221a8428984948a0b02947b344998bc2119444a42eb84ca18f2174d1ef170109267f584e117d9069e5a19197168d01ee5e581a700f6096c5df407b976a069c282824900f62e0412f8bbe8493069c1248071093109262828249034e0964192832306360ba419382e50b8e1734175820a8b8f069c12c832506460c6c174832705ca080c175c04116f22e1a124c1a704b20c9418d824905d514160d38259007e38bc11f8bf2893309e45e242eb8d3e1a44172859d04090b9e237856102f639b216ac21322f906ce15184652069069e8f581a705ce06cc16a42e78b8e1a5a16acbcb23d62ffc0d382290cc22e3c1518465206a0b5c000884716e62f6c3f4915900ea2e020d9d0d317b5069e5b991eb034e2f2c5f982d5171e0c8c5ff81b3064a0adc5df829d05ce01fa16ad1eb034e2f2c5f98bff03660c9419180810546119415e82e717f2178401b82d517b50b9e8f58bff1f322ed45df81c70dbe20e4442848d01721a4435082e505ce077c24d8afe85cf00dc21142d5a2b22e044778bbe836747ac5cc8b7317fe00f45ed915920722e045c7863d177d069e5e591eb0cc22ffc5428bf90bc2069c0d982d517f21a7434882eb001a2a0c3a88143028e0b9a175c14502820b9e5c08b99005e37d216ac1a7175a0fac00691eb150a2ffc33082e68367069c8f58a8517fe) (ReplayFast.packedGroup 6 0x6b450d8a13083a106c0ee85d112a6107c4f386bb1bd2065c4dd41dd81b6235c509802b002e107c4f386bb1c86082492641ad8b8a48720cbca5d12420d0c91d821306fa3a12084c6bb03ba235a06dd1ef083a10643cd810901b6065c91e87a31b0e467415689f90d161c2c4fb8e431362252c0d683810682084c9428e85133a07761a980d706124404185419781b60424155819703ba08cc90d919d0d16429c1578913098a2762157c41f123612ec4f641dd832e47bc3cc927e832f47bc3cc86b9214e0ab490789e3123a486c92e40db821247bc3cc80db032e0aac15781dd241e0ab411941dda3de1e6422784450832486c9278fd3212a1a2c85381dd1bee0ab432d41dda4fe192c1fb841f130e2534506891b13da07744d943f7930625144f0891313b226bc0eec2c50da203740ee42af9c2a08cc84a868b250238e2119ca15083e27a20cbd1ef0f361e8c4c2907f23de1e8c4a581ad0682084416285c50b9627e44fb8de7117220cc11940db821247bc3cd81970f462614497907f1296036c0d6c1ad13ee0ab615682ae81b70b148f787a3247a107420d85c513f21b449428a5d0d7624646f480db1362077616f8d96835b15fc4a5802b002e235c10491951339065e084819720fe04241558197035a0964157838d07ee17140ee8987129a0d041178f29133d07763568603083e260c4a289e105820d0410881dd0ae216321fbc109002e007c20c8aaf07e70184611436793be134448d42af9c2a172c3134197821247bc3cc841d0836483c4c589310556486c1de89e313de1b4c20f8a0f1c2a1ae44a790a71bd20d0410882c5123a26d40cb82df070220b46f741ad8212007c222808f037206b470a85d1013601f486b867e855b185c93a42ab883614549304215883230820d6c017003e026c04e807d00c2297485389650d72107c4b64113930e107c4c14109a3de1e541f2801f088a482c9198113021226dc385919d011e48cc1ed870b1b8e0de409d81310135042608991ef246648ac1f2920b0f2a1bec1c081ad245206d408483f306820ce490a89a501a2418c1828a1121ae25cc932860314da09346684109a3de0ab491581b506c60f9491982af2416107420c82151b0e0f7c0848973057220f4726807e821347bc91983e507be482c227843d04b2499415c8f87056e01fc006867d063e18b491f8108842b0ab491581b505be24cc1df83e5083a111420c8a6d0d6625cc12682c106ce219c4348865108621e41fb82ab041e08542df92128557208c0b282aa855b48ac0da8933077e48cc1f2920b088a18c43258651242629b410a86b312e60934160836710820ab2359c07d00b906b616f83e523de1e549159233055e044c49983bf24160d0c06d81ad10461acc32586512426085453646b3841e47bc20e84190b7e484c10a821314da488490a42afa3de482c20e84190da21b4c90989f10c9616fc29883290eed06b68f78795022624cc06d819706860e041df923307ca482c40a886710f637741fb81ad0ca241c415c851f246d06b691583e5003e1114536808f053606e45534113a3de48cc91583e524161e5420c83e1035248c4927853523d23e943188651136e27c49098a6d16021bec1c086b30226247c25d8a3513c9044e8f783e5241648ac919853507c23e949098215035a0384089819106d202044348ff11086485416282ae8d6708541f0853523de1e5492789b707020b7c9188651160210648f48fa516a627c40d48a510d6647bc3ca90ab13c9294605c80d301ae247c52889a501ba36820d6c3e1035a348284ac3e121294a168f787a313ba172c941c41f13ed4a0670a85d124ff283c20f89e2a4fb106c93dc6c9093949e691e89d713a61e044e15273a4e2275c3c589ca8f4749cc51287a3140949ce3cc879b13f93ab69398eaca46748cc3ca8789146549de360841b092942ce20e90b2a4eb107435c85cb0b3949c693887a30f1a282a904d275241227f293ac7a30f422882939d27314161e2450052738f421e3c5175271944e1e3c4fe526f8b9a0442936c9f70f422842935c4b713d949a626789e6a4cf133c4e751018056005c2e585d12201486e20d8419243549961ef86511079498e1f7800ca4c31aec24a525f883a16742d185cf21bd497625d89eea4b72884513877d144949663c38a209b770ea46dd5257889e1114733c3d11ccd49562fe896ca4a725dc4b9879112e149464b5894b130a26741178a04a49f14d4511521d883a106490e524d92a6284c8ca89a6a497283c3018a24a49310740158017022216741808202a48f491c9248a0b0efa2812924c7870f2628ca923ca2b145e1e045005245889e113420d832d07aa0f3c3888e189b0b107420c864d1b09490e6e389b6a483371c4ca523f8b2a165c00b801f0c2e01841db835101a20c2a91ed23d14661e3c502523d8f361e0c505523b9e52269a915d22b14561e845025239897227aa91bc08102dd48d626189bea46728bc3c18a2aa46347bc91587950f063f4c517522f889e10f42e885cf0c49487e917921f12a548be4a78355139548b625c89bca4571e543cd8a00a453247c3ca8910a44f26f4912c4b9137d488e0e18414a4430f7c41e521f8f22254290ec64b0b71373618f8dcc9c3b107420c89c71c3a250a90dc5310955486636b86ff1181299619c8a64a42f113c222901b06aa)) (q (ReplayFast.packedGroup 6 0x7544d1838f1c051e6e0708a988f2b14944fa469f86761a7a3c9c63514391df64768df90d9d1d7637086a28da70e2c1c089948d9f0d041dd83811f551aee1dd838107f10cde01a8336855f0c9c15746b387be46da2b8c3d50ae11ab62a492728d0f1ae492f465189963f7a313c0ab2305180e2f88c068b9709748a143498692420a29cc45d213112de0288bb885630e3458b41ad8f1a06b2084c0f70211037e1da8f968197037c065405585620152208c47d0a71016e234805a81f31c4c07c404d85ca01321fbc8bd220d0f1e0178686873310fc65c434780d244ca19bc27b1b250abe1908bae845f38c475b41ad8cc22da2084c037224103e61a3810901f247bc0d682af2422491c80d8e41069a104c1bd8337063e0f548db839912a225cc4c6822f13490e663c99250868f04248f781ad055e491c71f921085bf26dc4b9898d049a1042157c1ad021203e406e91ef083a005c00f8419055e0b7c1ea8347082a0d541ab8061073226346c385db18450e660d6810923de037416f83d501f210541a689a501b60d5490f833708260dec117904524a50d1e08491ef01ba06b415782df0f220d1c6e884c313dd0d1e8f7879109b6247216fca2f0f22289a157c1ad021203e406e844d0836111420c82af06aa406c71a8415145e0f4c89b84b307310abe0d6810901f20abc16f89511c820d5c26d890885bf0b7c1ab8e4085bf0f1c48f83471c82104c16f834d06f626344d2822f1c7e25ca1e3c349078e390420984db06f60d34487822f1c7e242a1e3c2df09b6243216fce41063e0f548db42af81ba0abc0d68a2f00f6042407c82df06ae10542b886c5099e27a2157c1ad01ba0abc51782330832136c49185f30733130c4fa42df89b6248a157c017003e042407c8e4106ae018471f90d7238906b60d682ab02120374157917f04650abe07c810903b70d648ec41ad82120d6407c80dd23de06b48ec81da84234a0c4ee41ad82120d6407c81ad1c820ab403d86d5021203e406e844f089a08cc4d486bb073247920d6c10906b203e415680dd035a121410841ad82120d6407c82ad01ba06b452e82119c8208ca0d6c10906b203e406e8211035a39044914211855a0d6435d83f713bd06b6084835901f23b4c156807b0daa03745378fe3118217148b5837b042206b47208a14842339044aa41ad867a3a1410882131311042606e80db23de107420d89d70212265c15782df13861e5c4e582ad035a0f1c4e289c712220cf420f89bd0d7637a472189ad12860e141098e8485bf0abc06d80dd13ae486c4df82ab096e26f2157c0db0836106415782df095626fa16fc0db0986273a16ac16b195d0abe06d91ef139e1e4c4e180dd13ae14c44df82af098e2442157c0db01ba275c8f789cf0f26270c29889bf12c648b2084c0db23de3ca44e787930212270a0ddc5f900fd042606d80dd13ae04244de89cf24364892084c41b01ae145493d40f981b606dc0dd91ef055e270c3cb89cb055a271407c810905bd03e606d81bb036e47bc15789c30f2e272c1e38195132e0b5407c43c7855a271452e82df883e26f207cc99723de1e5c4e5891101f213344de40f9855a271420d86bb093a390c05c80f912850b5606d81b7037647bc15789c30f2e272c15689c50d5a03744eb81ad138e113421e851d029204cc52e86bb1b1a244472189ad067a250c1c282d4855f06dc06d81bb055603744eb921b137e06fc4de84bb1221076e5138797141506ee06d81b723de06ec3c981b913850706281849c8377036c0db89ce81bb036c8f787550382491c16f925b055e1df44e781bb038603741cd841281bb104c1d591ef0efa26dc71a89a5070a0f1c35882dd0dea1b3c20d841912e6172c4c683d11b0a3b4c50c831f066e0d541ab81db056e254448f884d0c62084c47f875d10b2147c06e84b313e1172e8f7877d12e626dc4d28385078e1ac437a844d083a00a420c8ddf049a219c43288511206076c20a83d3126604ac2088e1f242e286431d8cd30eba058c65a441192e62694015801712a2080c15f8ce883b70cdc1aa82f303b625420ddc1c101b647bc157877d139e1d5492383a703750e661a683cf073210422c6c39923cd15c6227844d065a0f3c8f2436788362322157c36713ce07041578a2a86cf07041a9c4cf14550b7e3c2877f145507068f7835303820d9c15585710b1a45fc16f458da3de07041b382ab0efe0d4c8bf927e8ae3279c3bf89e286cf0d9c3bf878113f90d9e512878b1409070615681c114260d4c1ac841f1026279a0e0c2ad23de1e040e089f70556277c1b3905324d50d9e15682ab06cd07068f7878106a60d6420f81c1102627720e0c35306b21d54015801708320aac79489990ae207045578ed320fe3a4c2e288d1130625144f0863b03be33d22b8c2ab06b226641fbc02b002e007c20c907f1d26251403081df18290d4e3aa80db23de274c93c877f0556272c4de82ad1f11036e8f783e501b61d543c192792466483c15582ad0617279c16fc41f14250abe20c84db055e24820cbc53103b9036e0cb80db1456136c261892120a627ca157c5f303bb130c4f9419781b628cc8f7841d083610640cb8e150d7237dc15689531bd2286c3d18a2506820b4410989bb0da2486c85382df077627cc49080dd1ec1065e06d91ef1426065c3d182ab083e279a0cbc0db1466) (ReplayFast.packedGroup 6 0x176a182c6c7089e10f420e862b23be16740fc85da85bb1b5c3e380db0ebe1c2c4dd841d083216fc18f83f106fe00320ccca2b20b649a205dc07b01760f543da8da901f2066435482dc833302ec3da80f907aa36a40cc82dd9242136c515419981761ed41ea8da900f624444c484cf09b6244a05dc0bb0f66066406d419b8582327c0f04199837241e205dc49b0d7606641c58381017626944f689b681771aec24d819907160e041c680bb06f6066c48c41df83ee49ba0cdc07b116647bc20d81df0696066a0efc6d70f8e1c2c1fe81ff12bd066e108872909961c2c1ba8d8d003e11144b2807d077a260c04782c5128a0c14096809a83331aec0cd883300f6126c45986d7083a106c20c85070dee28044d282dd06720d6c4db870b1bd20f6c3628a1106d21be41a4819910f621dc4288a6503c2077c2c4897312a21a041cf83bd1c3e140c1ba898d1432360449983c9123d0da61ed870b09360efc1b4419987f606641b4cf9912650d6e19c83bb0df6127450886f906921c8c84890610b12140c4b98a6500fa2134427886310f20da478083fa86930ce447c88fd10a237e453283fb069207540ef8195123e0d6c4a846f9867202e4069908f123e213c43c8348893b0eec8f7807b083a106c36286a307fa0754532884f0fc621e447e83492122247c28180d309391bde0cd807b093622cc37b8d9912311bde28386bb033620cc03d849b116647bc36b841d08362394476884f114e37e437b86c51bd21a8c37983fd0e4a07542818a65093a26744ca80d307760d2448746f791ca126c28384850d76066c419807b116602ec37b84d5114e213c20c89f7133a0784532896b0b1201f439186fb0df226c47fa839f18a11bde453884f106601ec45986610e4a1a0437b898514ca13544ce498597aa373c8564507a32e141c10884d5130d141e24d86bb0336465c419850711f2214448c8339091a0bd248cc99d09aa2692283c07b093622cc35d819b0176465c28386810bf224644c284c91339261687c84c91401141e283848f14022a944ce491983aa20cc9378919133a24fc28382cb058a42444ad897b077a265248cc4bf1402254428382cb058a3e8c4b9898d077a26da1fed0cf0cee46920cdc19b07fa208e10884c9232d1ca64d7841f13650ff620d834b8d920ff21a4c34b1475066e03d849b11661b5c3e3870b0de61b1c35d80bb0692066c0688f8b20c60ec44a882cb12e5066e4db83bb14021b1c20d891f0696066c1fd8879114e36441fe89e4869301ec459834909b61ca23d3c06118411ca626a891886931b5c3e386f301a2418c39488f911ce13541a4894a8e531a9c392850324fa12fa35dc07b093622cc8f787a7078502ee05d849b938613544e743fd81ae126a1dec70b1b8e41b4547917c817701ec20e841b077a065445991ef0f4e208c5008a05068a1a9c05d89e913ee1b3420f88ed13ba37e435d89b11bd21b244ce838b0e523aa44a589850432436205dca0123de1e9c50286a7068a01ec36b83fd0d9a277447288ed109e37e435d89b10e160f6c3e3899d071602ec1fc8ea912320efc4c2892f011a047c83b4823877a066426a88231265064600b801f0cee173403f809d0322038403049e98cea34b2459d22b2432244435f926d083e27743d089e4877b01ec4f48a01077a0ff425f46a98d7e48621feca01068a107420d89110d8a48ac5028de90d4e26c43668e0d0d750ef6500834500f627dc20f86a913ba244491583fd0d9a0c541de88e3130a22cc6c28de713f127b636b841d08361c2c6f487c70d9226224f4c4d509ae47fc829891e9047208c8ff491580f61eb448a80da938f113c21e805f037a3a0c04e809f00fe0a2431549c5838626d61d784128b8f106c36285c6931327944c3c41f142125c620f891a92db1adc90c831b20a1259e17286c30d45258e37f86b71e0d12d607692770969255665b83651a0d254e4d2838912e525364b989650972259a498c41d0c26168a491d2091386273c3ce89ca923b0ed470846ad8d5a49c44e144bf897e465c82984cb24711e2e48e878b0f0a280248ed25913f9245635b921892231b0490c47938f0a1e7450545b9883a10642bd85b88c6f18dc3c98a268c6f18dc31d8a16921b34b47fc8d70921726143e58980921307fc4214903889e10f431283f10c55070607c877b089e10f420d85f90c4a16540e0868090d3113c21e862b2491219e509899f071627122bdc44f002e009400f8445005210642de857b0cb1219607c877b10ca17f45088e03133d21964d18e03144121664ad8e0312e5210e20e91dc8f8f107420d82e521fd1b4e6e386518da647e2263ca111236131c4f642a985520a8c14e8c7485530aa463c44cd883a10648fd42a98552341a25fd197097e134c2668a00897f2464328891e896b12fc48a84b5122512fe25f84b50982277225fc9eb099a276225dc7c70f6a03b425f84bb13d613644f844bf9232247c25f891481db113420d8445083212ac73880ed0a852106729895a86970d2c1a189ce90671ac435389a48977131c2608a00896b12ec25a8918905b086485d43c394561354502424d849a0f0a1fec34507fa21ec47386cd0d4e1aa450948238836106469d40db81b603e44e940dd81f2037451945ff8bfe25dc92a89708bff492c30085ff14251e8e512844f087a18ac4b881112166))) (q (q (ReplayFast.packedGroup 6 0x19dc8ea830723ee1f2c25f4307883e1a9c37a83450d9a2394453908b00fa259210cc3071311078620c8d4a83332624089819923de1efc25f4199817608cc4c4877b0f121e1c8fb89c50421044e05d82331312113c222927f0f0a044c0cc91f7068a0f0410c863116921974183841f2362238c47288ff109e1d6437986fd041e1ca44cc83a103c2259210cc0bb0466262493f81970b72133c20c89e10c6635620ccc989022602ec119927f0f0a47bc3e184be832f177426685d28227262493f844f087a1064312830b0226174c19f411393120c2c35380bb04661bd493f878523de1f343e785b90bba0d54266863124ae385c1bd84cf13be17f439188f911e6239c47f91b1061e1aba05dc0bb032e066410c898902260c2c93f8419089e10f4312833f9aae17f4183c4cf13bd044e19f81970432262405d927f03321b5c20e841b083217742e98d87099a18c4183877b0f6e1d7c8fb834502260b245e586a30d4a19ba1a0c97112250cfe0cb88230433065c22780bb087a066431281dd0432066405d921123de0cfc0cb87d707aa271c1a08a1109b6246a1a0c341032e02ec0cc85ff0dae086490891ef0bee107420d833f237e174c266875f0d461b243eb83d50b1221941bd82468683066410c83c2867f065c05d8419067317746a642198332065c05d8219060f036c1ea922301b603e4015801706aa0d3455485dd24990bd65e985dc843302ec0cb8199089e10f4312841d0832353461085dd0ba608fc11c805f0b7e1d9478b81dd098e162427541dd8832353a0e0c1dd145506660e0821903821ea48f78199032e02ec93f879f131107060cc83e5032e02ec36b841d0836248c8f781c10bee2444397800d06fa371c39441c18dae1bfc10781970832267c20f899917b624420ccc199038108662898910841f107420d89668383065c05d844f087a28844c489cf12220f543d5831b179647bc334840f075a18a45fc4199832e02ec2fb891124fe47dc3d591ef0f3a08440e187ab0dae107420d856f0e6a104a0cbc1970bee1aa20cbc20f05ea065c2e389e4832f0bd4183837b0176066410781972416106c55281c101723c844f341c181760664107819724160c1c1bd82f506720cfc20e8d991c062a9447288ed03aa02e44538df90682070410c85a306921b144f1434186f615fc227843d022217e431582890d023d0c63142199b3223b46fc88e5114e2a9405c8e0303aa107420c81c10b461b144c18d870bb608641a589131a0624ac0468e208383107420d85f90b2a07041a08de90df626ba19cc41d13a626f43628d991c062a9447281d50172229c2d181c10b410bd605d8199041e065c93380bb05ea133c51042f5833202ec1078197060e0d4c905835b099e0ce435a837b09a2247c1b4887b10f2214445382f5091e424434089b7073e0b721b4c34907f226341df89330a6a3bda1adc2c905a20b3c2678973131a254410c81f706b6017c817435b89a2247a1a5c1bf10010d261648ea8860f02ec0cc820f032e0c1c4e9800d06fa371c4dd4307832e0c1a18ac41b22490c1e17686d300190b76510860112e5065e3db80f914561edc07c81c307aa0bb4227843d05ba18ac183819723b50c1e20e868b234a167486f823d08290b763db81c32089083e10783c2848f2bb400b801f05b9083e05d921123de1f5c1ea8199002e007c1078a0113fa091c1838aed05b90c1e4b5838f0019091e1bd83ab073625ac4d88601156d083e05d820f09aa2882107c0bb033215fc26a820f001a0e14921420fa42247bc3eb84090756113c21e862b12e601fc8ea860102a2052c09d8ce31ac633146448ca702c2202a0ccc19901f2083c3db824712310b760db807d1d721f82123c0bb033203e410786d70f8e1d7c1d3834d0d8e107400b801f08320c1c48181f90b3a08bc19791bb0f4d083e0cc80f901761b5c18a8247132e1f1c385875f135a0b74182837f041d0b76363841d08320b72123c31503320d244d28199062a091c1a4c0f901761b5c20e84190f8e1b1c3af834905bb07fc1f882dd0b410d2636b87c70e1602ec182820f071a0e044af42dd863e0d3c117424783320c5405d8349048e1b4c07c877b05ba07dc6e389950df6472c1a0434992b60e34006424781f21dec1a286a70d9a10741a4893f03ee168412386c500be2664269890e8693268c4768df90d9e490218ac0bb033203e43bd837b0692268c4198997134a0d1436688ed1bf20d2c49f82d11f560c54475434b9346107420d834b0df626546f486c5099e26621a5c37b01f21dec1a085f90c02256c0fb8f6685bb26944d180f90ef6107420c893f0bb60b446c382dd12f50d261bd80bb041e0ec418243418d4e0d14843420f81f21b5c3e3875f0ef6107420c8d87099a083c4e58a211316253c16282dc841f03e436b87c70ebe133420c841d1b0e1c2c1078981131a25f449e877d1f59083e07c86d70f8e1d7c266820f05920b1c4a1420f8832107407c86d70f8e1d7c2df820f099a1d84393870b068248d44e7434181f21dec16e89b712a20d0441786ce85bb1a9c1a2900d0d99066605d86d7083228ac4d387c70332036c90589d30ec21d8c3af82dd06921c9c0ee434986f628ac1a286c7144a107450d8305121207fc2fc85a10bb620f44c782c90c6a3aa446a866c85bb1b1c20e82dd060a07fc1f885a1069e) (ReplayFast.packedGroup 6 0x106c20c83151ce207043e1828d04ce0b2c4a641c1889a11142a3830f17d90666088822f004a065c08980bb089a107422285c306960dfc12090d505ba1afc2d1873b062a0c140e0819901da103429e81e08383017c00b802901b21cec222844f0cb21f0c0e08aa1179622344f189bd059e25920e0c30503721f0c395873b0ef6113422286db066615a42a38be9205a0dcc1a4836703810c16196832315410b76012811302220dfc120844f017608bc0cb843d0c560c141ad86c506560b721bfc34b022600940cb80bb213a0d6c20e86bf0b4610645b78b6d15410d6e3e787cd06aa385a1a5c111083208fc6104349937a123c12643058f9e1f3470b83230ae104461178025032e044c05d844f087a107401580170b720d243e787cd0c560c140e1859d0222374c101839b06aa103419583cf1ca60d9c4d24349832e044c20e84190d7e16741a58bdb15410b760ee836705b9099e1338944851b489c4e7422f822608bc310802500fa0a42133c9510972251a123c945137a0b144c1422f804a065c08980bb0f9e1f340e18267045e3ae40fb8323248a0a32117c0250176065c3e787cd060e099c20c822f24ae091a183c31f0652385a163c44f083a111420c90011d06197470d42678176065c3e787cd038600940898017003e0d24183806120023a0c16383230ae21b1413342c78af616e45178a21143225444c68633058e34d2183c3551d7207dc8f142678f9e1f340e18017003e0184741832b06cd00960cb811301760c1c3e78025075608a43e7837b0ef615fc227843d088a18ac1bf86a50d8e1b141cd81110b8619641d083ad04ce278c5128a271346262c55286370796297a133c37b0ef6099c50d8a1d13420d6c4b74267889e111432c843d0c560dec3bd83b113ce28cc4c78977134e108431982c31c060ea41338d0a876311142278659076218cc1d48601099e25921d8c445089e19644c889790c6e18041618d36875b01fc41643a98832356a1d0ca2b145e288450c82dd0dea18cc391866b11f50e6e36381d50b3210f4227862b0ef6106442c8d5705ba1e8c7018601134d0b7616e8a2a86ff10f4227862b083a111420c91df0b3a07540fc85c310b219641cd8e03145628bc5108a1905ba0dfa1cdc445089e196420c89a71352268c4d0860106ff18cc6ad4025860e044c1bf85f700490dfe20e86891c6216842ce828510d100960cb80bb060e1f3c1d5819701760c1c3e784070802044c227843d083a106c4348eeb0bb6009442191df0d8a0e6c20d843d1dd6113c20e844508320dfc19785bf0cba01fc15a437f84460dd616f83678836106426784c31ce227621adc6f50c021aaa012c025003e00a42c690de860f02ec0cb83af0332044c35f841d0e7a16742d1873d002e007c20c8307037e376c610430780fe475404e8283047e0d6a0cbc1130176107400f844523de037435f8197241a0c1c0e1836706ea480c1aa922308260cb41e98a9f011e02748af85a286eb02ec8f78197241a0c1c0e183670226037435f841d002e007c20c83750b42167431090df1b760cac8dd83f286eb47bc183920d0386037471884130d7e10740158017075a0ea454f8dea86cf0c6c1918414832f044c05d80dd0d7e107430989310b3a17340cb83670e9d0da600b801f23aa2d7c8c84367923a0d6e1d990de832f02ec06e8517032d0d4e71e90c8832f044c05d80dd0d7e184c498807b23c201fc36c8196869710645f04197817647bc75680dd089a107420d8445032e1cd429e841303c306bc18781e0869310646114197a3de065c183c78b145e1e4c5134197889a107420d8445083201ec39a8413035e150c25983210656103a089c113032e146c93b41c192a60702126c9cf135a265c8fa8aa48333248c3ea91ee832f46fc0cc80bb01ba044c22684450832065c3e687d10cee01fc183824d0be60d1629e879b0673352c187c30f14161e5449b430f861e24bc291892c861f149c29589ea849b0d1405d80dd032e1f440cc8307049a1004006430781ba1024006424d817603740cb87d10f9a19dc1aa811323aa10340a8814b092d070650c8a2f131a25cc12689b6832f02ec06e844f087a11140e087cb0c4a17740cb807f1c1e19720e0c0bb01ba044c3e78677033206e48ea81c10abe125c10cc14b0019070628a8568833302ec06e8113089a106c222841906f6066418787cf03820d1410c8307237e19dc33a823f048201fc8168f3523560cac1eb8d95226e19446a58a3313e614ac49a43078176037418787cf033207041a2841d0832387c11483070226234419c8d731a5a336c1f58e1d13ae18ec4c04339843215241bd84190cee08fc120807f1e6a219c0ee8c7d0b1233bc67f82a30672263a1a2c017003e0cfe20c87a6838302ec06e830f0f9e0c1c2a481130056005c20c83670be6219c6a68c210cee19d403f805f03ba31f410485d90b12361467781c106720a8c67f433992160e2c4bd430f860e06641bd80bb01ba113c21e84190f96189403f830f013a017c19c430f8176107400b801f083201fc04e806106aa103419483d124ae065c2df8d73121a18dc4c5430786f602ec06e81130f9a1f4425d8aed01a60cac6c442198832353404e867700fd066605d80dd037206dc3e841139312044c41181bf09b60d02089c0bb0466044c0cc80dd0ef60c2c4c48219237e)) (q (ReplayFast.packedGroup 6 0x21b2182c30524c634ca199c4ef08de08ca0f2c00b03c90cb62368b4b1cc10c5614e8f9a8037004c00d42df88da093c16f430f886e0942185c2ef091603dc060430587d63e4a16fc46d169236cc11942dd8e8e18920fec65d011a466200bc01703f90b1e00b882881cf005c07340ef802e03ba071c01701c50aee00b8a86855b005c6da42ab802e1092152c0171e8d013600b804c852b005c8b34293802e3cfa146c01710d509f600b8d9e84cf005c3904263802e402a127c0170e01093600b8f70848f005c6d74241802e127a0fdc01703f508ce00b8456819f005c06741f5802e07d2016c017005908be3b28568844b0a147ff421d8b9604e4657421184c63b6a0edc0170ce211646da844703b505ae2b7853e823b0a6c1b284ed02d63cec3fa880d106e084408e42158bd60a7412e904709ce002c76f42118016093a107c70f06ed0786240901083bf227c0eec8810181070600b85ed08ba36d4338847100d6459c0e084470b56473478d91b519ad014e7bb805283b70a2c7a641c1802e17b4238806d08b22ed478f419982be060c0758cae832f1a3c28041918e563c7208fc207040a073c36486a2809f17ac14e885f009d044e5448076822311f423f8f450b75043e3628e9e81ff12242468c98818f35242a58d4a8183031c00180c081f312a487340ed869e07e486a40e1886a026a06fcdcd2175037600b821f044a00b206dc01707be087202ec7a5057500ae5a887d680530e2c0874025836e0eac3e04017802e00aa00fc3211d19005e02e84191842009400b801f005201841ae86b70daa17dc46080e10dd900a60148025089a106c2228419218a06ac07f85431ce20ce202ec02512da00ae0148025002e106c00f802b01b6085404b81b1037201848df86e1047e173c91785d103ba17fc14a89d50422135c1a0402b836e00a601280290056044c014805d004a1adc227843d01be03b437f89150c52037428d874881db037c01286b701da00a48f78017003e03e4721833e81f3009408882ab0d59037e01480ed004a005c00f84191c2a1e9a02ed1ef004a0ed420980df00ba1884156874f0e96145c35640df876a47bc155901f0a361bfc3dc86ac80bb0ed420980250d6e47bc8fb80f92432017406f811081f32ea45e540ed805203e4012835f14ba1bb401286b70d720c2a06ed1ef004a1b5406d89150d6e083c90c868717962fe4334927e80bb03748f7823304221e3c4da91f68053106401291bf1842005c00f8bdb00ba106c36a843d235a07740c8806100fe107437086a323aa00a407687b10f5a1d7c2ff86870572409406888c902a22e0c1238d2481db00948df84191842005c00f8bdb00ba106c36a843d235a07740c8806120a6107437086a3089e113438880ed0f8a17fc343839d204903b62268445083214f40768d4b023e0c3a014c419004a46fc6108017003e2f6c02e841b0daa10f48d681dd0322018420e86e10d461b9c22680290f4a1eec38280ed025604d486441918836009436a841d0dc21a8c2e7805f0ba217fc3d280e18f761cb425a405d804a1b5420c8bdb237e308400b801f00fa06440cb805d00c2026c917807e80bb070401291bf08321b545ed841d08361b84351807d0322065c227844d03320e7c38887610ec61b9c222805d2192038409b818c8383106420d8025237e1b545ed841d0dc21a8c03e8191032e113c2268199073e1c443b084ab1a961d7c3d687af075630843738017003e475404d922f011a01847c3810d01a634940e081db138626fc292892883b70b444f184c913f907064a589470a4a24920ccc07d03220a2a0cbc41d08362a843978292832301f401286d508322f6c20e841b237e1b84351843d23aa06262cb8602821f1ac45328b4f0e4503b62268445083203b403f810e822741ec0124111a3ee49fc3c68232821f14f46a5818b061d00ae06e81db01b5009620e8017003e044c012810f0d7e184c2ce85cd0056085405dcfa100c100ae0158215004a065c089810f0c26107435f859d0b9a1efc05d8017003e106403081ab01da47f419c402b804a044c0878613083a1afc2ce85cd126200ac00b820300fa4752087c0250226043c30b81df0226043c0128617032e02ec00b801f0832308403f806102221f4403e83688223414c226844508321f2c0de8344821f00940cb81130176113400b801f088a106408781110fa2353461085cd0cee018403f836920a606fc0a8856902962ae42a34111821e00940cb87cb0812100405d844d088a03b429e8025032e044c20c8d4d1a960644187410f804a01ec0cb8113022206243e5900115da06f41958571079e043c8dd86c5097e0b7a0c4c11120a600940cb81130176113422284190fa206fc6a685cd0cee0da403f81dd0b8e06242a38569029a2f241468267129a0b2c006802b002e080c677827d129906260df877b01c206642af81c10312313c0ab83d9017209340068b1b108107060708135023e043418f83511c420dd20ccd04d0ad104460128113002e007c20c8d4d184217340304025832e02ec227843d002e007c012822f022206642ed81c10f9e1f3431581c3058e01848e241c1833208bc01281130d7e070486f8017003e10646108a1f00c1070608881990bb638c41178197022602ec227841d088a1064152873b060a2a841928bcb0b7e197415a808d064e) (ReplayFast.packedGroup 6 0x1c04542638bda19c45a484590466098c7e6834084f714ec21741db84f60244275827b00da115c14a81db1f4e35a42f985cd0bea40f43f6881d0fd62214019827b08ae144c0ed8fa71986058c05485cf1ae9115e27581db1f4e35842f985cd03b6115c261903d0fda36dc7d38bd11985115e2f985cd03b609ec2fa845709d6012c2e881c5032a3e9c138903d0fde1fb43ef8db71ac2307c6b48183119a3cbc68c44578be617342fa81db04f613ac7d38d61207a1fb46db87ef0fbe09c40ca8fa70bee35a40c184571a3117de81e87ed1b6e2dfc65245f58986076a2f9c3b503b517c60e98e548b9b076c7d3827b012a3382261cfa71a59076e13d8bdb0986076c6a644c399e609ec62a80311a92025466c80730fda36dc2618bd11975130e62a8d25006209c46a4809519b201cc3f68db70fde1f7c2618d4b0306343c22bcbbb038e0a5c22b44c38062352404a8cd900e61fb46db8c1e89030f94447427b890209ec8a785cd00d6054414a800d0be231cc67c84c319dd17c62e6827b0902453c7d38cc300d60a540a8800d190e35a4696826f023a346213dc4811f4e358424085ed0be201ac22e8ecb09be09ec7d38c871a5a17cc66181610ab23a447d888a5194a20840a58433001917ce7d38d2d08ba04ec152800d1ad205a42a78433103239cc85145f189023e9c6b085f104f612047d38cfb18c6330c01c910300e517c62408fa71ac209ec2408fa708d201442fc8cfb17e22fd4631803900e61fac3f68885112e20746db84890ab23a44211850f09ca138c2c5858510ea395472b88f9094217c42658ca48be315642f880f722121c8a2f8c2ef091603dc7a0427b890209ec2edcfa719c1176640c8817101a1fcc61f45d1807a111a2d1c4fb2332371c5d044cb807a074c223448184f6353463e809b00d6120414a8d0f18fa352c2318cd902d2349414d80890fee053440e902b19391206692845d00d633645ef8bdb0bda3524240846d048e08cc65d84f70ab212242658f031a1e0964144889b053640dc00644819a92349422e8d4b09c2168c006814b0512120464e45a39a9233646a5854f02d210cc40c8e730b45173e1a0857f1eb50e6e1cd82d28b9b09ec04d45c78ab2170e07b85048b7f0c7c206427b812e09ea266ccef18f2312c6958c97099a32da2ddcecf114244e2255cd331a522e7c695427b8b76052413d43b59f4e318a13dc4ab0b76453c7d38c6319f6003413d8c8719863f543f38dad1ad20a548a2837105160ed468c45bb8b7612ac7d385bf18c633ec7d38d2d1ac235d413884890aae04c483e8cc28b7f3e9c2b88c6319f63e9c6968d611ad209c424484e10a963fd22ddc00d09563e9c2dd8c6319f635846ba84890aae1c6c87645bb801a12ac7d3846900a217b43398b4918c633ec5f98d6104f6122403b87ed1b6e395c02d90a31ad223742548cc30816139c7798ecc8b7305dc02c45a189c23f1225dd119066912ae2d08d4d18fa052462a85ed0ce2349425584bb0b72352a25dcd25051612ea2dcc0770fce04cc6d68cba8b4335342d08cf28b570a2c22045a198aa349413880770fda36dc0188d490912168400685ab1aa6155c098907d1975168e2d18d488b573154692827100ee1fb46db85710b47428c6a545a18912428c6a585a11e4e354a2d0c6710bda23748b78cbb052e061c687459d864212b22ccc29b18850e662f6846d073208ca2cac033030d039e07383348b1b34548118d168af710242b345718ce61cf45a3452b850a436a293c6230a4b093c6fd45238e661402290c4e71ff5144e22c84f50559141e13d8cee89a33ca48de44cf806200bc64944cd84f601e2265c3151c323bfa263c7f7103a40aa261c4211962047467542d582d20b52255c25904ea12aa25fc4590c4a18e428e44bba28a17b422c824702920dc4006824d22e6257474b83ed1c66258225ccf2503b512d622c82ad09e60d0433985930b362f12259c2691a0d12ae82a800c893f2e745cc86a2893b05f446d449b887e1892240c48f0ce23e7c77f87130afe3eca22bc8ab04a10da61b49012889f097c68c41a187ea0b6406481a0889b09c412f8cea82ff05fc0c091cf1d8243c486d444780de02b401644458f523e7221ed1a10cb5065e12781970e9910d6006830522563352212c481016d108612e826f19d5107668a825d1a510b1e15682c72185106e12d8c42883311742f686731f9e1cac8c08b490c52404427e8156880331e463a825d00190ec663283b118d10ff61428efe81bb03742df43fb8fd220dc53e43f99e5239147b140c38afe030a1f9c74716f10f6e2498f7a879f1dec2b643cb850a3b621e4c5ed0ce619621e1c28507610d0622c867306810f067c8873705bd0ef62738ec48027004c7eb43518be20d421ddc6771ffd0ed61b2895c876319cc7fb43ad89e608ca1d5cd9d10110ea633b8f7487431cac3e742818e3e456c140439b84520b44814806086ff148442d43758bda29da1b4c7f90536462a1b3c76f0cb90d6e2f6831508da18b411983b30e8613dc8e3820a862b11b418a435189f208ca1a5c46f21990d2615f8b04868b057c0d0431589f217d411940c38ffe20dc18a8005800a030a16ec1cd21b1076e23884590bda19c41568b4903b63f3416e4119901a20dc08c43418bda3c620e0c5ed0ce207042388b48867f0fac88f4339853a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76a026c0ad1afe0132092c7d30fae1d9c712404d815a11a42f6804d02ba056c0db81b900de0cc4092861b0c320a94765824f024e28dc80f874d0d6e00342a882270b463fa4319422795ae2b441be8ade824b02b40ad806f02ba069402681d10bda30a401f8051012a089c092823b1e9a2a741058027084d049603785ed0c4604940fa4331815a056c037815d037206940db804d03a245d42f68673117a1cdc39588dd066200fc02880951dca395c7148a29084d0cc60ae81b9036e19cc45e81a502b607448ba85ed0132098c2bb8bf3151902c62558c4a809b02b423481d11852014407883310ce605740ad8e33034a06e4113823b1caa193432580b1206201343788120809b01bc01f81e9009a00b409183e2824315440904125824a3b2a30ec0e9005904a603b8c68816301bc03d846900a203c430e81f51e8a04a405883e321e1089e11381d0866330a402881d1007e02b42f686250882110c21f8e4f066202540ad81a50372109c31a815b016211a402880f1002643c472b88db1451109e2348ed70256371c2f9865d06de0ad21b9c1d1044e30a2198c0ad02b9098e234851316ed089e02881ed807e01820d5cdc713720dc207dcb5901f62d743cf8b3881f71e643cb8791166d02b6234822700f602b40f6805b084e03ec080809903562dda0f6c227066202b40f6861908d219cc6fd824f0e061bfc30d88d7037238cc0d286490a8615442d1896883db089c339833111ae0744056807b008645d406680d7034a06e41b9805103da4384131802c8c6f2a4c54d8ab310fa2ad20f6c46901e20c0c02181ed002e474426985511ede3a3c2a144d393b627fc26989168c6b07cc03046339a0e09a462646038966312a2d2c469094613dc217864b0a8d126e2a8860486630cc419580ad093604b402882270ce611a471981a50372395472b864d0c960f8c10783770a861a6c25645a39a66351c56a8c4682430604090440f9ade33246468d1f1022359a201c99b0052280a198c1d1015a126c09685ed0662089c339807b06e2100c11d90f1081e40540288469034a06e472a8e570c4e192c8d182b11b9216942a881811a8d100e080840289f313e4886449b815a089c1b9c46906e6026213dc4690c9609ea1b9c0571fa23c32056c1d1013e0144056804302b203442e8826383d201820c0caf922462d743c18b3681e31b6c43840ad815a03c45bb809a8243098c6a340f1815a05640c0809a815b17b40e880430662027c028822700f6056403780ad0ba23b5c00a80d30242100c0fa90f101e23724360837321c62e82201c0431d8d0486113807b03a2027c2f680430662056403780ad1dae0484765861d040a08ec0ed433188d22e2c19842478b46091a1d0c3a11e3a1f3a113c1d1185211a42f6822700a2144c46780430136040420180cd0935100e61480510bda11a41138513119e026c0dc832b1cae100c23b84ad05621dbc8cc8624880730a402886031cae17b423482270a26233c04d81b9063a100c08081d100860364514876f1b8a1bc404d81b9001a35d47f48d2c8c0730a402885ed08d2089c28988cf013604040e8804300c116962a8901f0c09089e614805103a217b40218227019a034424dc53700c1089e30181d108d217b45a48c290936025408081b70b4a189c11390f10d2a3962113c04321e608247ec81cd056a0cd41ba82268b4b126c0dc81b703a2010c23485ed169230a404a810100a245d43198235056a395c69f9193145243c406c85a5094e37242fe87748c67126c0e88043185218860808ec68c07069424d44d995ae290c26c8ada893707440218c2900a211a42f68b4902b201bc05685d122923b5c00a86030935181630291a9165d1816302838b070a2c9a302cb1907022c7224dc15900de452405684690bda2d248ba8dc90be6126a301c15900de07440218c29229211a42f68b49015a3b5c028809b1cba3b02300c513169218141b785f2893718145d086c1093517fe2de82b50cb917f63eb875f1e3917de08080608a6f07a40f9802d088618a2225c44b0cb9100e201913107aa34fa289c3e107ba197227ecc691ace3d0c655445781ca12da078cb8901e110f630f905f1c16093c0118202871f1d942b187d4871b12a42144389894e10a2158c6c1171108868bb8dd516ae1e2459a41ad84422b341588b2107062caa0d3cb43034e2d8c0d687911689098e131838d164a0e2459c438d871e0e3458e426395a22bd41c58ade802b005480a8e7c84430f9458d8acc83b743447a78e5683a3076c289845d00d617b42348f4503a20a5427884570ce216bc66b8ded087a098a0e8c51308ae01ac22e8f4503a214dc02b822083a319c423485ed0b5e37b4035845d1e8a13ec27e81d1087b0c9c1928adc83a310f40e88220887b01ac22e8f4500ae10f429b45f58e861a8a110c06b08ba3d1423485ed1cbe19c411041d180d611747a284fd09fe11a42f686710b5e2d247558e1903a247320cbc673032d17ce6e389b906e5074639b81d11c51173e2f6867311be389a21ec06b08ba3d1427e84ff171619c470c807d1e9908862d78537044210f229bc4690b5e335c21787090a6d16d63148e0b172515f621e832f095a44620e8c4690b6a15f40e8843c8a27144c0edc1db1841173602d843c8a27076c28980988a7738a47a245139202115e0ed8c288117) (ReplayFast.packedGroup 6 0x9c86e856703a230a4234809500520a1401390dd0bda0c7c31580e70e660c8c3ba85fe863f07440148285004e437461485510b3602ec37581d50bf2184c18f81f903d60edc5118181068627045018a090dea100a1a1cf450e1e034218fc61303a200a4142802721ba30a42a8859b01761bac04b857f002209040c082f685f70bfc02642f7828213f2008c969138225240088342824b0a1410183b700460de43878f44824711a402880f100b6367403040e783a200a4142802721ba30a42a8859b08d202ec375805101e217b431587332022039c0f580d113f625a44e089c9059e34ca073c029004e074414290dd1852166c23480bb0dd601442bf80e713923b8a073c097024902ee6e18104804f07442cd846918520144078803f0bda110c21f86150c3e393c01380e7037229e42b787650b7a048c377822f1cce0bdc05d41239852039c0e880290886185430f803f00a2393c0dc856f063a101c117835f0175041611d82f9080a041c1b040e79852009c0e8802901ce04140914155871a0cd2091c1d1007e0144727846901e2048a093d01106da43c2091c61508ba10fc23481d10bda026c0fe876b2022128c88c8f770a7d04160e880291852009c073803f00a2393c30f845d0b3611a4078828522ea0c7c18e823b20860be408283b70246005409b913c82470edc24b8df102aa46647fe8de881cf00fc0288e4f087e110c23480f10ae2127417d8dc30ed6404425191190a7e3674073817721e20cd42028360804f00a401381230af615a2091c1d10b36048c61486ef0bda11a430a80271cce00fc0288e4f0c3e110c0788447082a1f34093875f039a404419a84a7096d111e0e88c290bda11a430a80271cce00fc0288e4f088606f405d41fb828243aa091c02703a230a4028803f047604161ab8060804f0744614803f00a2393c30f8615087e110c2cd846901e200a408286ef0246159c2b487cf0282049c3af8767092e009c0e690111eba0cd2091c1d10b3604140148c290dde00fc0288e4f0c3e185422e844308d203c414285ed0fae111c22b81f9046a07ec1db81231446055432e80ab1efa421222bc44703a2166c082802918521bbc30a861f0fae00fc0288e4f088611a407882850bda0dcc22b82ff01fa405c1db8335144626e222bc03f021a115c071444783a2166c0828c290dde185430f87d70aa203ec22e84430afe0144234812503f607b65148428824b07b408084fc820b04140dc8568820b0744614861f04760c7c190803f00a2393c30a846901e20494082443d966a2bc41658ab0820b074461480290c3e0be411d861508ba15fc2a88dc301f60d8408284fc824b04940304425966e380c58e44198bda2d2422083b18e8629ea1ccc6a3094610a21a1c2cb1a6509ee289876f0a8d006623484a309ee14fc765853d003209ea163cb8b058d0c5627b908086070d54295420191ae372c10240e785f207c410080e685f7185421f84690bda16f48cc865d1d463882172c11108510a9687b8ce6841f03a421441ef8aaa153466e419b85a22b7a008c011004644440c7419795e6298c5888b55166e2c8c1a1819a83170f645bb4157a3d60ec2093c75f0ece40447a7802d016611fc25d402983a245d423485ed005201ac22e82871e8a30a40289159012e03c409382a5073213dc18a81570b6a4044351853906061b04255805f1d75049e01481d11852025c8ac845d00d63d14020828722ea11a42f6818b0832055c719856b00de13fc093859b0b6a14e436186c11caa1544326800d044e065c12e8435054e2cc20cbc0ff165a341a0c5c1d10122025c8ac845d00d63d141438469026a083c0c5819703de3e7c7e782411c6611a402880f11caa016c72e864d07c63d4405d41ef88d201440788f45049e404423e8e56832f0a1c22e806b0bda14e40cb862883c334cc12e8c1a81a311a402880f1007e3b9401681e11e89013614684251e8900a6014804d0afe43aa05dc46900a203c401f80611cae07ac07790f0805300a405d86731c6502ee0148469185201440e885ed1cce06dc72e840c805300a461481d1009a4174028803f03e2111c0ff80bb0ce6184c06880cd01ae056401681b9031e134c2d18a4a817700a461481d1009a07e4028803f03e2111c23485ed035602ec17d81ff05ca11a407885ed1f3e2e4c221828d015e02ac80884f90e2228a43b684ba805330a40e8803f009a166c8ba81d50bda17e40f7843d0ce61854309806f02b206e48bd800d035a371c10783771d961bcc32485a312b225840148974887b07bc61481d1009a11a429d8101025a06e42fb85f30c3e10f47058e150e0a093c4e485a3199613622f9c4690bda06ac2f945f78a7630a404a810103a207bc80b846900a203c401f804d0bee1cac319901106462f2c77291ed16fa0ad44ab463380a200fc2cd80af01b22e2421445f78a7606e409681ef0fa636342f9c1ad001914ee0e88c2903de405c234805101e200fc02685ed02b2026c2e8827d04c607ac00a80d300c107be614805103a200fc02681f703de111c2fb81588937126c006422f8fae08bc3e7406f88d20144078806f1dca14ea2bbcdc70bfd14ee037853a8a4b192c72a424180a211a43258241085d12ae30d86190a4a08121b7c5f30e160dbc2de8692884f007c80e43319452395a0edcb29163e0e1459f40ad80b6)) (q (ReplayFast.packedGroup 6 0x2b406585a31a8e25d44b0838112b9032e0dc818e815b363483989d1015a34ca014c1d1185211a402880f1002211642f691751d5e3b2c27984f120220d043168ebf01c2453c014833103e900a622c84f300a203c427890110c5a00a407380170196006a073c5110d9500a6279805101e213c480880290de103862348c2900a203c40e8801108b245d42f683cb02a2166c75f82ad0292026a056c0ad01c224e4160893a81c30b2c1628956815b25844a082bf12fd017e73385fe80531a3c19082fd095a003c214401183a245d423485ed00520a14614803f00a203c400883c3178e017c056856f01c20c0c20a83d507a6399c08890310b4a17d2070c1d1078615bc01f8285178e11a402880f122ea03843b7811101ce1a8c251903a81cf0a141808743076e0f6481840e183a2038411d80ee81c3074401f8285178e473c234805101e214ac103802301c211a402880f1013642c40aa40e1850a2f1c22e835a815b17b40e880290022039c09283030786017c61484691da6041405683d301c104961d78538820b0a141d3820481cf00a4008805f1852039c0e88051050a11a472a8e57024a11f408281270c323d141568e4a824f17b4314826308ba026a082c1d1050a11043268104824b074401f8285178e11a402880f122ea106432683b1020b074401f8285178e11a402880f10bda14e404d80e102fe062c83483b681cf00a4008805f1852039c056c1d1007e0a145e3846900a203c4878823b22ea17b472a8e57015a129c20c864d01c201ac22e813b0a72148c7a240e783a200a41428c290022473c234805101e200fc5e3852b066a42941b9405f83a230a401f8029050a00445e383c308d2014407891750282017c24b8201020a039c07784690ede05f408886a309463c3a088c5ed0e660db427c40ef807e0a145e391cf08d20144078815480bf06dc0e8802900220f0c2b3805e81cf0c043a186ca80bf07440148011026205041e18551009a0744614803f08d2014401482850022017c0f480e7041e00b2073c3b321c1017e0e88c29007e00440148285078603bc69980e7009a025c5e3846900a203c48ba85f900be395c08887430e661a8c23b815700b1044661481d1007e00440148285041607141e1809701de34cc04a85f9076e0d8c0ab840e81df039c02681d1002230a407781e900a200fc23485ed1caa395c074802d0a6e192c32440ef809a30a402f8c2903a200a41428011239e00fc234805101e2025402680e701de082c011823b032a2f1c1bd91751caa395c09287430e661a8c25384770222085c30c83b9032e2ccc26d879f14c10496220864b030103be23482b507be08843268e5481cf0744026802900220f0c6e540599fce291a026c1d11852009e01f801983623b1a008cc29004e006400881d108d2014407885ed009a0b1c18a8e4b1d95004600c81d11852009c014828521ba11a42f6801100b208ec0f59203082a0f541e9865f16ee026c02882bb085101660e8802900320044614803f00b20cac18e83d316ee038c0288ebc81a30a940f7855b19bd02ee16a8f5f18e101660e88029050a30a401f8e2f004e43742cd801114de00642b5846900a203c471a841520860d5c0118f4500b24044037c47d08f2231202cc69b1b923422008c1d100520a140138019185200440fc81eb00b201bc71680d080df1ccc1b683b680b307440f584690bda016439986132196112c068405983a20a140f581f9076e38b41a1404da2b209f404d401183a200a4142802721ba00642b59175185200fc234805101e20dec2f68e2f1b86154402680110e66184c8088ded00b22724172405988d20144078803f1c5e40446e18d33087a01644e082cf12d1016601f917503aa3d14068811108f207c455182d1084900460e88029050a30a4013801921ba45d42cd803f00de370c026832b00b215442b580511f3e004405d82fb076d02ee23481d100520a1401390dd1e8a30a47cf82410656370c01f8e2f0032014407891750bda062c1eb836d0cbe404408884790176038e0a5809a817715ac08688c4809b07448ba859b007e01bc02c82851c5e11a402880f10bda01343998613219640442de8389066901360e891750b3600fc0378059050a43742a8856b00a23e7c092801105fe07c402680ef092e038c462405980a200fc1428469063a410c17c8023024a3d143998b670a0100660e88c290b36009c014828521ba02ec37580e700320ffc0938bf308d2014407885ed037a0c548788ecb02ee008402c412787fe0a1486e846900a203c401f85ed1c5e0c540a08ecb092e488c0d780211eda48042a1401983a245d42cd803f0afe11a402880f10032080c09386a10d3a2f2c1748be5177e050481a849e824f08d4234805101e202542f683151d96008409387330c264044251827b075614d42ff41278bda11a402880f1062a3b2c01081f9050a3e7c1db81b5035201642d2812684070a142f68e2f062a3b2c01080230406406424b8f6d20221ccc1af401983a20a148ba859b007e11a402880f10bda0c7c0fc823505ee01ec3098019062a0edc808849d1bd228e4254869285ef074401f846900a203c41428097063e07ac86e857f0bda18ac39980d113920bda18fc2850bda38bc18a8ecb0046080c18f8613003240441afc39d09f10c7e1d9862a81cf06dc0e88029050a) (ReplayFast.packedGroup 6 0x2b402f801117b619c42f68471169205f40e88597002e00541e18157047e02cc4b191bc816702b402f801117b619c42f68471169205f40e88157047e00542cb80950ad200fc1e188df20120f2469f87d50dce3f2411180fd1afd005600b80ad00be00445ed86710bda11c45a4817d03a2015403690090b2e055c01f823f012a034466c856b021e34fc15980b3009a0c1456f86230a4e093c1048eef002a0572059c733146e458200bc1d1015a164402f84710bda00445ed806d0ce22d240be80550b2e3ffc3128225087e031c46f81570096025411f822f0ad21b9c37087d3066a1d7c35180b3002e3d8c85080fd0301031e0e8805f015a19c411285ed1ffe0964238801117b62d240be9009018d017e05681d120123f1c056867103a2017c8de40c79a72031c6a9418b9716455a0bfc70d035505f60e084b882ef05ec0cc41558b2e0ff2093d1c11cf504960328afc81c301ec30640d38cce16da042c0650931017e042907b00bd031e0938d4880bf02140e880ad0b2e19c42f682250c4a10ec02f885702ae08fc2ee408583a202b40ab80850b2e19c411f85dd03a202b42cb85ed0ce21164312834102f9021605681d10ce2055c11f90090bda0554042846d0eca17fc063838f0135031e1ba846d03a202b42cb86711e9216440088bdb0dc2031c3dd872b1b663d92063c1d1015a40243388ecd013502160e880ad02ae165c338823f010a177205acd4b08c631f2042c155015a1b84373867103a2165c0ab823f07863d242c8900900222f6c2eb85b102ee0cac3b384b1024a1cac35180851c5202d40c0848301a6035c7b140858022074405690090b2e05541e1804d01c20044056867103a240240ab823f0b2e05541e18bdb1e921b9c2eb85b102ee1d9c092804d0e26021426f80770fce00cc0bf80c70a15021600880ad0ce207448048157047e165c0aa83c317b63d2437385d70b6205dc3b3832b0962049404d8dd7009a1644370872b0d46021408081818d7a125c0098482810b01dc3f387f3002202b40e8823f007e19c42f680610302011414b865d07c6117c0af808518f905de11f803f1f92367404d41258bda02b433881d10b2e05541e181570dce189421d81251f221b840089009009a08fc7a4803f0b222f6c69f85ff0fa61c4414b85690d4605dc0df818101c30384628418180ee1f9c3f98061008a31f457d8d4a82ef02d4300415583a202b42cb867102ae08fc2ee80ad03a2165c3388157047e3d2401f900900222f6c2f6817702aa258c6e38625087e3ca410481cd1ec6026c0df8d9d093a126a0bfcd55197a36b463f415583a202b40ab859702aa05f611f83f881c331646188c4101c231220aac1d1002202b42cb86710bda189421d85bd1a7e17fc842815503a202b40bb8f290aa2159c302800c82ef165c3388285024608920abc0111841055618e832b08da10fc13d84af0dd9049e6a58b9f18a904962bb81ab06560dba091cf291b5608f410241218ba20562082c4710bda399c04a810482232a041a48a9a821f3e741f083df177504162098303082903be00986cb22aa3e32070c11d186d0136026800c81970fb40ed404d809a31241348d04815b00446a6404d84ba09d462040298ace0482010c8d714de06b2008c1d10bda11a40088e5f0ce216bc6f6802100520c9448082b4805311a42d78cd70dfe19c42f68ded1692165c8ba8029055e1d9410685d51e521adc0078a8b0d4500a633884690bda16bc6f68cd71692165c72f91751f3a111453987ab227e17f411e820d094e3a22010c0111f4e2dcc00886710bda07442cb84690b5e335c6f68b4920123e9c8ba8021055e1d943b5820d0baa3ca4007842f09461b9402a80988043004433885ed03a2165c31284431ffe11a42d78cd71bda2d248ba80210ebe17342d7846900ae01542178a2903ea175437386e1066a129c351402188d216bc6f687750d361a2c2be84690b5e37b402b8055085e2b74514832103ea45b2008c011229e30a4014829500da00843a3804d17960ba45d291ed177e1654006404d88d200a4614805101e2004401087310e8207448ba839880432fcc0088029052a01b4035809b002211640e88029052a008c0108c29229e45d42f68149228a0dc427c84ef0ac214748a2846900a203c401f81b1034a16e476490f101ce043c104402983a230a401f8011229e00a41938323064a2f2c13e8ee517da2e945c791ed03260ad44934029805200440e8804d015a12d48b98287013502b62348c2900a203c40e8801108b245d42f68413079605442cd8ebf055a026a026c1b7005300a4036806b013630a4008804d03a200a401180e1007e02b4309861b0416081c1a78143153902b6008804d03a200a439d89ab0a2e27246ba404d805201ac036809b002230a4026867303a20d048b981f7007e15943e9876702450136014806b00da03840e8801108b217b404d80ad0c5a189402681f3019601b4035809b18520144008914f1cae06e46a3845308b214740a187530d160ddc74b8992819707444d580cb18510136014806d00d6013404d40e78a3a45c483240cb88d214944e840ad83a2166c01480e10022453c23485ed0dd202b40ff8617035627346a38ccb132502b60e8859b0dd230a4008914f08b23e7c0358469015a07e472a864b13a2168c6a3897512c20e2c4ac40ad80d6))) (q (q (ReplayFast.packedGroup 6 0x8c0068275173e018c0c0804f1a2905b60db8b40804704c401180630302013c68740238cce1d5c3bd801100ae11ac0c28f23052e41c40b68d150a9a008a0b6c6670bd605b20c2c0630302013c68a854d1f8a050464a404f8cce11840274181862213b465f417d802a025460e416d87f62bfa0b5c69715ed037e00a8011012a30b200ac01501be3184088c097184d037e00a80111ada34ac64280d3a2d2345a00ac01501a60444333875705521dec0088145001a0fb40aa907101be2d020aacb15223a2c1a088c01501df025c60e40d3802a004404b8c2c802b03bc3ab84610222199c00a80d302a9055e7ea8dbd152d0556154805518e9034e0778111002a199c23087570546034c62180558bd6015481f40b384ea02ca091c3471885034e151866708c21d5c1708271207a37043f787e7045a08ac51888cb0fe60b6406986411a1a0f9c36885750b5205b418c40158ef6048c5c7801518e5048e0918c3d22d233aa091c015170245a45df41118ef62f2c00a8cef189631e4077810585d6341a077c77b00222ffc6988c8b18ce00540198cff207a1f9c3f980ef020a043e0068d1d0536061c0998cc6820b004468e829b1e7603f609f8cc681df004481e87e70fe6359401084e11f8a32a4063c0c71a3903b66d68cc6818f0a6c79d812d198d02ce753807681632d6c88e8b34815b138454a4055a0421902011c56716b5006602a8d2c802b005400c806b08ba06e404b8287028a06dc09781471bae008c6a380ad0b2e22dc1278a370aa2078411340ad8032017e04b8c2880b3292c02c40238032051400a845d0022051c3a281b7050e06e4709805f0daa1adc0118f368033004400c806f804e34ca014c011004d008e2cb8dc2803300640a18099004608fc01440238032008c8de8029802200a202fd1770442017c3d0878f16c9017e110917716821e1c59e404d9d8e3532014cd191ae6321c63191691a59008e00a874701321af4011823f1be5008e36a8099007e0054008804d0b2e048c10486110046073c0148f1e809b1d043744019836e026400880151c260134080814100321adc3a68dab0dd23ca411e85971b923f62026c011002a384c026801880ab199c6b9404d813200fc00a80110d6e01342cb823f02460a148dc86230d7a1d341048703004608cc014c02908e5013683a80148053391476340279a3e31a46bd9169191900866b2854d1ad900662a885670441005600a8fff050e09640088019004e017a00cc011002a165c01084590c4a46bc7ff828704b200a4112809900320034026806f036e0fb459f8b410f0206e459a404d989231dc693863d1a09008600a8fff00220a1c12c822500aa0084026406f8cce3542026c05f009a0ae40e18d510cce0aa42a88b0e80ab00547ff828704b20894008802700aa017e62e8c811a26357202ac00d057201341f68d510cce0aa4583404d81620032013c01500433ffc14385970052026400cc0511f7200fc11f8061237a041c85c8d7c802b00640a381b70029007e22c845109e613c48088624802b009c6a98015004e351c00c80111852008412c801e8043014422c8683088218ac22a8021035a07b414640278032004401381a7139a1b5c3b8869b0d161a64133847308b200440d391af0c4a1ddc1948f0901320144125842c804f3534008804d01310086099870c803300646a6401f9af6323468f863d18d1006600a8195002217e400c845d03720a1c34b862b036e04bc220870d0b360ae400f81a7001a34cc0d680ed0aa218dc21e81110335007e010800c803306dc00f80990032009c11a81e70052004401f80511caa10a42bc862508860aaa00cc01f013200fc0fb8018809b370c0148dcb11ae00fc0288209082e1ba4378842f0d1e1672014c43b0891007e00a80110d0611042c9859b0132014400f8d831c7203b4217824b0051007e37485510ace03ec699843d0572044456f82c9158500560a28149050a11042bf81fa802301340e880ad0b22017c03685ed0ce200445ed800f002a1cdc16f8597003e40243b28471013e07f411f87bb2379013600880ad03a2165c338859117b6017c0078015003e40241e184710eca0f242f6804d16923e442e780550f923ae48de40558eca01542388e9b0f9e0cd42e48317013e00fc7e4401f8eca01b42f6856302f621248cc83c0802b003c056805f00222f6c33885ed08e22d240be81d120120054059856f02b2060c1234017847e3d8a00ac5ed015a19c402f800f009a00445ed8471169205f40e880550b22165c0aa82850832005400b843f003d013623882b306cd007e0c284a502d5005e2cb8335041a14aa00ac1d1015a055421f85970b2200445ed8671050a017c2388419044a003c2f68b4900aa05ec09191bd0ba608f400a876f0cae014a00ac4711a7e151c15984a50445003e056805f00222f6c33885ed08e22d240e885910b2e005473380170786003c39b872b0f861ef435180b3081a3a0c1aa834d040a188c03782ac801f02b40e8801117b6017c8048597002e0f0c02686710bda11c400a8e6707ca2d240be806d1ffe3e44059840d19b2007c75c83a506b2003c2b485cf1b8e1d7c89f808f013e063401f8ef101de12140638819068a154c6a540c78fd239cc03b8c591dce315a059c05f012a055a00bc011015a07442cb801500be19c40828c20802b) (ReplayFast.packedGroup 6 0x3d5c6b240d989c2069423181251b5a29d466381ff025a32a2057cc63022246440d9807f23aa35848a8819b00ee1fbc2a28da51c1212143f3805109c2070401e8101025a018405780ed034902be02d8e57048a0c841a780d9015e12b20e0c19b22a237640e041b3a322044401f82071f4e08fc763807f23aa04040df84970366317c63381ab0a9619945a641b384f201dc3f787e711961fcc0d981af08c207f40924207822201fc6318203990e080623185871a3107fe7a1848f0bf507f652a85291a1907ee53084db16ad07e6389848083ef0a6c68d41f5867e00bc715881883e7097c81941f19a9232ec8038d0e83df05a47b441ed9906063c68a41eb96f632920f4c0690bca078c42e41e788c6161c60c41e584ee07860a8800c83b7326c63a41c198d6070464a41d199ca3be46b241c188c6161a0dac58d192906960318c731916069481e41b39aca408c65441af98d6408c64141ab98be122c61a41a998d2323423185871a3d069e3b187d4834b11846d1419b84e609e461e419982c210ca0c7c3eb0bca0a6c1b48ea100122dc4423416d83ca42f2088cd6902da04440c7418584f219942f082a308ca2a440d98db114aa3434820863f0426403c02383cd063105b66138199031e34ac03f8c8519be35ac0c28d6d0cca05440b6418f9a5601fc6428c6101a6063c6b641999abe0664088807f031e35b46958d6b0cca34ac6428d6d0546337c6af85690ab20ae4587419980fe32146b58d2b17d62fbc630803304f2400c3f787e70fe2151451888cb0fe6063c6b68665221e0a8c6d88a91010a295468687150e3a410402380490b02138c1e68da6831f309c0c2cfa71a9506061de84c90a1905b60068d17053633c409e8cc082d71f7c51882790bca034414d88af1bc505563fd808481bf00cc13c8bcd2005034613c85e5222e0a6c87e8df4815b070c0d340678ef6004400a80ad01be35b466f8d2b0cce0fd40338151082604f40088d6d1982003468b829d06ca0552033ccdf01a215ac6af8067166a052c1448ca302760ebc18884410afe16ea0aacb2920b22c1a06fc0ad002a00446b68cdf18c234ac33383f51a2e032e14e825f07f639d2058c269240902b600a877b02d602b40588151082604f43bd8305001a11642aa801101be09640aa875708c2032c65b89551a0e058c88d8119115105566988cc72252347206fc4590aaa1dec0088697029a037c3ab84611682199c65b909b192d037e2aa8d31198e32a47358f84816302b422c816b0aaa00543bd801103321d5c058813f001a104c18280df0196055462540cb8ef6199c5a087771e1646bc065415584b21dec182841309ea0f3c00881a881bf11643bd80110d2e2b9c5a086670c0502c600a816b015a06643ab85550ef600440c0816d08260c140aa8c4b1872199c0b180b101be2d020aac01502d602b40cc818102da1dec182825908c21d5c2aa8011006601d43f38891223632dc3338155196505b6230875708b20a140b68c4b188630f4333818c82db11843ab816d0bd6341c0c28cb2830306643ab84590aaa1dec008869703020034209830515ce2d0459d80190cce145c7ff850718950606230875708b2155482a85df030205b623087570aaa018c0b68cb7031e32ca0ccc5550ef600446988c6707ea02a46638199033606920d4cb3b235e384c25f41a588b2004434b813f001a104c13a8ae68333004469880a9198e0fd42aa81990337096403b87ed103a068c09c80f7195106661fa877b027e0034209827515be2b8428b877f15c902a60548dff1d8506162aa80a909da058c85a8816830330e40a7909b186905b627681631e5502b60b58555002a1dec008856b015a00341f78067082627040c0871b02da3a0459c845d114a384c4108b3b22ee1d5c35b874d049e3f6c645846b1aa106066b286671a5105b61f785550ef6138438d8b391c262cec3ab816d18cd02b600a877b0ad605ac2aa8011030a1d5c230818108ba052c144869716b6281c3338d29015a325a0c0c16b002a1dec2b58011030a1d5c2aa819901620fd46948c4b0302341a0ccc18508c21d5c2aa86671a52312c27085a1192e013c454852f02c6065e09b8cb6830b15540088d651a6213840c28c671f8a3b0c65487ed103a02a40c9c137198d0616008814b19522dfc44d8d9b1f0a04ec6634181862644520b6c0330a1505ae00a877b002233943ab846102da3354333816b086a0554667416b88b200446728151199e30ec14e825f00aa05ac0bec285199905b60088ce519ba138466a8181199d037e7e98a6a80cf104c1828b34809f1fa476140238b96345a00ac023002a02546134023809e04cc011404f81be05f400a816d012630e4621806709da013a0b6c02301be05f433384610eae1dec0088033032600341f6815500221dec22c800d04ea05ac1f68063196613b403a87e710b6177c0b687771e164474065ce13063a032c1f8862482ab0a740aa9071168237340c241938046037c0be8459031e005404a8c18831f018c33384610eae1dec008829d04be013c02a816b09da0a14658418d853a0152011c02302fa037c00a809318be1384621818180d2013a011c0df02fa199c3ab80150ef60044011800d07da09d45cf8181031a1ddc785911d0ee2384c18e812d0d160c24065418d80222d046e68d15030b0a748978b148303)) (q (ReplayFast.packedGroup 6 0x5cc0968fb72092150c65484a909160a042868ff9086e182472a857f024f16cc17a87a5024d0446091811082ff070465d412384f201dc076c7ef0fce28c446587f31aa22f645ee818481a703b4069800f02463e9c0bf84091d9a1cfc6b0417f801a003c069812304f201dc3f38d9b0fde1f7c7d3800f11ba3584661887f02be20c468c412382461024766873f1a91048e006827900ee1f9c6cd87ef0fbe23746a48cbb10fe057c4188d0e81a7003c3b2856301a63e9c0918409071e3b346e2905d0e72167c6b88279091238242bf8f6322a1048e00780d31f4e014446e87650ac60cb4236800d04ea048c5fc8cc51cae12a402d840b052205fc68d8dc506ca29c2091c00d0e3e09d400788dd01a63e9c03b87ed1b6e330c273818081a7353c46e827901a6102476687131976139c03b87ed1b6e143424581411939044604a8c7c81a709e428188dd012a003463e8cbb00ee1fbc3ef81f11a1e0a6c73740c7991245a468d400f812e003a05ac3651cc902162768346809f45a4687400f809e312c05a804f010a003c6308c67018e050c0998c351872236404a8c32818f003c630809518be152c24484e118ce118461982a301a6125c62a80c7020b00fc10582b9037e2c22069c101007a317c270846118aa082c063c123187902d60278c6280f3125c05a404f812a013a037c27119f5013e042800f00de003c0278c791a6234ac0638d290e7604cc65b8d2d028605247f5800d00f2133412c8ffe818f31e46968d2516f6325c01e810104160414677404f801e013c063813301a6322c6428c6d02860524635800d091a09d470483c70afe177c78d40d38222034c151873b026645a40d78fff196609647e541af826611347e58cb2822304cc0078d6d1daa331a063c0c70222320c642803318ea097c71181af02820032088c11122d2345c01f91691a2a2dec64a8d0f0202082a088c0d322d234548b484890a9633ac27082711fe9031e0078c8b1aca35b46a88b7b195200f4080820b19fe40f43f387f3018d013e00781111ae6321c06982a30266330c79d804f0fe90446643800f1ae6034c0078d730222069e8b48d1482230a8c0f5812d0282003413a8fcb198503be11c8bd30816069c70c81ed0d4502be0d28e68810b02140578d2e810b044405781db01de34946948c1d00fe31e409e8cb709da34b47d38d31010a1fec1548f3a81df01fc08880af01de349466a8c79183a01440b4846309c207940f484a11cae34c20f4cc79010a1fec154808883cb05a42318065225a18ba077c0af01de076e0578c1d03a301fc63c8c4b1a4a34b47d381559a6202ee1368d06815f01fc0578111017632240aa8ce302d207440ed8cc502a200342a981fc83b704f40e8c07f1912338c6328ed5198a04fc006803302d209d41f580750fda20747314155822202ec0578fed00fe32246328033026633148a58fef00e902ee0aa91c5022202bc0aa80ba831f076c63e411d8aa643a205dc07f017631c48ea814d18d605440068c7507d6154c19f8c7d103e28c489381e8817701fc8ea81e502a2003409e80bb03a2118c08e855303fa32cc0c7866516c2330a0fec46309da07f208eccaf023a333a105c23f1d8d081e6528fa7195107f62ec843283a3118c65d84ed03a1079e2f0898482ab055403f8c0d015e051c0f341ed8b5a174a0f3c11102aa079c60541a9a3e222ec00490fa82ab01fc0888097035205540578565012e04440fe82011f4e319c3328149001a09dc14881ec8403025c62a41fd80fe09e401980750fde1f9c51888cb0fe6081c33281fd1f4e0804645420784f2159404b81ed02920a42100c4630b0e2ef45e081851a3907f663e846303df161c68741ed95e2135c25e84c914922bbc5568aea838304b464e415582aa06ce03f8c8682ab044404b820118c502be0578d6300fe02bc0888c8908c60554671854f02d206cc0fb80890fea1fdc739881d16fe10cc10c8ca68367338c03f8c8918ca12246294155815e3fb40578c6500fe322461581259a3645a46bb80ed9a9e3e9c6b840af81da02bc61240ed80fe02bc6068111015e306423184e10bca098414d8edf001236fa05ac2b9161502be03f80af022202d40928c8308c6025c66e816902aa03b40d9800d05063454130829b14d22b1c71083dd120906ce0aa8cdd04ee07b2076c07f1906025c66e8d611f4e35940768e49236505563328d611f4e3592092c0b500fe02bc0888097024a06cc0068155038219940f441c198e2153c1418c7504c215a457841558366003414184e103de3e9c23182b903fa05a40aa81c11a3907f666791c919c907be23184e119c205a40e08d18836706cc63890051146151482b81e99916076e7d38c8683671384032846303de214c2ed8ce4824b06cc6438fa71916199423081248367025c270806508c6076c7d381b3199a33fc0aac155236506ce63d81b31a39076e270846319f606cc68c40b59a9201fc057811109c202d463e809719b205a40e8cd0f03833b8414d87f5011106ce2c4803903d106963eb83d50f9904962708c730b12076a057c0af18aa02bc6a4811104f201dc057807f00c61fc409285e51a1d049627080b5112902be8c88111036601fc0578fa701b230f46198c5f22f2319a06cc07f033601dc3f787e70fda15146db80ed09c203640d28463024a12240e840ed99ee) (ReplayFast.packedGroup 6 0x3002041c001001a1c6413b83ed0cd2034403b87ef0fce1fac2a28a3110e6366c305860705b20b6c1c983970ae610dc2f18fdd06760a8414f8065006601e4118882b10c6072c1b580a5022e020c3ee40798e3209dc1f686690166037c03b829f0fde28c443982db0d3e0e5a022c07f186500a603f803304a637d200ec0d11929005e214801d0c39000604b8000801f45446b84001801e01e40008d330ac62f3c5e58d2508ce34b47dc80f51ca90006007800118d201e400b8133187213bc0a18c35014a3b742428149001a0044633809518660a8c01b8c5508ce412415c8c4306e209741b28abd206e0a2c3fe8c63007e02fc079820a802f003c0008c6900f2005c39e856308122e0462a846718c63ee472a84a90b660fda00bcc55002e125c0ad84670ac62e145c084fb02e63ff47db90490a8612a43b08c6317a6386472a85dd0b5a1d7200bc46700a2158c5c28b81007a04046318fb91d8e28b472a84a90946085c2e480ef0e6e0692000c079001e0254000802902921cec76e84850266050c006801704ea119c02884ef0286158439d813323823b7424281491c1212fc2bf8455085216ac25487510ea603a401f87d70d223b5c2054017801a09d465d8c9d005e029441f802f0fd6220406280bf1c120bb40798d4d0afe005c2d5400180f2004404a8001191a01146bd400181e2003c000807901d6125c0088095024e05fe64181a71ac9049e04a84890262049c6358c6d00663b0c05284e70fd63ef44408fbe824f00442b1873d238210243eb87d30ed2049c8b480110ac61cf48e084090fae1f4c3b48489024e0a8c233809500663b0c3f387eb0fe6220472a8db12096001c5848fbf1929049e2338bff1ae63ee43738e550952350a075c0111aa2025407540f18282000603c8001002235ec04a8c8d008b45a468f4001801e01e40228563001a02540bf805108ce03c40008b8f1caa10a464380f58952128c2d681268003003c00880f5092e09d4151916900ee1f9c3f587f3110236c400080071a2a003c0088489192a02fc0c8c4670ac6025472a84d7233e2c2426f90492095049e2d9840b03220fda07ac05108ce03c42b1827517fe359407a8ca91bb2331c6b9857f09f605cc7db8e552092150c254812682ff00446a880eb809e31f2022c00f001a01e4080803d01720044075804481f30fa407c40eb84ea004401980750fde1f7c07580f50b9605fc68a41ab8b920e820bfc27501d600cc03a87ef0fbe004407a85cb0fda36dc3f38d9b0fe628c4028846701e2040401e8563012a139c153850d0e2639542148061095208a410d817f171e102c1fb8c8682ff0a8c6d882d3000e0e0477d40f9845a0b4a07ac03300ea1fb46db805108ce03c42b18bff1aca1224273850d1ae61c4c72a84290b6612a420583f681d704b40088095038231b2022c09502fe09d401980750fce1fcc6cd8d511a92139c63e82a31b62011400380f881a700446a84079801e01e46998c4b1a5e031c069814909de025463c8d3108ca17846998de11a4a119c82480eb192e00bc68382a911dd03ae2338bcf179603d469640d39a5e34a469280d31a52025463c8d3108ca17840989189196d034e2338d2f1a6217845e78bcb001a378438f80d3192e122c76887ef0fda34b42a28db71f7218242868e55095215fc26f85b320920cd437382f481a734bc38f809518f234c423285e100c604b465b84e7091210e2063c4c31a4901e600780c718ca034c0758149012a05040d58c3318ce0a8c332807881d7025461980d318ce11941518c650bc2199462a8467001a03ac62f8143186a12344c28c63036730f40c0c03f025306c410540eb8bc2199402890571176224c47b863e81a70ed462a40c7812a031c6bc8c09180a323413c81290fde1f9c6ba8a3111961fcc0c28d7b1f4e354a063c0d301d635dc04a80c6822309d46bb8d4f08ce025464481111ac613bc8248181194e00bc03a87ef0fce1f7c3f98db100121f920c0c27508ce02546448bfb17f201dc3f387f31a1a057c31390e71ae1044613a8095191235dc03b87e70fd61fcc4408db10002001c0888ca70916031405f82ef01e633f401f820b1ae104466bb8095191209d403b87e70fe636c40038d9b00a20a8c01e8101025a331427380f99df609d403b87ed1b6e1fbc51884890a1a0e0475a806081d7034c0078095022203ac07c8c83012a050c635813318da0294017827900ee1fac44081b3091a09fc05f818118e503e600780d301f106be01e862081f3044407582790ac601dc3f785451462232c07c866505463f0c52a81f905b103e603b87eb110a22042338d6509de41240998cc701f232a4052802f091a42a46b980bf19fe0606079816f807e082a07ccbff00a2119c0788d7301eb03e47dc40eb812a06bc6458181001a02545c68b9104f2147c0ca80770fde1f9c3f587ed0a8a366c4408fc31b4a1c7438a813118da139c0a08c6b005e122c05280eb1cf23f1406280bf078a0cf426080f502de11d440a885110ea160c17941c1998e45a465941af8302003420482790ac601dc3f78545119604c40d78fc3116229520d7c27900ee1fac4408181001a331c2738141195200bc2458fc0830309e438f80770fde1fb42a28db720ae060466384e7091214320c0c27900ee1fbc2a2905717fe1fb46db871f00a2119c078856309f6)))) (q (q (q (ReplayFast.packedGroup 6 0x6411f80210022166415c848918be155c02282850282125c5608a7f16120b2c0e18b02808b00440b98c6680430074000800f0ef600a433d8fa718a9006600e8c3d08360074619800f0032004463382a308ca30f4000866118861f6402a85a70eae315463084671ca9006661e80010cc20064632401d803a0084000800f0ef600a401580110572165c11f8661008a096412f8275040a0a9c00682ed1e52050424b90f5161a136c7a0404580ee36f4022402b80220aa40158c8a808b0b641f6800d050a050424b80d1158100ae00882a905363472010c01d002205fc226801d002201dc3f787df005601dc3f787df119628c400e80110002003c3bd80290cc2011402681af092e0344704802108ce39542d385c5057202b403784650546190c16c8789161901be67f8ca91a3a155c0eb8fc505360c3a010c011004245a40da404d8022198411480ac808b00446798d5105d6343a015cc73020e322a010cca91ada00842d0401d8002003c3bd80290cf63e9c6a48001001e1dec014867b1f4e353c0008661001e1dec014867b1f4e31f413c80330e2e37d403a87ed1b6e10dc0ff801d028201e400640298cfe004433e400f812a003c0148c69000219dc632867518aa00043308c5f0912319c2f08985036500a600780010056034c000800f005600a40008661007e08fc0d88044808f31f40768d4e808b3b1c0374029801e0004014827100b619dc68040298002003c0158661005219dc1708d67181232346bd8d0108ca0a8c6e0848900ee3824116822b0fde1f9c3f685851462232c3f98db705b236c46868047077e218448388b90b5218fc3218ee70bd21d6a014c02901a201dc04187eb110a2f540778c72805301340008661007a04040378ec7228e3954244804508ce00a2037cc7d02460112026cd631aca320c67b8589152100ae7d386751aa5003e04a8c63089e003c015803f0002198403b87ef146201bc0d8804c80df08a416b82a9015a322a015c06f000200ac06884971a9a35846b980770fd622043f387f3000219f401981eb190e32946b48db1054606447b9402b8cc21134080803d1a9a014403b87ef1462018411482d7190e0a8c6b9400f80660004008867f1ae209e400780d1190e03ac80182030fd61fb44408db71ad2329446e8cc3014a3efc89d400f801e00043308101007e00446b08141001a01dc3f68db70fde15140228281083e44d2007c0111a9a016c01580d1001e3822015c0110056016e0cd8cec8057040401e846900a20004008867f00b6395c0308e55048a3cf4096831d06ba0d3c0dc801100560ac4147814107460034525822681a719dc01340ad80ee1fbc51882d703e60aa468e402983360364704858919f100668ae8c42800302b40148011012a000404b8149001a34c463c8c4b002b454c6834001812e034c0148001012a02b4008877b1a6234a42ab8489002a006407d8cef007e0aa4105823f020a29748de40fb815a312c0198029012a31e4008815b1a6100560148001002a02b469480d30912155c23380511f72043c8d182b101f5043e0dc8b4c815b00a400080950022043c33380ad0292003415c82a907da06dc58340ad812e00a40008015012a043c05681bd030a320c06984890aae0aa401f866708ce004408b81a7190d06f662f80d30052000400a84890aae025408780ad055200fc233801102e6318c0d3c20b1f720414846916082e7317c2ab8667001a05cc1f688a31462442c62141858052025415480010cce1dec8b481171a32458411f84d0822f00341f680b2815b043c04a80ad18e6045c61940ad81a60004014810f015a30f4333801508ce39542d38465150a310a056c10f01a60004014801508ce3ee48b48d15021e034c014800100a2025415186670022155c24482b916162c3c15891a30159043e0878029002200fc06981291ae5043e0148011000233fc04b8039002202546458c67030a052408741858022319c81e87ed1b6e1fbc3ef82711aca155c2448d1d05363ba421b850882e73c54006415b80e61fbc3ef8f311a0d034e0698d24824f09d4017904e824b0fb454b82d904ea30f2069c09518fa025c62a8029009e034a08bd03d0fde1f7c083d03f18e903ee05681fb037a03ea056c77b0ace02b42338531085100a604b802903a234ba07acfa71a4900a604b802881a31224833402980523194041c07f024a3222022c07f1912353c6b8820b1f4e3b1c67e8d7704523702014c083008a00a413c80010cd21dec03f8c6b091a31d42f28985190e31cc11f803f18fa3e9c7638c8b0572041c14e8b0b10263acc70440298282020c0228279000219a4000800d0e3200a40224083800219a43bd80810106034461a848d18860a6c2748c3d18c600fc62a820b1f4e041c15c81bf161e2c2c26a88131625034604180010cd200f40808c43053613a461e8c550416318a041c0830002034438b814901d503be3f387f30fde232c51880ee81e31f9c3f987ef119628c45cb8b9b030a081a077cbb3176e13ac0c28cfe81d709e45f38be300ee35843f787e71462232c3f981851aca037e7d38d4881a300043348279006637d42f080d11a32037c7d38d1c81bf03446874083800219a400682770e32020c63180df18c231540288fa708ce10ac63385a708ca0a8c2f08f2d221d037e3348c6318aa3e9c633910f0eae) (ReplayFast.packedGroup 6 0xac0a8800d0cca1784151846507d609dc7508e9d108e21140b481671c8e1fcc44986070cc636946d8815514aa1604024906f116a16a2023c081013900ae0208005005602ec24b82a30c620204068811919ee011c0068283057202d468a40bb805601040028219008f19941518ea1108a351468a402b808200140238497000a122408c84650ab217840b6802b0082199415181230c620204006809d01760a0c09d8c8f01fe06345608261196503fe07b848914b219e40b78cba81770a8c232813b01d1011e01582188083048c8ea40059a5e02ec0d980470a0601c4040808702a2003402080d30bc2119460e8c97047e0aa40028d06808f06cc05d80ff0bc2119460e8d29192e15640b68cb7035e011c06dc13b0019011e07b855901b6011c44f82ed110a3b3c696857f047e01f410241af992e33bc0d790a8836702ec0a680bb0bc211946948559091205b409a8cb6835f22243ef8d8b1a0d06a68c78db0834f048c7aa419b867e206c185419181ee3d620c6cf79057a0cac0c2c31d021902ce1f58275016601dc3f787ed146220741cd418182c23c0c5eb8d0c82ff123470441759a2a32cc2ac80731b723c0a0b9c889110e1f7c6db825104ae0e1c287416d9d163c0a0b5c0db1ca22a0a0abccf9207e345a05dc0bb1895048e091815701020654091807100be04c4000816b025e30420b5c465042a30620add19b185d055e0a2800c82ab178485741238246041a098c001183902ee05d8d2e81f309bc07c41298a3e019a029c46f00a5038630c80e0824f3ed4189889a824b2a0c13588bb117e20d444091048247000460e91691831047e8b48cce810f017c043807a822b0f442df408b81ee303a043c13d0552022c0f0842107d6020c0a6808682230dec0ca816101de381c022408786f60aa431882b9032a011470380ef02c232cc0438c8e8107119467580831961022e2328cef1a0e05442f5800d21ca20ec3ef880f0ff2022c09c8087192d022e65b895502c2022a074cc93001232c2069cc8708ca34b4151813d029a330c0048ca4811305a426391b2809f03dc02740838bd6020a043c0f7091a013203dd08900bd00260b0810923ae0222002c48d006e03dc069826b084615fc00287f5010e0024003807b03b100163ff8837000a0942026c2ef009a0842045c08b0229034e2468889110e1f7c4018f530182002c128838304ad017e02f8cdd01870004612405f80be044461d8cd9182605346388cd5054632440618cdf14b604f465740c399221234028803b18e233541518bad1762116c035863108ce03ec7dc8e550bbe128c2d380e9047e05441058ccf05720034079825d0186338c1a882870526047c56240c385461194332863f01a6030c46340e983a6409c09e80e8823319940f34117843a333a088c147020d043e56184d709aa28fc52e8ac8820f000460541058cce0b62080c7f30552021a02fcce100be318a07dc46709de08ca07ac00119a903c61fa80ca803b008400e40ef80fa299a05ec2ef0066030405e841f00160cda076c001013503ae07b816c81b7122c86040d9873a04aa069c29b0352209a05ac261158101a612e85eb00d102b61f68126812f42fc0ce408386ca058408c87f51dfa0024003909f04a901ee77a883880f33ff48d6405588ce0152034c06909da3eba037c6d701b5016e13281c71e0a01da02ac7530851013e1778a40809b077441c404783be4302022c07d157d00ae33290570546230c4258ea08043012c0c188cd0ba20b74835401d88ce395402884ca802b13ec5d0400f8b9613b405a4001812a025c00a8149001e007400a80211a52122400086771a66155c6258029026232da014c4e71f763b0a00ac00f1896008463c800d002200546984027847e2ff2010c00f1896003c000801d18f2008407a867a8043003c69780010cea055200ecd2d001f025c007801d0042060462a401d801e025c631400f812a00cc007801d004e31d464582a9026631b40c3805a804f0074010803f001e009c09480010cf200ac02d8133006634648b48187198d009e00e804f1aa100760138fa7190e003c00880271f4e052400080970cc200740068d7100ee1fbc0b58d18804f31f4008800f000219840a48d4f02ea07ba010c029012e000404a80210cc2310c61e8c3322ba31940088c6708ca2a142d38c630cee3954233804680430254014800f012e000433080450042013433b802700f2015400086611e26322c14d806e80f333ac68e82a900df055c02dc149001901360268d1880ab31cc8b48cfe809b35cc8b48c86804300040108678808b00447d38d1909d601146b84047988630f46308c67003231a2014c201012a003c0a48028808b00cc2c481e3170d00a66a6800f012e0004330800d0052354467982a9004219dc0ab80268053198400886751aa6113401980750fde15145188125008a1c640148486808b07dc64440298b122eaa010c0970042000433080770fde15140228149005232246458c730bc242b2014c051012e008403b80010cf6159403d800d0052119c2778e61022210a482480ef0952439c02340298fce366c0a18029008e03ba014cca71ad604cc01440478fd6221485480f0808b011c03b40299e663312010c19b00b6319200ec8e115a63112007c097012a003a00cc7570319003e000800f0ef600a400e8c5f1866)) (q (ReplayFast.packedGroup 6 0x20613a803300ea1fb46db848900fa02046638bd119c9020614e8b6b195e1564059407d82ea333a001c003018501e63ef8d651a2a0a745ca82ff00f1000e001807e80f30a74332854514621f7c6d282d70dbe15fc5ba4003804e0004616800300f204c40a082850002125c6078c1904be37642bf8c2903722b8c0ad40798262000460b8f13183101ae2e58d1480a3002c36f40038126000c08340418ffe20dc7ca80be800700046128001185a00340008003183a303c13a9023184e00340008093184230a486991410b66306415b8b6b07be30440dc88548007000460e800d1832000c0968c1080070a748238003030d009e0008093181500262cb8026800b00140418011001230ac002c001000900260028041000200240a38c250912014400682770e3e01ac0968c1109ce143444d8c19053640da035c001028e3094006871f0912303c0978c1109ce143444d8d9b1d3239e2028c005028a002201dc001184d0026002808100020262002c005001233940048c5b1825002603580790076052c0288009000a331c0068d311aca05841f58559113a2f4203cc14d007501ae028803b001200146638c6702c23b0c3f787e70fda1f7c6cd8db717a2359468e80b1053100ee0288009000a01ac01d80510012054403c80051952331c00680f702c20fac0ce88190ffe0422035cca91aca171c663403b80a20024002804d18cd00267aa813500a2020c0048f5500a204ec01d800519523594698800d01a203dc2ac833f10321ffc441830b01823b3c67f82ed0afe35cc1438eb080a3004400440478ab200a2004c005001235dc0208047001a01ac6b285591eaa0144654813500fa331a028c55901ee122c028406b9eaa0104023800d000a00246bb803b198e01ac0a68ca880d700140b083eb01ee067440c92071a39011e0238009000a35940358cc70b8e32a40a58005001215640148c6680d704ec7aa40478102054404d403b810204f404d4029891200a2018c03100e90026040809d008e0024020808100d6026c0438fa71a9e052c006803b0ab201f465d4087808201ac02380091ae20224043800c8113020407140879ac21564661807d877a37f40cc406b801204d47aa4047801205347aa40258aa615646af4009804a00246074025810e00260238f550082002403e8fa71a9e3e9c24680f71a9200942ac806a80fb00247aa80411ae2123407b8d610ab21414661806b81b601461f58e7e801301447d38f550082343c14d813d1976058408480091d0e1ff2028cf55008235c407b808900d6116c126846d0102353468c80511caa098414d84290c8e194c32a80b51cda04f403e8353147d02d62af8d7507ea19a45839093149d02262468037032235a2043cca51f4e3272041c005185901ee2a9855d1add01e60028d3080cb10c44748ca880bf325c7c78cb6809b32a47c78cc6808300140208c1c808b43bc0954041818e34c201dc0df1ac100962ac8c9d0b8632ea003c5030ab205740cf839f216d001609180050102001c02f811f19a9001e31880810572069c0128041000e140c002812308ca019466a82a9092e336464880370916333c2f5803b00d618c40288045050e2b0472d825d19be0034233813b195e139c052885b0ffa005c062804985da4582022cc910916333c666825b0099010631880810572069c0038503000a048c6488cd50552338c667848b0cca09840208497158200dc141800d024a135c0b5404199aa333c6718d23199900ae0728e94804b00140918c12800f069c003800502461194667814b001a085409a8cae800f00140918cd4800b18c404082b9004a01240388007054600ac02080050246119403c80d3010e165c143815118de003421a8413008a09746598009192901e665f8009194100960248071000e0a8c01580410c62020403c82b9092e3454068813b001a0fac12e8045004a2b02024c0070056020403d804922d2010464a4007800e02040208465192e0aa40048cb6800f00ac0038d2900f300ac040813d00f5001e02084650102325c0bc8f7f0fce001c080402b80f2069c0358559091200ac0c082a30082140c24b8005024611943188081013a323c01d80bb011200346608cbb0512014423382b919662c24560856f04b61cf400b83bb01d101e60d3802b054601042818497091218c4040813b001a02ec15c8c9504ba013603e8ac0805712242ac802b000a069c22e863101020ae45e580410a06125c24485590246325c1548d07179e03dc584813b0ade15a4006804d19de0a1c69680791a4901063188081034e052c02080830572053469482a30102003420e8cbf07d60442041c63101020ae424485590a06010400281a70296048c2328065001a0aa401583eb03022e9c5d18cb30bd60974478804509ca138c2098e0701de059c0b280b501060a1c5608ac31b92035c3e1837715762b2c1c28abc816b17ac01c81c7207e05cc3ef883508461fe4422858b0b0a36c407c88ad0fb500ae2328d07005632da020c135034d00ae2f5816c800b119400282a30056010405a814d194e002409e8cc4816b00ac6b1802b016a32b402080050ab2060407f813b198903fe05a802b000a003465380bb87d6156401b911f1032205c3ff87f3035102d60158d63000a15642448181008200ac09a8cc4809305e47bf87e7000e4632015c0050082) (ReplayFast.packedGroup 6 0x120c2b68a53094a0432037c0531872000461d8c690cce00e414e806f186a04248c5880480df014c61c8c690cce000461d814f2226003200cc065006a014c03f8c67053a000461d825b207e20d4422801918c23b74037401980a6096c81f8839104a318c41d880f110200d403f80011876118400c8c690e7619dc0388c391bca3e14006814f186901c60ea803500a601fc0008c3b027204fc61a800d0b5615fc07540198cce0062037c039020a31a2035c03500023394058818705c6057c14b906b1ad90196002800280a7024401a4051865e0cac1908f8700a500e662583f518d100d6000809b000a00e46418035027a31b201ac035001a001401c8151190500d600280510072320c0008c7118ea001463c8c7304de0fac1b2814d18d603dc01a82ef014a21bc1c84051800a00e4641814d000a31e40008c710072320c0a8800d07d631ac07b8051091a00dc0328c8b055231d420082b90bd60104423806b19120a1c2cb8abf18de104a035c005000231c48c38c7880cb00140c74051800a321a01cc005190e001428180031f4e31f200ac011002a331c03e8cb6802b001401c801102c600547b5845f08c2344403280a11916015c01e806d0be200b2023c005005201fc6064029800a0044001402584ea12ca011c88b1a820302010c6670159006e0008c2c802b154c7618e010fce2244262852c800f00040068ec30fde1fb43ef881d000e04740118d6c800f045c6724003800e000c63c8c831916122400a8c6b092e0094636801b18e215640148c890042036a014cc6b18f2322c09d800d005231cc14382a90572100456040298ab2066a012c06f003631c200ac003000e005409a8c6c804343047289056802b000c003801b190631c42ac84891e06228c3ef8c791916052c00a401b8002303200ac00d0b9631d2003c00301da3032001c003000e00540488c24802b01fc04f801b1aca337465080f718be34a40688ec30fd622046b080c105da05748b080148037309400d8d65026e317c019804b0ba20714694800d04ea01cc3f787df0dbe345200dcd2918be309401e801b1ac609e408187ef00f2317c66e8d29197e358c08187ed103a1fbc51882791aca19940068ea1052e008421990e902be41ac6af402187d6012c012906b02be363c0ce401b984a337462f8d291aca006c0108d670cce0fd40658d1480433b0c3f787df007a012c5f48d6517ca01b439e8d15053a097c36f8fa9172a07141b1828505fe00b48b290190156474a00dcc5f197e34a476187ef0fbe01ac006401599ee3c4c68a4007800601fc0038021192e00540488c4b19aa2f3c5e58d31092e01bc65b8d070bd6049c69584fb0c9e3b0c2188d2d1a4a1fbc465801a802b001c66a8021002a027c64b806f027632da010c007002a33540a58c4b008e065a003c051004200a400a80710122319c0488c3500de30e46218087030613ec6318c3500de30e4003903f187a0a1400480d922c1001e61a806f187200dc07b883910762204442881d1cee3b3c7f280a10afe31a40038ae2810f30d4621812718c101c606884970ab2042c0458a57185215bc39e8677044a29640388a450512302a038c2cf059a0b0c5298a3d04862932037c109100e2f42028c1c9009600842ac8029002a193c21b84e109ce01c40288ca91a3a331c0bc8f7f04be0d2c3f7800b052e3bb2028c029004201bc76187ef194a34643ef8f7f04be0142037c015005200842ac864f09c20724038846f0492137c041806d010e0a1401f8009047e165c8e1852b15c63ddc2b7906b0a863e1c0374087802a00a401085590c9e13840e480710492139c26f84370862020c24b84cf00e61fbc465807d003602066878f1319e5006e025834b1f0e0a5c0c18ffd21a6169c2d985ad0c7e191489782b721b219843aa831d02562154086801b035615ba03ec089196501c624b85691ada345c12f8f1301a233e41428ae8804300840148c9119ca2a2476890230fce337c6098ce119b2366c23781771f72434c83584a90b66333c15b8f13063a3334086816e805300540388081029600a4633807d05fe4584631407d988612240258559187a40fc41d8db71e06315461c84cb21a500a62ac807d0052064a03ec07d05fe04dc8b0808680fb15640198489005204dc03e80899e2632c2043c5590052330a041cb8b17bd020600a814b013d01c600a8ce5029630ec5448033091201c42908137195d01c6244814b18762a242ab8ce71c1215fc6708ae3050a333c00ecf131999005600e80151896024460e8015802a01c4048815c80e3308402b8071002a042c2ac808b001a0fac0d188191ce603448518bd1092e309c6088a5714a60d2c183912e802b02040488081001a01c41f58559003a319c621829d04ba318c62a8c4318ce00f4036804b1c7600348698a2d0b66020c04690d9010e05bc07981a3102e0c4c81b8c61002a30e2043c1d30241020e0c58158810330b4038801d001a302c040825d1831020660c85eb026a30646088e9909ce046c5e84071803a008661d809118250076038815d001a008460e8cd51a4a341c13480770fce15646988313005234ac00e8cb6804300340108cd91aa230846878559009600f414e80b2804309d401980750fda36dc851807100da015c869809f229200f404085d103a6087c72e80210316337c01282970165))) (q (q (ReplayFast.packedGroup 6 0xac008800b1a3a00ac005819500423b0c3f6881d0fd622040398003090a38242bf87e700660b84031806b00220fac029803f006a012c1bd8d19047e01845e08c9501e6008c7a580bf0182068c0ce8f81039a32cc05382f102be45342f390d90696023c68b845f06fd002e010807300d60fac76187ed103a1fbc3ef8a310022000c01a800b0dbe32a46a88d7301ee11ac04b8fb9047e19843a891bc801700fc01a806d0096000c00581c51efe00b4652847b00e101ce029802480e300fc2cb823f23e60822035c003006a09f404183db006a0044001849109261164010803f00d601a46a58d0f1aa237945fb4021807e00d413e8003179e00e40088021092612441ed80691a49008601c845900a600d46258003090a325c03884ef00d6009468385df1da21fbc3f587ed01ee3dfc3ef8881103a0304050800b014a09540108cb680e300d40018d251a5a3f84556816e805700d40488cef084233ac1f5837b187a00d46778003090a01fc70480110afe33fc01580cb0e7619842d54025804a312c12e8c42803b0074037c047009f0194018c007006900760188035012200740278035000601fc22c84910926012c036803d1c762e1479c8c5508d61444119406b80da0cca027c003003a124c2488035009601b401e8e3b00fe004402781d500d601a40408d5080d31164025806d1c7611ac5c58e5501f6099c2d68170809f00d403f806d179e34b4692846b1caa16b4133401d86f60754001830d00d20a2c0378071009e00440398c97003a3252039cfd50fd6220407b80bc809f0dec0ca8ca7009e34ba038c1bb006901be034837b032a30d4625804f85de013c1f58427159d00c6018807f000900c60188195027a027a018c011185a304460e826f07d6306481f83390fbe0bbc3f78c0f029a00c4605406b80223ce46018bc3179e3c4c5c2406986f608dc1378c4a808b00d4002402186c6011200ac151013d002676e8064800700d40018007802201fa002c0051819000e0028003002a0034004800700a600d4000804b199e3474621802500fe3b0c3f787ed146220740108c95027232cc0348d1708de3b7468f86670aba0682034c001023a333a010c0010012014c0038c43002a00340128ccf0042345c2a981f4804300540298035000202e40a98009000e310c03f8d1d001a012c76e834b1a3e0a5c0104015800e019400a814f19290056003806900ca04fc00a8ec30fd622040848cb280d3001c0298c42802b000466740099a0e001e032800701ea34c42f580091a56118400a813f196e34f40a78c96802b001c0048d2b1a6217ac0298c4b006603d4032800d04d201d43f787e70fd61fb43ef83951102207465b8139192e154c7a980f7091a002c060825506fa447a004c065006a001c03f8053189600cc07a8001009611bc76e8d330012003421a826900ea1fbc3f387ed0fbe366c40e8015196e04e464b855d223d00560c380c901610026032800700a6312c07a813f196e053c7c78c96800f01940008009002a3394003800d027e053c026400780ca001c2778035002a01fc22c806d08de08cc2ef80090002339412f80770fce366c3f787df0066012c0358cc702720d2c654829704a200660058f7e800f0024000801519ca001c6bd80651ada01a40548555001a331c09c806e802b002412f80070002005467380770fde1f7c36f800b1f52019400c800d1d2e04e47bf8caa8033097c0008ce700ee1fac440813f029e33240848caa802b002433380f10cce0a7400a803f000e002412f8065006a000403f803302260fec06587ef0fd6211c21a87df11020b5c142814f0dbe08a4648800b038a123405180c4802b00240008019000e002412f8065006a012c036801508de13bc0388cff1af601fc03b83f508b21fbc3f682330fbe20742ef8ee9052e023c0af8f8280e317ac14e807100b63402038c66701e101a66b68d7b015203f2015c0cb1e26199c6804015800e002412f8053000215b400a843508260a2c03d8ade802b00e40048065027e0052003c03500fe019400384f50012097c01a80010096116439d8139027e1474006854900d201bc648848d1c1215fc6708cd9047e19dc235842902de00ac2ee406f800201a412f83eb03ea32a414e803f04be00d402583fb01962064423839a80d3097c267801900ea1fb440e833f192600767898ca8800f0024032800100723b740038069002b007467f80151ad901a66728ccd195e337c2308084800f002412f80650002001c6728caf19be17ac14e846100d20f1c006814f1921001e004803900ca01bc663804d029e001a037c25f00ee1fbc3ef8a310fce00cc01f8035009601b414e86df001607147bf802d00de323c0a7800d07d60b4c06780cd0452330c2cb8fd880df17ac0c38395001a053c651403980fe00d200ecec30fde1f7c3f385eb00fa0e540ab4019803a3392004c05318c600d40298019187a319c14e85eb00fe000461d806500121cec76e86770776318411282590aa600346f28c39027230d401b80f7091a010440c833e8013014c00c8c3d18ce0a740008c3b00ca00e4004806f027204fc61a841301ee12345298b031ef23e1c0c282b6801300d40298001187600e403f8597047e00fc22c8b851702012c036825904ba0024102800d22aa0bfc18082f90e8e0f2c75f8c351e72147470280f7091a) (ReplayFast.packedGroup 5 0xc64e403d8062018201cc007002e03d2001c0030002005c66c40038012002c000809f001200e400140018002001a001c01100ca0114001803d092612441ed804680972a2461d4049a12e3fca022c0830089011e0348044802b005406e404386960112020c01501c100e600a9148806f38dc0224035802a08ca018c04b008900be0468044805b11ac022402b80ae0112013c0150ef21c1c1d64025a1a60112011cfe1008900560368044800f001c004c07f0089001e0038009002a011c6058011185a00340998c11183230740118143181d00560a48046801301140498007802a304a002c00700020012003c027004a1b5c0158009000e11bc036802d00ae431c3b9869b0d161a64032826700fd00b66928007012a006c0238133182205240a18c19001a008c6074025800e0092015c009000e0c8c34e8773004b0b9c0324009836e11bc003806509de41240bd8093005a003401285631cda371c015828b005e00240a1830c805f06b40d8805d0a360162016c00702920192015c02f001200ac23b802d092900be004802b005e05ec2b18541000e1a440288d94805f0024015800700ca00bc02187530ea21b1436086c900fe11bc277904902f638dc2b1800700da116441e80fb036e081430787d6805f158c0bd846f0056001c0328e6d0ec213bc8248e370952002423b854100da40e401786a3092604cc15b80b71dad00be015800700ca0024346802d82861d4a004c007001201fa015c56302f63a9404a8046805330bc00b800119cd008e017829d030d002e00e8045012602440058c12803b07840144019806e23d200bc015006a001c03280150006144428a85190a36002c006813f006a005c00e803900be013400c8c9d192a32947f08f1301ce458464940199d861fac440801500061214005800d01ee0424060807d0092330a00bc015006a024462a8015006a0064032801d0006002c0068fe10ea6310c364813f002a00d4235807f18ce312c61a806d0096002c0068c39021220143ef903f187a00fc8b08016803b0054005800d006a01fc008814f00c900660188015832a002c0068015008d002e0058c1d0016001403f8011185a011c00e8c171832097414e8ad90046199c6148c2f18de0a1c60580331d86061c3f78c110fbe04e436f8019181d008e005800500fe0044616829d07d6011c011813d19e23042011c00500fe004461680cb1815008608a912e8017007401a804f00fe00ac01083eb00a600fc01a8003090a01b4025837b002201ac039800b186a319c01b8c430bd60a746318597047e018407980d5008208240098847039e0b6433091bd0bae1d447f080dc8017)) (q (ReplayFast.packedGroup 4 0x2c61d804b008e3b0c24687eb1c12225c66c857f004600942d584a10b9200fc26e80f3000d00666ba856519c1003e006800b002200e40078027003e0084094800d006200e413a803300ea1fac4428459026604a400880030052006c3708053008a0ea428e857f0b1e13c400c804e808b000c24287511c12008c2bf8cbb008a18942ef83c68063000c0058ce700921d440118cd8801f319c0268c3b026630e40078c42803f04a428f8011004e35d4018801f0d16166c05786850dc6461200fc0110006116400f8053234e02ba029c69b09e6458a00fd1c10022000c22c87d70fa61bbc18d831d003e1de4469851c8063002c00885ab219e02bc35c86ef063a0d6478840278e760044005800d004e04a401d8042804f1cec014402188b2004400580310e7600840298565034a009c3e640538016004401c803d002e33946678f13199a01448de40218062157c0104031801a002c0088031000a010e01c8017005200f40238ce5199e199c14e80ac8063019c01440218e761f3444c81a50016004422c8021004f02bc013818905161a0a010c00300160044002802102a600c4021403d802e30ea003c03d000d014611f8006807f00fc00340318062001a015c02b00a9013e001849e8097012c01c403b800a00ea026c0031869011e0018c90808b) (q (ReplayFast.packedGroup 3 0x1fbc51887df000e00dc14b82d907ca10d43a38ccf0d6617ac774817d1555001e5d8800b000a00e454480030022339422c802f0a66104401a8041199e183c28e829d021d0016000803c8007000c0a4800306f6007400b8c3b0096011c0028ccd07e615fc0bf4005802233940018ccf0bd600e414e837b003a016c61d4003802e000c003803b19c1000e013800508b218942f780110042001c001800b001a1af42d5803b19be010c01f80510dc23b742eb802b00260052002c021000e165c2e08025001e00146a5400f8016004401c8c3b199a33947898cce800f003c2a4851f004e019c00c8021000e159401440078dba) (ReplayFast.packedGroup 1 0x1bc0048001002e336400b8ce1005a005c005800500722a24001801119ca198433b8023005200942e285b30226)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29967 : (runProg 6 (evenMask 217) (s29967,get4 s29967 0) p29967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h78 h85 h88 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s29967 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z929,Z4664,Z929,Z929⟩,⟨Z1636,(R (R Z6623 u40 40) u104 104),Z1636,Z1636⟩,Z2768⟩,⟨⟨Z300,Z3632,Z300,Z300⟩,⟨Z1115,Z5333,Z1115,Z1115⟩,⟨(R u121 Z2109 121),(R Z7144 u35 35),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2915 57)⟩,⟨⟨Z602,Z3881,Z602,Z602⟩,⟨Z1351,Z5529,Z1351,Z1351⟩,⟨Z2325,(R (R Z7545 u40 40) u104 104),Z2325,Z2325⟩,(R u121 Z3136 121)⟩,⟨⟨Z764,Z4380,Z764,Z764⟩,⟨Z1504,(R (R Z6070 u40 40) u104 104),Z1504,Z1504⟩,(R u34 Z2547 34),Z3267⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3475,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z979 91),Z4712,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u36 (R u34 Z1727 34) 36),(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),(R u36 (R u34 Z1727 34) 36),(R u36 (R u34 Z1727 34) 36)⟩,Z2797⟩,⟨⟨Z406,Z3746,Z406,Z406⟩,⟨Z1156,Z5372,Z1156,Z1156⟩,⟨Z2170,(R (R Z7266 u40 40) u104 104),Z2170,Z2170⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z648 78),Z4116,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u91 Z1381 91),Z5606,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2386,(R (R Z7629 u52 52) u85 85),Z2386,Z2386⟩,Z3179⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4452,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1535,(R Z6245 u88 88),Z1535,Z1535⟩,(R Z2591 u98 98),Z3283⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3538,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1035,Z4953,Z1035,Z1035⟩,⟨(R u101 Z1892 101),(R (R Z6962 u35 35) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2830⟩,⟨⟨(R Z482 u14 14),Z3816,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1203,Z5422,Z1203,Z1203⟩,⟨(R u44 Z2230 44),(R (R Z7372 u40 40) u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u78 Z709 78),Z4270,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u27 Z1399 27),Z5749,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2431,(R (R (R Z7708 u40 40) u52 52) u104 104),Z2431,Z2431⟩,Z3201⟩,⟨⟨Z822,Z4526,Z822,Z822⟩,⟨(R u27 Z1560 27),(R (R (R Z6419 u40 40) u85 85) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2675,Z3305⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3579,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1099,Z5038,Z1099,Z1099⟩,⟨(R u37 Z1972 37),(R (R Z7011 u40 40) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2859⟩,⟨⟨(R u91 Z544 91),Z3854,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5460,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2278 37),(R (R (R Z7464 u40 40) u52 52) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3089⟩,⟨⟨Z726,Z4326,Z726,Z726⟩,⟨Z1446,Z5852,Z1446,Z1446⟩,⟨Z2465,(R (R (R Z7804 u40 40) u52 52) u104 104),Z2465,Z2465⟩,Z3240⟩,⟨⟨Z901,Z4604,Z901,Z901⟩,⟨(R u91 Z1598 91),(R (R Z6588 u35 35) u52 52),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u37 Z2703 37),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z933,Z4670,Z933,Z933⟩,⟨Z1648,(R (R Z6627 u40 40) u104 104),Z1648,Z1648⟩,(R Z2778 u38 38)⟩,⟨⟨(R Z324 u8 8),Z3639,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1141,Z5341,Z1141,Z1141⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z7149 u40 40) u104 104),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,(R u121 Z2930 121)⟩,⟨⟨Z612,Z4060,Z612,Z612⟩,⟨Z1356,Z5552,Z1356,Z1356⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z7575 u85 85) u88 88),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,(R u121 Z3143 121)⟩,⟨⟨Z771,Z4404,Z771,Z771⟩,⟨Z1511,(R Z6117 u85 85),Z1511,Z1511⟩,(R u34 Z2560 34),Z3271⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z4722,Z989,Z989⟩,⟨(R Z1813 u100 100),(R (R (R (R Z6859 u4 4) u40 40) u52 52) u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2802⟩,⟨⟨(R u1 Z424 1),Z3752,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1164,Z5387,Z1164,Z1164⟩,⟨Z2214,(R (R Z7270 u40 40) u104 104),Z2214,Z2214⟩,(R u57 Z2948 57)⟩,⟨⟨Z663,Z4212,Z663,Z663⟩,⟨(R u91 Z1387 91),Z5659,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,(R (R (R Z7661 u40 40) u88 88) u104 104),Z2398,Z2398⟩,Z3184⟩,⟨⟨(R u78 Z807 78),Z4468,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1539,Z6306,Z1539,Z1539⟩,(R (R Z2618 u35 35) u52 52),Z3293⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3550,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1040 u88 88),Z4962,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1896 101),(R (R Z6973 u35 35) u88 88),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2834⟩,⟨⟨(R u78 Z486 78),Z3823,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1210,Z5428,Z1210,Z1210⟩,⟨(R u44 (R u36 Z2234 36) 44),(R (R Z7376 u40 40) u104 104),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u78 Z713 78),Z4286,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u27 Z1403 27),Z5789,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2435,(R (R (R Z7770 u35 35) u40 40) u104 104),Z2435,Z2435⟩,Z3205⟩,⟨⟨(R u1 Z842 1),Z4538,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u27 Z1570 27),(R (R (R Z6461 u40 40) u88 88) u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2682,Z3309⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3594,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1103,Z5218,Z1103,Z1103⟩,⟨(R u101 Z1996 101),(R (R Z7015 u40 40) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2874⟩,⟨⟨(R u91 Z554 91),Z3861,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5474,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2287 37),(R (R Z7489 u85 85) u88 88),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3099 u108 108)⟩,⟨⟨Z733,Z4342,Z733,Z733⟩,⟨Z1470,Z5872,Z1470,Z1470⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z7808 u40 40) u52 52) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3247⟩,⟨⟨Z911,Z4620,Z911,Z911⟩,⟨Z1617,(R (R Z6608 u40 40) u104 104),Z1617,Z1617⟩,(R u37 Z2714 37),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3447,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z941 27),Z4684,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1655,(R (R (R Z6771 u4 4) u40 40) u104 104),Z1655,Z1655⟩,Z2788⟩,⟨⟨(R u72 Z380 72),Z3666,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5352,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2150,(R (R Z7194 u40 40) u104 104),Z2150,Z2150⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z617 u108 108),Z4080,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u27 Z1367 27),Z5569,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u78 Z2362 78),(R (R Z7602 u35 35) u85 85),(R u78 Z2362 78),(R u78 Z2362 78)⟩,Z3155⟩,⟨⟨Z775,Z4420,Z775,Z775⟩,⟨(R Z1521 u14 14),(R (R Z6139 u40 40) u104 104),(R Z1521 u14 14),(R Z1521 u14 14)⟩,Z2571,Z3275⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4730,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u37 Z1879 37),(R Z6892 u35 35),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2806⟩,⟨⟨(R u65 Z443 65),Z3780,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1193,Z5399,Z1193,Z1193⟩,⟨(R Z2221 u108 108),(R (R Z7312 u40 40) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z700 78),Z4240,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u91 Z1391 91),Z5718,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2414,(R (R (R Z7665 u40 40) u88 88) u104 104),Z2414,Z2414⟩,Z3192⟩,⟨⟨(R u78 (R u72 Z814 72) 78),Z4488,(R u78 (R u72 Z814 72) 78),(R u78 (R u72 Z814 72) 78)⟩,⟨(R u78 Z1543 78),(R (R Z6320 u40 40) u104 104),(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2627,Z3297⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3566,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1065,Z4988,Z1065,Z1065⟩,⟨(R u101 Z1901 101),(R Z6983 u35 35),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2841⟩,⟨⟨(R u78 Z497 78),Z3829,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1219,Z5436,Z1219,Z1219⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z7420 u85 85),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u78 Z717 78),Z4304,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u91 Z1423 91),Z5820,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2441 44),(R (R (R Z7774 u35 35) u40 40) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3209⟩,⟨⟨(R u65 Z872 65),Z4546,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1584 91),(R (R Z6501 u40 40) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2691,Z3313⟩⟩,⟨⟨⟨Z247,Z3602,Z247,Z247⟩,⟨Z1107,Z5315,Z1107,Z1107⟩,⟨(R u101 Z2000 101),(R (R Z7074 u40 40) u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2886⟩,⟨⟨Z560,Z3868,Z560,Z560⟩,⟨Z1326,Z5490,Z1326,Z1326⟩,⟨(R u101 Z2307 101),(R (R Z7514 u40 40) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3103 u108 108)⟩,⟨⟨Z752,Z4356,Z752,Z752⟩,⟨(R Z1494 u85 85),(R (R (R Z5997 u4 4) u40 40) u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u57 Z2490 57),(R (R (R Z7812 u40 40) u52 52) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3258⟩,⟨⟨Z918,Z4640,Z918,Z918⟩,⟨Z1623,(R (R (R Z6613 u40 40) u52 52) u104 104),Z1623,Z1623⟩,(R u101 Z2734 101),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3470,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z967 91),Z4700,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z6810 u4 4) u40 40) u85 85) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2793⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3727,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1150,Z5364,Z1150,Z1150⟩,⟨(R Z2166 u108 108),(R Z7232 u88 88),(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z642 u14 14),Z4096,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u27 Z1377 27),Z5591,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u78 Z2373 78),(R (R (R (R Z7608 u40 40) u52 52) u85 85) u104 104),(R u78 Z2373 78),(R u78 Z2373 78)⟩,Z3173⟩,⟨⟨Z787,Z4436,Z787,Z787⟩,⟨Z1527,(R (R Z6202 u40 40) u104 104),Z1527,Z1527⟩,Z2582,Z3279⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3521,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1025,Z4940,Z1025,Z1025⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z6924 u40 40) u104 104),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,Z2823⟩,⟨⟨Z459,Z3792,Z459,Z459⟩,⟨(R (R Z1197 u85 85) u88 88),Z5417,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2226 44),(R (R Z7345 u40 40) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u78 Z704 78),Z4254,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u27 Z1395 27),Z5736,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2421,(R (R (R Z7697 u35 35) u40 40) u104 104),Z2421,Z2421⟩,Z3197⟩,⟨⟨(R u78 (R u72 Z818 72) 78),Z4506,(R u78 (R u72 Z818 72) 78),(R u78 (R u72 Z818 72) 78)⟩,⟨Z1553,(R (R Z6401 u85 85) u88 88),Z1553,Z1553⟩,Z2641,Z3301⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1095,Z5025,Z1095,Z1095⟩,⟨(R u101 Z1939 101),(R Z7004 u35 35),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2853⟩,⟨⟨Z509,Z3835,Z509,Z509⟩,⟨(R Z1225 u8 8),Z5450,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2242 44),(R (R (R Z7453 u35 35) u40 40) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u78 Z721 78),Z4318,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u91 Z1427 91),Z5848,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2448 44),(R (R Z7792 u35 35) u52 52),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3233⟩,⟨⟨Z892,Z4592,Z892,Z892⟩,⟨(R u91 Z1591 91),(R (R (R Z6569 u35 35) u40 40) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2697 u100 100),Z3317⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),Z3615,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1111,Z5325,Z1111,Z1111⟩,⟨(R u121 Z2096 121),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R (R Z2908 u88 88) u104 104)⟩,⟨⟨(R Z586 u4 4),Z3876,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1344,Z5506,Z1344,Z1344⟩,⟨(R u101 Z2316 101),(R (R Z7541 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3111 57)⟩,⟨⟨Z758,Z4368,Z758,Z758⟩,⟨(R Z1499 u85 85),(R Z6050 u85 85),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2525 121),(R (R Z7816 u40 40) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3263⟩,⟨⟨Z924,Z4656,Z924,Z924⟩,⟨Z1628,(R (R Z6618 u40 40) u104 104),Z1628,Z1628⟩,Z2753,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,Z4666,Z930,Z930⟩,⟨Z1642,(R (R Z6624 u40 40) u104 104),Z1642,Z1642⟩,Z2771⟩,⟨⟨Z317,Z3633,Z317,Z317⟩,⟨Z1138,Z5338,Z1138,Z1138⟩,⟨Z2112,(R (R Z7146 u40 40) u104 104),Z2112,Z2112⟩,(R u57 Z2918 57)⟩,⟨⟨Z603,Z3882,Z603,Z603⟩,⟨Z1353,Z5533,Z1353,Z1353⟩,⟨Z2329,(R (R Z7567 u85 85) u88 88),Z2329,Z2329⟩,(R u121 Z3137 121)⟩,⟨⟨Z765,Z4388,Z765,Z765⟩,⟨Z1505,(R (R Z6071 u40 40) u104 104),Z1505,Z1505⟩,Z2548,Z3268⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3477,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z980 91),Z4714,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R (R Z6852 u4 4) u35 35) u52 52),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,Z2799⟩,⟨⟨(R u1 Z408 1),Z3747,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1158,Z5382,Z1158,Z1158⟩,⟨Z2207,(R (R Z7267 u40 40) u104 104),Z2207,Z2207⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z650 78),Z4120,(R u78 Z650 78),(R u78 Z650 78)⟩,⟨(R u91 Z1383 91),Z5635,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,(R (R (R Z7635 u40 40) u88 88) u104 104),Z2388,Z2388⟩,Z3180⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4456,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u78 Z1536 78),(R (R Z6261 u40 40) u104 104),(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R Z2592 u98 98),Z3284⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),Z4954,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1893 101),(R (R (R Z6963 u40 40) u85 85) u104 104),(R u101 Z1893 101),(R u101 Z1893 101)⟩,Z2831⟩,⟨⟨Z483,Z3817,Z483,Z483⟩,⟨Z1205,Z5424,Z1205,Z1205⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R (R Z7373 u40 40) u52 52) u104 104),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z710 78),Z4272,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u27 Z1400 27),Z5750,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2432,(R (R Z7709 u40 40) u104 104),Z2432,Z2432⟩,Z3202⟩,⟨⟨(R u72 Z823 72),Z4528,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u27 Z1564 27),(R (R (R Z6420 u40 40) u85 85) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2677,Z3306⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3589,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1100,Z5039,Z1100,Z1100⟩,⟨(R u37 Z1973 37),(R (R (R Z7012 u40 40) u52 52) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2861⟩,⟨⟨(R u91 Z546 91),Z3858,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5461,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2281 37),(R (R Z7465 u40 40) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3091⟩,⟨⟨Z728,Z4328,Z728,Z728⟩,⟨Z1447,Z5869,Z1447,Z1447⟩,⟨Z2471,(R (R Z7805 u40 40) u104 104),Z2471,Z2471⟩,Z3241⟩,⟨⟨Z906,Z4608,Z906,Z906⟩,⟨Z1603,(R (R Z6605 u40 40) u104 104),Z1603,Z1603⟩,(R u37 Z2708 37),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z934,Z4672,Z934,Z934⟩,⟨Z1651,(R (R (R Z6723 u4 4) u40 40) u104 104),Z1651,Z1651⟩,(R Z2779 u38 38)⟩,⟨⟨Z326,Z3641,Z326,Z326⟩,⟨(R (R Z1142 u85 85) u88 88),Z5345,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u44 Z2130 44),(R (R Z7150 u40 40) u104 104),(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z613 u108 108),Z4064,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1357,Z5555,Z1357,Z1357⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z7576 u85 85) u88 88),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,(R u121 Z3144 121)⟩,⟨⟨Z772,Z4408,Z772,Z772⟩,⟨Z1513,(R Z6133 u35 35),Z1513,Z1513⟩,(R u34 Z2561 34),Z3272⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3508,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z4724,Z990,Z990⟩,⟨(R Z1814 u100 100),(R (R (R Z6860 u4 4) u40 40) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2803⟩,⟨⟨(R u65 Z434 65),Z3754,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1169,Z5389,Z1169,Z1169⟩,⟨(R Z2217 u108 108),(R (R Z7271 u40 40) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z670,Z4220,Z670,Z670⟩,⟨(R u91 Z1388 91),Z5661,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,(R (R (R Z7662 u40 40) u88 88) u104 104),Z2401,Z2401⟩,Z3186⟩,⟨⟨(R u72 Z808 72),Z4470,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u78 Z1540 78),(R (R Z6317 u40 40) u104 104),(R u78 Z1540 78),(R u78 Z1540 78)⟩,Z2621,Z3294⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3551,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1041 u88 88),Z4963,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1897 101),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2837⟩,⟨⟨Z488,Z3824,Z488,Z488⟩,⟨Z1212,Z5429,Z1212,Z1212⟩,⟨(R u44 Z2235 44),(R Z7394 u52 52),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z2998⟩,⟨⟨(R u78 Z714 78),Z4288,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u27 Z1404 27),Z5793,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2436 44),(R (R (R Z7771 u35 35) u40 40) u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3206⟩,⟨⟨Z852,Z4540,Z852,Z852⟩,⟨(R u27 Z1571 27),(R (R (R Z6462 u40 40) u88 88) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2684,Z3310⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3596,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1104,Z5264,Z1104,Z1104⟩,⟨(R u101 Z1997 101),(R (R Z7045 u40 40) u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z2880 u40 40) u52 52)⟩,⟨⟨(R u91 Z555 91),Z3862,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5477,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2290 37),(R (R (R Z7493 u40 40) u85 85) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3100⟩,⟨⟨Z739,Z4344,Z739,Z739⟩,⟨Z1473,(R Z5957 u4 4),Z1473,Z1473⟩,⟨(R Z2485 u104 104),(R (R Z7809 u40 40) u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3251⟩,⟨⟨Z913,Z4624,Z913,Z913⟩,⟨Z1620,(R (R Z6609 u40 40) u104 104),Z1620,Z1620⟩,(R u37 Z2716 37),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3449,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),Z4688,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1656 u88 88),(R (R (R Z6785 u4 4) u40 40) u104 104),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2790⟩,⟨⟨(R u72 Z381 72),Z3668,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R Z1146 u85 85),Z5356,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2162,(R (R Z7207 u40 40) u104 104),Z2162,Z2162⟩,(R u121 Z2935 121)⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,⟨(R u27 Z1368 27),Z5581,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2367,(R (R Z7604 u35 35) u85 85),Z2367,Z2367⟩,Z3158⟩,⟨⟨Z776,Z4422,Z776,Z776⟩,⟨(R Z1524 u14 14),(R Z6153 u52 52),(R Z1524 u14 14),(R Z1524 u14 14)⟩,Z2574,Z3276⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3515,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4732,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u37 Z1880 37),(R (R Z6893 u40 40) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2811⟩,⟨⟨(R u65 Z447 65),Z3784,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1194,Z5400,Z1194,Z1194⟩,⟨Z2222,(R (R (R Z7324 u40 40) u85 85) u104 104),Z2222,Z2222⟩,(R u57 Z2955 57)⟩,⟨⟨(R u78 Z701 78),Z4244,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u91 Z1392 91),Z5722,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2415,(R (R (R Z7666 u40 40) u88 88) u104 104),Z2415,Z2415⟩,Z3193⟩,⟨⟨(R u78 Z815 78),Z4492,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u78 Z1545 78),(R (R Z6369 u40 40) u104 104),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2630,Z3298⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3568,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1066,Z5003,Z1066,Z1066⟩,⟨(R u101 Z1902 101),(R (R Z6984 u40 40) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2843⟩,⟨⟨(R u78 Z498 78),Z3830,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1222 u8 8),Z5441,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2239 44),(R Z7421 u85 85),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u78 Z718 78),Z4308,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u91 Z1424 91),Z5829,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2442 44),(R (R (R Z7775 u35 35) u40 40) u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3210⟩,⟨⟨(R Z878 u85 85),Z4548,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1585 91),(R (R Z6502 u40 40) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2694 u100 100),Z3314⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3603,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1108,Z5316,Z1108,Z1108⟩,⟨(R Z2009 u104 104),(R (R Z7087 u40 40) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2887⟩,⟨⟨Z565,Z3873,Z565,Z565⟩,⟨Z1329,Z5491,Z1329,Z1329⟩,⟨(R u101 Z2310 101),(R (R (R Z7531 u35 35) u40 40) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3105⟩,⟨⟨Z754,Z4360,Z754,Z754⟩,⟨(R Z1495 u85 85),(R (R (R Z5998 u4 4) u40 40) u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u57 Z2493 57),(R (R (R Z7813 u40 40) u52 52) u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3259⟩,⟨⟨Z920,Z4644,Z920,Z920⟩,⟨Z1625,(R (R (R Z6614 u40 40) u52 52) u104 104),Z1625,Z1625⟩,(R u101 Z2738 101),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4704,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6817 u4 4) u85 85),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2794⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z3742,(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨Z1151,Z5366,Z1151,Z1151⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7240 u40 40) u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2940 121)⟩,⟨⟨(R Z643 u14 14),Z4100,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u91 Z1378 91),Z5596,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u78 Z2374 78),(R (R (R Z7609 u40 40) u85 85) u104 104),(R u78 Z2374 78),(R u78 Z2374 78)⟩,Z3174⟩,⟨⟨Z796,Z4442,Z796,Z796⟩,⟨(R u78 Z1529 78),(R (R Z6203 u40 40) u104 104),(R u78 Z1529 78),(R u78 Z1529 78)⟩,Z2585,Z3280⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3522,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1029,Z4941,Z1029,Z1029⟩,⟨(R u101 Z1889 101),(R (R Z6938 u40 40) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2824⟩,⟨⟨Z475,Z3810,Z475,Z475⟩,⟨(R (R Z1198 u85 85) u88 88),Z5418,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2227 44),(R (R (R Z7362 u35 35) u40 40) u104 104),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u78 Z705 78),Z4258,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u27 Z1396 27),Z5737,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2427,(R Z7702 u35 35),Z2427,Z2427⟩,Z3198⟩,⟨⟨(R u78 Z819 78),Z4508,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u27 Z1554 27),(R Z6406 u85 85),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2642,Z3302⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,Z5026,Z1096,Z1096⟩,⟨(R u101 Z1940 101),(R Z7006 u35 35),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2855⟩,⟨⟨(R u27 Z518 27),Z3837,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1227 u8 8),Z5451,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z7457 u35 35) u52 52),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u78 Z722 78),Z4320,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u91 Z1428 91),Z5849,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2451,(R Z7794 u35 35),Z2451,Z2451⟩,Z3234⟩,⟨⟨Z894,Z4594,Z894,Z894⟩,⟨(R u91 Z1592 91),(R (R (R Z6570 u35 35) u40 40) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2698 u100 100),Z3319⟩⟩,⟨⟨⟨(R u78 (R u72 Z284 72) 78),Z3616,(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1112,Z5326,Z1112,Z1112⟩,⟨(R u121 Z2100 121),(R (R Z7120 u40 40) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z2909 u88 88) u104 104)⟩,⟨⟨Z592,Z3877,Z592,Z592⟩,⟨Z1347,Z5507,Z1347,Z1347⟩,⟨(R u101 Z2317 101),(R (R (R Z7542 u40 40) u52 52) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z759,Z4372,Z759,Z759⟩,⟨Z1500,(R Z6052 u85 85),Z1500,Z1500⟩,⟨(R u121 Z2529 121),(R (R Z7817 u40 40) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3264⟩,⟨⟨Z925,Z4658,Z925,Z925⟩,⟨Z1629,(R (R Z6620 u40 40) u104 104),Z1629,Z1629⟩,Z2758,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,Z4668,Z931,Z931⟩,⟨Z1644,(R (R Z6625 u40 40) u104 104),Z1644,Z1644⟩,(R Z2776 u38 38)⟩,⟨⟨(R Z322 u8 8),Z3635,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1139,Z5339,Z1139,Z1139⟩,⟨Z2117,(R (R Z7147 u40 40) u104 104),Z2117,Z2117⟩,(R u57 Z2925 57)⟩,⟨⟨Z605,Z3883,Z605,Z605⟩,⟨Z1354,Z5535,Z1354,Z1354⟩,⟨Z2332,(R (R (R Z7569 u35 35) u85 85) u88 88),Z2332,Z2332⟩,(R u121 Z3138 121)⟩,⟨⟨Z768,Z4396,Z768,Z768⟩,⟨Z1507,(R (R Z6072 u40 40) u104 104),Z1507,Z1507⟩,(R u34 Z2551 34),Z3269⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z982 91),Z4716,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1811,(R (R (R Z6857 u4 4) u40 40) u104 104),Z1811,Z1811⟩,Z2800⟩,⟨⟨(R u1 Z411 1),Z3749,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1161,Z5383,Z1161,Z1161⟩,⟨Z2209,(R (R (R Z7268 u40 40) u52 52) u104 104),Z2209,Z2209⟩,Z2946⟩,⟨⟨(R u78 Z651 78),Z4192,(R u78 Z651 78),(R u78 Z651 78)⟩,⟨(R u91 Z1384 91),Z5636,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,(R (R (R (R Z7652 u35 35) u40 40) u88 88) u104 104),Z2389,Z2389⟩,Z3181⟩,⟨⟨(R u78 (R u72 Z805 72) 78),Z4460,(R u78 (R u72 Z805 72) 78),(R u78 (R u72 Z805 72) 78)⟩,⟨Z1537,(R (R Z6262 u40 40) u104 104),Z1537,Z1537⟩,(R Z2593 u98 98),Z3291⟩⟩,⟨⟨⟨Z88,Z3545,Z88,Z88⟩,⟨(R Z1037 u88 88),Z4957,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1894 101),(R Z6968 u85 85),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2832⟩,⟨⟨(R Z484 u14 14),Z3818,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1206,Z5425,Z1206,Z1206⟩,⟨(R u44 (R u36 Z2232 36) 44),(R (R Z7374 u40 40) u104 104),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u78 Z711 78),Z4280,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u27 Z1401 27),Z5751,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2433,(R (R Z7710 u40 40) u104 104),Z2433,Z2433⟩,Z3203⟩,⟨⟨Z830,Z4532,Z830,Z830⟩,⟨(R u27 Z1565 27),(R Z6438 u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2678,Z3307⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3591,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1101,Z5206,Z1101,Z1101⟩,⟨(R u37 Z1974 37),(R (R Z7013 u40 40) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2863⟩,⟨⟨(R u91 Z548 91),Z3859,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5462,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2284 37),(R (R Z7466 u40 40) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3093⟩,⟨⟨Z729,Z4336,Z729,Z729⟩,⟨Z1455,Z5870,Z1455,Z1455⟩,⟨Z2477,(R (R Z7806 u40 40) u104 104),Z2477,Z2477⟩,Z3245⟩,⟨⟨Z908,Z4612,Z908,Z908⟩,⟨Z1606,(R (R Z6606 u40 40) u104 104),Z1606,Z1606⟩,(R u37 Z2710 37),Z3341⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3443,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z935,Z4676,Z935,Z935⟩,⟨(R Z1653 u88 88),(R (R (R Z6740 u4 4) u40 40) u104 104),(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2781⟩,⟨⟨(R u72 Z334 72),Z3661,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5349,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 (R u34 Z2132 34) 44),(R (R Z7151 u40 40) u104 104),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z614 u108 108),Z4068,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1358,Z5556,Z1358,Z1358⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R (R Z7580 u40 40) u85 85) u104 104),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,(R u121 Z3149 121)⟩,⟨⟨Z773,Z4412,Z773,Z773⟩,⟨Z1515,(R (R Z6137 u40 40) u104 104),Z1515,Z1515⟩,(R Z2563 u52 52),Z3273⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3509,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1000,Z4726,Z1000,Z1000⟩,⟨(R Z1815 u100 100),(R (R (R Z6861 u4 4) u40 40) u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2804⟩,⟨⟨(R u65 Z437 65),Z3756,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1170,Z5390,Z1170,Z1170⟩,⟨(R Z2219 u108 108),Z7280,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 Z698 78),Z4224,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u91 Z1389 91),Z5673,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2404,(R (R (R (R Z7663 u40 40) u52 52) u88 88) u104 104),Z2404,Z2404⟩,Z3187⟩,⟨⟨Z810,Z4472,Z810,Z810⟩,⟨Z1541,(R (R Z6318 u40 40) u104 104),Z1541,Z1541⟩,Z2623,Z3295⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3563,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1044,Z4970,Z1044,Z1044⟩,⟨(R u101 Z1898 101),(R (R Z6978 u52 52) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2839⟩,⟨⟨(R u78 Z491 78),Z3825,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1214,Z5431,Z1214,Z1214⟩,⟨(R u44 Z2236 44),(R (R Z7403 u40 40) u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u78 Z715 78),Z4292,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u91 Z1421 91),Z5798,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,(R (R (R (R Z7772 u35 35) u40 40) u52 52) u104 104),Z2438,Z2438⟩,Z3207⟩,⟨⟨(R u65 Z859 65),Z4542,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1572 27),(R (R (R Z6463 u40 40) u88 88) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2686,Z3311⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3598,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1105,Z5313,Z1105,Z1105⟩,⟨(R u101 Z1998 101),(R (R Z7060 u40 40) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R Z2881 u52 52)⟩,⟨⟨(R u91 Z557 91),Z3864,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1307,Z5478,Z1307,Z1307⟩,⟨(R u37 Z2291 37),(R Z7498 u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R Z3101 u108 108)⟩,⟨⟨Z742,Z4348,Z742,Z742⟩,⟨Z1477,(R (R Z5994 u4 4) u35 35),Z1477,Z1477⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7810 u40 40) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3252⟩,⟨⟨Z914,Z4628,Z914,Z914⟩,⟨Z1621,(R (R Z6610 u40 40) u104 104),Z1621,Z1621⟩,(R u101 Z2729 101),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),Z4692,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1657 u88 88),(R (R Z6797 u4 4) u35 35),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2791⟩,⟨⟨(R u72 Z384 72),Z3670,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R Z1147 u88 88),Z5360,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R Z7219 u40 40) u85 85) u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z639 u14 14),Z4092,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R u27 Z1371 27),Z5583,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u78 Z2368 78),(R (R (R Z7606 u40 40) u85 85) u104 104),(R u78 Z2368 78),(R u78 Z2368 78)⟩,Z3166⟩,⟨⟨Z777,Z4424,Z777,Z777⟩,⟨(R Z1525 u14 14),(R Z6185 u88 88),(R Z1525 u14 14),(R Z1525 u14 14)⟩,Z2578,Z3277⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1018,Z4921,Z1018,Z1018⟩,⟨(R u37 Z1881 37),(R (R Z6909 u40 40) u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2813⟩,⟨⟨(R u65 Z450 65),Z3787,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5401,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2224 44),(R Z7330 u85 85),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u78 Z702 78),Z4248,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u91 Z1393 91),Z5734,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,(R (R Z7683 u52 52) u88 88),Z2418,Z2418⟩,Z3194⟩,⟨⟨(R u78 Z816 78),Z4500,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u78 Z1546 78),(R (R Z6370 u40 40) u104 104),(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2632,Z3299⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3569,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1067,Z5021,Z1067,Z1067⟩,⟨(R u101 Z1903 101),(R (R (R Z7001 u35 35) u40 40) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2845⟩,⟨⟨Z501,Z3832,Z501,Z501⟩,⟨Z1223,Z5443,Z1223,Z1223⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R (R Z7426 u40 40) u88 88) u104 104),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u78 Z719 78),Z4312,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u91 Z1425 91),Z5840,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2445,(R Z7782 u35 35),Z2445,Z2445⟩,Z3211⟩,⟨⟨Z883,Z4550,Z883,Z883⟩,⟨(R u91 Z1586 91),(R (R Z6503 u40 40) u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2695,Z3315⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3613,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1109,Z5320,Z1109,Z1109⟩,⟨(R Z2086 u33 33),(R (R (R Z7099 u40 40) u85 85) u104 104),(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z2890⟩,⟨⟨(R u44 Z569 44),Z3874,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1330,Z5492,Z1330,Z1330⟩,⟨(R u101 Z2311 101),(R Z7537 u35 35),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z755,Z4362,Z755,Z755⟩,⟨Z1496,(R (R (R Z5999 u4 4) u40 40) u104 104),Z1496,Z1496⟩,⟨(R u57 Z2499 57),(R (R (R Z7814 u40 40) u52 52) u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3260⟩,⟨⟨Z921,Z4648,Z921,Z921⟩,⟨Z1626,(R (R (R Z6615 u40 40) u52 52) u104 104),Z1626,Z1626⟩,(R u101 Z2740 101),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z973 91),Z4708,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z6821 u4 4) u40 40) u88 88) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2795⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z3743,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨Z1152,Z5370,Z1152,Z1152⟩,⟨(R Z2168 u98 98),(R (R (R Z7257 u35 35) u40 40) u104 104),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2941 121)⟩,⟨⟨Z644,Z4108,Z644,Z644⟩,⟨(R u91 Z1379 91),Z5601,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2376,(R (R (R Z7610 u40 40) u85 85) u104 104),Z2376,Z2376⟩,Z3175⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4444,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u78 Z1532 78),(R (R Z6204 u40 40) u104 104),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R Z2588 u98 98),Z3281⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1030,Z4943,Z1030,Z1030⟩,⟨(R u101 Z1890 101),(R (R Z6951 u40 40) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2828⟩,⟨⟨(R Z480 u14 14),Z3811,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1199 u88 88),Z5419,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z7364 u35 35),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u78 Z706 78),Z4260,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u27 Z1397 27),Z5747,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2429,(R (R Z7706 u40 40) u104 104),Z2429,Z2429⟩,Z3199⟩,⟨⟨(R u72 Z820 72),Z4520,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u27 Z1558 27),(R (R (R Z6417 u40 40) u85 85) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2644,Z3303⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3575,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1097,Z5029,Z1097,Z1097⟩,⟨(R u101 Z1941 101),(R Z7008 u35 35),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2856⟩,⟨⟨(R u27 Z522 27),Z3839,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5452,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2246 44),(R (R Z7462 u40 40) u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3052⟩,⟨⟨(R u78 Z723 78),Z4322,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u91 Z1429 91),Z5850,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2454 44),(R Z7796 u35 35),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3237⟩,⟨⟨Z896,Z4596,Z896,Z896⟩,⟨(R u91 Z1596 91),(R (R (R Z6571 u35 35) u40 40) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2699 u100 100),Z3321⟩⟩,⟨⟨⟨(R u78 (R u72 Z287 72) 78),Z3619,(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1113,Z5329,Z1113,Z1113⟩,⟨(R u121 Z2102 121),(R (R (R Z7137 u35 35) u40 40) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z2910 u88 88) u104 104)⟩,⟨⟨Z593,Z3879,Z593,Z593⟩,⟨Z1348,Z5508,Z1348,Z1348⟩,⟨(R u101 Z2320 101),(R (R Z7543 u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3118 57)⟩,⟨⟨Z760,Z4376,Z760,Z760⟩,⟨Z1501,Z6058,Z1501,Z1501⟩,Z2537,Z3265⟩,⟨⟨Z926,Z4660,Z926,Z926⟩,⟨Z1631,(R (R Z6621 u40 40) u104 104),Z1631,Z1631⟩,Z2764,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,Z4669,Z932,Z932⟩,⟨Z1645,(R (R Z6626 u40 40) u104 104),Z1645,Z1645⟩,(R Z2777 u38 38)⟩,⟨⟨(R Z323 u8 8),Z3637,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1140,Z5340,Z1140,Z1140⟩,⟨(R u44 (R u34 Z2119 34) 44),(R (R (R Z7148 u40 40) u52 52) u104 104),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,(R u57 Z2929 57)⟩,⟨⟨Z608,Z3886,Z608,Z608⟩,⟨Z1355,Z5538,Z1355,Z1355⟩,⟨Z2341,(R (R (R (R Z7570 u40 40) u85 85) u88 88) u104 104),Z2341,Z2341⟩,(R u121 Z3142 121)⟩,⟨⟨Z770,Z4400,Z770,Z770⟩,⟨Z1509,Z6090,Z1509,Z1509⟩,(R u34 Z2558 34),Z3270⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z4720,Z985,Z985⟩,⟨(R Z1812 u100 100),(R (R (R Z6858 u4 4) u40 40) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2801⟩,⟨⟨(R u1 Z415 1),Z3750,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1163,Z5385,Z1163,Z1163⟩,⟨Z2211,(R (R Z7269 u40 40) u104 104),Z2211,Z2211⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z654 78),Z4198,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u91 Z1385 91),Z5656,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,(R (R Z7658 u35 35) u88 88),Z2392,Z2392⟩,Z3182⟩,⟨⟨(R u78 Z806 78),Z4464,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u78 Z1538 78),(R (R Z6263 u40 40) u104 104),(R u78 Z1538 78),(R u78 Z1538 78)⟩,Z2594,Z3292⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1038 u88 88),Z4959,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1895 101),(R Z6970 u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2833⟩,⟨⟨(R Z485 u14 14),Z3820,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1208,Z5427,Z1208,Z1208⟩,⟨(R u44 Z2233 44),(R (R Z7375 u40 40) u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z712 78),Z4284,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u27 Z1402 27),Z5752,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2434,(R (R Z7711 u40 40) u104 104),Z2434,Z2434⟩,Z3204⟩,⟨⟨(R u1 Z836 1),Z4536,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1566 27),(R Z6449 u88 88),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2680,Z3308⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3593,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1102,Z5208,Z1102,Z1102⟩,⟨(R u101 Z1995 101),(R (R Z7014 u40 40) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2868⟩,⟨⟨(R u91 Z550 91),Z3860,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5463,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2285 37),(R (R Z7467 u40 40) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3096⟩,⟨⟨Z732,Z4340,Z732,Z732⟩,⟨Z1469,Z5871,Z1469,Z1469⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7807 u40 40) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3246⟩,⟨⟨Z910,Z4616,Z910,Z910⟩,⟨Z1615,(R (R Z6607 u40 40) u104 104),Z1615,Z1615⟩,(R u37 Z2712 37),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3446,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z4680,Z936,Z936⟩,⟨(R Z1654 u88 88),(R (R (R Z6756 u4 4) u40 40) u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2783⟩,⟨⟨Z352,Z3663,Z352,Z352⟩,⟨(R (R Z1144 u85 85) u88 88),Z5350,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u34 Z2135 34),(R (R Z7180 u40 40) u104 104),(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z616 u108 108),Z4072,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1363 27),Z5568,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R (R (R Z7597 u35 35) u40 40) u85 85) u104 104),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨Z774,Z4416,Z774,Z774⟩,⟨Z1518,(R (R Z6138 u40 40) u104 104),Z1518,Z1518⟩,Z2568,Z3274⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3510,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1011 u52 52),Z4728,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1817,(R (R (R Z6862 u4 4) u40 40) u104 104),Z1817,Z1817⟩,Z2805⟩,⟨⟨(R u65 Z441 65),Z3776,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1173,Z5394,Z1173,Z1173⟩,⟨(R Z2220 u108 108),(R (R Z7299 u40 40) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u78 Z699 78),Z4228,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1390 91),Z5691,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2406,(R (R (R Z7664 u40 40) u88 88) u104 104),Z2406,Z2406⟩,Z3188⟩,⟨⟨(R u72 Z811 72),Z4480,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u78 Z1542 78),(R (R Z6319 u40 40) u104 104),(R u78 Z1542 78),(R u78 Z1542 78)⟩,Z2626,Z3296⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,Z4975,Z1063,Z1063⟩,⟨(R u101 Z1899 101),(R Z6979 u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2840⟩,⟨⟨(R u78 Z496 78),Z3828,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1216,Z5432,Z1216,Z1216⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R (R Z7415 u40 40) u85 85) u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u78 Z716 78),Z4300,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u91 Z1422 91),Z5799,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2439,(R (R (R Z7773 u35 35) u40 40) u104 104),Z2439,Z2439⟩,Z3208⟩,⟨⟨(R u65 Z866 65),Z4544,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2688,Z3312⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3601,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1106,Z5314,Z1106,Z1106⟩,⟨(R u101 Z1999 101),(R Z7073 u35 35),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R (R Z2884 u40 40) u52 52)⟩,⟨⟨(R u91 Z558 91),Z3866,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1324,Z5484,Z1324,Z1324⟩,⟨(R u101 Z2304 101),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3102 u108 108)⟩,⟨⟨Z749,Z4352,Z749,Z749⟩,⟨Z1489,(R (R Z5996 u4 4) u35 35),Z1489,Z1489⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7811 u40 40) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3257⟩,⟨⟨Z916,Z4636,Z916,Z916⟩,⟨Z1622,(R (R Z6611 u40 40) u104 104),Z1622,Z1622⟩,(R u101 Z2732 101),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3469,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z964 91),Z4696,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1658 u88 88),(R (R (R Z6798 u4 4) u40 40) u104 104),(R Z1658 u88 88),(R Z1658 u88 88)⟩,Z2792⟩,⟨⟨(R u72 Z390 72),Z3703,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1148,Z5361,Z1148,Z1148⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R (R Z7230 u40 40) u88 88) u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z640 u14 14),Z4094,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R u27 Z1374 27),Z5587,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u78 Z2371 78),(R (R (R Z7607 u40 40) u85 85) u104 104),(R u78 Z2371 78),(R u78 Z2371 78)⟩,Z3172⟩,⟨⟨Z783,Z4428,Z783,Z783⟩,⟨(R Z1526 u14 14),(R (R Z6201 u40 40) u104 104),(R Z1526 u14 14),(R Z1526 u14 14)⟩,Z2580,Z3278⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3519,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1019,Z4939,Z1019,Z1019⟩,⟨(R u37 Z1885 37),(R Z6923 u35 35),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2815⟩,⟨⟨Z455,Z3789,Z455,Z455⟩,⟨(R (R Z1196 u85 85) u88 88),Z5415,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R (R Z7335 u40 40) u88 88) u104 104),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u78 Z703 78),Z4252,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1394,Z5735,Z1394,Z1394⟩,⟨Z2420,(R Z7685 u88 88),Z2420,Z2420⟩,Z3195⟩,⟨⟨(R u78 (R u72 Z817 72) 78),Z4504,(R u78 (R u72 Z817 72) 78),(R u78 (R u72 Z817 72) 78)⟩,⟨Z1548,(R (R Z6371 u40 40) u104 104),Z1548,Z1548⟩,Z2639,Z3300⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3570,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1068,Z5022,Z1068,Z1068⟩,⟨(R u101 Z1904 101),(R Z7003 u35 35),(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2850⟩,⟨⟨(R u78 Z504 78),Z3833,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R Z1224 u8 8),Z5447,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z7436 u40 40) u104 104),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u78 Z720 78),Z4314,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u91 Z1426 91),Z5847,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2447 44),(R (R Z7791 u35 35) u52 52),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3219⟩,⟨⟨Z887,Z4552,Z887,Z887⟩,⟨(R u91 Z1590 91),(R (R Z6504 u40 40) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2696 u100 100),Z3316⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3614,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1110,Z5324,Z1110,Z1110⟩,⟨(R u121 Z2093 121),(R (R Z7109 u35 35) u88 88),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2896⟩,⟨⟨(R u44 Z578 44),Z3875,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1331,Z5505,Z1331,Z1331⟩,⟨(R u101 Z2313 101),(R (R Z7540 u40 40) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3110 57)⟩,⟨⟨Z757,Z4364,Z757,Z757⟩,⟨(R Z1498 u85 85),(R (R (R Z6000 u4 4) u40 40) u104 104),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2516 121),(R (R Z7815 u40 40) u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3262⟩,⟨⟨Z922,Z4652,Z922,Z922⟩,⟨Z1627,(R (R (R Z6616 u40 40) u52 52) u104 104),Z1627,Z1627⟩,(R Z2748 u85 85),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3473,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z977 91),Z4710,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u36 (R u34 Z1726 34) 36),(R (R (R Z6831 u4 4) u40 40) u104 104),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,Z2796⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z3745,(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨Z1154,Z5371,Z1154,Z1154⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z7259 u35 35),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z647 78),Z4112,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u91 Z1380 91),Z5604,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,(R (R (R Z7611 u40 40) u85 85) u104 104),Z2382,Z2382⟩,Z3178⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4448,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u78 Z1534 78),Z6210,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R Z2590 u98 98),Z3282⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,Z4952,Z1031,Z1031⟩,⟨(R u101 Z1891 101),(R Z6960 u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2829⟩,⟨⟨(R Z481 u14 14),Z3813,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1202,Z5420,Z1202,Z1202⟩,⟨(R u44 Z2229 44),(R (R Z7371 u40 40) u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 Z707 78),Z4264,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u27 Z1398 27),Z5748,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2430,(R (R Z7707 u40 40) u104 104),Z2430,Z2430⟩,Z3200⟩,⟨⟨(R u72 Z821 72),Z4524,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u27 Z1559 27),(R (R (R Z6418 u40 40) u85 85) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2646,Z3304⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3577,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1098,Z5033,Z1098,Z1098⟩,⟨Z1958,(R (R Z7010 u40 40) u104 104),Z1958,Z1958⟩,Z2858⟩,⟨⟨(R u91 Z541 91),Z3841,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5457,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2276,(R (R Z7463 u40 40) u104 104),Z2276,Z2276⟩,(R Z3074 u52 52)⟩,⟨⟨Z724,Z4324,Z724,Z724⟩,⟨(R u91 Z1430 91),Z5851,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2464,(R (R Z7803 u40 40) u104 104),Z2464,Z2464⟩,Z3239⟩,⟨⟨Z898,Z4600,Z898,Z898⟩,⟨(R u91 Z1597 91),(R (R (R Z6572 u35 35) u40 40) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2700,Z3326⟩⟩,⟨⟨⟨(R u78 (R u72 Z288 72) 78),Z3620,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1114,Z5331,Z1114,Z1114⟩,⟨(R u121 Z2106 121),(R Z7139 u35 35),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z2911 u88 88) u104 104)⟩,⟨⟨Z596,Z3880,Z596,Z596⟩,⟨Z1350,Z5512,Z1350,Z1350⟩,⟨(R u101 Z2322 101),(R (R Z7544 u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z761,Z4378,Z761,Z761⟩,⟨Z1502,(R (R Z6069 u40 40) u104 104),Z1502,Z1502⟩,Z2541,Z3266⟩,⟨⟨Z927,Z4662,Z927,Z927⟩,⟨Z1635,(R (R Z6622 u40 40) u104 104),Z1635,Z1635⟩,Z2766,Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29967 ok29967)
