import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s23896 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035930178205564986) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 9298239993616737894484) (lf 1433647) (lf 1433647)) (node (lf 6376104027) (lf 1071938082557263892) (lf 6376104027) (lf 6376104027)) (lf 3178761)) (node (node (lf 1122313) (lf 1080989267981631588) (lf 1122313) (lf 1122313)) (node (lf 12416622761) (lf 15838666860) (lf 12416622761) (lf 12416622761)) (node (lf 8121098343) (lf 129755660517446) (lf 8121098343) (lf 8121098343)) (lf 3342661)) (node (node (lf 1261021641035644936) (lf 1080962874132037660) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 811075) (lf 891787498379329544) (lf 811075) (lf 811075)) (lf 131407411994799) (lf 92368305192984)) (node (node (lf 125905424130181) (lf 1144008871808335916) (lf 125905424130181) (lf 125905424130181)) (node (lf 8634058124478226382986) (lf 666610815545278478) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 13872528070710259515448) (lf 900827139132686376))) (node (node (node (lf 1138823) (lf 126456924258368) (lf 1138823) (lf 1138823)) (node (lf 1482931) (lf 1112470481216372748) (lf 1482931) (lf 1482931)) (node (lf 1567320846287667228) (lf 10335813658) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3375385)) (node (node (lf 147337511018500) (lf 1117024658312331376) (lf 147337511018500) (lf 147337511018500)) (node (lf 1548349) (lf 16576643152) (lf 1548349) (lf 1548349)) (node (lf 13282196221107966115880) (lf 15838740588) (lf 13282196221107966115880) (lf 13282196221107966115880)) (lf 3342673)) (node (node (lf 119859250946186) (lf 1080973869248479260) (lf 119859250946186) (lf 119859250946186)) (node (lf 1630279) (lf 666609719254876172) (lf 1630279) (lf 1630279)) (lf 7584194641) (lf 136348770959384)) (node (node (lf 11745435815) (lf 9297996781644673400884) (lf 11745435815) (lf 11745435815)) (node (lf 13893165199) (lf 7231970431693979353102) (lf 13893165199) (lf 13893165199)) (lf 2072701) (lf 94567328645164))) (node (node (node (lf 1409392645) (lf 1035937878545055816) (lf 1409392645) (lf 1409392645)) (node (lf 6936804533563976614036) (lf 12013699092) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7315693637) (lf 11006623780) (lf 7315693637) (lf 7315693637)) (lf 3227941)) (node (node (lf 82814444134824463330082835) (lf 131948911755288) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 68723839311901) (lf 6051198663690790535176) (lf 68723839311901) (lf 68723839311901)) (node (lf 13429734148749317144620) (lf 1071964470836445252) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3514795)) (node (node (lf 52228882882575) (lf 1080973869248479262) (lf 52228882882575) (lf 52228882882575)) (node (lf 5436416071) (lf 9395896332) (lf 5436416071) (lf 5436416071)) (lf 2056371) (lf 116561319460892)) (node (node (lf 828755251310133384) (lf 9298059835337991585850) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1744981) (lf 693635712783958036) (lf 1744981) (lf 1744981)) (lf 139104597409980) (lf 900827139535339566))) (node (node (node (lf 1105927) (lf 1080980471888609364) (lf 1105927) (lf 1105927)) (node (lf 1564839) (lf 12617932860) (lf 1564839) (lf 1564839)) (node (lf 1892455) (lf 12617121852) (lf 1892455) (lf 1892455)) (lf 3473719)) (node (node (lf 83418980840616371454885892) (lf 1035920280117379100) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362592315) (lf 103363220307976) (lf 4362592315) (lf 4362592315)) (lf 9298240007368016167116) (lf 3539315)) (node (node (lf 55528894275589) (lf 8855473075661373751336) (lf 55528894275589) (lf 55528894275589)) (node (lf 876635) (lf 891789698342109196) (lf 876635) (lf 876635)) (lf 16712114357) (lf 13086752798)) (node (node (lf 4094009381) (lf 1144052852273938496) (lf 4094009381) (lf 4094009381)) (node (lf 12618104419007622332438) (lf 130851816718356) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 70926889525313) (lf 1026919680415924276)))) (node (node (node (node (lf 155655) (lf 1116999922454822970) (lf 155655) (lf 155655)) (node (lf 131403384938639) (lf 8855473108646722584676) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586587) (lf 1071938083765469204) (lf 6107586587) (lf 6107586587)) (lf 3178765)) (node (node (lf 9740205152083657170950) (lf 1135032463510175844) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1531963) (lf 15972884590) (lf 1531963) (lf 1531963)) (node (lf 8121016361) (lf 770128) (lf 8121016361) (lf 8121016361)) (lf 3293511)) (node (node (lf 1261038683667202056) (lf 900822184887795740) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1859779) (lf 74773099675656) (lf 1859779) (lf 1859779)) (lf 8855513644349823500462) (lf 13086752792)) (node (node (lf 125906229436549) (lf 8855464070661142249516) (lf 125906229436549) (lf 125906229436549)) (node (lf 1695823) (lf 90169483231246) (lf 1695823) (lf 1695823)) (lf 8389615723) (lf 1035935127954047016))) (node (node (node (lf 1204363) (lf 136352529055808) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 9396215820) (lf 1482805) (lf 1482805)) (node (lf 12913148743045081579550) (lf 7305793443383040573466) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3490073)) (node (node (lf 1171471) (lf 1135039060579942512) (lf 1171471) (lf 1171471)) (node (lf 68723839311931) (lf 5460866824533992112136) (lf 68723839311931) (lf 68723839311931)) (node (lf 893035) (lf 882808889648119868) (lf 893035) (lf 893035)) (lf 3359063)) (node (node (lf 51129237069845) (lf 1080980466318344220) (lf 51129237069845) (lf 51129237069845)) (node (lf 98531217785703672605851654) (lf 7305604284502109274124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175186156) (lf 139647305891864)) (node (node (lf 15503581351) (lf 1116991671687970868) (lf 15503581351) (lf 15503581351)) (node (lf 184723389923400) (lf 882783600880680974) (lf 184723389923400) (lf 184723389923400)) (lf 70926889492541) (lf 1026915282369413164))) (node (node (node (lf 4630683653) (lf 1117002671837872200) (lf 4630683653) (lf 4630683653)) (node (lf 9002857884217955877012) (lf 81369229582356) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 107598678076771388835266596) (lf 7231970443788607258660) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457321)) (node (node (lf 10403111059) (lf 98960341893144) (lf 10403111059) (lf 10403111059)) (node (lf 68723570745373) (lf 7305577260705321746440) (lf 68723570745373) (lf 68723570745373)) (node (lf 139104127639781) (lf 1062958370958999622) (lf 139104127639781) (lf 139104127639781)) (lf 3309929)) (node (node (lf 1335331) (lf 8855274917277769089064) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 130851279847436) (lf 44535120437257) (lf 44535120437257)) (lf 2007157) (lf 131950724382748)) (node (node (lf 101166412497032) (lf 1080973869248479296) (lf 101166412497032) (lf 101166412497032)) (node (lf 12544308438262509879316) (lf 6936714443421567451156) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140204511772910) (lf 1080971124630487086))) (node (node (node (lf 4764803079) (lf 1135023667417153620) (lf 4764803079) (lf 4764803079)) (node (lf 2023591) (lf 13154312260) (lf 2023591) (lf 2023591)) (node (lf 131407143526599) (lf 130854501072956) (lf 131407143526599) (lf 131407143526599)) (lf 3506491)) (node (node (lf 116560313360530) (lf 837764092583575580) (lf 116560313360530) (lf 116560313360530)) (node (lf 4228341791) (lf 9127559176) (lf 4228341791) (lf 4228341791)) (lf 9298226494919463764140) (lf 3449251)) (node (node (lf 88255274414894044026257412) (lf 9372026945722454507560) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1794253) (lf 76972122832908) (lf 1794253) (lf 1794253)) (lf 16443547861) (lf 117657073008670)) (node (node (lf 7315365933) (lf 8855401035659521736776) (lf 7315365933) (lf 7315365933)) (node (lf 1761493) (lf 8781496937186935144468) (lf 1761493) (lf 1761493)) (lf 3162371) (lf 1080962875944468532)))) (node (node (node (node (lf 548883) (lf 109964249595968) (lf 548883) (lf 548883)) (node (lf 130853629116558) (lf 9298276037806919712880) (lf 130853629116558) (lf 130853629116558)) (node (lf 137453652033690) (lf 103364428267546) (lf 137453652033690) (lf 137453652033690)) (lf 3293453)) (node (node (lf 110512261111943) (lf 1080990367493259366) (lf 110512261111943) (lf 110512261111943)) (node (lf 138001528627387) (lf 107764152664132) (lf 138001528627387) (lf 138001528627387)) (node (lf 7584129065) (lf 770140) (lf 7584129065) (lf 7584129065)) (lf 3260747)) (node (node (lf 50031738724379) (lf 116553870213148) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953868501719538221060) (lf 6051198665889813790732) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1974385) (lf 116561319460888)) (node (node (lf 8412526037914533249156) (lf 9372062976718496792620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465167) (lf 107761669537806) (lf 5436465167) (lf 5436465167)) (lf 16980599019) (lf 1116999921246863400))) (node (node (node (lf 1597587) (lf 139651063988288) (lf 1597587) (lf 1597587)) (node (lf 93091568025198314593337364) (lf 1112497969007476748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15504023779) (lf 84668704325658) (lf 15504023779) (lf 15504023779)) (lf 3244315)) (node (node (lf 927837190347636870) (lf 1135043454868357240) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33539064438813) (lf 630578719991365640) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906726115) (lf 891820483728162884) (lf 15906726115) (lf 15906726115)) (lf 3178845)) (node (node (lf 33537050976269) (lf 1117018059967332380) (lf 33537050976269) (lf 33537050976269)) (node (lf 7896134315035445444742) (lf 693631317019148300) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 111830139851395718072385586) (lf 92363473354780)) (node (node (lf 22542605918217) (lf 9371846808334429126708) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839167571) (lf 1062927584633520142) (lf 5839167571) (lf 5839167571)) (lf 114852675792889672658419772) (lf 1116987274916986924))) (node (node (node (lf 11074084997) (lf 1144024264971190339) (lf 11074084997) (lf 11074084997)) (node (lf 1515699) (lf 81371847163924) (lf 1515699) (lf 1515699)) (node (lf 134706081079493) (lf 882795693226885156) (lf 134706081079493) (lf 134706081079493)) (lf 3326251)) (node (node (lf 1220629) (lf 1080973869248479256) (lf 1220629) (lf 1220629)) (node (lf 139100905971885) (lf 8707529810309797806088) (lf 139100905971885) (lf 139100905971885)) (node (lf 132507057823917) (lf 108860241838150) (lf 132507057823917) (lf 132507057823917)) (lf 3309933)) (node (node (lf 15235080355) (lf 8486403086197690269736) (lf 15235080355) (lf 15235080355)) (node (lf 110514274869385) (lf 8707709956493916209164) (lf 110514274869385) (lf 110514274869385)) (lf 8389566565) (lf 138547794247708)) (node (node (lf 7181017123) (lf 1135023662652096576) (lf 7181017123) (lf 7181017123)) (node (lf 117112149942421) (lf 8781388850795878055956) (lf 117112149942421) (lf 117112149942421)) (lf 70927023841401) (lf 1135014320159031342))) (node (node (node (lf 11208302727) (lf 1026938375871692886) (lf 11208302727) (lf 11208302727)) (node (lf 3825639449) (lf 1466448) (lf 3825639449) (lf 3825639449)) (node (lf 1108016365720846502) (lf 13154091076) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440961)) (node (node (lf 2080579607) (lf 1116987273641295900) (lf 2080579607) (lf 2080579607)) (node (lf 17114325167) (lf 9127854088) (lf 17114325167) (lf 17114325167)) (lf 110621361578709332567834702) (lf 3416479)) (node (node (lf 125905424130211) (lf 9297969755648862617644) (lf 125905424130211) (lf 125905424130211)) (node (lf 1794255) (lf 76974404632588) (lf 1794255) (lf 1794255)) (lf 991351) (lf 136348770959390)) (node (node (lf 59927477723149) (lf 9150611991234194735176) (lf 59927477723149) (lf 59927477723149)) (node (lf 2040023) (lf 8707745989688981749780) (lf 2040023) (lf 2040023)) (lf 3318163) (lf 1135006071473012788)))) (node (node (node (node (lf 1138821) (lf 117660831105088) (lf 1138821) (lf 1138821)) (node (lf 434227) (lf 806221308240166920) (lf 434227) (lf 434227)) (node (lf 1567320846287716436) (lf 10335518746) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3260687)) (node (node (lf 1171595) (lf 1135033558256894019) (lf 1171595) (lf 1171595)) (node (lf 1126004373065261234) (lf 135802974240838) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8121098313) (lf 15838576734) (lf 8121098313) (lf 8121098313)) (lf 3211601)) (node (node (lf 10404369013426501148690) (lf 139646432968732) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 7822338331541218279556) (lf 666609716033650700) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8657969263) (lf 126453166161944)) (node (node (lf 3154452519) (lf 9372026949020989390894) (lf 3154452519) (lf 3154452519)) (node (lf 7449862223) (lf 9530228750) (lf 7449862223) (lf 7449862223)) (lf 17114816731) (lf 1144021519011135528))) (node (node (node (lf 872488965) (lf 963880284506996808) (lf 872488965) (lf 872488965)) (node (lf 101716973625493) (lf 1112519959240359948) (lf 101716973625493) (lf 101716973625493)) (node (lf 8634112179769926238370) (lf 107763145932836) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490077)) (node (node (lf 1155209) (lf 1144052853146370172) (lf 1155209) (lf 1155209)) (node (lf 35738221977629) (lf 5460875831733246869512) (lf 35738221977629) (lf 35738221977629)) (node (lf 1941613) (lf 107760730112068) (lf 1941613) (lf 1941613)) (lf 3342685)) (node (node (lf 10478164998020038606868) (lf 1135039055815114780) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1646665) (lf 8781388846397831544844) (lf 1646665) (lf 1646665)) (lf 2007219) (lf 107214866432028)) (node (node (lf 3825541129) (lf 9372026952319524274228) (lf 3825541129) (lf 3825541129)) (node (lf 14698602707) (lf 6936669407425293664276) (lf 14698602707) (lf 14698602707)) (lf 1139548161054703804) (lf 837765197531136046))) (node (node (node (lf 13221601413) (lf 1026937276360065108) (lf 13221601413) (lf 13221601413)) (node (lf 2023609) (lf 882803943590625306) (lf 2023609) (lf 2023609)) (node (lf 1099008066820260036) (lf 90166262366244) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3522869)) (node (node (lf 29139004497941) (lf 131948911771676) (lf 29139004497941) (lf 29139004497941)) (node (lf 138551150198956) (lf 90169080578056) (lf 138551150198956) (lf 138551150198956)) (node (lf 139104127590605) (lf 130849266434128) (lf 139104127590605) (lf 139104127590605)) (lf 3309935)) (node (node (lf 29140078370853) (lf 8855392010868080934952) (lf 29140078370853) (lf 29140078370853)) (node (lf 745551) (lf 882782498953134092) (lf 745551) (lf 745551)) (lf 7852433461) (lf 139651063988252)) (node (node (lf 1342130966160048162) (lf 1135039055815114816) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 134704470204565) (lf 9932767252) (lf 134704470204565) (lf 134704470204565)) (lf 70927023808577) (lf 900818890849321012))) (node (node (node (lf 13355835527) (lf 1117010368419266646) (lf 13355835527) (lf 13355835527)) (node (lf 8120705081) (lf 1466462) (lf 8120705081) (lf 8120705081)) (node (lf 7584145509) (lf 13154385988) (lf 7584145509) (lf 7584145509)) (lf 3195205)) (node (node (lf 14429642887) (lf 837768490630152220) (lf 14429642887) (lf 14429642887)) (node (lf 1597507) (lf 882780299124572168) (lf 1597507) (lf 1597507)) (lf 140203907735783) (lf 131950724382787)) (node (node (lf 99517413531813) (lf 900814488306450476) (lf 99517413531813) (lf 99517413531813)) (node (lf 1925315) (lf 6051198666989325418510) (lf 1925315) (lf 1925315)) (lf 2089207) (lf 878296496611885096)) (node (node (lf 130304812884109) (lf 9150666034429723279432) (lf 130304812884109) (lf 130304812884109)) (node (lf 16711852233) (lf 891794096388620308) (lf 16711852233) (lf 16711852233)) (lf 3482023) (lf 107214866481210))))) (node (node (node (node (node (lf 155653) (lf 1080966174479351866) (lf 155653) (lf 155653)) (node (lf 3154436111) (lf 9372026969911710318676) (lf 3154436111) (lf 3154436111)) (node (lf 6241869907) (lf 81372451045396) (lf 6241869907) (lf 6241869907)) (lf 3211529)) (node (node (lf 40134926082057) (lf 1117018061242564708) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622837) (lf 16577822828) (lf 16711622837) (lf 16711622837)) (node (lf 7584145481) (lf 130855172161606) (lf 7584145481) (lf 7584145481)) (lf 3162439)) (node (node (lf 1261038683667218452) (lf 1116991671687872540) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1614019) (lf 74772965359624) (lf 1614019) (lf 1614019)) (lf 140203773452463) (lf 107214463729688)) (node (node (lf 99517413499013) (lf 8855337969871575646252) (lf 99517413499013) (lf 99517413499013)) (node (lf 15906480325) (lf 84671925010446) (lf 15906480325) (lf 15906480325)) (lf 16712114361) (lf 1026913083346157608))) (node (node (node (lf 1204359) (lf 131950724382784) (lf 1204359) (lf 1204359)) (node (lf 1532083) (lf 806234502648332300) (lf 1532083) (lf 1532083)) (node (lf 52232909938719) (lf 7231970438291049119770) (lf 52232909938719) (lf 52232909938719)) (lf 3408153)) (node (node (lf 147337511141389) (lf 1117024662070427760) (lf 147337511141389) (lf 147337511141389)) (node (lf 35738222026805) (lf 16576659536) (lf 35738222026805) (lf 35738222026805)) (node (lf 13282196226605658472488) (lf 15972958318) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3391829)) (node (node (lf 981886983751221386) (lf 1117002666804314140) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56630687899719) (lf 84671790792716) (lf 56630687899719) (lf 56630687899719)) (lf 70926084186193) (lf 136352529055768)) (node (node (lf 15503532199) (lf 900818886352961588) (lf 15503532199) (lf 15503532199)) (node (lf 16040714383) (lf 7305757407988951777294) (lf 16040714383) (lf 16040714383)) (lf 70926889607277) (lf 107213926957100))) (node (node (node (lf 2483134469) (lf 1080973871060746312) (lf 2483134469) (lf 2483134469)) (node (lf 9002857885867424759972) (lf 9933086740) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7315693605) (lf 129753378816036) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 10134659219) (lf 138546786828312) (lf 10134659219) (lf 10134659219)) (node (lf 33538661785629) (lf 81372987424776) (lf 33538661785629) (lf 33538661785629)) (node (lf 13429788193594314407980) (lf 107760730226756) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539301)) (node (node (lf 52231030431759) (lf 1144046255204073502) (lf 52231030431759) (lf 52231030431759)) (node (lf 44535120453641) (lf 9395994636) (lf 44535120453641) (lf 44535120453641)) (lf 1859795) (lf 117660831105052)) (node (node (lf 101166412513444) (lf 9371846811632964010042) (lf 101166412513444) (lf 101166412513444)) (node (lf 51132995625029) (lf 8781343814799604269076) (lf 51132995625029) (lf 51132995625029)) (lf 2089087) (lf 954858787842981934))) (node (node (node (lf 1006706695) (lf 1117009265149542484) (lf 1006706695) (lf 1006706695)) (node (lf 1564823) (lf 16577429564) (lf 1564823) (lf 1564823)) (node (lf 6913024071) (lf 12617220156) (lf 6913024071) (lf 6913024071)) (lf 3522871)) (node (node (lf 117110136283283) (lf 1080956277062172700) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592303) (lf 107761266884616) (lf 4362592303) (lf 4362592303)) (lf 9298240007368016167084) (lf 3252619)) (node (node (lf 88253503491431971867082756) (lf 9150620980841263448104) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1486246157188972610) (lf 8781541968785162420236) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16980549861) (lf 109960491499550)) (node (node (lf 3020201997) (lf 8486457146985404858440) (lf 3020201997) (lf 3020201997)) (node (lf 14430134471) (lf 9933160468) (lf 14430134471) (lf 14430134471)) (lf 70926621089857) (lf 1026927929504596020)))) (node (node (node (node (lf 286727) (lf 1135009370007896122) (lf 286727) (lf 286727)) (node (lf 131404458745999) (lf 9150621013826612281444) (lf 131404458745999) (lf 131404458745999)) (node (lf 8255135771) (lf 90170288537626) (lf 8255135771) (lf 8255135771)) (lf 3195149)) (node (node (lf 9740205152083657170948) (lf 1144039659006836836) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4094124059) (lf 1466496) (lf 4094124059) (lf 4094124059)) (node (lf 6912811049) (lf 15838576720) (lf 6912811049) (lf 6912811049)) (lf 3162443)) (node (node (lf 1269787) (lf 1080966172666970140) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 78074720927756) (lf 1613893) (lf 1613893)) (lf 9372026984762365821102) (lf 109960491499544)) (node (node (lf 6641602578041397330052) (lf 9298239971626505338924) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5436465223) (lf 7231862345302922264590) (lf 5436465223) (lf 5436465223)) (lf 8389615675) (lf 1080956278874701864))) (node (node (node (lf 1335435) (lf 138547794247744) (lf 1335435) (lf 1335435)) (node (lf 33538661720085) (lf 16577036300) (lf 33538661720085) (lf 33538661720085)) (node (lf 12913288357382577569822) (lf 882790195534528538) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3522841)) (node (node (lf 1216014782356905990) (lf 1144046256076603504) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 33539064504365) (lf 76974940848136) (lf 33539064504365) (lf 33539064504365)) (node (lf 909419) (lf 891816086486958140) (lf 909419) (lf 909419)) (lf 3408215)) (node (node (lf 33537051025421) (lf 1135023662652096540) (lf 33537051025421) (lf 33537051025421)) (node (lf 127007486189767) (lf 693631313797922828) (lf 127007486189767) (lf 127007486189767)) (lf 1974510) (lf 139651063988248)) (node (node (lf 15503515783) (lf 1135006070465888308) (lf 15503515783) (lf 15503515783)) (node (lf 1513271052884099144) (lf 891790796914212878) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 70926889361469) (lf 1026927928967725100))) (node (node (node (lf 4630814725) (lf 1135017066589290568) (lf 4630814725) (lf 4630814725)) (node (lf 466967) (lf 98416223453204) (lf 466967) (lf 466967)) (node (lf 130307497681093) (lf 7305757420083579682852) (lf 130307497681093) (lf 130307497681093)) (lf 3162411)) (node (node (lf 14161207443) (lf 900818886352863256) (lf 14161207443) (lf 14161207443)) (node (lf 103916399665325) (lf 666607517010395144) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307900350637) (lf 1071965570347958342) (lf 130307900350637) (lf 130307900350637)) (lf 3178861)) (node (node (lf 303139) (lf 1080956277062369320) (lf 303139) (lf 303139)) (node (lf 4899512329) (lf 9396289548) (lf 4899512329) (lf 4899512329)) (lf 8389599349) (lf 131948912074780)) (node (node (lf 3154485283) (lf 1135017065582231616) (lf 3154485283) (lf 3154485283)) (node (lf 12544308434414017740820) (lf 7231862348601457147924) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1148555360443678910) (lf 1116988374428614702))) (node (node (node (lf 4764852231) (lf 1144030862913814612) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361316282518) (lf 16577495108) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 131407143526567) (lf 12617515068) (lf 131407143526567) (lf 131407143526567)) (lf 3350935)) (node (node (lf 954862087049461892) (lf 94562295316508) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4228243487) (lf 9127575560) (lf 4228243487) (lf 4228243487)) (lf 9298240007367613317292) (lf 3506553)) (node (node (lf 88255274414894044227608580) (lf 6862999537914772619308) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1925325) (lf 76974404534284) (lf 1925325) (lf 1925325)) (lf 16443547829) (lf 125357412614174)) (node (node (lf 7315234829) (lf 9371909869724328706120) (lf 7315234829) (lf 7315234829)) (node (lf 14430150857) (lf 7305793440084505690132) (lf 14430150857) (lf 14430150857)) (lf 3187075) (lf 1080971125033140276)))) (node (node (node (node (lf 548899) (lf 116557561364544) (lf 548899) (lf 548899)) (node (lf 130854635823246) (lf 9372063014101892137072) (lf 130854635823246) (lf 130854635823246)) (node (lf 68725718605909) (lf 107762474844186) (lf 68725718605909) (lf 68725718605909)) (lf 3326221)) (node (node (lf 13490266249) (lf 1117019160754192486) (lf 13490266249) (lf 13490266249)) (node (lf 138001394393243) (lf 135802840121412) (lf 138001394393243) (lf 138001394393243)) (node (lf 8121000009) (lf 15838576732) (lf 8121000009) (lf 8121000009)) (lf 3293515)) (node (node (lf 10404368998033204142098) (lf 131948912050204) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11953940559313576148996) (lf 81373255860236) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584211053) (lf 117657073008664)) (node (node (lf 8412526040113556504708) (lf 9372080991117006307372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6375989319) (lf 108861181181966) (lf 6375989319) (lf 6375989319)) (lf 16980599003) (lf 1134999474403246120))) (node (node (node (lf 1597603) (lf 954873081494143048) (lf 1597603) (lf 1597603)) (node (lf 93091568007182266614972436) (lf 98415686582284) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15772475619) (lf 84670986027034) (lf 15772475619) (lf 15772475619)) (lf 3277083)) (node (node (lf 9597722761) (lf 1135043458626453624) (lf 9597722761) (lf 9597722761)) (node (lf 68723570860077) (lf 630578720796672008) (lf 68723570860077) (lf 68723570860077)) (node (lf 16846266603) (lf 891820486949388356) (lf 16846266603) (lf 16846266603)) (lf 3195229)) (node (node (lf 51129237020685) (lf 1080990361923141660) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486430125394151096454) (lf 90169349013516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056437) (lf 107213926793244)) (node (node (lf 2751782921) (lf 9150611980239078457396) (lf 2751782921) (lf 2751782921)) (node (lf 6107619411) (lf 1071934784022495246) (lf 6107619411) (lf 6107619411)) (lf 139105067180221) (lf 1116999921515298860))) (node (node (node (lf 13221568645) (lf 1144024269602144328) (lf 13221568645) (lf 13221568645)) (node (lf 1564857) (lf 135799618895892) (lf 1564857) (lf 1564857)) (node (lf 134706081079461) (lf 8707745998485074772004) (lf 134706081079461) (lf 134706081079461)) (lf 3375413)) (node (node (lf 15944596496403) (lf 1144024264971190296) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916332548268) (lf 84671522357256) (lf 103916332548268) (lf 103916332548268)) (node (lf 139104396091597) (lf 1071965570348073030) (lf 139104396091597) (lf 139104396091597)) (lf 3342701)) (node (node (lf 1017911383462019235) (lf 8855337967672552390696) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 13490512009) (lf 8781496932788888633356) (lf 13490512009) (lf 13490512009)) (lf 8389566549) (lf 138551552344092)) (node (node (lf 7181033507) (lf 1144030862041055296) (lf 7181033507) (lf 7181033507)) (node (lf 16443416773) (lf 103364025614356) (lf 16443416773) (lf 16443416773)) (lf 70927023841393) (lf 878304193998700596))) (node (node (node (lf 13355786375) (lf 1035945575126450262) (lf 13355786375) (lf 13355786375)) (node (lf 8120639541) (lf 974928) (lf 8120639541) (lf 8120639541)) (node (lf 1108012517094375590) (lf 13154107460) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3522881)) (node (node (lf 5838675991) (lf 1135001672419213340) (lf 5838675991) (lf 5838675991)) (node (lf 139650796044462) (lf 7231970428395444469768) (lf 139650796044462) (lf 139650796044462)) (lf 110621361578709332567638062) (lf 3539325)) (node (node (lf 99517413499043) (lf 837764092986343468) (lf 99517413499043) (lf 99517413499043)) (node (lf 1925327) (lf 1071933684510867468) (lf 1925327) (lf 1925327)) (lf 974951) (lf 136352529055774)) (node (node (lf 103915460010125) (lf 9371972920119112007752) (lf 103915460010125) (lf 103915460010125)) (node (lf 16711868617) (lf 882786899415564308) (lf 16711868617) (lf 16711868617)) (lf 3326211) (lf 1135014320561684532)))) (node (node (node (node (lf 1204357) (lf 125353654517824) (lf 1204357) (lf 1204357)) (node (lf 483379) (lf 12013600776) (lf 483379) (lf 483379)) (node (lf 1567303803656110108) (lf 10335535130) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3326223)) (node (node (lf 1269899) (lf 1135033563021803622) (lf 1269899) (lf 1269899)) (node (lf 9224227824150620029082) (lf 135802974355526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8121098281) (lf 15972810846) (lf 8121098281) (lf 8121098281)) (lf 3244369)) (node (node (lf 120409073868947) (lf 954873077803057180) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412634141899923931268) (lf 666609716838957068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584211025) (lf 126456924258328)) (node (node (lf 6912548903) (lf 837768491032854580) (lf 6912548903) (lf 6912548903)) (node (lf 6375989263) (lf 129751902421006) (lf 6375989263) (lf 6375989263)) (lf 17114816699) (lf 810742500255236140))) (node (node (node (lf 1409359877) (lf 1026930675532202056) (lf 1409359877) (lf 1409359877)) (node (lf 103915996881045) (lf 12013649934) (lf 103915996881045) (lf 103915996881045)) (node (lf 1876069) (lf 108862657576996) (lf 1876069) (lf 1876069)) (lf 3359007)) (node (node (lf 9530605704) (lf 1144052856904466556) (lf 9530605704) (lf 9530605704)) (node (lf 68723839311925) (lf 6051171642093026263048) (lf 68723839311925) (lf 68723839311925)) (node (lf 68727060930605) (lf 107758448508996) (lf 68727060930605) (lf 68727060930605)) (lf 3162463)) (node (node (lf 10478164998020038606860) (lf 1144046255204073500) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535120453701) (lf 103363488743436) (lf 44535120453701) (lf 44535120453701)) (lf 2056439) (lf 9328656412)) (node (node (lf 10920724715757726105608) (lf 1080966172667019322) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14430134419) (lf 7231817312605183361044) (lf 14430134419) (lf 14430134419)) (lf 139105000128700) (lf 95666840272942))) (node (node (node (lf 11074183301) (lf 1035944471856726100) (lf 11074183301) (lf 11074183301)) (node (lf 1564851) (lf 98416626106394) (lf 1564851) (lf 1564851)) (node (lf 1099008066820260004) (lf 90166262464548) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359031)) (node (node (lf 46731190542357) (lf 837761893560287260) (lf 46731190542357) (lf 46731190542357)) (node (lf 1135011022429913260) (lf 7231862342004387381256) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139104127590573) (lf 8590688336) (lf 139104127590573) (lf 139104127590573)) (lf 3482023)) (node (node (lf 55528357437477) (lf 8486529186987256873000) (lf 55528357437477) (lf 55528357437477)) (node (lf 876623) (lf 882782499087351820) (lf 876623) (lf 876623)) (lf 16980582645) (lf 98965375057950)) (node (node (lf 1342130966965370924) (lf 1144046255204073536) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1098995421161226388) (lf 9932865556) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 70927023743041) (lf 900827139937992756))) (node (node (node (lf 13355901063) (lf 1035953267949748324) (lf 13355901063) (lf 13355901063)) (node (lf 3825541145) (lf 974942) (lf 3825541145) (lf 3825541145)) (node (lf 8121016421) (lf 13288210502) (lf 8121016421) (lf 8121016421)) (lf 3227973)) (node (node (lf 117657878806662) (lf 98960341893148) (lf 117657878806662) (lf 117657878806662)) (node (lf 565315) (lf 882780299929878536) (lf 565315) (lf 565315)) (lf 132507192058031) (lf 9328361496)) (node (node (lf 95119098552453) (lf 1080958476085624876) (lf 95119098552453) (lf 95119098552453)) (node (lf 1925339) (lf 81373390077966) (lf 1925339) (lf 1925339)) (lf 2023655) (lf 878300894658461736)) (node (node (lf 103365704188044) (lf 9298239987019668127816) (lf 103365704188044) (lf 103365704188044)) (node (lf 2040009) (lf 891794098670321684) (lf 2040009) (lf 2040009)) (lf 3514795) (lf 900822189384204346))))) (node (node (node (node (node (lf 286725) (lf 1080971125435793466) (lf 286725) (lf 286725)) (node (lf 4228243471) (lf 9372081013107238862932) (lf 4228243471) (lf 4228243471)) (node (lf 6241869851) (lf 81370169442324) (lf 6241869851) (lf 6241869851)) (lf 3227913)) (node (node (lf 9740205143286557491204) (lf 1117018065000661092) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16711622825) (lf 15972810803) (lf 16711622825) (lf 16711622825)) (node (lf 7584145449) (lf 13288603718) (lf 7584145449) (lf 7584145449)) (lf 3211591)) (node (node (lf 10330428896601853558792) (lf 1135006070465789980) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630403) (lf 74773099577352) (lf 1630403) (lf 1630403)) (lf 9372026984762366017742) (lf 102263909990424)) (node (node (lf 125906229502117) (lf 9150485875051465343020) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758931085) (lf 6936669404126758780942) (lf 13758931085) (lf 13758931085)) (lf 136905708437688) (lf 1026927928699289640))) (node (node (node (lf 1335431) (lf 131954482479168) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 9395658764) (lf 1466531) (lf 1466531)) (node (lf 69825364418591) (lf 7305757414586021543962) (lf 69825364418591) (lf 69825364418591)) (lf 3424537)) (node (node (lf 1206988891270258692) (lf 1135039056821846128) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 35738222026797) (lf 129754385449040) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925227) (lf 7305793462074738245692) (lf 1925227) (lf 1925227)) (lf 3490133)) (node (node (lf 15944730714125) (lf 1135017065582231580) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768226848834) (lf 6936669403027247153164) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8657969233) (lf 138547794247704)) (node (node (lf 11745419427) (lf 954862082686713908) (lf 11745419427) (lf 11745419427)) (node (lf 130855776862350) (lf 882783598464761870) (lf 130855776862350) (lf 130855776862350)) (lf 68727732019293) (lf 900814492802809900))) (node (node (node (lf 4630618117) (lf 1080973874818842696) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424759956) (lf 16577101844) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6778560549) (lf 130852890460196) (lf 6778560549) (lf 6778560549)) (lf 3326245)) (node (node (lf 10403094675) (lf 1080956277062172696) (lf 10403094675) (lf 10403094675)) (node (lf 68723570810925) (lf 6936642379230459625480) (lf 68723570810925) (lf 68723570810925)) (node (lf 13429788191944845590572) (lf 108857825820742) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359079)) (node (node (lf 10551816850382935736334) (lf 8855211866882985787432) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4899528713) (lf 9396011020) (lf 4899528713) (lf 4899528713)) (lf 1859763) (lf 125357412614172)) (node (node (lf 92919873962120) (lf 9298239979323086733370) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327672045637) (lf 693635715065659412) (lf 64327672045637) (lf 64327672045637)) (lf 70927023726687) (lf 1026927929101942830))) (node (node (node (lf 1543577607) (lf 1117009268907638868) (lf 1543577607) (lf 1543577607)) (node (lf 2023615) (lf 13153894451) (lf 2023615) (lf 2023615)) (node (lf 7449927751) (lf 12617236540) (lf 7449927751) (lf 7449927751)) (lf 3359035)) (node (node (lf 98966046916740) (lf 1116985074618007580) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362592287) (lf 108860778528776) (lf 4362592287) (lf 4362592287)) (lf 8855504637150434525356) (lf 3408249)) (node (node (lf 88255274378863047984037892) (lf 9150666016837537234984) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695949) (lf 891789700623810572) (lf 1695949) (lf 1695949)) (lf 16980549845) (lf 109964249595934)) (node (node (lf 7315234853) (lf 8855392028460266979400) (lf 7315234853) (lf 7315234853)) (node (lf 14430036119) (lf 7305757411287486660628) (lf 14430036119) (lf 14430036119)) (lf 14167680482238421467248) (lf 1035926879670681652)))) (node (node (node (node (lf 548871) (lf 1144021520219095098) (lf 548871) (lf 548871)) (node (lf 104465350049934) (lf 9150666049822886068324) (lf 104465350049934) (lf 104465350049934)) (node (lf 14698569883) (lf 7231862351899992031258) (lf 14698569883) (lf 14698569883)) (lf 3244301)) (node (node (lf 11342520455) (lf 1144039662764933220) (lf 11342520455) (lf 11342520455)) (node (lf 94905178124558541550665754) (lf 891816092325429308) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8121098341) (lf 15972810832) (lf 8121098341) (lf 8121098341)) (lf 3195211)) (node (node (lf 32437673631771) (lf 1135009369000722460) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042054213) (lf 639588119208902668) (lf 55531042054213) (lf 55531042054213)) (lf 9372026984762097385646) (lf 109964249595928)) (node (node (lf 8412526040113757855906) (lf 9372026947921477763116) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6376005711) (lf 738668412804562958) (lf 6376005711) (lf 6376005711)) (lf 8255266875) (lf 1080971124227833896))) (node (node (node (lf 1597579) (lf 138551552344128) (lf 1597579) (lf 1597579)) (node (lf 93089501971846011145191444) (lf 846775145632071692) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6913040483) (lf 891797393983979546) (lf 6913040483) (lf 6913040483)) (lf 3162395)) (node (node (lf 1216014783430647814) (lf 1144046255204073539) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 33539064504349) (lf 6936606350433440595976) (lf 33539064504349) (lf 33539064504349)) (node (lf 1007723) (lf 8707755018878469062716) (lf 1007723) (lf 1007723)) (lf 3424599)) (node (node (lf 51129237069837) (lf 1035953265466703900) (lf 51129237069837) (lf 51129237069837)) (node (lf 127007083520135) (lf 693631314603229196) (lf 127007083520135) (lf 127007083520135)) (lf 1974508) (lf 9328377884)) (node (node (lf 8486285992611741450374) (lf 8855337974269622157364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 184725470322766) (lf 891790800135438350) (lf 184725470322766) (lf 184725470322766)) (lf 68727329366109) (lf 1035935128222482476))) (node (node (node (lf 9463472261) (lf 1135017070347386952) (lf 9463472261) (lf 9463472261)) (node (lf 516119) (lf 81371847065620) (lf 516119) (lf 516119)) (node (lf 130307497681061) (lf 846766896073637924) (lf 130307497681061) (lf 130307497681061)) (lf 3195179)) (node (node (lf 14161240211) (lf 1116991671687872536) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021045) (lf 666607517815701512) (lf 139100906021045) (lf 139100906021045)) (node (lf 139104396091621) (lf 108860241739846) (lf 139104396091621) (lf 139104396091621)) (lf 3195245)) (node (node (lf 11208532131) (lf 7822320299542938452008) (lf 11208532131) (lf 11208532131)) (node (lf 5436416009) (lf 7305757406889440149516) (lf 5436416009) (lf 5436416009)) (lf 8121131093) (lf 136348770959388)) (node (node (lf 3959808045) (lf 1144024264971190336) (lf 3959808045) (lf 3959808045)) (node (lf 14295916741) (lf 738671708118220820) (lf 14295916741) (lf 14295916741)) (lf 140204511772862) (lf 1116999921649516590))) (node (node (node (lf 9597689991) (lf 1144030866671910996) (lf 9597689991) (lf 9597689991)) (node (lf 4362543157) (lf 13289021510) (lf 4362543157) (lf 4362543157)) (node (lf 131407143297191) (lf 108864805060676) (lf 131407143297191) (lf 131407143297191)) (lf 3375425)) (node (node (lf 954862087049461892) (lf 900814488306286620) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819325103) (lf 129751499767816) (lf 12819325103) (lf 12819325103)) (lf 1957999) (lf 3187075)) (node (node (lf 95119098552483) (lf 810742495222071340) (lf 95119098552483) (lf 95119098552483)) (node (lf 1679499) (lf 76972122931212) (lf 1679499) (lf 1679499)) (lf 16443416757) (lf 131950724382750)) (node (node (lf 33538124849165) (lf 8486529204579442917448) (lf 33538124849165) (lf 33538124849165)) (node (lf 16711868629) (lf 882786896194338836) (lf 16711868629) (lf 16711868629)) (lf 3195139) (lf 1116991672963498036)))) (node (node (node (node (lf 9518817198302440767492) (lf 116561319460928) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1071961176664227982) (lf 9372081028500401651824) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398294557) (lf 108861986488346) (lf 51133398294557) (lf 51133398294557)) (lf 3162383)) (node (node (lf 900812293645844612) (lf 1117019164512288870) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 138001528610971) (lf 1112519962998456388) (lf 138001528610971) (lf 138001528610971)) (node (lf 8120999977) (lf 15972810844) (lf 8120999977) (lf 8120999977)) (lf 3342667)) (node (node (lf 10404369013426501156891) (lf 136347495432220) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11953940565910645915652) (lf 6936642381429482881036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 70926084202605) (lf 125353654517784)) (node (node (lf 8412526040113757855876) (lf 1080959575597252654) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449731143) (lf 9530114062) (lf 7449731143) (lf 7449731143)) (lf 16980598971) (lf 1135014319756378152))) (node (node (node (lf 7158066364012550996100) (lf 954873085252239432) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103916265447589) (lf 135799081926668) (lf 103916265447589) (lf 103916265447589)) (node (lf 15504007331) (lf 84670986043418) (lf 15504007331) (lf 15504007331)) (lf 3293467)) (node (node (lf 1171597) (lf 1144050654123114616) (lf 1171597) (lf 1171597)) (node (lf 68723570860061) (lf 630578720930889736) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040943843) (lf 107758314192964) (lf 16040943843) (lf 16040943843)) (lf 3277149)) (node (node (lf 51131384569877) (lf 1117019159478976540) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486466154191170060422) (lf 6936714439023520940044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2007267) (lf 98965375057948)) (node (node (lf 31338833158153) (lf 9371972909123995729972) (lf 31338833158153) (lf 31338833158153)) (node (lf 14698586323) (lf 6051225691885624573972) (lf 14698586323) (lf 14698586323)) (lf 139104664527037) (lf 1135001673426501676))) (node (node (node (lf 10000375941) (lf 963886877818667092) (lf 10000375941) (lf 10000375941)) (node (lf 1515687) (lf 135799618912276) (lf 1515687) (lf 1515687)) (node (lf 130307497435301) (lf 8781541981979301953572) (lf 130307497435301) (lf 130307497435301)) (lf 3391797)) (node (node (lf 46730922074131) (lf 1144046255204073496) (lf 46730922074131) (lf 46730922074131)) (node (lf 1135011022429913260) (lf 7231817306008113594376) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139104396091565) (lf 108860241854534) (lf 139104396091565) (lf 139104396091565)) (lf 3211631)) (node (node (lf 1351717) (lf 9150485872852442087464) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 7305793435686459179020) (lf 13490495625) (lf 13490495625)) (lf 8389566517) (lf 139647305891868)) (node (node (lf 7181131811) (lf 1135032458745249856) (lf 7181131811) (lf 7181131811)) (node (lf 14295802005) (lf 107762072190996) (lf 14295802005) (lf 14295802005)) (lf 70927023841345) (lf 98965375156276))) (node (node (node (lf 10134610055) (lf 1080981571400237142) (lf 10134610055) (lf 10134610055)) (node (lf 4362543145) (lf 2023504) (lf 4362543145) (lf 4362543145)) (node (lf 1108016365720617126) (lf 129755526299716) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3547567)) (node (node (lf 5838725143) (lf 963865983540641820) (lf 5838725143) (lf 5838725143)) (node (lf 1441187619047702584) (lf 7305757404690416893960) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 110621361578709332299202606) (lf 3383707)) (node (node (lf 125905692565667) (lf 8855274919476792344620) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695883) (lf 76974404648972) (lf 1695883) (lf 1695883)) (lf 974935) (lf 138547794247710)) (node (node (lf 130304812884133) (lf 8855473093253559795784) (lf 130304812884133) (lf 130304812884133)) (node (lf 1745097) (lf 891794095449096212) (lf 1745097) (lf 1745097)) (lf 3416479) (lf 1144021519816441908)))) (node (node (node (node (lf 1335429) (lf 125357412614208) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 98415418146824) (lf 417827) (lf 417827)) (node (lf 1567320846287716380) (lf 129752707727386) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3391763)) (node (node (lf 1155085) (lf 1144040758518464614) (lf 1155085) (lf 1155085)) (node (lf 1126003273486450842) (lf 1112519963132674118) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 7583899689) (lf 1048670) (lf 7583899689) (lf 7583899689)) (lf 3260753)) (node (node (lf 102264984453258) (lf 1026930672914726940) (lf 102264984453258) (lf 102264984453258)) (node (lf 8412670170696942895236) (lf 666609716973174796) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 70926084202577) (lf 131950724382744)) (node (node (lf 6912598055) (lf 7379535397975390371892) (lf 6912598055) (lf 6912598055)) (node (lf 7449731087) (lf 130851414065166) (lf 7449731087) (lf 7449731087)) (lf 16846250171) (lf 878300894926897196))) (node (node (node (lf 2483101701) (lf 1026930679290298440) (lf 2483101701) (lf 2483101701)) (node (lf 134702859460773) (lf 1112473780288176148) (lf 134702859460773) (lf 134702859460773)) (node (lf 6778806341) (lf 11006509092) (lf 6778806341) (lf 6778806341)) (lf 3440927)) (node (node (lf 1204243) (lf 4295196696) (lf 1204243) (lf 1204243)) (node (lf 35738221912093) (lf 78074452492296) (lf 35738221912093) (lf 35738221912093)) (node (lf 68726792429613) (lf 1062957271447470148) (lf 68726792429613) (lf 68726792429613)) (lf 3211615)) (node (node (lf 17044242358287) (lf 1135043453861691420) (lf 17044242358287) (lf 17044242358287)) (node (lf 4899528773) (lf 107761535320076) (lf 4899528773) (lf 4899528773)) (lf 2056419) (lf 13086752796)) (node (node (lf 92919941079177) (lf 1135009369000771642) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698569875) (lf 693635711844433940) (lf 14698569875) (lf 14698569875)) (lf 139105000063164) (lf 107214061174830))) (node (node (node (lf 13221666949) (lf 1035944475614822484) (lf 13221666949) (lf 13221666949)) (node (lf 1466535) (lf 12013830180) (lf 1466535) (lf 1466535)) (node (lf 1099004218327990436) (lf 107764756545596) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408183)) (node (node (lf 46732801155093) (lf 900812289282998300) (lf 46732801155093) (lf 46732801155093)) (node (lf 138551150149804) (lf 738665111853760520) (lf 138551150149804) (lf 138551150149804)) (node (lf 130307497500845) (lf 130849266450512) (lf 130307497500845) (lf 130307497500845)) (lf 3391859)) (node (node (lf 55528894308389) (lf 8855464068462118993960) (lf 55528894308389) (lf 55528894308389)) (node (lf 745539) (lf 8707745985290935238668) (lf 745539) (lf 745539)) (lf 16712114405) (lf 102263909990430)) (node (node (lf 1342130966965354530) (lf 1135043453861691456) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1761367) (lf 9932881940) (lf 1761367) (lf 1761367)) (lf 70926889590897) (lf 954870335466537012))) (node (node (node (lf 13356032135) (lf 1035953271707844708) (lf 13356032135) (lf 13356032135)) (node (lf 8120639529) (lf 15838576691) (lf 8120639529) (lf 8120639529)) (node (lf 6913040457) (lf 13288308806) (lf 6913040457) (lf 6913040457)) (lf 3260741)) (node (node (lf 13745439023113) (lf 900818886352863260) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 882780300064096264) (lf 581699) (lf 581699)) (lf 140203907735759) (lf 13086457880)) (node (node (lf 125905692598437) (lf 1116987273641459756) (lf 125905692598437) (lf 125905692598437)) (node (lf 1794187) (lf 6936642382528994508814) (lf 1794187) (lf 1794187)) (lf 2023639) (lf 92368305389608)) (node (node (lf 129754989961380) (lf 9372026963314640552008) (lf 129754989961380) (lf 129754989961380)) (node (lf 136353804878024) (lf 81370035126292) (lf 136353804878024) (lf 136353804878024)) (lf 3547567) (lf 900827140340645946))))) (node (node (node (node (node (lf 548869) (lf 1116994971498381370) (lf 548869) (lf 548869)) (node (lf 7449468943) (lf 9372026971011221946454) (lf 7449468943) (lf 7449468943)) (node (lf 6376087579) (lf 81372451143700) (lf 6376087579) (lf 6376087579)) (lf 3326217)) (node (node (lf 9740205152082650513412) (lf 1135032459752079460) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136351858458792) (lf 15973376110) (lf 136351858458792) (lf 136351858458792)) (node (lf 8121016393) (lf 753744) (lf 8121016393) (lf 8121016393)) (lf 3227975)) (node (node (lf 1261038683667218440) (lf 102258876825628) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1728707) (lf 74775381278728) (lf 1728707) (lf 1728707)) (lf 9372026984762366017710) (lf 9328656408)) (node (node (lf 125905692565637) (lf 9371846803936382615596) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906480269) (lf 693632413309550606) (lf 15906480269) (lf 15906480269)) (lf 2056315) (lf 1035920282600914984))) (node (node (node (lf 1597575) (lf 136348770959424) (lf 1597575) (lf 1597575)) (node (lf 1466515) (lf 12013633548) (lf 1466515) (lf 1466515)) (node (lf 12913288357382577635406) (lf 846761398515499034) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3473689)) (node (node (lf 918828891447050372) (lf 1135039055815114819) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35738222026781) (lf 135805658841168) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449976939) (lf 882808887232200764) (lf 7449976939) (lf 7449976939)) (lf 3539285)) (node (node (lf 33537051025429) (lf 1144024264971190300) (lf 33537051025429) (lf 33537051025429)) (node (lf 98530627489893313900199942) (lf 7231817308207136849932) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175186156) (lf 138551552344088)) (node (node (lf 15503515811) (lf 1026919677798383668) (lf 15503515811) (lf 15503515811)) (node (lf 1513271052884099144) (lf 882783598598979598) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 70926889492573) (lf 900827139401121836))) (node (node (node (lf 2483200005) (lf 1117002668079775816) (lf 2483200005) (lf 2483200005)) (node (lf 9002839869819446395028) (lf 1112496870032703508) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 59930162274341) (lf 11006902308) (lf 59930162274341) (lf 59930162274341)) (lf 3375401)) (node (node (lf 14161191059) (lf 1080958476085461016) (lf 14161191059) (lf 14161191059)) (node (lf 68723570810909) (lf 7231790284410349322248) (lf 68723570810909) (lf 68723570810909)) (node (lf 13429788193594314358828) (lf 108857960038470) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3457383)) (node (node (lf 10551960982613777399830) (lf 8855247895680004816936) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5436416069) (lf 129751768203276) (lf 5436416069) (lf 5436416069)) (lf 9224480056518695862450) (lf 126453166161948)) (node (node (lf 101166412513416) (lf 9372026955618059157562) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995510293) (lf 90169885884436) (lf 51132995510293) (lf 51132995510293)) (lf 140204578824383) (lf 1080959577409585198))) (node (node (node (lf 2617319431) (lf 1135023663659057236) (lf 2617319431) (lf 2617319431)) (node (lf 1368215) (lf 13154803780) (lf 1368215) (lf 1368215)) (node (lf 108203214782563297027211302) (lf 129754989428796) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440955)) (node (node (lf 116558232961156) (lf 810742494416699420) (lf 116558232961156) (lf 116558232961156)) (node (lf 8523358271) (lf 9127460872) (lf 8523358271) (lf 8523358271)) (lf 9298240007368015970476) (lf 3424633)) (node (node (lf 88255274414891845003001860) (lf 9298239969427482083368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1679555) (lf 76971988615180) (lf 1679555) (lf 1679555)) (lf 16980549813) (lf 116557561364510)) (node (node (lf 4094009357) (lf 9371900862525073948744) (lf 4094009357) (lf 4094009357)) (node (lf 1108003719927611542) (lf 846758099980615700) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14167680482238421401664) (lf 1035935128759353396)))) (node (node (node (node (lf 286739) (lf 109960491499584) (lf 286739) (lf 286739)) (node (lf 130854635823270) (lf 9150666050922397696102) (lf 130854635823270) (lf 130854635823270)) (node (lf 16846119067) (lf 738675007458410522) (lf 16846119067) (lf 16846119067)) (lf 3260685)) (node (node (lf 13490004103) (lf 1080990363735162982) (lf 13490004103) (lf 13490004103)) (node (lf 105016045559963) (lf 1112497972765573188) (lf 105016045559963) (lf 105016045559963)) (node (lf 7584129097) (lf 1048656) (lf 7584129097) (lf 7584129097)) (lf 3244363)) (node (node (lf 50029859676187) (lf 109955995140124) (lf 50029859676187) (lf 50029859676187)) (node (lf 11953940565910847266882) (lf 5682263784414951669772) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 9372022478413690945710) (lf 116557561364504)) (node (node (lf 8412490009117514285188) (lf 9298276000423524368428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449747535) (lf 103363622961166) (lf 7449747535) (lf 7449747535)) (lf 17114833147) (lf 1116985075893731368))) (node (node (node (lf 1335443) (lf 139647305891904) (lf 1335443) (lf 1335443)) (node (lf 93091568025198314593337380) (lf 1112496869495832588) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7181475939) (lf 84668570009626) (lf 7181475939) (lf 7181475939)) (lf 3195163)) (node (node (lf 1216014783430770703) (lf 1144046259834699888) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 68723570860085) (lf 7231754255613330292744) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040960235) (lf 1062952873400959036) (lf 16040960235) (lf 16040960235)) (lf 3539287)) (node (node (lf 51131384569883) (lf 1080989262411497500) (lf 51131384569883) (lf 51131384569883)) (node (lf 8486466157489772093634) (lf 693631314737446924) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 958563) (lf 13086474268)) (node (node (lf 1384489) (lf 9298059832039456702516) (lf 1384489) (lf 1384489)) (node (lf 184725470322760) (lf 78071500242958) (lf 184725470322760) (lf 184725470322760)) (lf 68726792364093) (lf 1080958477897957420))) (node (node (node (lf 10000343173) (lf 1144024265844047944) (lf 10000343173) (lf 10000343173)) (node (lf 93696104730989123072213014) (lf 81370034888724) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 125909316706469) (lf 8781496945983028166692) (lf 125909316706469) (lf 125909316706469)) (lf 3309867)) (node (node (lf 7748434236364146507923) (lf 116553870213144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100906021037) (lf 666607517949919240) (lf 139100906021037) (lf 139100906021037)) (node (lf 132507057823949) (lf 108857960136774) (lf 132507057823949) (lf 132507057823949)) (lf 3244397)) (node (node (lf 15235063971) (lf 8412616109902717845544) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 846753701934104588) (lf 13490512069) (lf 13490512069)) (lf 8121131061) (lf 136352529055772)) (node (node (lf 7181033517) (lf 1080980466318344256) (lf 7181033517) (lf 7181033517)) (node (lf 14295916693) (lf 738671708923527188) (lf 14295916693) (lf 14295916693)) (lf 140204243271870) (lf 1135002772938129454))) (node (node (node (lf 10134560903) (lf 1026938372113596502) (lf 10134560903) (lf 10134560903)) (node (lf 3825639465) (lf 655411) (lf 3825639465) (lf 3825639465)) (node (lf 1108016365720846534) (lf 13153992772) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408193)) (node (node (lf 116560313360516) (lf 1026915279751708700) (lf 116560313360516) (lf 116560313360516)) (node (lf 17114325179) (lf 130851011411976) (lf 17114325179) (lf 17114325179)) (lf 62129856929839) (lf 3219847)) (node (node (lf 99517145063587) (lf 7379508371979579588652) (lf 99517145063587) (lf 99517145063587)) (node (lf 1695939) (lf 1071933684510851084) (lf 1695939) (lf 1695939)) (lf 9298276040562678857908) (lf 131954482479134)) (node (node (lf 59926403915789) (lf 8855464086054305038408) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761481) (lf 882786896999645204) (lf 1761481) (lf 1761481)) (lf 3252619) (lf 1116999922052169780)))) (node (node (node (node (lf 1106053) (lf 117657073008704) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 9372081032898448162936) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 10335420442) (lf 68725718556701) (lf 68725718556701)) (lf 3211535)) (node (node (lf 1155211) (lf 1135033559263707238) (lf 1155211) (lf 1155211)) (node (lf 855787295844221082) (lf 108863664291910) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6778593321) (lf 1048668) (lf 6778593321) (lf 6778593321)) (lf 3178833)) (node (node (lf 10404369013426366930962) (lf 138546787123228) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8412670172896167502018) (lf 7231790286609372577804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 62129856946257) (lf 125357412614168)) (node (node (lf 1368103) (lf 9298239972726016966702) (lf 1368103) (lf 1368103)) (node (lf 5302181903) (lf 9530212366) (lf 5302181903) (lf 5302181903)) (lf 17114816747) (lf 1144006673658003496))) (node (node (node (lf 1089541) (lf 963880280748900424) (lf 1089541) (lf 1089541)) (node (lf 103916265447573) (lf 135799082041356) (lf 103916265447573) (lf 103916265447573)) (node (lf 15772442787) (lf 103365099356196) (lf 15772442787) (lf 15772442787)) (lf 3391773)) (node (node (lf 1171593) (lf 1144050657881211000) (lf 1171593) (lf 1171593)) (node (lf 35738221977645) (lf 630578723212591112) (lf 35738221977645) (lf 35738221977645)) (node (lf 16846282987) (lf 107758448410692) (lf 16846282987) (lf 16846282987)) (lf 3293533)) (node (node (lf 51131384569869) (lf 1117024657037197340) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 7231862344203410636812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007251) (lf 107214463729692)) (node (node (lf 2751766537) (lf 9298239976024551850036) (lf 2751766537) (lf 2751766537)) (node (lf 14295916691) (lf 84672327663636) (lf 14295916691) (lf 14295916691)) (lf 139105000128748) (lf 1144021519279570988))) (node (node (node (lf 11074117765) (lf 1026937272601968724) (lf 11074117765) (lf 11074117765)) (node (lf 1515671) (lf 12013748250) (lf 1515671) (lf 1515671)) (node (lf 134705543946405) (lf 90166128148516) (lf 134705543946405) (lf 134705543946405)) (lf 3506485)) (node (node (lf 46731190509587) (lf 109955994861596) (lf 46731190509587) (lf 46731190509587)) (node (lf 138551150198964) (lf 693629117995892744) (lf 138551150198964) (lf 138551150198964)) (node (lf 132507057627309) (lf 6308986960) (lf 132507057627309) (lf 132507057627309)) (lf 3285391)) (node (node (lf 55528088969251) (lf 9371846801737359360040) (lf 55528088969251) (lf 55528088969251)) (node (lf 110514207752328) (lf 882782498147827724) (lf 110514207752328) (lf 110514207752328)) (lf 7852564533) (lf 139646432993308)) (node (node (lf 1342104577880981538) (lf 1117024657037197376) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 16443416725) (lf 108861583835156) (lf 16443416725) (lf 16443416725)) (lf 70927023808625) (lf 107214463828020))) (node (node (node (lf 11208351879) (lf 1117010364661170262) (lf 11208351879) (lf 11208351879)) (node (lf 4362543129) (lf 1466460) (lf 4362543129) (lf 4362543129)) (node (lf 9076870067985174806694) (lf 130855037943876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178821)) (node (node (lf 14429642899) (lf 1035923578652311580) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601592) (lf 7305793433487435923464) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 140203907735787) (lf 3309953)) (node (node (lf 125906229436579) (lf 9297996777246626889772) (lf 125906229436579) (lf 125906229436579)) (node (lf 1794243) (lf 5682263785514463297550) (lf 1794243) (lf 1794243)) (lf 2040055) (lf 139651063988254)) (node (node (lf 130303739076749) (lf 9150620998433449492552) (lf 130303739076749) (lf 130303739076749)) (node (lf 2040021) (lf 891794096254402580) (lf 2040021) (lf 2040021)) (lf 3449251) (lf 102263910039610)))) (node (node (node (node (lf 1597573) (lf 126453166161984) (lf 1597573) (lf 1597573)) (node (lf 417811) (lf 806222408020246540) (lf 417811) (lf 417811)) (node (lf 12839492372788973043740) (lf 130852219371546) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3277077)) (node (node (lf 147336437276676) (lf 1144040762276560998) (lf 147336437276676) (lf 147336437276676)) (node (lf 1126004372998078618) (lf 12013240400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120770601) (lf 130857722298476) (lf 8120770601) (lf 8120770601)) (lf 3293521)) (node (node (lf 119857170497674) (lf 1035937872303685660) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412670172895966150788) (lf 8781316788803793485836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8657969261) (lf 131954482479128)) (node (node (lf 11342766243) (lf 8855274923874838855732) (lf 11342766243) (lf 11342766243)) (node (lf 16040714439) (lf 9530507278) (lf 16040714439) (lf 16040714439)) (lf 16846119099) (lf 878304193461829676))) (node (node (node (lf 4630585349) (lf 1035937874786959432) (lf 4630585349) (lf 4630585349)) (node (lf 134702322458773) (lf 9932529684) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852630117) (lf 11006607396) (lf 7852630117) (lf 7852630117)) (lf 3195173)) (node (node (lf 1812111379) (lf 109955994845208) (lf 1812111379) (lf 1812111379)) (node (lf 68723839311917) (lf 5682263782215928414216) (lf 68723839311917) (lf 68723839311917)) (node (lf 13429788193594314408036) (lf 107760730210372) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3318163)) (node (node (lf 52228882915343) (lf 1144052852273938460) (lf 52228882915343) (lf 52228882915343)) (node (lf 40136939708425) (lf 108861046964236) (lf 40136939708425) (lf 40136939708425)) (lf 2056403) (lf 109964249595932)) (node (node (lf 101716168319113) (lf 8855337977568157040698) (lf 101716168319113) (lf 101716168319113)) (node (lf 8043744303020015894674) (lf 693635712649740308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1139548161054703804) (lf 900815592314437678))) (node (node (node (lf 13221798021) (lf 1080980468130512980) (lf 13221798021) (lf 13221798021)) (node (lf 1466519) (lf 98417297195044) (lf 1466519) (lf 1466519)) (node (lf 9003074083391570215076) (lf 108864268189756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424567)) (node (node (lf 46732801187861) (lf 1026913080728420380) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564735) (lf 738665114269679624) (lf 1564735) (lf 1564735)) (node (lf 139104127393965) (lf 130849266450524) (lf 139104127393965) (lf 139104127393965)) (lf 3506547)) (node (node (lf 55528894341157) (lf 9150611973642008690728) (lf 55528894341157) (lf 55528894341157)) (node (lf 876611) (lf 882782501369053196) (lf 876611) (lf 876611)) (lf 16712114389) (lf 9328656414)) (node (node (lf 1417261) (lf 1144050653250650176) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672278) (lf 129752305074196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926889590849) (lf 963869285632622644))) (node (node (node (lf 7305658333200028598407) (lf 1080989264223535204) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8120639513) (lf 15839158380) (lf 8120639513) (lf 8120639513)) (node (lf 6913040425) (lf 13288325190) (lf 6913040425) (lf 6913040425)) (lf 3293509)) (node (node (lf 31337759285257) (lf 1026919677798285340) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 882780302345797640) (lf 680003) (lf 680003)) (lf 140203907735727) (lf 9328377880)) (node (node (lf 125906229469349) (lf 1135001672419377196) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925259) (lf 7231790287708884205582) (lf 1925259) (lf 1925259)) (lf 2039929) (lf 107213658521640)) (node (node (lf 129753983254668) (lf 9372081006510169096264) (lf 129753983254668) (lf 129753983254668)) (node (lf 1794139) (lf 81370169344020) (lf 1794139) (lf 1794139)) (lf 3383707) (lf 1026922978950807610))))))
set_option maxRecDepth 524288 in
private def p23896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d1e2b1856709aa1e6c3a380d915911ebe452837f06fa026404b802d005600a401080190b6e133421c8547077e0fbc3d748a58132025c010801907ea1ebe04a80ba8e8f12243a347018e02122438c4793839a1eba10bc22d042e09f613e85df0bba208a13ec8a50bc620aa10bc22d17721e4c392882b1a3a09f45e785790ae2041c3108625091212542ff85f7112e221c32d867109f2085c68987ce977308b42ef8bb899d3020c40783f507de204c40b80f302061cee06d873a97731df42bc8bb9091214f440f84f908e209842e7421781360b8c0cc82f5049e0a8410b821b19d2202a693c09b0446166c14f476981e603c43b44d1d8132025c5f3c08101752f3e0788774977315e42448495103e206c27c843108e209842e547e589121f92564c09b012e2f3c5da812d16212ae62b185ba8f77347c3754249844209223c7c49510351b9626685b88db707343dd46478ece1b92116c6470db608b43c749d78ac6133422c886f8a7a16da116c7ed04de08643a6872101b221bc1508ab90c4617d432a822d046205540ac815d0a9215543d888831162136c4eb85b695730424081808301e6211c1f7887690df1d343f6809b10de0b1c1568d1c90df1d343f6809b012e00a400c872101ca036458a87e1977204b45f346478db6191c3a647cb8ace16ea357c6af05ea17f433946478c8e00a400c80e70db61f2c423864710c61e3c43783ef0e4221dc13d80db01e6040c31086250bfe17dc35486710fc121be36d864710c61c8406d8bda8fc309ec20b88b107de159c43b88270ee215d407982e519da109445a858f0b760a8417a47cb8db6191c3c787cb0e411f6621884588f97006419c8021012a0ce400c836d005a0c640418863092e220c2b5849d09162284449843108b2133445886fb0e9a036c20b8acc8e27349c08346ff8dd2189237dc0290032039a323c6db0f1e0fa443b83f5108e0dd4010802d06621c84041848b112615ec2ba80f30ada209c37d88b50bb6175417388a1116234b43e581990c8e16dc26684971105191e2bd827b0a7a1654239880704aa086c127865b0bfe18843238105037603440aa82468df71b6c3c783e907ea211c1ba8021005a0cc424588930af61bfc37d84f90b9614f423746fb8f1e1b6c1fa86fb108d1bfe2bd82610dfe1bee24e88a08db71bec38987d90f1d1b1e36d86c68fb3215c1ee8375005a00841fd83310fb2122c3f2885b092e1f8242dc5770aba1c3c12a858490af15dc2b082830b091bee38983dd0aee1e3c1ba836d005a00ac0148021003208a437d85850aba157c18f819107f603ac04a833110ae216c38a8d331075216e0ae84970e1603745e3485581ba040a419c6f10c451bee1fd86fa8f87084c31047638ece188a37dc3f70df51c3e21884728dff13e423a46fb8e26008400c80950f1e09bc1148577005203ac3b187070e1e1bfc172855904321bec15c80df1a611d9e37886548ec700641b6802d06320f741ba80210662095413782190aea03cc3b188331026020c3e181070c4217fc32d824f05ca1d9a3efc59b0b991f0e0cd819910b61f0c23a8d2d0a06217c2ed886a8ec703cc1ee8375004200b4198826f0aea156406e8ac9101e1f7c3b182e504de08640db81b319fa08ca41bc5ff0cb6093a3efc0f30aea026c04c810515722afc31085ff0d5233b409f87628e2715dc3c7837506da00b40148021003221bc2c2828307ee0fc41fd80eb063221543ef8713066220dc04a8d3381ba2b22698c2311a5f19542fa866f05e91b1637a86c490df1e3c2ae856110de1f7c3f083f3092e1f62437c3f110dd215e42b8497106521be3c7855d10de05742af88550056158400c8191005200841fd80eb0e26025441b80dd01062b02695c6550bea188c0814ac981062b1c19e8ac88f1f34ac3c74cfb8206093c67d86209a57008400c83fb012a34aa696c1a909f611d2695c0991a53025c05d4d278c4a1ba43384d2584a61732691c55b0b0915062a0826a9a4315ac123466d8cda0bd268fc5fb0c5134764588a11100d1ea611185790b36151a3cdc79b02b605643f0479b8f5205743cd42438442090a123c221048d346e0f181e5168d346645888b50baa209a68bcc4303d62cca509c1eb0952130a109c6f50d51084610882610425187e36b861e8483088412045c18b8214cc2de4a118446165414e45bf8ac616fc4ebc53d08b50a5e11182968d93275c50885d5142517c62f886c88d9f1b3c33dc6e30cf5339602c8ce49a2b1ba432f4333860a0cca0e4c1a308e907160e282550391344e0d4843108e11b761a286dc8c971bb43254d1185f6110401f83128bdf028430685ef0cf60c4a687c4410981343620e8d0b8c1e342636b86b49a0f00f40db80868c9f17c43274d05895e0e02681c67f0c871afc321464d8dde1932680c0ad19e733cc32646418086190405046dd80d2021a355c3df0a621aac37886dc8d071bb43414cff8952130267ec24f0ca633ee37a865a99f301ac0564cf78c12185637686148c5b1bb43164cf58c5e33ce377861699e31b4435f86108c83059430686e30c8133be22184c0849b092c12682f699db0ec41ef4ceb8af6068c1354ce985de166c14d4ce7874602c2672c3850635338e6718a0f0922258a671c47908fe2592670c47908fa27e20bdc1a308e105b60b6817b0069233613682771199) (q (ReplayFast.packedGroup 6 0x1bae35f86d08dcf0e1405344f789fa13dc1c046db8af20bbc3ef45cd8af21732357c2cf0b2a16e2354c05306aa0c7234ac285038d085e10b8d1884fb09f441388b10bc2228233cc69506c519ce2de86988ccb011432dc0a10c770ea4314c6130cd61a82312c0870c0b1b8c30245fd8dde1b32146c21b021a0a322fdc407027e044a2fbc23101410b7e64b8099173e026c6108097169604b416f872c8b7b1bbc33c458d8d9e0c4a2c2c09f062208c6309866b0d0100a6118809b005206ec6108099173e0b7e09f8c9c846300a40dd85110b86327464b8c8f08020e3421583ad042b1aec3768696840719cc33a86f2828b024c05d4029805215e414285850aba157c2a488570b7a026410a814506fe0db404b80bb0a5614b4040809309f213a411885fb0552080a118c5bd0bee09dc2fd821b05be1634083858b0c521fc443386c101ba195c11845fb8ff61ffc23e88008bef1c2c38c847d0e29163610d85bd04ee0b7c08386210c521bd436086650cae163414645eb81ba10922c6c21b012e0b5c0fd8155045e1d6c086873485bf0fc43b440298b7a026410a8145012e00a440388b104360aa42c580bb0e42020413b87710e9a03c408685fb020d093637a86648407025c15082a3054a1fc43da817903f5051617082e30f7100a601482790b7a025c04c80bb0102024c0a286e70dd61ba436086710c52080c382872505c20aa417b42038b7a041c1268bcf01e20aa43ae41458ae216042a5852b109613e42438896805309e42b88099042a16f404b85df10161f3c10d82e101761c943ba875101022f3c08681070c421bd432d863b049e080c0a2402183760db404c8097005a006401486e505be008405d80930632211c40789d70bb220ec427822d09f211ec41f402185be00641b6802d06720c640dd80290dca275c010886311060c3400c836d005a0ce418c88630e9a1bec2c680db0e41163604d809717de2c5c1e7c12d1775008616f801906da00b419c8319005200844eb858c80430b7c01481bb0bb217ac19c8375004208b427c8333079d1636249881a879f00641b6802d06720c642f5858d13ae0f3a2f5c01906da00b419c831913ae124c445458d8af213e40e442df837600a437283f505be1634385871509261c822c6c099037600a4372856507ea163440788470bb2213c2c782150b7a16dc3df87fb09aa07343d2458d837600a437283f507d20dd4010802d06620b7c3b48099012e02ec040836d00320c6c2c688270ee21d3413b82e5020e18942fb86710dca14b426a87b1057a0bd22c6c565079e15ec0d184730a7a150c2dd83db0e020a0411d81c2879f121c249887a86fb068c23942df899a14b2014c1bb06fa208c16f83f711421764455871d10461db42de880305c215942c785bb054216dc2bc83f7114209fc1bf836d0e92043401485cd0b1a094c06c87e90bfa0b442f540298aca163c2db85bb0af20dfc1b6802900320f3c072822105a2151c27284310d5117ae0bf84e485bf0df43a4885f1046026c35786fb0bd6200c1118a110b2a0b34150829f0fd20b7c13685591a5e10922f5c37d10be1abc41182e1054e1c7413b858d021a1db22c6c21b0df2026c04c8bc1177a2ddc5df838d08020eb434b85eb0eda1a2c0a08363020616342fdc629051a17ec33446af81b61c721bec6af03761b9441385d7105e0df42b1848d10350df62c785791a4a1b94413837d0932203a1bec3f5005a00a41be83ef077e163c2bc837f06da17343af86a88d5f06ec1be802d0052178c39d85790b1e16f436d880705c21c3c1fa83ef10c61c8443b83bf04ee03cc2ba83b10b9a1aa4130877d0a6a159c23987ed06420a8c35783e08efb15e42c7837f06da173435482530ebf096c13085470862163c2dd87830b6d1c3e2bc86db0b1e0dfc1b6875f03461734129825b0efa16ec2db870f0f0713940fa81c28e1f0dd4016802108621c3c2a383e306611df64238563091e220a3afc8470906224a354c58f0af20dfc1ba86a88eab34ac212473b8bb6178c0dd86e511691ca62bb8d228e0f158c26685b68e0300a400c80e4842b0bc427f81a104291b962bb86db850a348a354c5cd045a196617885088cab158c372464984c2094c0e346278aee0a142c245ff8aee16122fec567048d17e60a3824f1a2a18f22fac135165916f61778d268a4f17f432c4425843208c2116c5790b1e172210bc4250b7906ee11682170376149c2dec8b90bbe20ba293c22d037610962ec85d1105506ee10b822d084a178c2ec88ab0f2e1ca40dd870110d506ee13c8d1d0376042406d87548377189c2fc8649093e122424a884f113a222c2bd84310ac613344eb845b069e055438781970375109610b822d0ae220bc383877d0bae09fc41185bd1026149c0418ce9101e18841f785ff0ebe205c3b486a9084a33b2293c78f0a9a09fc2b184cd0b8216dc15085950fee086c39d81090c4617d432a82310faa12241688527103e1e8427d86da8e8f15ec387470187ea127c42745bd87ea127c4074217845a085c2de858f0af2173417782f10e021df42f1878a8e031c042b185b709b61d1c2f188030f261f1a3a3c49b10451c0624d849510fd16f62c785790b9a172412d82ef09f21c04452802900321ebc2b3856301d616f43c3847b0f0516f601585670032158c0c887e50e8e16f404b81ff05a5) (ReplayFast.packedGroup 6 0xc441e080e69aa30f546a8475d873e1d726abc3c1062130c60248c309aab103c2068d53889611442a34d51869e0c626a7c1a7086a054a6a6c56308b5352e1cc865c9a93348c0524d478412082c135459d8702048c2ce82989a8b180c3cd880e82ef05dc01a4077836e022203ac07500ee09aa205c05f06d2103c206882b063d1026204840b07921a36349868c9a870e0c4354d4180ba34fe1c183d5063134f601281909a5b0c146964d3b809e025269cc07d04d533de0558cf7013d34de0db86dc9a6b018c0424d339a46027a687cd0f0c2d34c61c381f700ae029a696c4af0fc934ae1188826815f0e6c09f80ae9a4f026c06280e502de00d2692c3dd08c20cda691c231062534763cd80a0896712cc68cc4b10a8d3456194820108c21422689c1e31065213e255814b109d1af633086bc9a230c0c1c183809a1f12ac33048a5872a229267cc05b01cd33b60d7808699cf0d2c67340ef870603ba66ec39b19b91e4e017818e81df11543c940e981de006c07447a18e5a1e843904ce983be0282673c039036e22c43f4872099cb10342a34ce182660f1c2c2470b80ba1c2a66ec13f0155334e19e8ca88dc71844304864f0c2a1b8a665c38306a211544034ca9888a0c4a618c3c706212f3e30480a48b97017c22a831e85df0bbc2cd85ca977310c42384b77815202ea3b8c39d0ee1205e1ca881695930d941b984e493af0f5418f48cd85f601a419f85f30d020c4245cc3cd07a6151a45ac613013d2296222833d114903ee1f280fa916311141a583129157056c18948a58626119433b8683065121ae02983d510d51ed63da8684913b15942dd41d98c9e076244bc34f0fe1224e05f81290225220e30a80aa8c3318cc30c80aa90f719dc202865c90ef15a422d486b86aa0c62433c0730069218e254866090bf1fa418946518ca219e2427c20703b1212e2008678907f053401a4115880a045241dc3d10a8d20ce0998041014920be02e831e9057113c22b8546904f0f1c18a48238aba10c422d47ed80b61fb240fc62d080a045c008865c8ed310143b4481788ca0ca2409c0c5023d203e01c809e8f7f12a432e47b180c602aa3d7c39f06611dc6031820701591d4603180ac8e9b0e8439dc07901611bde06280e68de3166c17782988ddf04fc2fd800901551bb601780e48dd3185405646e3815a002c0ec46e187161efa36fc38b0f611b061c587ae8d7f0bec3b845ef85f617ba233c57308cd0c4617d8310862b0bec18a430f85f60c3a189c2fb06250f7e2ba83de8d7715d467645818ae216021f0c57507c10c9617e832486530bf419446a588f63382117c219045d08ce10c8232864f0bf4193467584461cea335c75107161d32315c6750c551876374861c8be719ac2f946518cd61942322c66b0c89186e335861a8cc31bbc33040158dde005231fc6ef0c7d1a4e36086a48c731b0431c40c18de2030231bc6f10c6d1a4635f86f68d0f1b8c343465d8dda19722f4c6ed0bd11a3e37686ba8a631b84298468d8dbe14c21b1c69106c51a2e34783628cc31a341b1465f8d260d8a32ec68b06c5093e330824e8c3b197c12745ed8cba093a060c61d018100562f680148be717cc00a45e98bd20052367c2fb0696110401f86ce90170e5c67c480780a60c6a354c3030d511b9e04b86e686fb15ec1be48038af634b2400c57b1a2507262bd81c88243026c090411d81360472091c09b02451ffe1a58d10866f0c1419b432f860a0cba3fdc09919cd02c604c80b08b9315e42e447f784f2233214fc223053d0a76111829c8b9715e42e5411f8136047a1dfc307077d029e04b80a686330c0c18c45cf8af2173a067c227019d0916110824488e715ec23944778af611da237c57b08dd05ee2bd817a88e315ec23844758af611d219ac30506690cc6182833088730c2421c431786060c5a18fc303063d0c76181831c86370c0c18d4153844a054a1f3c57d07cd1fc61818ce48fdb09ac11c80e48fd316f430147e5873e0e023e7c2fb0f9d1b6635f86d88fbf1714279460b8dde182a3e7c1eb0ee117be02281ef088e17ba305c60b0fa901be03787ce8fab07ac05047cf80e209aa3e3c43b098d1b3e18986cf09811ee619d80450f720eaa3dfc0390f7d181e33586068f7f1ebc3dcc6990f6b1e6c04f47b186820eaa3d7c343075506560348720831b065400e818c8ea31d441c9839519b9198e12786750cc518be377862e8f4b00bc07547a18c061e6e377860a8f2f05f40e247938606017c18d46d7994e169c65446b58d6a1b5c33e478f8f1e2db40978b2e8f1f04ac09b8c308f1716642e647878b5e130a14dc22305351e0e11480ea8efb015406280ec8eeb00940c74771808a11042f7476d88361b36359869881171b3437786988113022c00080888b1b343c220858c8ed302fc08b46ad8dd21ab23afc1a1041d0a6611182988ebb0e0425ac4b7096a151a3adc30300a60d5418d47518e9a332c1cc8cc68e9b0e3c1c68cd28d4720cc351474980620e0239dc59505311cd618485468c2719ac30946b38dde1aca396c03901411c9626b84d305b91c8601c80868e3b07ac05146338dae18ca38cc05301291c56039835106651c3e106850e8e170f54073470587aa031402e80e68df70d9c1b686f9844e089401a46f5813e33c426146d18d7e1b442614585808a1612379ccf10981))) (q (ReplayFast.packedGroup 6 0xc4435a841890ab200418b46b9883a22d435c424b9baa028a084c27110a90406084824b0201160613985809a7301ec69c4e29870a0c62133c267038d389e2e284f09c4b016418f4e2380c60e4468c80849c43016c3d2c7a5032533a61c68e1a934b0ec41e449118d3a0ea2464c79b19d122f648888bd01b62322467c3910f361a64467463b8c76027a464c0d9134922f646488bc8fcb0c143f248cf868e0ea2464c8c901be233a70fc07907420cc270ec525075d1d263a481229c370d241d44e19802e34f2323c647046522c602588b09c2f016c0758e15805e0642193c397064d244645e88fb01ba2442709c3910751384609f87b09c1f15942db45718ae209fc078861c9c1b148c635496b857a0b0c158899a91cf25ac6f988e7054623aa6f9c96b054e0ab44b649559be62554240895092e7018c441808692d723a44b582b912e5382e520822b14b925de705897f12e20a8c4bb4e0b9c1625cc157896c9c170aa415d896a9c130c4c703c6730751381602280a099630e440564af795ee32c457c4e038d2e0eb2377c62d0c2a0e6c3774e018f361a641d54dff88820d1c1894d33808a34ca6fec0f7006937ee63381ed188537e602880ba99630d2c1a28cb095ef0d1c1a0834d15ed270616382ad138137de1c883aa9beb19cc1d54ddf875601246de4ddb9bbe376a499c489126537ce24d848513ed37c62418499093a258a2fbc0450bee0c426f7c38b075537b61c88b929bd70dec1b88de98af615e42824de780d6018c5724de580c6021a6f1c34d00c6367a6f0c05b01c91b3e1a486ce815f02bc2fdccf50bf5358e02d80e901ce08846b14ddf9bbe378424e848f12bd37866ef8965092e28326efc499093e124c4ae4ddd80de02526edcddb1bba27bc24a89f89bbb124424d89f09bb7254c4aa848d129d3766253838f0cb9375e0998dc11bab342c20d4dd38d3216f46184dd188020e3433043ed87da0cc26e7c06b065137362e2842a864f01ac1934dcb873212ac3ef4dc98ed20384157841e912710144494dc78d6a107a6e2c3110d6a106a314c6290759370e25481dc9b830104099809e9b7f01a41934dbd8ce60c426ddc12d1b73011404f4db7897207fa275c3530129138e42b818a86d7138c1b584ea9b6b06a42384db38342070a2c8c5910b260e026d8c45d08b634fe02e834f1a7d36be00b8025032536b619d83a89b03010c2218d809b57163c2db4da98aa609dc15d85ea9b4f153408187bb0b01369617282f69b4703c442a4da19b4225544a8847b129d36866d08495091227b26d0c9f708fe27c210ac38d074e085421346cf8ffe1b3c33d835b0d360eaa6cfc3910756357c0564d9d895e139a6cdc58f0b993666200841c8cf304fc20386790155365e02181ef014136561c7851b0755364e6af880a9b2301a440b851b1b19363e1b8850e9b1b36243604d858a3a0e9a365c65d0d96130a6c1c37b09c920ee1ec883a9a3332b41d4488391061802088c64d0f3612a40f5866101460284088800503b92ab61b18d0908311e0e27584e50b2234620e8c35703a22ab43c18ae09aeb220c34b4d5f8c361a823c1cc5f1abe35d40a581b7007a10ec1ea805905fa01a43c14d7587aa016461b8d6b0dcd2d4632e8696955b2ab462f46d383ca1b4a556cae116a207441ab8aad029606dc01e806918c20e2c19c8d37195f362c65746d38a4212a422184c11ace191632286d29ae31484657c03d1a6e1b7c656c6070d4117b600a80c1818217b25a8c1d116a230dc656803b17a532b619c8c61189a34c46334c4d89521484034838b0dbe1a6434b869b0bfa1a0c30284c1189735c41944b5183a20d5c556c1df00b2029a0e8c357067231840e8803700ba017c59d8ae118be34745568ac4966b078c5e44aad83c62ab45e44ac58716360c3704aad826631320e8c3571b0a0f5418f843b158a0ce40e88b5108aa2cd40a58aad036e00f45a6806905fa0f543c1c7830c0634da3c1c63f002a059c05e878283a331845708d7507aa0c7c21d81d1195a1154625814b15eb06dc0f1864083a30f5418f8af51a3a01a417e803907aa034436f86990d2e1a6c3418605064e065469b8085037203cc08180e70c4202f4109801503a219741d983df080232ba6c5c6030c0218fc341816508f20ca26c3c6110c12190c3418329090a11e40b24d1d871600e46bf8d1d1b0d36166c28b3a9b131a1c34d4d8598be0ce46c28ae118c20e2c57acaf50d360ea257ac0690c0a1a1c57a4d8780d2180c3428af49b0b2b846308d850dc132be657845518993616631813317a5360e034809f0c121834341860515eb0ca42428194958b0d5c19c8c61158a0f5418f843b15e935be260808b0dbd2bd62908d6f15ea2d341c584a909821bac34f83aa95eb35bc2908d7b15ea12a401c8d81898233c667880a09aff00e436f8d7d8c5202826bdc5210dbe1a646bcc5fd19fd35de2028660958b31846b78d750a422cec1d586990f362b126bac38b18bd2b163968ac51ae701040504d7188fe1b726b7c1eb16751d76182875c9adb008c04a4d6b830a03a233cc61b0cf135a602c86f69acf052c0b24d65837e06f40b68d63818609aa6b0c3130cfe1a04321860702ca002c0434d5f870a01544eb4d03870a21aa223cd0302c90c56025844706293576035839701551a2e343868a9ab70f941984d59807e) (q (ReplayFast.packedGroup 6 0x36f41d5400f851604ac0078bce9d8308ec760469583421a523e7cef90f9e322c0f587cf19163be435f80b70c893c2e1f480e88deb169c37a4f09867e065276dcedb01093c1e184814f00693bae24a892e8f9f0d1c3e74e2b83d63baa3e7cef90f9e38aa758cd7d1bdd38ae7158525194138ae715838d193138ae02283ab1d761a640ef85bd1c560c4c65483c10876310c0f38c671d622f7c6708c929e0b0f6c1fe4447888a111a2c6c5210b193c0e022865e9db3011476c4f018a36327a464c0451d1e37bc21d86991192063a77fc23701d13be605a8ef916813bf661886b51df9368e0788da29dfb10141e3812908353bee11c80e89df302d45a38ef71dd20e345a24ef7816e2aaa77ac23b01d13bce2d7812f0839312e034803f18950e9e1c683a69de30bec4314eef894e3962147c28f04d51aae0178de0878b0f141e186aa9ddb19ec34d8e1a9dd714843674ee9807e197a773c46d066d3b9630185bd116110265288a4f08122efa771c14f08713b862d589d88d1b0ec434689a48987129c2614edf88760c3a76ec02f03253b6e06a85e89db30e2c32f4ed78b86143a76ac221044a0642769c38b071a31fa768c0490cbd131e22084c69953012c6544ecf8442089429c854508b20642766c04f0186039a765c1bf037a09aa16dc405025e0b6a764c2ed041d3b1e017818a9d8b082c3a64ebd87423af2761c347067a2a62322c34b15cd13162548d670c8a1312760c0c51bc12c0619e834b160105de0c481768f27006c3c94ced844208940c9406180c233b43ba4d0b9a16029275fc36906f6139a75ec57b0afa01e419b4c4f83c6079c6274cdf871e0e3466f4e739ce630c275dc0451d7335f41d54eb7888a052c2234eb58af60cda745c3651d153ace0348e2e9d6308ec7104b0586962c126a5c4010956352a735c60d0c0a182434183931cd60652757c38f17c13ab619d83aa9d570cec6f74ea9818a016c11d80ec99cb103c67246738ce60eba753c3c101d13a961b4837b09d13a8e34c8e309d4318a404f4e9f87c6151a74ec01f0066062a74dc23503193a661b2837309d1090e2b582429d2f14cc29e845c9d2b0a7c1694e93891a240a3efc3990fbd3a462b1845c9d1f011436f833b1d05398673086969d1b0c4c3398e6c9c4f08ec0c644478096111a40fc12f103d19e61cd8678919b00fc4664df3845a206a101c5df040537c61cc8e2692d725ac6f94da780e613aa562c0391589368e13f8da69b2309c46d14d81869a3642452c1ef1b01004e02588a48023004c00849559be2255268ec3451a39334e0258cd299c30bec67048278092209a71cc0511c71373e1cb8dce9aa301746a8476982521da2714c0591c5138961c28e249d170dcc2734e898876349a743ce8307553a162f48601010d3a0e33983129a77077c21d84e89a4f0d1c18986731b29104e20984be833f01cc1a98d3b060a013c04d80c5006a067c02780c5012a03941408d2703853a0602786f68cb319642824e7f86a634ea71dc05b1c7534ae0228d2b1b81197e290865e9cfb08ec6f04e71872239c22c2c2fb0b091b9e02c86e69cf70d444034e7987160d0c6ea4e77851e047273ac4011bad39ce11888329ce314841d54e6f90c61a62736c38d07512bd60a5844515e91cd618387349cd711fc6ea48cb81be232a734c0c51ab1399e0fb84e88da700f4369416580160592732c3ab0c17182c34c4e63868607ac68e4e6185fa10041c9865c8da706dc36949d780ba275a488c41b071a342448845cb8706172a72fc05306a20c6272ec1b7069a00f47204447888e0c4a72dc055014d39662008d4a8b1b0bec2c64da58682205a445c345102d143629086de8a0f14341b98506910f0e1c053487f818a047241fc30500fa20fa40dc6db05b1155e2ab842480530b7c01088870052222c2ea881a80530b7c010888710361784014887e8e2703c413b87131b49192e12686528b632edc0968b128a9707ac63342f78aaa1092101c2790a960aa42c582f7040616c22c0c54f0b01076e17885ce83af0bb428541178dd6284a007c64b0c5a076c0eb8361001e045a6a2c03900c635140434e57850609121b1c39706c5003600680ac9cab15743134e5380a208d40df818a9b27364c36f4e5180f200d2708c39b1c2110a620384289c9b015c7264e4f86f2143a726c1f3014d193e03483430c9e1b02719c0790d3e38cc36c836109e1207e14584ab103d38fe2028e3e8d9b1b3420e4e4b86f200d2724c1e301492d465a883a69107220c0424e4783a600523bac0170ee934de01e8d369c8b01cc1994e43886211ba720c39100c60eac327ccad010d0d7e1d58cad0e410d761a186c1195a06520eec04303c60282008c35d00220d7c71f828b0c6a193c0ee4e3f851604bc08b4e3d8192047a120c281048138ee11d818a9c7306f40a6818a9c4f12ac7134e3788a611342a34e358c523702719c3a10d3e1a5c36c868f084e0f7405883370402118427a4e31871a0eb2660c38f071a33026c1c3691b0536161c78c310ce63612717c03f0d321a5c34d85bd0d06181462583129beb0e3c28b83ac8e93026c20782930e9134561c783aa8cbf0d1c6fa8dfe86c701ac30a86831a2a02b216dc4a903d20a2c1b1865f0c66193c08b800f1b850a2611482890b420b6a716c03f06920c42715c045062137560348328916b) (ReplayFast.packedGroup 6 0x2854364898d13b537ee6fd8b3a9d0b0bf403483431d09152e0f3854a942b170c50a4f4d80be3d32748c3031d212c061a38b009bc714846f1420385c2080a6c3c44d1b0d08ce2ac82329e6301147984aa58ce62a922cec09b0b3938ce1cc8e329c5f0d2c7174c4d869a3132345c4ab0d16222a75bc1b71d6d3e262cb83809f0f0d2c6704f85870a35427c1c34d1cd92b161a18ac49f03018c1038cb09b5b38bc6d64f7f80aa1bda6bac39100c635d470d4f7d8c121834341867b1b9e11e41894f7b868e31827bcc04506763ac27bbc4451e353dd618986b508393dce2428e789b0f053c2348d869ee307dc3734f6f875632b469a4e71869a39c27b6c34f01dd22ae01f86050cf622ac6f24f5f8a86116a759c1f709c910861e38420940b19641064a018a0a19643c549d387e2387a1b9c37309c1274619f8eb2939f273c4e889d30bc228124e8c5d30bb627424e7ca01139e17545014f57942a3a0c4e64d0d826634344194edb982631cc09f8b909d0726343648a17931a285a50ace830d92263450a4e838bae176c2e989dc942f178450b498d8bc617644c64a158bae17444ec498d8bbe28524bdc97b131617544c64cf583de30e2449c13f112633d46ae450180c6021c3a88d34886714040d484329b8700ec76d4d8d8f9e02ea5a7c04505f6101432e8609151525ae096880e886b069c21a8472846709c406e8232920f31740f68c3891cf239c4b5890711f20a9447d4907856e0aac4834b2580b608ec0c94b15969e2c540948b249b0f12c421c43ed87f20fb269ec0511a7a0252546c45500be063a545c12d013d03de1dd80f7019d19466c68e78800b0e440888617095207ac3ea80a3000a000400380ab021a043c3288dc282231e6c3ea800702212296290804303de22941ad8eb8945b01e41d08332822718bc0894719809e288a339c6730e32299a511c221143f089c0724a199d06386a464c6831b9d19ce3398525151519ce6c38a7f0e323d5c12e82510442089c0e38673119228b45468a1900aa039250cca191446397450f4a8d868e01147b18f0f147528b6112822100b60642464c67304ba09440e385450a7211747af80ba8ce7097412881c7068e08941118221016a19cc02d818b032239440fa84d109b60d5c4d689bf13f60abc51688c9151919ce52e83470ce632a27b0c1b714353d5e6c38a7f04ba09440e38f571ebe297450d8e5d016a28ea7afc2250442015c0fb818a9ca302641128227060a39426c3cf5f006e01446c383471ec60284306867b195229727afc221044e039405c8f57944e0d1c5208ce114ed1c6638c8a7e9c1718bc71f47199ebe3d8438c8e0a8f43078c3d04e0b815202ec12e825f01523d5c03f8f6d143600f40318f67036e180c31f86e7029605541c181df03f2058c5308d511c153db67a68a5c9ed73d5c05d4f4d84ba09440e38f6a8e333d7c38c8f6d14b91c661aa8f611ebe1c646c3c0b9144d1c6612e825102aa070c1c88f4d008602847b78f0f0e3229b40358d869edf0974128815503860d04536871980e61c627b0cf6114753db607780931ed53d867af8303044a089c04c806d006a01e453f8f6914363d847a6c1df1e9a3d8a7b5c225044211540c84f69816a289a7b3c34d1a0d3d7e7af805314353d96111822702393d7e02c8a2700be3d7c7b1c1e314b93d8668e8a6c9ebf0d3401b80a10f361a647368a7880db02640364f5d83ea0b527adc4730a1d022606e8088933f0aec154899e9eb31a64286404d812e01327abc0970606016437c4f5587aa38a27a9c1eb1ea300e41a685211d7105a60a5804702d1013602688669e9f1a5c6fa4f4d844a088422a81929b0f052c6c34f4b83ce19927a4c34d0c77010431d4867844a089c182886680db01b479e4f47922e0abc4834f4583d629fa5e7c1f9110d2be60f38bce886710cc238468986822be2278c4f10d113d0e22a838313ad065611d805b032a06bc78e4f419ba21a641d34af986422c041a28af8911701a44454f3f814218343028d369e7b0c0c02986f8903f0e9c40f86969e7712440b14f39891e12746b348179bde362440b4f3780863ae259bc1e503d62cda79ac92f11c605744804f338f3a05743d54169845605a2798c04300822f2a664c347067a3322748c30906ce0de42738e9109c937c61c7838d16e5309e0928c268fc31f840958137177d13c636c84f08a8314646f8453b8a761502314c629014137ee0f58dfa846308c45254f2f84760b4a3d2c23b0f493cb64aa89f913ea12244a947a580b60c4c188843b07821e92795c38b1b592cd60f38b349e5300bc08f4f278396005267dc4ad07891d4613d80630ea202ac0cc8cfa9e4b18fc0b14f23808a04dc6858f218b563662625c38b18952ece1c78bb28dc712ac3714cfb81e20bac67d4f1f818a039278ec6ed1c753c6e33983129a2b147468a4dcd873a101c09f8dcc9cff01cc73f46e3808a1b8a78cc137025630ba67cc41107012f3e6a58137179d33c60628cf8846320cc1188826898f169c67884c69e2f0e6c32e44c38b4e130a583c34b160d0cd6039833490f721ec618488380c6220a78ac40108310076017801d01d93c4e110822305a51fb60988137180d145606287ec898714542614f1187821bda787c3911d7133c60228cf09e1b01141c8865e8dc70e7410386e301413be667281229b7b)))) (q (q (ReplayFast.packedGroup 6 0x74463c8c61072e044462e804506762b84304860d0f361a0c33d86991b9e0c4c23c8eac95c3044462e8c63067633845e9804503a236ec6088e811696355a088cc6103a2167410a8b8f0722318c0e8835515c21a643cd8dc117a635041ea8c671d0204446084ae198c22b841c18c671f323192570c1d106aa02e459d805318c621ac18c8bd3078239d46324215816e074657081d11676318410a880f0f361a647c18c64842b074459d8c6302662f4c10a8c6494c3169c6cc41d198c2074462e8ae1069229820e8c1d1016a2e3a0e8cc6115c20d340e887f10876018c6328e6d0d321a6c2fe86051ece30dc37380ef03be319c2908cfe896f0cbc19884310356151c5dc840f096e1f920e8c33915c2074462e8c6114c300fc63180b5171e0e4432f8eed18ce0f1c5308bd314c701544434a6183be07dc75b8c3683a30e141a781d08b3b02e459d421598d6085462e8c6318c231ac59d8ae100720e345318a61080216746338e0d0b4e0eb434c879b0d6625ac0508419182237ec1e0840b102516761c18d3f03a2350210acc6116762b8405d838d0692308470d8c5f0d320c141d080790f36318c4b58401182208544098c6910fe1fec1b4859c842b01e41d085c51a2a147410a8d251c6531e605b8b8e988f01ac1a08da50a363c9a610cae118c236b46324be7810e375424286c097c701a47178e6c8dbb121436e4b9f807e348c3964b4b8722381a40bc51b102d165e2cb85c895e30bec6a548db878e375a3dac0990746341221bc5430a7a10420a9c03302a6150c29e843719f11bde242895e8c17182c37b895d08f6258237bc49509122822305c49b090212344ad459d852e0a64062840f0b3912ee097828b11b5013e0278c9c894b0e2c0228f7d15150b7e6ae8d5f1e55075601c87b51b9d013e0278c8505be2f8c64781d5173e12ec3058c21027e1bdc5788d7509491bde05c84ba8c170b7c5f180c509760154647838d009e3214305836901722bc437b8c791c360d2434c85bd1ab11bde16f8d5117c5182e16f881317c512ee6478c9705be2f8c5a584bb025a04dc6108c6b018a39f4623860b0c221e6c32186991cda38c402181e31e71182e16f8be3192e12ec0968c21018a04dc6358e7d17cd12ee0278c8509761a643cd860a8977323c64b838d0802013c64282df17c638c425d8c21018a182c3078d0908360f047408af11c361c2c63c460b9b72027c051880f18f2010c5788c4719963b9225dc1d5173e325c200804f190a1bbc30486b11b72028c4b5841b083a31e457883c109763e6c72f44a59f0a31e20eacf9503aa02dc57841d580720754650860b1f32323a0eac2df17c6075463c804f1a7e32120eac039191e325c1c682df17c60bec1a487cf1c36199434c81df0f3616f46e8896b101e38b418984a5184204dc1e0843b102631ac074836910fe0b34274416b81022dda08ccdd91e9d013e0278401192d013e08c8699191e05ac578804f1f1d05ae1c983430751046616f8be3009e2d2c02a839305fa18bc2de816b18f202d46478b9f00d6198405c8af1007e38b41e086f701ce308405e813f0232075400a416b9e9218fc0278b4b05be2f8c1c2835507aa2bc4712843b05be2f8c02a80a701d2077c1148185188e00f40db816a9e93013c5a582df17c63d247aa8c789e933d242de8b9f191e0b7c5f1804f1696015405c8af11c5a0f0437b8c211f1b04fc6ba4f49809e3e525f3c1dd188d013e64782df17c63e3463c833b17ce2bc40278c97008a0b7c5f18e6d0d321e6c2de8dbb06223c446104be7813a3d245f34f8d85be2f8c7a48b9f00ba0f5437b8c21027e357430b86150f361a5c7ce8f8d15e13e7616f8be310d60e0c6508f998a4238c27a4c0b715e20d0c1c98f4918f20ea416f8be300ba0f5437b8c210d321e6c7c6c96b192d3d2605b8af11b5b01a41a183931b590b7e16f8c969e4f36246fb42df993a3c9c5a582df1f1a31e46478dc10f361a641aa80531cea3e647184f2781720b7e16f8c969a0f04cc31d42df993a2bc47938b9f00c6323c16f8d071f1a31e42008f49070a38a41e08f830d321a6c3598605083604d46358e4d1ece311a7a4cc8f15e22d2c0998f489e4f323c57880b5193a2d2c651c1331945341e1c68c9c99470e347a4489383aa1da216fcaf11f1a31e47ce8b4b067200ec1a78c8f190a0bf4034838b192e36046518d0705be327473686990d2e1a6c30a86051a6e311c1d18b9f112602b4610811f1f4202f47934fa19a62313465042df9f1a31e41c2803b06060b7c1c084af19423e7e62681df0dcd341e6478d8119460dc41bd8f9f016a2e7c6838d31188d341e0348d071cba180428883629d0b06dc0a58e849f3f0ffc647838b05fa3284737ce6f0a193e767c68c79191e0d3c6428ac50266325a7cdc38319413e661e08319070614846504f9783ca213a7cac0b516953e4e7c988cb81b6232a7c9c8bf01ba23f27c6cf8d192d3e4604f8f7d9efa1ee27c6cf8d193a0f1c5788c8f071a3bb67768e2c9f1b02e47c64f8f81722d2a7c6cc9d16963e2e1e38e748ff7082c3fd4e5b870e07e472d4ee583d632824b8cee51bc925b64b8896d05920b0c4d5496d92e225fc163896c92e30af416082b912e1346e0bf82dc93370884140826a85670b14159899a9a2f17642ed89649343346c68b498d854a0afc15b89a08d93) (q (ReplayFast.packedGroup 6 0x26064c989810bbe2642260c4a903ca130253fc1f5164929e62d985b50e6929de1a48a71807e3582536c5670489297605f8405078e30c433b867d0c5a187c6848dc880ef0d3403b455189ce13942d0843b1ee910be2a88589085e14c252bc4011e2d29062008b50947700fc0348f73010d24462008910902f0d0440b4a2786921a0c6254a239aba357c2864a1b8b160a32507c92912020374460461785220b4a089ce11027e101c05f81130c2d27be1dc8e3690bf00fc42f8de493c301f423683328f0f12a40f487869313148472e488f86923ada3e1c0431e7d1eee24286de8ec716cc2a346f984320b9467e822e8dc7036408187bb0b0109e613c854d1b221d8c2f5422f8aaa0aec11746cf84661d8c08446bf8ac2395a2a2c5610506091a07cc0f91bf90416079810488b703cc1d880dd07c21f0c082437f8b2e08b4273425f869a3652048c38f0a3a0eb203fc1e30dc50136519804d152d01b620086b8800b01fc51d8f6908b6297453886730972001450d806d14da097412881c71a3a077c61b407f94e201b4536838b0ce6116c52e807f00ae017c5138f0314cd01fe0028a710ce612e422d8a5d131201b412e825f000a02a403f8f6a80db001453886730972116c52e825d04a214840e38c3703be2a9453886730972116c52e825104ba00140e38c3703be148450d834d144e00e43678f0f14ce28ec02f8e50800b27845388673000a01b40268e45144e0ce41a881eb0d7e299a036ca710ce6116c52e8a6d0a420d040488a6700da3cf41bf843b011a31e21bfca6d0a8a116c52e8051044a088437c837f03be062a2a2ca71095219ca1bfca710ce614846b7406d94e219cc2908005097201b44f086f304ba096c1bf888f041a151237cc45b14ba29c43398a6d0a420d040488a67000a12e4036805113c21bcc12e825b044a089c106808d1e7a283c44785458a12309a048c05109721bcc2a285390616110422c8ecf110200a44f780910df100162a2825d08e629c433984b900da013451381eb0a4200124f0ca23143629c433989e114da0e841cf8a3b14ae378a4f0ca1b14e227841d18d81150d278650d8a7106860c841ba836f08b6297412e825f00fe1be402b805f13c2289a511c37508b62974028886714da0bf4538867314f212a428686991ba229da4f0ca7714ce116c52e8ce11482016c53b8a6719c2288c520498984ba09440e38ece88b729c422d898902aa36dc339445b8172116a4aeca151d06278222dc1550a8a14e44ae8c6908b525764ae844318c525766318f610de609740aa8251038225742908a70931331a453f844302aa14e42a2845b0de629c429081e513111bce6348c5d1e8a1bca62ecc5d18d21bcc0ef825d04a2289c52e8c370172071a62ecc6914fe07943794c378a8a14e411282210316063402f84588d170d3c516439585fa0e543454c27950e11945364a57950e081c51d46f398d229fc52b86f30a222a96128825d038e286c538834d016a28ec72e839114ba0eac62e8699087635e252bc0b90de51c666798cb08de730dc28886f314e228ec5138a1b07220d3461346f398d22a9461b8511000b29c451d8a2707223c0c533800514da0d0475880410e322902002c05300e60d4443386fb100e026c21d8a5709521bcc0024a138b4e284a63cc05f1da930de634806d18d22a942888a711436289c3e78c370da6299c728805f14b931a625c8c638ce629c262fc487110901b63e7806d14cd317602b8ed4986f29b46bf8a1a984f00e475c4c2195d22aac0998ac2982307ac59e4c0796862f4e0f18c3e971f2c9c59dcb5902522c5a506c05114192bde5808af696370d2478d488387220d244414b1582522c8a587c3911edd2b863e78c74941f0dfc7254a0d837a0532505ca0b025a04a45904a0b96e204946034a0986da0dfc274494f86ce0de4274431f87060c7a496c3b707b523861a48eba851b0ba414647458e8a00a401a48df91be253c49848df925a237c23d88e0925b122424a892c93ef0dbc72749f5870620ba4f8c8df11ca123447148dd926e124449848cf91ba233a352c47312b5120e352848293db0e1c270498b829e151a4bacc61026a04bc5de4961826a2c4a4aac111026e04bc591478f8f1e3192007c1e7001d254603e839f1dcd05360a6818e8beb17d44a887e10266309a4a8c5f5162924d649a82c9056a25d249ac98b0562271236bc9350dae319a49ac5ab0b5232f2499c9511e5a2554243849f12c1247e48f893311c212044714933893624ca48fc8e5126e121449a48dd91ba121c24f88e091bb2374244891e92c70c0c266845892bf0cc43a349519e5a2554507848b12c9233e49188e5091624d2352c6a512a227dc24689f48def10ec46786f68beb257c2fa8b0f025e2c6a2fac1270be9257e09887e092b736844ad847d092e124c4b1495b92b6121c245895e92b7256c24f8a0a890727b42418a090932282a241c487090628324f6c9f113da12044f74951891e124c507494f926a11fc47248cf892a12343c646f78f22228c24888848c17182c6718a0d0dee282a24ec8cf129e121424e89ec929f233c4a7848312b5233e23c8491091e25422cec133158912961a086df1b120c9a10ac12d094907465a58cd2822307442ce8c610222317410a8b8f119e044462e8c6315c2317c0e88dbb1b8230440cf8bd295c3) (ReplayFast.packedGroup 6 0x11fc42046af8d5e1e8c15587d68d5f0a94151879c84d315ec13282690af21c3a0eacd4503aa11fc699455186760e5c0228f908a83049c0248a5c8a031cf43fc82b5105913160f284c4899306dc1a58970884305cc0c18034879f3d1c15182bb12190cae02d823b03ea3c720c4c03f1385060611380cd1c6d01b6292804e806f108419c805b00a2007c01b801908aa132426c843b000a06042bd835706560e042c883ff1c6e103403683130d0219ec309869b03120f3c0928501025a2ff46028ce9159914065de8abf19d22f021e7c06d08420ce421d803700ae0c4c33d869b00a213642648455000a06041ab801f00320cac1c083ff00b6168442188b5078e2c8470e8b188313108419c80370992136426d84cd1b721544421406d80ae014426c84c908aa1084002818106ae007c00c832b0b220e042bd8e37081a0ffc190833900b600dc2d083cf03121ae45f786b900da18ec1c68cba8313115402b805b084201441ab83210032132400f84d9099a00140c0832b070215ec2c88e37081a0f3c1fa818916ae2c5c5af8525141d0f3e1c48b3b13250e2609283cf17dd0606210805b00a2015c01b80170036115421d835707ea0fbc19b838906e20e7c1df81810a0217d42d98e370f9a0494529812d14791406210845507ea0fbc00d83bf0672016c02b80370876048c2ca8e370f9a140418986770cf61a6c1d48aa715462bc45504501952604cc523418188420fec0c084cd123d10862a085010842016c0288057006e11542d0843b11421abc036834b11a62c0a357cab106962d5a280c42100ae00dc22a85a10a021abc5ab8b6716d20f1c20088b48d5f016c02b8b188a83108402d845517da2ff43578bfe8a03108402d803708aa1684280806d996a2fb40368cb68a0310843aa818900a2060401b84c9099a10ec18980050cfe19dc36c86830a02232c42884610a821aec4a6838916063754662454188c2108466b8cdb0a823362428c93307ee3e4c42848cb80b62ff2280c43b1a6604b409b8d2b006e0c4c34086070cee185426684c9000a10843aa805b00a2232c35d8acb0a02253655287470a09232e4ab84210eaa016c266894d1195255e26681810fa2016c00d8be9134a2f0a4a6c51913fa17145ee48cb80b6300a210c7550312016c0288057006e11540aa84cd0b4210ec4af88cb08420d344a68b1b1a56349c4ab8525181125364a68525135a27f44a089c911a227342ec89f8939b0fdc1f889e513d203d4367494d998601b45f944218b4225341a383130cfa19ec684869b1cda2b3c09984209197257c02d805100ae00dc22a85a111962ad45548aaf08020f1c1a388b49197257c0c4805b00ae11542d0834d139a2d6c58b84011cda1a643598419119610724e6c34d12be015c01b843b062619ec34d8d951f06255c5b9495f80a2015c01b84550876257c5b68b591566270e1c683471431257e028803708aa10ec4af8b0915f626c61c683471c11257e25c8673099a06043e8805b003611541a6895f17de32ec1c6863b024a04c465389a58b6638dc206811e92bf0d3425c8673006e10ec58d83130cee1a0433d86830c0e1a6c51d8e1b071a337c35d8cce91a704cc1e3840111a51f462bd87d08d77006426484d9099a1f946f586ba92af0d3425c867300b600dc21d83130cee1a0433d86830c0e1a6c73686c112ae34ac5fc8a550d75255e02b8a370d762d82360c34d14761b024a6caaf158e2bf4036c13300d91aee00c84c909b21aec3f285931c6d1abe02d8051006e10ec565834b062619dc34086150c0e1abc5788c008d5f016c0288acb14961d5400f80370032005c26484d9099a14041c08aa50a0a1abc4af4501949a29241c483a30a022e02469cdc7104d22865828cb690a3278c4a6848513c9211e1f18e368fa315dc49947cd946a28bc6938a388eab1d540288019002e115426484d9045a1f343c587fb0fa1210e02b8b428fa3014402b80ba8f9b1f941ab4755800a13642c78579030211342668e37045a1aec6cd826104a611cc39489328d7b098423986588d77006400b839f06620ee469646af8afa164c4f7402980521abc247848d108d1abe421849311411a8e03981ab08e51a4e01d83c7069637122b0c125162a2d0a22cc1f30dcd10be2ae845888571f442ef87cc87c303c4172883687970ec408286a307950b1e13880d90aaa0b1c3aa410981e60422109c9cd0ac226c4469855f13ce037410c855d13e6156c4ff86af1b52194c32b852704261a4c1f888d30aa621444f58575076203cc35d83e1134a10bc1c984010d7a10aa357cb2d0d5e0fdc4f346af90ae26c413885590d9e042431187670bd636a415b82a313fe261c4e1855b0dca1abc4ab84db02ba27ca596c0f111a509060bc82409653380405148f781722b4a47ac0b915d10c8e47b832311e92c9e5df8125165904e609c8125027501d603a80b08e07037c06d870291bf17d446f4b258af606a41354aa58a0a06a42854a878706115427249fb939227ec15489be93272c9c1a78b2893230e0c18c4981886a11cc18480348b1b012c25481e50b1925f64be8980803b08ec00e8a7e931f078c314498b8b6616d42e5845507a2262c53f4629872218a2278c5c507321194278888a865f15f42bd832e824b04940998c1892ff132426c838092fb263c4bf85d112f9263e2ec85d5131d))) (q (ReplayFast.packedGroup 6 0xc0c00f830706de00c411486fd01ca1b5c3a985c10ab60f6c2db8dab0e821d242ca875901ba0b4c2ed8bf117de2eec0ef8405083a1adc25486d08daf08a4397874f0e7a02cc027830906060c1c2d085d50dae1d6416b8c750f52169c2af8bef01ba1d02397c73d0166013c2ef85d90ea61d642e08dab054215942b3872f0e821cdc13c86fc8eab00cc00f85630ea91b0e59b86c28e3703c4367470f8f661de424a87aa8def007c01880e48d872d740f18c5288df0c24182846e8a931bdc3874497982231d21c4c389171d0fce0868c2287973ccc0ac815b0fc509be45b85d51165084e63b82071721057639185df0e1102ce1848305016609bc0ae821309aa133424b83cb07e61254249852790820df43c0449786120c0c019801f060a225444287b306fa1e440c7815b18710fce1378213099a135437980b3061200cc00f83050796125424b85790b1e29e43e5819307e611be27c846e87e70fcc3c44497809e125c2ec848a892f0c24182889f06fa1e62245c309060a1f3441043cb899a013c184830510fa11bc27c888d0bb22072109c26f060a0c24059815d079611bc27c804f13260c1418480b304de057410983cb08de13e4288804f0606127c3de835718de0c0c1828c6d075e1a5c3418dcf089302dc5c843cb92be013a109c15d04de02cc027895f06120c142378309060a0df427c87910f2a17443cc415d84de0c2418283cb08de0df423984f910b6095439485ff02ba1dfc40e849707f620420aec857003e00cc0c8804f060611241098889187205743f94213809e175444683fb092e084a224c7950baa1e621e5c8570aee09bc37980b3060600cc00f87e70796135426686e514f2063c3d6878902b227dc41043cb8166226c41088570fce155413682bb07ee1c6c42e85eb0cae347c08483f110e509be059804f06f20c24181836f060a11241e5851914ce31dc13789e304aa160c23987350a0a20842c785e1113509be181804f0796299c22480b306120c1446585d714f22734245837d0dee09bc40e448b912a123443e43cb81660c24182889106fa11cc12a89e30dee09bc41240b3809e0c0c059852518dd02ce05983cb104911261bc836f1bd2279a216c84313ca228a1e5c0b3009e0f2c2bb88570a72278c21685830f06112424584850bc21e1426d879489171e34245847d87f62112224c47908fe1e321e5c0b304de11ec23c88a284df013c13783ca885b0a144f143cb86060c1c45188cb110a175c26d8a6714d62282137c4b9009e0c0c183857f0bc617644658881115e136c2bc858f1d2238dc117c673152107362bc858f0e6902ce0e6826f0166253c372822e846720a423d881c8167073402784d5016611ec44485df103902ce13781cd016608be4f98160816708cc13780b302f207d426a81cd06060c1411788890fc60aec6528c6107f60d0441e422f84de189c2a48233016605e426a8155039a12e423e842d08921b0c29389f307961f6c136822e846709bc059817902aa0734414881d085a12e431385490abe112436185270fae205411987088797222423e884c816709bc0e281cd0166024c0b0c16118be20f20b0c47d13d102ce13781cd06f20d9c37284e9050a36cc313855f0a92215c0e280810a22007c013836f00620fcc43880b30fc6039c38b80b1079502ce23e87db0e1a077c0408303003e00c418280dd01ce2f2c5f58bed079605841c58eb901662c5a438c83508fa21621f9c09303890f2e181830504e203745f58bed16fe0f2c252426f839a0c0c18289c309aa27bc23f848909162224442883d10ae0fe43f1885904de15541ab83f3010221c44f5871693df1e1423e847b0f020fec3c849c3839a1bcc1818033003e253c0c789c313de1e1423d87910aee215c53c877b02be1dfc4fbc2b7189127be181847f0912221442b87e302b230e24e1c7ab08fe1de20e6c4d108c2270c27189a5099a0c24181801f006214ac0e6845d0ad615a44f784890fde21940ac872301d603745e549ef92e2013a4f5c0dd0795073622984d108c2270c27189a5099a013c184830713d627dc3d48971085612240e6880893d7270c26884e3099a013c27f89710912264a4e1c4cd09a2013c72a89ef08a605fc50789ff08c227cc4e18309060e1ea416a89eb12ad283e181830518d927fe02789f30f7a121c4c9c8b3132622da4e1c9c30f4d27ce181830501260d5a4f7c303060a27bc63649eb890e0d044f58c60920f241c59e49ef838a3954266804f13de0d04049895693df0c0c63747bd909221342e88852885710ac3de497192e21e524f5c8b3057e20a2271c309060600cc00f84e30aba11724f4c47b1091279e182830908de0c0c5478a9508ca146444849e589121e323c1c36706120c0c1838e9d08ba1e0a4f1c37906ce1ca42ff855d09c114e612885390bfd27362c78ab892bf257c44d49c38f66121c3d649a58f661eb424487789327175441449718efe177c3c8495f912a177c4104957902221242ef884c921b175c45788a30bb22092465c8cb1152228c2ef88248baf175c2ed85e3116d234e46985db0bc222ea469c8af0baa22a22ebc8310bae20a2465c8cb105a177441448cb8bc6178445948b59a161072450ce910b1e38da428c38b13a23ab2421c481090a1e423e6c37d0efd1e761a38cb28eab159c0c8470f91021e1424d88848d77) (q (ReplayFast.packedGroup 6 0xb8663d846519190b3e0228d48858f153c13942c18d06375209cc139085a1e22159c2071729099e12b826684e709cc323858081e703cc080882c827304e4216849b112109d61a3858c84df09c42f5421b870e399a10cc2bf056505662ed8158824b04943f0419b808a0c4a0cbc39f13c104062d0810082bf0d14735415d87161ee20acc511142d04e61848305085a11cc44a410987961e143bd815f0ef10406079810907ee20542a983f1103202cc39e84170e7a20541d8801f00620c1438480e701b62fdc1e486a707f618ac408833f0201042608480f310621b6c0ac80f30ec21fe42c5873d0a020a34333870905d2086c08480f31062013c46581390ae105660798828821303cc027810902b21744414415981e620b2084c0f30166013c41685d307ee209440a821907f62074186881081e702cc02780f30b86175413788d307f60fdc10c884d10d20c3444440f381e60424459804f02b2255c0ae849f12e10576459804f12ae0c24182837d090e257a0acc0f3021222cc02788cb117611bc4af848913e625c2084c0f3060a042472a885b04321e5444d84851151042607980b311120fec426830d07ee21a2079c1590212065c05983f701e605741fd82c105e213fc2e7415d81e6013c2f080b302ba11f2079c04f0bc20c2418383051caa157442d821911a621843c6871f11220fc43d4855304ea15cc0cd8875100a03cc10d82e1055220dc32985eb10ae1faa160c853111a0c34436421985820b9a0acc109032e02cc1848305059e0fec16381df05ce253c1fb815910ae0df410c84bd19921f043b288410fb61c342b9819d04da057c07886f8843321643e2876b10fa1f8c38b82e30ae6067410c826d1b5203c467e415982120b3c16381df032e0b9c1fd80b3003e009c182885707ee02540ac8b0110a61e0423786ba82b321643b587170f0a1f8c07881590d9d0b9e72a84e2859f065c02785e106120c1c46987c90ede0fdc1f882e310c221d42ba82cf110239542ae878d0f5209d40cc871f100a086c15483e10cd90b3e02785e101660c3423e42c78212065c0598033003e009c01883fb0e661cfc1608745061a0fdc3a042c189a210ba126c309060a149a0cbc04f0bbe1d3a09cc13909f213fc4af819d085504e60cb804f06120c1423b895f033a066c215897105e21d7a084c109003e00c409c885701c904e609c80d10582013c2ef8309060e09bc1eb83e90f521c8c43c880904ee03cc0818621049a286c3b94139803e00c40734109809e177c2f080b305f20c1409c8109119609bc42182c710ca105c2a9846f149e2fdc528895f067a118c4ab8bfd07de0e2c204887916a2162434642c7809e177c16783e90fde21e439180f3058d0576440830d10c1042609c885707ee02cc18283fb02120cf41a38bf482130b043ed883504da0bdc1f8870d0cae20e468f8108827304e442b804f0bbe0b3c43280db02b90b3e18183070ada0f6a09cc04f02720fdc07641398bbe1fbc06c815c81db1c0c3ee80d90e2102ce027830301661adc07682cf027214e41bc8c7505ce22ec2d38bef07ee1eb2173c0b301da013c1bc85a3085e1adc09c85d505ce1fcc444826d05721c9c06c8d2f0aad168e35b83790a7204e4059804f060620b43eb8c750b4e2fbc06c870886f303b42ad85390d6e02cc1bc836706060dbc2e085b70e921f345ea453982721bda167c2cf01da0fce2ad853903990b3e1678139003e00c407280b3060631d402785a706061f9c5f742cf8d6e04e400f803101ca1c9c3f980d90f7904e642b80ed8166013c076852d119503b635b80ed02722024167803106ee048c1818773021a29640e685670b7104e609c82cf0b460fcc41082210ace07322d1c04f0da2232a09cc0310d6e0ddc07681230166013c18185d7105a140463a85a30b4e04e43b045d790520b3c00281cd0ac6207424a847b09150fce36186f6859f013c2eb82cf0da22092167c04f01da09bc16785d9101a0fcc37b882087e7013c2ec80310d6e0ddc076812306060fcc3618388859f013c13780310d6e0ddc076812301660d9c181801f059e16e4168872f0c7116e618183070ea6159437b83da859f02cc2e040ed8166013c00f80310db6175c167826f0b2a16e470780ed10421eac45142cf809e1b6c2eb86b701660c0c00f80311052209441885d1105a16542dc8e0f0fae03b440a80df0b821c1c16786d7103a1e0c3d14639814e0e2209cc7f9021a0a3433486390271210e1bb8031023d09be13785df0bb222ea1f9c2210ace07341b38303003e029c16883f30eed1b0e059804f06ce0c0c00f85c105a208ec42180a70d8617643d148438442159c0e683670606007c168823b014e1b0c3db4821809e0c0c18385d9104215941ed48218d6e1ef43d687e78d6e0ddc01887cd0db6048a3e6c30318e20c0c0948c128f7b0c0c5ea43f3854e0fca3d6c86d01be1fd22dcc5670b2a0b342dc472f86ce0c0c00f82d10476029c397475390ca007c01887ef01da037c3a947ab90ca02cc2e086b7060600cc00f80310b6e1c1c2b388850fde03b406f8753059e064c3d9878382be2f2a3a9c30306ee00c40918809177604343b9442f86120c0c217472f8d861eca36bc81d061200cc00f830503220df423d88208da302cc29646b78e5e1d3c35b88570e6d1ade397874f0e7a02cc027837906ce) (ReplayFast.packedGroup 6 0x77c5c48abd00d200f47b381b7029632ba211c0b51721104e21d8cfe86c7111c1b1841307160bf4649850d144612a425286990cc2108c648444786c60b7c223838513ae1b9c21d81df1af60b7c1b184471c261a5c30a8c9900d633743828c1c888f0e2c17e8c750a1a1a6425488631aee0ffc4098c12885f052c01e8f67036e362c72e436385be02e4698806b06c630e46208e6d0d2e0f5430a8d6919ba302a1b1c06b102e0e1c02a838b00da0eac72e8ae315de275c257836309a2221a1b1c6970d3618541b186051aba0dc469b881315d604fc56943098466044216fc0b905be0c24574885108271484649430f9df6358a184c2df07160c244e88f2a86130e2c17e8aed0a42143422086990bfa16f418784a90826218a16fc2df00aa02d4698888703be2af475b8b8885bf34c416f806b102e2bbc01f84c918890b7e69882df0a223aac34c85bd19a6214456c42df895e015444381df1a620b7c7558e6d1882052c18442df87161a5c4e8836306e2204c57582df15a510b655e87cf15c510ae7308e6c884307d4713441b8af2031477c86f10f523aa41da8812882f1f3c65e44098c06052c1158f24864b15cc2ba83248807006c6b643f39d9a3bfc13543e180860d1c222833f06250f7e2918ea087af07d44c584e8803f007c21043cb803e25fa07cc01f01f10f2600f87b482ef007c0bb43c5803e16421c0c01f1ac90de600f84f686ef007c1c0416d803e05b201ac01f0069024634b8e308117130c045809086df0d54077421f803e13a42c8821e86cf1e6c7ac433f8d02184c0f18e0486531a142de819a8623078442743099952111c33b848511910c1e2908cee860b190c79d8168860717ec66e42338a420d0411942f988fe373a17bc33b1df90ba61e38049068e36f2173c6f11b1d0a2e1e3841a827b357c7364003871604bc035828b022a04f416f833b080a0bf475584a501ce1a64231862f0cc238fc2568003078a36f216fc13f05bd045630c8114824f167c14e401180220b6a043c03d0d321a5c34d85bd0c0a0c4c188808702ae370a089c12702250b1e01e84c8855b1a5c34d86830c0a1b7473c42a58cee1a0433d86830c0e1a6c360429b828e100c31e86ad07bd0a360db8a7684ff334c3f48d3684f332b4736426f8a363972136c2070e32213a126c5370821092653f81a31c75091e290823387561a642fe878684471e6c34c825e843f063c0c6814f0ada151a02ec01f018a017401a421d843a087c2f441cd934e26cc2ec89b4835b15b414082468347068c3a341ab827e0e6c0968cf6834f026c207875c82b70d1c70e413998e604363e78b9882130a040bf8242820b007c0d381ab0069040600f878b1f121732073c38b01ce1b7a079cddb0e8e24ca076c071035902ce1a087bb1b9d007e00f80b281cf3624194401f803e03ca06ece6d00672bc434b403184fe1b8a016c1a10a11009e06e82c6803f013c08083fb003e00b4152890c803f009c080802d020a007c486804e803f00c400f83f501ce159c1bb803307f60f2c027824d039a27cc076818f04920b3409181090272176439188090f6604344424139901a1cac3db888d021b043406d815b176904160138101003e159c0168033009e0fec4868105079627cc0c741058ace0bdc11940ed8f321e442ec877e804f040401380ed0b2a0fd43a087370e7a1bf42ac813904da09bc06e86571a3e088c040810507de1d0a111c303060a0d5a076c0ed009d05865db8111025e2f6a076c10107ea03b401385950b0e00b41fd81cd0212058441487d70ff21c242a682ad051a192c137416182c21fdc11185d90fea09e439542238fde20242ac84250c960a32084c7730ec217643bb4027800a0404181830506ae00b4173804f121a0934013884306ce007c01880e50212135405382d30be90426018801f02020394049802d05ce013c486824d004e383c07682a505a6195408441cd90da21942ec8814821300cc00f8191039a04245e44027809e00b411182e7121a0934421810106ce007c15280a7004e0bb414d852d14f216d417486f701da28f4510812d14a5009e11182e7004e0dbc058829f053a02ec13280930e6a29e474e856305f10b9e2bb855b0e69073635787f906f21f4a0b0c1390e6e0a9c3e9413985720a8c39c40eb8ce6297a016c5790b1e07340808303003e00c4182835713e60fcc016873505ce05843aa80eb027211bc1528109134a0cfc2968a790172301c1e38b3516210a9626a852c827304044f983f3005a05842a4402d803e00b40138031060a09743798981027109363ac874f0bb21cf20e6c309060e0f220b0c563039904060808305067a0d1c63d4101820221140b0824d10920c24182848106fa2102126c3e102c309340b088490202211402783f310a6176c40841618f02040424d8844820305843c082a51092040442683d7092a20f2152c811020221342bb86f306120c1c2ad85470b2a1ff429684d514f21e9c152811082c3058442483e18dca0936080884c82c306bc126857f020221340b083d78de6158c02781cd10a617644084233905208cc40e849509150f2e1848962879308841d8c5670a8d0de615b879e867f219442e847b10b10c361458c1685f3268438742f786120c0c266845e85e3039c2fa42e98606007c183803101ca0f6a173c56503990b8e62781e11671))))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c67081370222108c5bd430798260be6760811085cf16b421f84be82d703bc1fa85ca81cf3374591400385f2000c023816a800710bc17c8047060e0d045a38b43167a01b418484af008e28a4512806b03720e2c1d58d9301ce1a6410084610b7a30c458984230222000c591881305ce21fa183c1b9008e0c1c5a342f985f210be0238b43008e0bf429084a9033a2d12181c3d51de90be60238b470ce60be41818047167a0cfe036885086070be40238b0b03720e0c22a89d7008e2c4c18481b90b960f4c07783cd070611544eb83f900be011c01d8a2b00da06e402386510c9e11840d7830307920e8c04c84af043e151c0fa840f11bd0be617c833e884708ec6f080e9005e0f0476f8a7e882f1014779429b85d603d425488631aee067414d4309808e0c245a4429385260482184c309016e360419fc04715550c260238c4716150c1e22a82f715550c1600d8e14860712c47714105820a2602152c8c5012623420dcc2a50372011c59942a5854a0d0469b86050d36387402742a58372011c555830906060c1c1a083051cda1a5c30a806b19ba014c1528383097219cc0dc804706aa21ac17b899108960f044888a2b16462c4c45c840f026a04841498110861306e40238b44860f0c1c0dc804716790c1e1a0838b1c0e334a182c04703722d0a181c1b905f3011c05b8b0a85ef0e0c3ad42a5860a06e40238b4684670e2c34c83a8837308cc17b8ac503720a942ce82da833710ec0cd867708c61a0217bc1b904660a9417b8ad900da0d5411980470dbe1a643cd8dc1178e35044d042f7854a06e41198ad904660d5402982f7132235041e08bc71cea310217bc23306820e2c62185211d722ca402082db825a0ab65e3870518150a961198c3e837308cc027852503710a260f1865a84ff0cfc669423383ba1e6c34c806d0dbd06e661c81b9187d081605b8ad883cb148c31441b9867633845e38045071605744288dbd025a2b641e08e81181506766e88ea2812339640484169825a31c20a3c213015902fe05b8ab48093105c5d84047808e02fc0248d31192502fe05f8049051102fe024823318e202e437381df17b602fc5744049817205a4344804902d2011c1198d3118ea2f7c61882a515d901260b4838b033a012408580b5028e108c7688b90828f143434d86050d321484119838b05fa01ac6cf84a50aea06e47688ae314ca00ec05f8085028e072c0e8c0d3002906e62908ac310a22f520cec68902d302e40b4804706820124085823308b202d46988c6717362f7c09a8aed150229f40368147807601ac1a0838b05fa0eac6c980e70c9e2c3c34b869b040a06740dc80fd0c2a181430e80ab0c7a051c4888a4103a6370a0b4c2db008f0d0402340d588021b3471840478172035402380b5157a34dc302869b1cda2e6206ac047016a2e22023c0470a1a1a642fe80d50172079206ac50d04660e2c6b889d1178e30e401d8f9e808f011c0b480590dce077c06a8c4300da397206ac233179e0444035838b05fa074461f8bc7188204d401d8e6d080224447118699055a198406a8e471b250746035838b085d05a6040823304fe00ec1c5816918722f8c62041698992397463982ad1cd9011e0e880b915da1b9c0ef80b900b208cc5e78ac315b204445758047029608ac73686990d2e18fc34182f702d1074605c8ae303a22b6217bc2f902c5079656c84a903ca0c1a13fcbd504fe2b0a0f0cae1173502fe01d8c4c8093012417b81e108ca02fc6098c1d05b70e2c22c8308817f11dc22c8111017202fc1c582fd06060b6c5764477880a11da232cd3103c10c0e01d84651c7d07861818c0b03c23074182c5210a1a110c34c85fd09810786024830318260bdc605805911ee052c023838b00d206dc69b864f1b1607845e7811086070bdc1c582fd080a0c0c1828e6f18850c1605c830488ef0e2c17e8e6f18e90c1602380bf080a0c12237c5211e010c161c582fd1d0a39bc576430385ee0c0c05c8059017e0c1456c803b08ca2f3c71f811088cb01a41c586310c661814343869d17cd117e24283aa860b016405f838b179e044418283ab1c161a62182c059179e04441158047017e052c71f81e1060a18d2181c2f7017e012461c8047017230e47428ae285ef08cc5db840505ee0e2c17e8d311cde2f7a17bc2f7046602d45bd42f7817208cc1c58bc7176e2b0c01e81b712e604fc5ee428987163b4417b404980920e2c768804907163ba411980b915850126024828905ee02d460c8b9706063242223cd8119290bde1198bda851323d4024c2f704660124698844717bd03866c08be080930bdc6988c1d080a117c0248c31078e02fc09485410cee19f4633862d0c3e34240f9876901c20a2420f445f846602e456842f785ee117c05a8b9688bf074461f4303817e00fc1818b4b027e38b406d8882888f0a9461842f785ee111c01f838b08be30c41e386770d0236f4231c6830c0e28ea22fc233176d111e1c582fd088e30c41e380bf10f619dc466862d1125111e119827f84fe2f1a211c23316f50c0e035830285ef02e41198ad315d20bdc56143639ba639b216fc4a90cf108ce1a080b504660d8c5cb423386c60b7c22384231ee202d41c28e4d02220e2c1198b9a888f0b7c1b184470846340c05a8b89157a35c45cd444786c60b7c1c3842310d601541c580b5110e) (q (ReplayFast.packedGroup 6 0x10f430a8683064e03d47408c1719ba33ec5a74215867a000c10a827f18790856022800303ea1e947608681182e184c6dd415f853602e4060404980060854630815f00920b045ec83091e862b9c61e81ed0f850c266a1815e8583057c1c18003172a0f241ff8049042a318409b8dc10c1a183c3028d0905822b9c69b8c3d0b960f0420f85ab009d08560af8005070601240018a7506122f6410a8c3d03c61f0c4358ae68613000c5ca8a7502be00140248dc10c1a18141608ae71a6e30f40fa809e8583000c05b8b94843f014c6eb83c1043d057e02480030582318409b8c6f172a0cf46dc8d33016e2b9c0af8c8885830b041848048849310d41244309800631bc5ca833d061230f466986810c0e34dc05b8ae68613011400181f5016e2b9c0cac1950c0e1a043d242c180920a6e0018bd918de09ee19e8ce0849b01645e7421f86aa264204fc3830746026422a84af09d20f142e583cd00be22e404f821e84673a5c11941538822054c1de803481c3038444e85ca846710dc208853708b907c606380c5082107465028508839f02143c541cb878a09342dd41b9813635541bb419b832210d4305410f821e2b9a0b4c153006a05261de80ce821f06dc61e40c180062d0204fc2670c92053c21c846b1336064a024c00300922e52042c2610e8e1962024c003008f02d45a040038006011c73180490182324a024c09f009203042238046809303040238049000606e40428511192603845ed811102622b12042c0c10006011c01c8069068606e4024838b06ba1b841d58eb9035e1a6434d81df0c0a021464982fd151a2f6c0a481d081c312bc0fa8a8681830e2c0018047068600e41ec819b000605a409980c101c2011a060c38b0006011c1a1803907b20302069c3030221030602383430716043c06980c10751043e087819b800601240dc8f4302d204dc1818c6682d30c24023410f82d214440874169808e000c2ce81b9000601240238bdf095e118c543410f8ce6000c0238039068606e4024805f07160d743708eb9035e04cc09681df148a2edc5ef8b7b013611542e58383095e0f241d1840d043d011e1a08046813f01247a181b8808f011c3cd8232808f011c0b48ae9095210ac575404782d22bb404f804902d206e4023810f01a2308204fc04902d2000c0dc809f00822bb4087c4550706275c56140d3800601a41a1838b03350306001872d101e00e4034834307160bf434c86970d361854341821d0c0a202c6ae83251b7e1c84042819901e20bac13d81cf039619842f483b3021e034c060419b8c1218343cd86830c0a1a646ea845f0e4102ce1d18a0107910126024819b03e231c41a18003071621444e880b31e12217c3008479058102ce00180b309220ca20f8c19b06120cfc00181b9003a066c184833f087d066e14d804902d22b8c001833b0aa204dc6708169158610bc0884049809231c400181f1060e000c56283670093000c2118e2b084610540f880030336012409b8c668337000c21688510a22066c088813102562f6c60c88131b06118e0ef8d1c885b0c1c0014423882a07c40018169060e2ba220ac0031b721e6c34c8f2a853705a457441f1800606e40f88c71053604cc00e8bd48537000c20a81f183e212e40b4800306761f3c2168b9719c20a6c2178b7a83e307c4211843f18e205a400181b9008e0e2c0968463068600e423284970cb511961a1800303720e2c0fa8d190329118e7608ad4887f31c4001813317a9108e0f88169000606e419d8045084610bc02481f50f4a1a04303819515d110be0018045067605a40dc838b025a19940ef87a50d02181c0ca8ec115a5108e0f8833f0845066e19d819b0005108e0b48047184107c60f88003082b2b141b3c16915c507c600181b9067616141e08ef502d207c45748309958a000a14dc33b000636e4304860d0c0a289c69941f180060cec6708db90c1218343028d3302d2289c561416983720a6c0f8838b000600540b48111026e0c247818c7083e3000c00a8169022207c41b34169853600540dc8003071610541818ec11e0605a46094415853606e4181841486cf0d9c0514415802a0e2c0018f030a420d040238c1116510c261aa83d50e160c24354817f08050a6e00a800305360104001838b06820f662908e648537005428686970c2a1a64290838b05fa2f6c05b8b7b1016357414d84a487af005400183d717aa0104001804707160d042908c111d710f5e00a8ed900050f461e68318860f04dc08842f998e200760968137060d005600a82f90372000c1e88c93026604b400e43d187a2005417c834100060f5c5ef83d90a96000c051879b0d32384a1ecc30303710f5e001838b0c750f4600a82f9016e2e6a184c3d501d10be61b781b8842b172c1ec83d109660e0c22a83d682bb29fc11d86aa81af33845bd4015802a0574638806d03720d0406b8bd50152000c1c58def0d2e18546ae8215022204dc0f38b28842b3b0476d40d780060e2c683401582ba00540018551067606e4649821519c2007609b8c1d05f22f7a00ac30900da000c2a88045067601ac0dc838b05fa37bc6c98f791d1e36f434c81cb03ce10ec1e080150222007406b8bda8613013c29280030aa20cec022838b05fa37bc6c98f791b7a1a5c20a81cf0cb905760f08449068201b405b8003037237bc0ae86990b7a) (ReplayFast.packedGroup 6 0x72c11989ec814b0e7c0524089811200c406f81b98dce134444b40df811214440ab80df02a339745c840df869200f47bb4089806212e43398017095e0e1c026808902a206e42b1856b0ad2139c3be81df01bd06e60188097070e34b41cf84af1bd212e4339815119ca10c432c81010a090596473811082a300c425c8673002e02241cf84af1bd2025c1c38d2d009a27b46c181df02ae054467285650ace3dfc06fc1c5111e06dc0368959128e037c5ea4157816a00c2044c4af0062025c1c38d2d081e02242728ab91d7d05461cf8469087205440e840898062025c1c38d2d009a022426d81570ace07140368f3482af103c2dd40898062077c25789ed069a10ec146803d18e639b434c863f036e059410f4067869e38a2018c031187a00c4024806718f501de6728d2c80cf019c0188b4080cf013405d804d0062078c5738031190e01dc033804d0062043c02180a10c1a1814308864307060f241ff8c17025a092c1e083830296359c0b1843b13ea0c5c5ec8339011101de0338f65002e01e41cf80b109f61a2a033c03100ce31ba00bc34f07060e7c2578de9013606e468884e106360c5c00b8565066611a4672406780622d04018804d15ea2b9a018c04d00622b640188c3f00622ccc0338031069a31041c68e6d1a0e1a643cd896b055a30e2033c031069200e46208e6d0d3216f4189843b1c5a0f043cd880f026e25ac1c6865b19c2077c032cbc71816044443f8813068203a2018c04d02ae2ba413c834d036e08dc276804904f20a2c01881b7069a055c118804d172e07141608c70806306dc1a6838d008622c42228ce70cfe1a045388d331d0e002c03280670c8617c430381ed0a4a059c03b827101b200c408184a10c42188c362876708ce14bc212428b9922055e02680bb04f20134167828b071a010c09f815706722b8c6a08ac300da38d21a0c2cd1d490b3e0268aeb051709e4145823083b3010c0ec428b869a010c3a6820103b3052c0f1872d0cb607643084279851609e4118804d069a06dc0e282c1059d0ca61ee842685830d3c03682c0859f0a2c5a2803d027e2cf2160c079073e28b44a984fb016107661ad81d8851701345554279809a02ea118c231009231fa118c2c1009a09e4118428982662f5a13cc38d00860d34144423780c61e82118c04915c906d65c981b180c6087a0abc0430511021e1a482fb007a018c7368d750d321a6c0438141028616f43028e2d062637941e181b50362055c2f6421f9ece0d3413c404d816e01320eec3531c89054e0f18b3e809b02e402640a582a610441dc8950809b0ca403983530f5e0e7c1978197014a012410f8231009a07745a0823718ae31647c58bcc846f321c6448bd9088a100409988270d6a0a2a118c0a5059e31ba10fc0a5059e31846378b41187a07b4075c04f190e3c8c644404d8972094454f804d01d63d8c0e184451cfe08c210acb57196a32e41ae8bec83ab012c09fc4451361035e0228391068e01b41b38d3b1d0d029625c867306520e7c03982cf0682029409f83530f5e065c1978b9103ba2e5c1a380d6827f02941a0832900e607541a987af032e0f7410a821f008a0e441a3806d1d0e37dc2228697181e316c347813f0851087e0228391068e01b46708dbd1d0e37dc1e084450d321e6c6dd8bb51cfe03a411b81c2842b067c10a8c0706cd08560228391068e01b46708e87088a2f1a0eac341014a12e43398329073e01cc16783530f5e065c19781d503bb39fc0e1825307d20fca0eacc7100da0e440ea8e35179507560ee879b1d4631ca052c34106520b3c10f834307b22e5c20a8215008a02943cd8699068e07540ad8b8c87b30b3c1948341043e2e441a1c34306a6065c1f083d91cfe070c140804507220d1c0368ea71b790d0e4838c7100da18a40218c49181a314409b833a843f0d0419483430812067c5cb8415068e087a20ac1e31711087e7398b79043e2df2204c19f07b20f865e9836687b30e44022834700da0d9c67081e317920ece09b8ea087530d1c3324367808a0d1c0368f0e86870d0419482cf033e0d0c5d28b8b17422e9c5bf8ba903da10041aec5ab1a190d0e798890700da18a21a0c2cf167a2ccc58583470722381c654433f83c630ea19dc3910dde380a194c04918f601241678b3f18da0f8461d41fb83f60daa167c2cf0706397c1a8832780e60c961f487ae861310043b68e30859f012463e804900a60e0c160835510d626441e08c7f1cea2f5a160c049167d0a6e0298355079a264213fc6990d663c52007cc6f1682003c60b421f826e0752007c045001d085609b812d1709032e03780cb0069075622282ce832b07d474d415f89be0f143e541158bb224ea060ccd717fa044c617406b825e2caa024c003190e030403581151e860e0c4eb800500920e5c0018a7515ce043c61e803d068a25cc644813f182e355440941158182350c03540c181820124035809d0152000c5ec80bb1912100410f40c180d6000c5ec80c100b22f3c63080b900062b9c01d8d310dce30f408781df081234da07ac13f022901ae024800318de0cf40358ae7007e132461e80f51a6203040ea813718c207d40ca40f5800631bc0358ae7007e01242648c3d053634c4060406b800631bc19e8a6f14e60124035839702be02e40608045042a318409b8cf71b72161469986090782))) (q (ReplayFast.packedGroup 6 0x1440f6801f002e0dac0288073095e138437d836906da003c052820304e7005c00f823f80a2369a052c39f00e608642578e3d023e0c1476580a50241080e0b6809301ee1eba0ebc6f103ae0a5a0f6c17909d5007e05d80cd003d05260a483c8832323cc47488f1040623aa066c079073e02c427d80de803f005c05d80790132003c25784e106d60da406686bf003e05e403c839f0162064406086f10a06048407b8336832331ac0b481d281f7056c5838cb8819b12bc270838306d20dac00b80bb00f20264007839f097202c43fd80fb02da1a54066829701ee07b419b85030181033625784e107060da400b8155024203343788151018214cc63583db02d2009e0138191047e155445e82731229009e482892b127a009c461423f857606464808e9311fd03ee182811f010201e407580fb164a0a1c1fd89d282cf249448482af11f90206339822f143a296c5258c6102ce2a7a02dc3cf11f2241415488fa801f003c02d808109a60e7c3e583c50042013a075c33707de0cca040c017001e1bcc040839f00e6086405b8ccb00b6215c11f8d8701d606441cf851106a6391427c8111051a013c4be82ab05920af44ea849313b90aae15581e716810aae1a38b9118e60cec609428d82ae0a344be82c9057a272a0c8c01702f239fa040c0bb002e003c75e8079073e02c476284fb04120204187405b802e016c1558f1f095e1c040078de1005e064c26b87e5024e0ab40c8839f0126391427d84f905e50ab673f82aa8323005c15584af032e0642155c00f01760e7c03c874d09f63c2c19b423380b6026c062883f0a2908662be8eb4832f0e7c75e826881d7031411940c781d631ba052c29502a101ee03d80fa810301e40528a2c8047267c4db82a31389003e1cf84af1bd2005c6c38023044208fc0cb865908c209e466582ab018a031c07185470b8e142c10082ed10ae39fc0d781790126003c035878f071a01b41d6869f0be202041a38b3d022204ac09b8c2a810302044c189c9137e25044fe82a509460ac42ec8712801f034410c82ad001e3182156c06d126e124c497421991ae22fc491891b0432368a155c017004612bc13c807300b639fc0b78179006a0db42724279832e08e676280ba832f005c011839f095e37a40cb82391cfd01ae0358c60847308e41108d3904f23b2a0cbc017004608e411080bb01870e7c2578de9002e065c061826b1a8e11b428441978132065a016c267005a071a0c8c05b032206f40df82ab143e09aa155c07304f1064602d819084ff03040f6cc6b03da09fa0c8c6ed0321008e00b8de101d2008c1fa8324851b07b4635428b87ea0cc2016cceb005907b614581ed16e10a2e09b812b186509fe1e7890311f6241410188f884f3030c07d424b96d6336c6018d2b197108de11b8b67026a2c6211bc13702622ff2035cf1900d62d9a119cce5023d08c61a6834715e50866490890f0bc6248a0f6c12f1661074e4f888dd09363baa0d8c05b1dba37820cbc05b107e09ac69c80fa82d31fb4590813516e100c60188977043226ac15589bc82b305646998cc3197e2fcc1c68d0682b70d341a38afe82b32dd45af8ab7007e3a320abc92511da0afc48740c1942a257436481590bba277a026c8fd058a2492018c98d12ed005e00b804918f6005c0268ae7002e30f401880c1002e055c5e7805902b5030600b80c11879059e1a58540818300c404b83871a5a06c4093804d03a6055c1188017021e0e7c44b843b02ce0ce40cb8e29076a10442cc86e708a2005c630804d021e071425781ed09a203040b4850b093225d410688e50457094c2ff4167807a31845ca8de50c0618fc0a5816704562f62118cd3f03a507b65d784bb170d06c60ab81d3000a12bc1cf803104d2025c1c381b11a59074e00b815702b731bc1638b94814b0fac19b40178062029472d8017009a055c0ad8add15762b0456f83910a4a2f3c02c82e915b5056e0ab80170062029472d8bcf00b230fc036834d03a630e433d869b02b60eac1c88b8c83a730e41a68c31178d06d62da84e8814b012400b80a5187502f62cf8298814b0134052801715b1029600b8c3f0062029400b834d1a7e02f20d8cd55112d02f60888c41178e019e09a89110782019a052c017187e00c400b8097070e34b41ff80bd187204440528bc6817b055c0188017012e0e1c696805500da0d341ff83af036202f45c48c39069a0ebc34b861500c632c41c886a105f600fc5a881d30be506c61a686990b7a356461c40a5826a1a4a00bc04d0062005c0d8824d014906c60188017049a00c405a81b518e606c45c841b5869200f402785251eed005e00b81b50092013457241b582ae005c02481b4837309fc73641b5836a31fa043cf8d010d05a64a488e3054e252a03ecae9022204d4561401782ae01f4026801702d234fc574811115862b4c55e8aeb00da04d419d4017897219cc01881690372005a0b4c04d00fa02920a8c6f103ae0a6206fc079145a0fbc19b40a595c60754575407d8062037c0dc807c811304441158b7a80fb013401883870112055c06f80591a7e12bc04b8d2d073e0714052807d03a20cb40db834d00da254a052c39f014a16641a78505154a1ebc6a780f902d1037e0ab80890062025c1c38d2d073e037c28881cb04663a940ef888f02a1037e0448031012e0e1c696839f095e) (q (ReplayFast.packedGroup 6 0x33940648127005a007a059c017095e02cc1c381f709cd02ce007885b095e03e426e80b3017503e600b8857001e115457b843b009212bc745894d0db600b407c40fb98c22d346328ca5008a3dec74640f985aa007a075c0f907cd00b642b8030803f31845a68c65194a00660228e8c801f006400b80fb037e014400781f5005a33b4506839f00e608646c3814901d60d4c03b87af07d20f8c00f84fb09f20bcc1488547047a16d42b741498032005c07d81bf001e07d442b872905b903ee00b823f003101de039821906a601da016c017001e07d41cf801900e6086402883530f5e02541f283e31e2605fc76586171c6d00a60df8235050d007e2578de906d616d43b14019802e003c0fa801f095e34c400c802d09c9006600b800f03ea007c0b58d3101f610ec00c814900523cbc73e859f03e1006600b8453001e07d400f8d31003203ec6c3839f095e05642d984cd004237a46968547077a02ec03c8ec502ee3a520acc017001e07d400f8d31005a36720a4c01f095e1f941e48d2881f7005c00781f51b0e12bc04d8e4d1a5a065c206840f0032339471b81b4803307d4112825104ba00640e38e3a8193215c2ff82d504a6167c14f40c39a6202ea014c0fb0191007e0618387003e08e46cd401f873e12bc06184d31bd2003c26c85b30b6a00a41c38369002e07d46c38aa50032151c1f1814904ce19244cd8daf06620fd400f83be82930da43c9877505160efa098c8570c4e0632061c0c3070e00b208dc64904ce071c67581a10a1d030e257800f002e07d41b48387070600a41b5843b023608d440d839f1bd22a94285822110ae03040618a0b05b2092c176826b1c7a0e2456b818918690326064838914162c9c5988d2b1789046e00780cd802e07d416e40c38182030a03bcd391ab609aa014c017001e08ec0fa82dd001e005c11d81f509b206c2007c00f1a62005a007c02900e6005c028800f00ee05fc2754077819a00a400b800f02360e7c02881311b0e114c2678077099a01cc1a98e450f5e025427c80f702e200d410b804e826339546d3411b873e00a40398219002e014400784af06a61ebc04a83e507c605f40028ecb1c6e39542e3850b05da239c63580c109b200841e240cd819a00a400b800f02fe39fa066c02901d20fd41934077873e01cc10c809b10ce01da014c02d005103260ac824a8187092c0ad8158810300c4088401b80363b1a014c081002e003c229839f0176026403c8ec504f2006401480c30d7e09140bb8257019e14fc1de83cb009e173406040c384f2005c00780810176006401484af073e075c0b2402981320e7c2578de908a6361c6728121079638f408f86f10052006c01780c30d7e0292061c18b050a0296060804e810312bc1cf80171b0e003c2298de909ba12e421d845503be020403b81d709b6061c0c281750176026403c83c9006a0ef42088599014a033c12b85ff04fd029605d84af073e003c26e83c9002e05d404c818700f200d41de8d8708a637a425c843b08aa077c0408077082216645528ec5030a05f4061830f07da0a1a03bc09b00ed0206339822f146628741a58b9e80fb05a4635402982a2166c14a8aa50a75007e00d8edc803312e47a68673045e28cc50e8a4b1f0e2a7a007c029003e134c1cf84d5002e00640168051001e06fc5368193005612bc3f283ff0126391427c8ccb0dca14442d0807d022205a411b808105860af40e689a3092626a2040c04d12de0ae44bc407d822201f404080a5190e31bc5a088db17b102961a38c7301aa31c2040c8fd056e243a03ec8ef11e2124c476402d819a02ea014c019003e00b40498017001e06fc5368ccb0052044411b81d3009b0d1c6388137167900a600b8051001e06fc53680730052360c67680a514220592014c0170f5e1b94007804d01ee00a40b6404d8dca032400b84df095e026c0b687e5023604440a48499091e24c2016c01f0032003c1cf8017095e12e405d864904ce01e433a807d009a2a1c040802d0502059203ec0170c9219d413386e5073e12bc6f4800f0e76048410483ff1b06164c4cd81df01c204c419c8111039608dc03683af0d321e6c03e872d162604d45a141cb829201b4063c0c716810526489890b05462402098c1cb03da052411b8347069a2abc0988ac683db044411b81d380da26b415c89c8839703240a481cb0c8a08520e5c347069a2b8a0a4c23118c10326490891d091a248a026c09909be05240b64019803e0e7c00b804d09aa134c0c687cb078a0064015818e809b005c11f839f095e37a400f800f002e361c05d8ec50cea01342fa80c909be063435f81d2819302ec00f8099073e12bc3f280171b0e37a4762867503960136090811d081a164c11383b10609007e007804d0d7e07b41cf801f04e609040498e4509f2013c4be80c902220b2415e89d513ba124c4e540c98192044415f893d0bb224fa064c919122e174448a404d8192007c05b801703da1bcc288839f00e608646658203012639143d784fb09f20f9476582f3053a14cc313800f0f5e03dc2fa8017009e085c0b6897d02220aac02640c9803e005c0f6839f0406024c72284fb09f203220b3c1671382267415a89ae819301440648ea51e52064a064c09b0de60e7c039821909ae05b4696811b01920bcc765420380e6005c02884ea83db005c1b5801f00e6) (ReplayFast.packedGroup 6 0x30c04c83a3078a0382061c03700eb0bdc05d4037870e3aca01ac019001e00d401b80b706ae376a01bc019001e005c02480bb01c601442578ac909ca1e4c3ba836d141a04140e84035803212e4024800f02a2007c00b88570e52156c0c683051c320954129819509be366c0278021006a0e8c1e285ba806b003c00b820d0a0e37e40824019801e005c02480c3017203cc25c8049001e054400f84cd002e030c01a85b30876115405c8019006e068c0bf84db00ea1b6c169408198f601b4040407582fe141c17682d2806f13342578d9b006e0dd44a64019951e3b0c00c403780ea38da01ac4af002e003c25c804902a2007c2668165018600dc19c8035017203ce22a80cb8192033a01ac4db08a61154226843b097205442d980b900520cac00c803519ca060471e8e77024609ac1668e38806b021401a4037895e003c25c804902a2007c266816501e612bc00b800f097201240a8801f006e13340b280c30fa2032a061c017001e12e40248151003e133426c80c3095e0e8c1e481cf129903ce13080f282cb1ca442d825504a6366c0b2415b9242243c2ed892682a319cc54b412b969a30940968caa80df06fc037838081f3215c69e405b8bea016a065c0f304aa377203ac051037e05c40658eca806b2cfc6998c6c803f01d405c8035003e01d417b80f882032cfc1838c7c81f3012400780e383be033a06bc9d912260ad44dd40cf98f62cfc6368ed3075100d603a80b7006901c60428080806b007c25784e907060dac00b8075001e012403886db09f23b8c01a40858ac22f5a01acea51412014425c808501260234047885702de00d409582d901920ff4090819101c617d2047c0311eba32946308b4d174603241b34085941a3a9402884b9031a1e4c42b82d901921a941fa812305e20642040cc7b167e31b476980451d4101c60278075002e014400f8a0d01023a640078049095e0214047853508e6143c06782ed00e1033e506820c811f25f400b84af09d2003c024808f01930544088408f811a024c1c18a0900a20574047816f016700d4095892d07f9023e392836a810b012400784af09d20e0c74c801710ae04c40c9855f086a3884287820d05da00c47ae8ca5169a32ac6328f8b17c902062578e991412003c00b8049031a1e4c3ba8857020a143c10682ed009e01c64be815105b2044200fc01708aa11340078049095e020400f84dd09a2056c04c83a30d7a040200fc075016e012400b800f0876115422980810db602cc2bc844d00ea12bc04280c902fe01c4047801f1b3a035c27e81bb02020de40bb82630b8e33941de81f1019d007e00b8049001e115421d86db08a602cc25c8369099e0b64090801f02a2064407c893482a3079c59f4071802e012400784550876020436d807508a602cc04280c902fe12bc0ad8017089a014404a80710d46059a042c01708a611542268051001e012419c808502e6060c0bf8f5d006205420c1c095037601c4351816706f236720b9c5790b3205260a4854682cf12bc1b284cf03a102ce42b85ff005a02cc0a880c881af33345b28cb301ae2eb20b2c94d0a0e0e8c10640818092003c00b845500ea020425780b702b731ec59f8c6d01ae2e4a0abccd116ca32cc6958bfa82a33dec652412b877603aa066c8cf00d60d1c5aa8c2902563292042c79d199902062578365099e253203ac00f00ea005c0b5835680eb005c0ab8085019a01d4040817912b613e46ed4081802e07d436d816480eb033436d8579002e12bc042821b01760e8c0ab836b09f213fc16c808112b619241408074819b005c2578085043602ec1d1809901de055c0078127009203340ad816d02a2077c0c1817302ce3d5c26b83c9030a0f041fe83b901d5061663685f7167d05b6140811a82a30dac00b83a3001e05420adc0cd002e12bc042821b01760e8c0ab800f03ea08d41b5811b02a31dd4058880312b5033600b84af010a086c05d800f024e03340b6815102b5059e6668cd116ca3354635806d02cd05b60668017010a03bc0ab800f1d4a0634324826701020a5c14c88130a7e14cc0b4c3e71e09055e007801702ae0d5c0acc3f90b95055e00b84af010a086c05d885702ae05a40ac878a82d3005c0b484af043602ec1d1800f0792135c0b685330a6a1af42e6416d802e05a4257821b01760f2426b88570db63d7400781270c4e17fc12a82530b9a14f42398111093a27ea0b4c8570262063429986490b99059e09b838d1651055e00b84af010a086c05d83a302ae215c0fa800f02a2005c0b2c00f024e056e0b3811082a307d40a884d70792167c14c81598c9238643fd415790ae04c40c68583023505461d184af06d6141455281f508e614f40a84127867203bc57b4085802e34c404240b3846a0b52042c00f002e113405d8085099e0f2422980490876115457b801919ca13440598357024e007c14685991c6e05261dc83b507f9049e257800f002e113405d8085099e0f2422980490876115457b801919ca049c26882d8824f0e8c36d859f053e09841058f5a803328c45478a9900322a6a042c00f095e02ec04c83a3010a253408084dd001e12bc745894d0db63afc024801708aa0d5c57b843b05b2007c4fd812102ae03e6036806a81930b54018801e8167005c69880b309a2133c00b84530aee003c22a8af7089a10ec02480bb0792)))) (q (q (ReplayFast.packedGroup 6 0x6400a8029004b003c060827d0176173c2cb85c900a6098412985990386009468840298176014c1fb83fb1321006600a8019001e03042e785c904c2094c29e8e9708e2070c3054019801e008400b821103be215c07080bb07ee0fec1f889cf01d20b5c014821300320acc66c83c71801006642b80e9002a003c0018019012a395404683ad0186032434c8b3f0f363cc40504029932e26642ea89948033100c42b80e90aee005400780030032047c1b8836906f61034270855d006a19ac59f83ad1e6235f200cc85701d200a40618019010a01cc06440199e6a0062014ce970aba08ac14f402190ae0b7200acd31002a013a00cc8c111b224a438d8900802f01b400c4015802e02ec00a80290042003c7a18015017601440178111009a084411680cb1b4e0d4c0cf81bf037a2844179807700ea120c564857b00dd01d626d817f11cd013617e800318de321c5a08c89191a011457c402f83ea16cc059815c80531b941958028804b369c1d2401781760054012800f045a00a41b780210222014403a8017037e024c536802f03be031c036807d009a02f2017cd830326239c017811f1421005e028800f1b4e0e9400b407586de044402884db1572035c2ca808111ce05fc6d340298ab616ec2c98051001e1b9406f8da700420e9403a83cb03be04c2012c015004a008405d8029002a16cc2da81f500a2003c0718a0d1b062b240758093011a023c23a8482811f027c047833101ee3c1a075c1f5159201446d3801681c70dbc028800f089a035c0408da706a605ec19a857d108d020663e808105122cfa06bc00318de2f64643827b1681009600a81f50176014439486e5004a394a067cb0118dd03362ca82cd0b7502f64e489f90bb227f2059c23b1e5e37840748f1f053e0edc1328e36814b047c09082cd0035027e71e809f059a048204fcdaf05a60864147409586b23abc66f88db1be1023e23882191d3e0cda03ec937022a244a03ac111018e000c63e8c6d167e3c8c63f405b8046035a013c3571265005669880148033146464640158032009c00780150b9e165c2e4826104a614cc2cc84750bfe02ec00783a5009e09f41bb84dd0c16024c2414015814a006405d800f0422077c01383a500ea12e442b80df009e016c03e81c90c4e024c2af8111019e00541f880e9046e056c19e8213064501f606f8857017603e41fc8e170222033c1eb80c680b7037c42b8577001e12e421d817509ba132c226845302fa390c05980ed0bfe06ec1298377017a33941fb830f00b500660138075017601f41b584550876003c25c80b30032042404f80308033009c03a80bb00fa003c1b58e4308a6113422a84b9012a173c1778253011e091420d8019002a01ac48f401980320ce406640b3816603ea047c4b90062023c059c01518c10256052807d86d6395442b80bb00a2062c012c02507f60252013cd3100ea003c05982110176038c11f81bd037e05e4061800f01d6332c0aa80931c8a05ec2a185350a7a17240608c6b00ee03cc074807d004d03ce1ed819f053a0bca071c0b301c602ea075c0e3018608fc31383530a6a05ec72240e380a205f46d340e18b9e172412985330bfd037e0ac80ee81930fc41fd833081870d941b940b3801e3a2c1b5844d017608fc0bd81dc80eb07d41b58453001e01d4313817f05aa027e17780a480eb07d4007836b08a601d412985ff009e37cc060407583ea34c403a80bb06d6115421d800f0972173c04f80c10656055c00a824a813f07d41b584530bfe0a0c16e40759a6207d41b58d1b047e02ea038c3711401017615082e280930e8406f40378136017201ac09b096d00ae17d887a803f09c422d4019803e0064636401f9bda331c1cd8baa8033032459f8e050cca18246638bab185a01ac37740178c16066c21a818f03ea057a007c0171a62005c01580ef0b960e0c25c8049001e054400f8035003207d444e85930792051200cc017005600d400c807506de0e8c00b84b90092003c0a8801f095e192404f8d9b04b2046a015c049001e038c25c8049001e054400f8035002e00ac0278037019202dc372812706ae19244c289791b3617644c34037805602dc25c8049001e054400f85b30b6a005c01583a3006a1b9400c84af06ae099c3248d9b023605b412c8daf006e134c1e480b110063b8c0a44037801e0d5c00b84b90092054400f85b50dca12bc282837d0492150c0b4402b8092003c06584b90092003c0a8801f0056005c01a816f047616d405d80510dca013c010808d012602ca015c049001e005c01b80bb00a2144400c8193005e05740158371023e01c2015c4af0092005c00784b902a2007c01a803709a602ec00c80510326053c01585b30b6a1b9413483770a8e0ed41dc80c2806f00d400c84b90092003c0a8801f002e12bc56484e506da02ec02881bd006e03842b385bb0a7a163c239850481c3005c01a816f0092003c25c8151003e02ec0de80510dca12bc2da823b03a20df42a180eb07b6030e04983fc806f2b242578193086a074201ac01702d6012400b800f0972054400f8019006a13540c68857006e015c0a687930eea025c78380b906ae1a9201bc049001e032c00b800f097201240a8801f006a135400c818d0f26144421082cd023a01c201ac019002e12bc01b8035003212e4024800f02a2007c00b84af0706) (q (ReplayFast.packedGroup 6 0xe0c017805306aa0c641fb80c0805f07140878968803f003c6468015803e009c00a802f09b61b9a017c059063e0fd43f84015801e007c1168061004e00542e2816b0041005625c8673008e02dc00a80490006003c00f822d0b4201840138383006200cc017886b00fa04942c985950241011e01380030706003c0234049801e007c1168061004e16cc0b580490b8a0082024c003097219cc1c1800f008e00be01783550afa15ec19a8a9c808f02ec641804900f20e841a7873b066220041f483168063014c00185a1071a1b940198da7067e011a017c29b1aa60bda00fc061005e171400180310096007a012c94b12ca177c4b3401f804e0e0c007816b03f6007c06085cf05de17240ed826104a600942cc80b70e9a07045dc805d0242016c095891e8063009c1268003001e018401785c5071a12e43398027070605ac00c801f0182173c177859703b60dfc12984e103be1d3416b8d211a820ce40018b3f1e6e30ea017c061005e00c4025c0270706003c02580c10b9e0bbc2cb825309c2017402d811080970fdc1fd8e288063003c0138061005e00c40ef816b009500c61c1837f006100be00184b90ce6009c1c1800f00320264641834f1c3e0e841f8802f01810186007801680bb1154121402193b624ec01082b9054e26e44e385670199007e070885707ee0fec02e83f11372235450189fd1caa281c4b48083003d01761fb83fb062d012e1c6800f008e2dbc5a985ab0065011e00183ad0d321e6c0508d7300862f4469f8c548067000c5b78b5316c6035409a8d3f163d00c61b5845512f601746278b528043276c49d88d5128609dc17280f105ea19c437f81070206034406c80db1372280c2a283f5035a02f40418020805f165c2e4859906ed00a601482010e99009e0138c89005e011c0138c73006202d40078b730a3a2db46f8804b07fe204c58e8d85069202fa018c02718e600cc6328031192101361ac86b880630114018851d071e0eca019c027192200cc1c7802f004e011c2928c73009a31040f188e1016e2baa026c0271c6a3b045ee4047804e3224013802f001e02d40238b6d165e37c45ad8b73080a1474025c2fb09560d1c5a84047806612ac019838f004e32446398b4f183500ce0138031801e326a013c027005e011c0138c6f05f6321c025804500622be46304031804e00cc643804b005e10046378af10c1219dc0184033804e013464380330096171401784ab08020bec1d083990cc21b5427982010e7501360138c6e806714640254031808a02dc05088db019e077c0f18bd90f4a30f2014c3a100f214741cc85c50d3e1a5c71986d90d1e11843ef833706c20ca2013c029004e012c01780b70a3a00cc5744027804e00f409f8029805e012c2e2851d005100b60018c6c80530e6400183ad18da38cc2308048804f00a4013802d005d00a6013802f005202d459940298052009c025851d005e02d459e8349074e1a642de8e2d07822d0c28e83a70d321acc0888d851e422c4c67889548053009c0178029005b02d477b4029805e02d40138b33005e02d4025851d167a00fc1a483a70d3216f4189843b168636140ae8b12804f01d4017804b0b8a0e6428e8029009a0814017804b0b8a0e6428e804d0222009c0ef8f23016e2ba2013c04b005e003c03085cf05de172411681db04c214f41b580310e9a11c405b802d02fe009a030c0b70a3a171457481371275013601c83ad1d421a6434f879b0d22028408882c9057a179a014c02900ea012c28e83990b8a00bc10280450542003c1a4804d1b7a077c7508e87078210ec6f988d5187e036c0968064805301d4022804b005e00a40308e8902b9018605b8ac31f162ba2014c1f5008a14741cc85c506920e9c74386990d3e1a6c21d85bd0db21a44302836b159201842d080b1040200a203acc39009614741cc802f00ea02dc571407580723a84638801d00df38d45ea404b801e012c646404d86921992025c02f00960e340078c77009a003c03a811106923d2a026c0b51691012e007804b005e02d4007806f16923114036804d00eb02dc577404d808a0e341a48e8708760574026406f801e31da017c02f191201bc03a802f18de0bec6438401172a0e6405c8ae700c60acc68780ac80eb00bc0028015187a2d045ca806f00fe31ba037c02f001e3232017c00f097219cc00a802f00de326c28e8c7318822e641c783ad0d3602e4575834900c622ac136406f80de01dc5c88075172d00ce0198e3080ef12e43398015005e01bc03b851d071a003c04083ad0d321a5c326868f1b9a02141888110810b171428e8387013a003c15081f906fe24ec46a894313b603c40a1827705ea19c433786ff0c6e040c083813b06923612040c51d071a38c434b861501722b8c031814680ef30fc61c807585f6147403b406f805e12e43398015001e2a1463b8b9d188a02e4037404b83aa31da017c4b90ce60054007802f00ea326c6208b99009614744c78b4480eb01d40ea802e80ef12ac0484075897219cc00a802f00ea147405d838d187e2ccc20080451d42236c001812d178e30ec0cf8c0a80eb003c0ea8c4480df2a2464a808715dd013664a8f8b17c100be639800f18ee147466083ad0d3e1b6400782131b9500a628c85e509ea121c23d83128043252c68b89688033003c00c838703f20dfc01080c08033) (ReplayFast.packedGroup 6 0x2ec6398b91072200dc63a807f1be900de698826f187100a61118a8a803300640148037069e387c1f18a2d001e0e8403c8ebd000a1d3405a84fb0a06013c292804700e6017c02e80c900f9017e02f83e9063a102c149882a80e707140ff89a1118e260c0418944808f04442e080470b5624e201bc74d0e0a0f541a78f551c3e0f94516800f1d7a00146a384fb009e149477f81110b5600da02ec5610b61011e09b8960806f25542e08938805300a41d08079016212e4294804f03b600dc3458db50a6a21ba01bc3a100f203240604029806e327c12f8c990052013a01bc3a100f202c41a78a2d1c3e0fa4039403590fe00dc0d28ec88033006401a80bb001e2e6c1c28521008e01dc5cc40479c9a01d201ac0bb006a022400780050046017422c8111008e04d40b04089801e30741a68c9900cf04f470840478b5e0e4404080d50022306a01ac0bb0dce003c0338391006a11640234077822216bc1a68076806b003c033808100c60e7c02c8385012e00141a7806f0fe238a4197856910ee12d43ae803508d20ffc1ee808913123102044c3911c62023c34b40818a46013a033cc99069a018c10f8c4308b20444040806717bd020600280811025006600c808b173a02245cc8b9d1736145c2538529009e0d342d385c51e8222b411688a6811302ec0448b83173201645e781110a360d3440f408980b22f3c37381df03ee2e240a5803d036e097c34c863f02c608a478f80888117024405d86e703be024c64c8c9b0116013a049c46f009e0d340208c9f0b4e01da048c0bb0dce07dc1a680910082326a048ce6d00c61a5c30a821f1f023112023c047022101260968048811f185434780ad084e080476b401987220062042c51b010902364158457034d00be71886990f3600ba042ce3100ff1a5c006c615040e00346a54043861238d475083c10086172c56040078a2e0e3c08c80071d4101ce1c1885480df0d3c1e8404d8b4e01341ef406d871a3d4a030c03900c60e441a68e710a420d7c58786990d2e1e6c30a8dc10ea1008e1cf8385012e0d3c3f88e29065e008c2b4806f10ed014e19c8a2c8093146c7504047869a091a022c1eb07223d42020c7711abe097a012c0031c6a2f5a010c38b1bd9000600a800080330e3c5ce40158a5a003c29540018042000401283831cf6112c2288ccb016e02e40278019001e005c6d88015010a2d146488e3517b900960008021016e0dbc05c80190002003c0278017004a2e4c61d8b3f0086054c314402580060066000804f00323222010c001003f009c02740018042013c00f8c8b1926000402080b717360e4405c8b4700da38d40128bdf0b56034a010c01f000201046458c93016e2e6c1c880b9168e00840368e3517bd010603f801f8172013c0248523000202dc00f8061004a169c2d48b97168604441818bdb0082011a012c0531b4e023402280531b4e01cc012817d1a3502360298da700e617040888939004a05f40bf896c80c3000c2918b3f18fa2e4c1c88e35075a2f5c34c83030f36040438e40498092014628f804e809300040278c870b4e2d0400f804906062f640488dc08093013c2d385c118c204dc49c4045811a009422b817d02fe16dc2ca82d2804b0d54029831d100e0fa4012401f817200040248351016e013c028852300c22d0c0228b450b4e0eb420086990d2e1acc3478f1507821aa472f801f07fa0d941ee8e45084e10c46a68a1480c3148c0308c3f171231042d3839101aa38d416d406183de010c6cb86290f363a8c5cc404980a201840288049016e013c02881ef0086000c0f28b9280a3013c28f8c3d1682365c30886eb009e284c643404587220e3458640018172023c0008c7503c2024c028800319020e445a380451b4e06bc036834706ce0a9475083ad1b7a077c34c80db0b7a2f7c649819f0f4a2552049cc43168e011409f8c9880030004049808f009e148c2248b3d07220eb434c879b182235cc05182f917a9000604787cf012a2c2c0278523068e0e44001865f1da20eac59f800116261a5c0cf861501ce2d1204ac08f009e3c340228523068e37fc33d869b074e0432049c093167a30e40218cf5011e013c29186290891024e0498b3304ea023a049c7cf011e3c345c483470bdd023e05c808e8123045c308408f809e31bc5a08c8b03d6147c2638c86810b0e445d94081881e0dec0628059012e2a0c6b4883b03fa113c783814f0fe20cb421c405795da322c1c68a7d1502078463a80871f1a0d2470d8c43183a1a6402b85bd186238b47888bde80ff322c0018c80802307a400840779cda1a642fe81b907821b9c71281df0f8d01d63698b8880df10dc3ae40658b5e100473681b90d320f043598417083a304c09a8f7f17a901860018c3a80bb0f54018405b8f7e19da025c5211e0601ba017c4a9005e1f52024c003167d011e0f58628806738c434c838d08023bc2018c6e71ad63892017c007033900961b2833080430f5401040238a6e3d7a010c6a906aa014c18c83650e2a10c46d8856b01d1007e0298e5f063a0d9441187148033009c00c800f045a007c2e2816b0a32008200cc015004e0e0c00780170032318401785cf05de165c12984e100ba008c7708c868033003c00b802702d6005401785cf01c2096c13082530032070c05b810f004900be0078017003e1714013816b002a))) (q (ReplayFast.packedGroup 6 0x2d4002c005000d003600b800f0013147c0234005808200ac00c800d000a02a40258011008e396c0168111006200a402a812f003600240574031800a12ac054804b00620032008c005095602a4025800d002200c6002839d00c21c140168063008a01bc0564011800a0e74014801102220184031802d00b2019400e82fb08b20112006c031022200bc016800d005a04d43588f21009d00360068004806300c400e8005073a02a46988459008e01142538061005a018c02d861b00ad00c60308031008e018c02c8004806307e437382c7008900ae00080668027010c009801c804b07ac0234005800a010a011c4a70a2613c2005c00b0c49006e1cd812f01e9001600780470002003c01b806b070a00141ea882f00621b9c3cb8053003604442df852d007e01444b3401b806e0e14002800107aa00c402986e7105e1e5c074800f00820b44296804f00a2169c4b34005800200940e28053006e001400780410056006c3798023005e04a4398802d1bce019200dc1c500a6013c02888e30b4e04a400d402b800a00a2012c037000200140078459022200940248459022200542e080510b5e24e2012c02b006a00ec0898024800b02a40368033003200dc002834f004d001601b8e29079a0f4c01b8385004e0e7c197800501361d74672801500bd00ce0078047008200dc00c804f00a200b42d386e703be0e5c17e840109521b2a00dc01b007a00ca037c61b00b501b604e80010175019e04e8b76806f01ac0228037001e011c17d8001004201b40164037801e011c03382fb022200dc7bf83c1008200b425485af073610045564067806e3dfc1e0800f1d82011c020801d062a19dc17d84a900cd01ae0008b7680b70bec4254037801e011402382fb00c201ac01b80350736100402d87fe80d701ac020406d80c60192035c4a905f61104413867700cf295c016405f88d2017a032c2df005100fe2d485af007d01860008020807b110c01e81b7098900361ce800c80bf0dec038405d881e0a4a02cc39d040e34047cb4057809602b2001c00300d50156001830c80a7000c087404d80060b82025c003056501260018974808f000c6454045800631ba021c003191901060018c86807f000c66d403b8006335a01bc00317fd00d60018bfc8067000c565402f80062f62016c003191100ae0018c2e8053000c60b4027800631ea012c003160500860018ae6803b000c61e401b80062f3200cc0031681001e5ca80038002001c574801d15da2bac04080330005001e0038025000600fc05a8b970722006432f8c928033001c01280b5172e003c00d4007804a000c01f830b000e008432f80030616015c64c4007804a000c01f834905f6003c00c80b5000e009c03180291a6200ac61886770d0219ec30a821d0c0e1a6c3d88cb11a6a3794736819905d603fc07e8a7b0bf100ae5ee8a43147e021c5e3402980c600641a48f8d19362f7461883c71bbe00ac33b84ef0dd1009e5cc836316f5001e0078003069234c453181df004e018c0148e6d00ce1a6434b85bd000e2bc460f4029993609b46204027973203745ce40258006363400ec04f003a000a010c391071a04e200ec30b001e14ac0134019871e0e3464d400780aa39a2001c003000e2ba2001c00718e2006405a80071686000c0078c9300da3242001c007000631f400e80211eda324a010c007192a0e3c7a98b42803b001c64a838f168600e41a6851b17a63ae200cc0bb000e00145cb8391000631f400e800f19263244040834d13120eac61f86970c2a384400c8c18803b001c5cb801b8082325200cc059070a0e7c1a7806f0fe20cbc046400780322b8c003801b016a003c5768081157a0e441d686990bfa1b9c0ef800315ca2bb4040834f08261fc200dc019000e003c5558aed15d6020401740078032001c05a8aef15d62af41c78084800f00645778ae31556006c576801d15a610140968006803b2bac05d800315ca0e8439d807915de2aac2008007006a308200dc01915c62bac0018ae515de34fc555838f1842146c02140198032007400d802d016a000c59f8039001e32040108c15025a01340274021967e003c6408ed301021c14012401b803200b400c801d016a000c59f8c83007200a40018c830e0a000c1c7801b167d007600c801d005a00dc007802100062e4c640834d0a4226241d58c3b0d3211642fe8787022100de00c800317260104641401d803200b40018b93167e00740078045190100760018b9300420072014c029182900760018c83167e00e40318c7f03563054382801b8a36009200cc01b016a006401b800f18ea2cf401c8521069a229461c8c73071a3a8400e804a806f006c05a801918e6006400d8b3d007231dc1c780370092304a01bcb3d006e328c5ea4037874201e40588201167a29ac002887f018a01ec17682331872083c0ec81a900a5006e00c80371722011c0078c7500c60e441908c73010238c434b861501563b6c0078c75080238c434c86b30722018c34b8615015601745ea803b0282050c2fe84ed14d229941a689891c4639040328c3901fe06bc0d98111049e198c72681f30d8e0da405284a90f7e047c173830105fe006c3c9853108ce08f43ec85a51131017602a887f102603147bf80e506d20f040538419059616bc0884047801e31d45348a6500c22cf201bc01918ee) (q (ReplayFast.packedGroup 4 0x10c2e2800d0052001c00c8003005e04cc002804700ba17243ab816b1a9600743048d12800b001c00c84b90016010c0168061000600bc2948009009e008c2e28027005600140ed893b02660102006c00b008600b4001802f008204a400680470a5200240278a610d621d2c777400d805a101c005804300c200341ca8026801b0034022800700320d3c07781e3003900360228041000e0064005810b00860184001802f10661824341888b004e00ac1a78031006a10cc6da8437002d002e0208003005e001c00c8133001e0184008800c8007001c001803700161c14008800100420104014812d0019002e01980448013002402740038006002c69f80268017004c0224003802a002c0018f430089000e0278037001600940208047013a000401085a7005a011420087050606000c00d40158616004e0198015003d002e000802100d2002c0228033001e004a005c00b006f001c00c400b8002008419080390082007401683450726002c023800f009a1c146ea80290d0a04b43cd8e48801700040108345003a014c00540058e76001201aca2d000900ce3e7800480631d340024017802e3442015c3a10009002e221800a803700e445a401781320012005c1ef0072365c320800b0c1900360238019009e00e400684a90de900460128018800f) (ReplayFast.packedGroup 1 0x201040028021000e00640018f87005d0016020804f000e0064001802f026600b42008061000a04442d581e700350016022802d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23896 : (runProg 6 (evenMask 217) (s23896,get4 s23896 0) p23896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h24 h38 h52 h72 h80 h85 h88 h108 h112
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u80 (R u72 Z812 72) 80) 112)
  have u78 := (R u112 (R u80 (R u72 Z818 72) 80) 112)
  have u76 := (R u112 (R u80 (R u72 Z821 72) 80) 112)
  have u96 := (R u112 (R u80 (R u72 Z823 72) 80) 112)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u111 := (R u112 (R u108 (R u80 Z2468 80) 108) 112)
  have u110 := (R u112 (R u108 (R u80 Z2474 80) 108) 112)
  have u104 := (R u112 (R u108 (R u80 Z2479 80) 108) 112)
  have u128 := (R u112 (R u108 (R u80 Z2480 80) 108) 112)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s23896 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4494,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,Z5812,Z1148,Z1148⟩,⟨(R u37 Z2278 37),(R Z7270 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3351⟩,⟨⟨Z141,Z4680,Z141,Z141⟩,⟨(R u91 Z1422 91),(R (R Z6483 u24 24) u88 88),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u52 Z2652 52),(R (R Z7657 u24 24) u88 88),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3641⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R Z5123 u78 78),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6848 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2845,(R Z4058 u76 76)⟩,⟨⟨Z925,(R Z5463 u96 96),Z925,Z925⟩,⟨(R u101 Z1904 101),(R Z7045 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R Z3075 u44 44),Z4276⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4536 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6036,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R (R Z7342 u24 24) u88 88) u128 128),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3432⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4710,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1500,(R (R Z6608 u104 104) u110 110),Z1500,Z1500⟩,⟨(R u52 Z2671 52),(R (R (R Z7686 u24 24) u88 88) u128 128),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3696⟩,⟨⟨(R (R Z668 u78 78) u79 79),(R Z5153 u78 78),(R (R Z668 u78 78) u79 79),(R (R Z668 u78 78) u79 79)⟩,⟨Z1765,(R Z6916 u128 128),Z1765,Z1765⟩,(R u52 Z2871 52),(R Z4110 u76 76)⟩,⟨⟨(R u91 Z967 91),Z5596,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1997 101),Z7118,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3158,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1354,(R (R Z6186 u24 24) u88 88),Z1354,Z1354⟩,⟨(R u52 Z2553 52),(R (R (R Z7507 u24 24) u88 88) u111 111),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3491⟩,⟨⟨Z429,(R (R Z4917 u76 76) u78 78),Z429,Z429⟩,⟨Z1516,Z6750,Z1516,Z1516⟩,⟨(R Z2776 u38 38),(R Z7761 u111 111),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3763⟩,⟨⟨Z742,(R Z5273 u79 79),Z742,Z742⟩,⟨(R u52 Z1824 52),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u121 Z2941 121),(R Z4156 u78 78)⟩,⟨⟨(R Z1036 u88 88),Z5670,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2117,(R Z7183 u111 111),Z2117,Z2117⟩,(R (R Z3210 u110 110) u128 128),Z4384⟩⟩,⟨⟨⟨Z88,Z4608,Z88,Z88⟩,⟨(R u91 Z1387 91),(R (R Z6450 u24 24) u88 88),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2594,(R (R (R Z7635 u24 24) u88 88) u104 104),Z2594,Z2594⟩,Z3577⟩,⟨⟨Z484,(R Z5083 u78 78),Z484,Z484⟩,⟨(R u27 Z1554 27),(R (R Z6818 u24 24) u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2800,Z3841⟩,⟨⟨Z903,Z5408,Z903,Z903⟩,⟨(R u37 Z1885 37),(R Z7004 u111 111),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2976 121),(R (R Z4212 u79 79) u96 96)⟩,⟨⟨(R u21 Z1100 21),(R Z5752 u96 96),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2194 u44 44),(R (R Z7236 u24 24) u88 88),(R Z2194 u44 44),(R Z2194 u44 44)⟩,Z3279,Z4446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4504,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1193,Z5853,Z1193,Z1193⟩,⟨(R u37 Z2294 37),(R Z7292 u128 128),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3372⟩,⟨⟨(R Z166 u8 8),Z4688,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1447,(R (R Z6487 u24 24) u88 88),Z1447,Z1447⟩,⟨(R u52 Z2656 52),(R (R (R (R Z7662 u24 24) u88 88) u104 104) u111 111),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3649⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5128 u78 78),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6869 u110 110) u111 111),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2855,(R (R Z4080 u76 76) u96 96)⟩,⟨⟨Z929,Z5495,Z929,Z929⟩,⟨Z1958,(R (R Z7083 u24 24) u88 88),Z1958,Z1958⟩,(R u57 Z3110 57),Z4296⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4544 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,(R (R Z6055 u24 24) u88 88),Z1307,Z1307⟩,⟨(R Z2404 u48 48),Z7353,(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3437⟩,⟨⟨Z300,Z4716,Z300,Z300⟩,⟨Z1504,Z6714,Z1504,Z1504⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7696 u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3716⟩,⟨⟨Z678,(R Z5161 u78 78),Z678,Z678⟩,⟨Z1788,Z6923,Z1788,Z1788⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z4118 u76 76)⟩,⟨⟨(R u91 Z980 91),(R Z5605 u96 96),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R (R Z2033 u8 8) u38 38) u48 48),(R Z7136 u128 128),(R (R (R Z2033 u8 8) u38 38) u48 48),(R (R (R Z2033 u8 8) u38 38) u48 48)⟩,Z3173,Z4346⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4580,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1358,(R Z6201 u104 104),Z1358,Z1358⟩,⟨Z2566,Z7512,Z2566,Z2566⟩,Z3512⟩,⟨⟨(R u65 Z443 65),(R (R Z4980 u76 76) u96 96),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1520,Z6755,Z1520,Z1520⟩,⟨Z2784,(R Z7773 u104 104),Z2784,Z2784⟩,Z3799⟩,⟨⟨Z830,Z5359,Z830,Z830⟩,⟨Z1831,(R (R Z6980 u24 24) u88 88),Z1831,Z1831⟩,Z2946,(R Z4174 u78 78)⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R Z5713 u96 96),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R Z2140 u44 44),Z7204,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R (R Z3258 u111 111) u128 128),Z4408⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1391 91),(R (R Z6455 u24 24) u88 88),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2632,(R (R Z7641 u24 24) u88 88),Z2632,Z2632⟩,Z3595⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5090 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u27 Z1565 27),(R (R (R Z6823 u24 24) u88 88) u110 110),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2804,Z3861⟩,⟨⟨Z908,Z5414,Z908,Z908⟩,⟨(R u101 Z1891 101),(R (R Z7011 u104 104) u111 111),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2980 121),(R Z4222 u79 79)⟩,⟨⟨(R u21 Z1104 21),Z5764,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u112 (R u108 Z2250 108) 112),Z7246,(R u112 (R u108 Z2250 108) 112),(R u112 (R u108 Z2250 108) 112)⟩,Z3317,Z4454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4516 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5869,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R (R Z2325 u110 110) u111 111),(R (R Z7332 u24 24) u88 88),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,Z3378⟩,⟨⟨Z177,Z4696,Z177,Z177⟩,⟨Z1477,(R Z6538 u104 104),Z1477,Z1477⟩,⟨(R u52 Z2660 52),(R (R (R (R Z7673 u24 24) u88 88) u110 110) u111 111),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3666⟩,⟨⟨Z628,(R (R Z5139 u78 78) u96 96),Z628,Z628⟩,⟨(R Z1734 u38 38),Z6903,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2859,(R Z4088 u76 76)⟩,⟨⟨Z933,Z5507,Z933,Z933⟩,⟨(R u37 Z1962 37),(R (R Z7108 u24 24) u88 88),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3136 121),Z4304⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4552 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1330,Z6068,Z1330,Z1330⟩,⟨(R u121 Z2516 121),(R (R Z7383 u110 110) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3445⟩,⟨⟨(R Z352 u79 79),Z4722,(R Z352 u79 79),(R Z352 u79 79)⟩,⟨Z1508,(R Z6723 u104 104),Z1508,Z1508⟩,⟨(R u101 Z2732 101),(R Z7733 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3742⟩,⟨⟨Z688,(R Z5180 u78 78),Z688,Z688⟩,⟨Z1813,(R Z6931 u128 128),Z1813,Z1813⟩,(R u57 Z2929 57),(R Z4127 u78 78)⟩,⟨⟨Z992,Z5616,Z992,Z992⟩,⟨(R u57 Z2067 57),(R Z7160 u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3180,Z4358⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4587,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1378 91),(R Z6211 u110 110),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2584,(R Z7526 u111 111),Z2584,Z2584⟩,Z3525⟩,⟨⟨Z459,(R Z5017 u76 76),Z459,Z459⟩,⟨Z1544,Z6761,Z1544,Z1544⟩,⟨Z2792,(R (R Z7786 u110 110) u128 128),Z2792,Z2792⟩,Z3816⟩,⟨⟨(R u65 Z872 65),Z5377,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1848,Z6989,Z1848,Z1848⟩,(R u57 Z2951 57),(R Z4182 u78 78)⟩,⟨⟨(R u21 Z1049 21),(R Z5723 u96 96),(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨Z2152,Z7213,Z2152,Z2152⟩,Z3265,Z4416⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4628,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1397 27),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2642 u116 116),(R (R (R Z7646 u24 24) u88 88) u110 110),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3616⟩,⟨⟨(R u27 Z518 27),(R Z5099 u78 78),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1597 91),(R (R (R Z6828 u24 24) u88 88) u128 128),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2827,Z3875⟩,⟨⟨Z913,Z5441,Z913,Z913⟩,⟨(R u101 Z1895 101),(R (R Z7026 u110 110) u128 128),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4242 u79 79)⟩,⟨⟨Z1115,Z5776,Z1115,Z1115⟩,⟨(R u112 (R u108 Z2255 108) 112),Z7254,(R u112 (R u108 Z2255 108) 112),(R u112 (R u108 Z2255 108) 112)⟩,Z3326,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4524 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5954,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R (R Z7337 u24 24) u88 88) u110 110),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3386⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4703,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1495 u85 85),(R Z6572 u104 104),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u52 Z2664 52),(R (R (R Z7679 u24 24) u88 88) u111 111),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3690⟩,⟨⟨(R Z644 u5 5),(R (R Z5147 u78 78) u96 96),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1760,(R Z6909 u104 104),Z1760,Z1760⟩,(R u52 Z2864 52),(R Z4102 u76 76)⟩,⟨⟨(R u27 Z941 27),Z5583,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1972 37),(R (R (R Z7113 u24 24) u88 88) u111 111),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z3143 121),Z4312⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4560,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1347,Z6096,Z1347,Z1347⟩,⟨Z2537,(R (R Z7502 u24 24) u88 88),Z2537,Z2537⟩,Z3456⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4730,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1512,Z6731,Z1512,Z1512⟩,⟨Z2753,(R (R Z7747 u104 104) u128 128),Z2753,Z2753⟩,Z3749⟩,⟨⟨(R Z694 u16 16),(R Z5188 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1818,Z6957,Z1818,Z1818⟩,(R u121 Z2934 121),(R Z4144 u78 78)⟩,⟨⟨(R u52 Z1009 52),Z5649,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u121 Z2102 121),Z7177,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z3206 u128 128),Z4374⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4600,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1382 91),Z6254,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2588 u116 116),(R (R Z7541 u104 104) u111 111),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3570⟩,⟨⟨Z471,(R (R Z5069 u78 78) u79 79),Z471,Z471⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z6794 u24 24) u88 88),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2796,(R (R Z7806 u104 104) u110 110),Z2796,Z2796⟩,Z3824⟩,⟨⟨Z894,Z5386,Z894,Z894⟩,⟨(R u37 Z1879 37),(R Z6995 u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2956 57),(R Z4188 u78 78)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z5748 u96 96),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2163,(R (R (R Z7230 u24 24) u88 88) u104 104),Z2163,Z2163⟩,Z3271,Z4430⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4640,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1401 27),(R (R (R Z6474 u24 24) u88 88) u111 111),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u52 Z2648 52),(R (R (R Z7651 u24 24) u88 88) u128 128),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3633⟩,⟨⟨(R u91 Z558 91),(R Z5115 u78 78),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1659,(R Z6840 u104 104),Z1659,Z1659⟩,Z2837,Z3959⟩,⟨⟨Z920,(R Z5454 u96 96),Z920,Z920⟩,⟨(R u101 Z1899 101),Z7039,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 (R u91 Z3038 91) 121),Z4256⟩,⟨⟨Z1141,Z5783,Z1141,Z1141⟩,⟨(R u108 Z2263 108),(R Z7260 u111 111),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3335,(R Z4472 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1160 21),Z5813,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z2281 37),(R (R Z7271 u104 104) u128 128),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3352⟩,⟨⟨Z161,Z4682,Z161,Z161⟩,⟨(R u91 Z1424 91),(R (R Z6484 u24 24) u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2653 52),(R (R Z7658 u24 24) u88 88),(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3642⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5124 u78 78),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6857 u104 104) u110 110),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2850,(R Z4072 u76 76)⟩,⟨⟨Z926,Z5469,Z926,Z926⟩,⟨(R u101 Z1937 101),(R (R Z7056 u24 24) u88 88),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u108 Z3094 108),Z4290⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4538 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6046,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2395,Z7343,Z2395,Z2395⟩,Z3433⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4712,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1501,(R (R Z6612 u104 104) u111 111),Z1501,Z1501⟩,⟨(R u52 Z2672 52),(R (R (R Z7687 u24 24) u88 88) u128 128),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3708⟩,⟨⟨(R Z670 u79 79),(R Z5154 u78 78),(R Z670 u79 79),(R Z670 u79 79)⟩,⟨Z1773,(R (R Z6920 u24 24) u88 88),Z1773,Z1773⟩,Z2873,(R Z4112 u76 76)⟩,⟨⟨(R u91 Z971 91),(R Z5598 u96 96),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z2000 101),Z7119,(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z3160,(R Z4328 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1355,(R (R Z6187 u24 24) u88 88),Z1355,Z1355⟩,⟨(R u52 Z2554 52),(R (R Z7509 u24 24) u88 88),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3495⟩,⟨⟨(R u65 Z434 65),(R (R Z4919 u76 76) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1517,(R (R Z6752 u24 24) u88 88),Z1517,Z1517⟩,⟨(R Z2777 u38 38),(R (R Z7762 u111 111) u128 128),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3783⟩,⟨⟨Z744,(R Z5309 u79 79),Z744,Z744⟩,⟨Z1825,(R (R (R Z6976 u24 24) u88 88) u110 110),Z1825,Z1825⟩,(R u121 Z2942 121),(R Z4160 u78 78)⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5671,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z2122,Z7186,Z2122,Z2122⟩,Z3211,Z4386⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4610,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1388 91),(R (R Z6452 u24 24) u88 88),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u52 Z2597 52),(R (R (R Z7637 u24 24) u88 88) u110 110),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3579⟩,⟨⟨Z495,(R Z5084 u78 78),Z495,Z495⟩,⟨(R u27 Z1558 27),(R (R Z6819 u24 24) u88 88),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2801,Z3854⟩,⟨⟨Z904,Z5409,Z904,Z904⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7007,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2977 121),(R Z4214 u79 79)⟩,⟨⟨(R u21 Z1101 21),Z5756,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u108 Z2198 108),(R (R (R Z7237 u24 24) u88 88) u128 128),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3282,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4506,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1194,Z5854,Z1194,Z1194⟩,⟨(R u37 Z2296 37),(R (R Z7308 u24 24) u88 88),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3373⟩,⟨⟨(R Z167 u8 8),Z4690,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u21 Z1455 21),(R (R (R Z6490 u24 24) u88 88) u128 128),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u52 Z2657 52),(R (R (R Z7664 u24 24) u88 88) u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3661⟩,⟨⟨Z618,(R Z5134 u78 78),Z618,Z618⟩,⟨Z1712,(R (R Z6889 u24 24) u88 88),Z1712,Z1712⟩,Z2856,(R Z4082 u76 76)⟩,⟨⟨Z930,Z5504,Z930,Z930⟩,⟨(R u37 Z1959 37),Z7085,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z3112 57),Z4298⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4546 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1324,(R (R Z6056 u24 24) u88 88),Z1324,Z1324⟩,⟨(R Z2406 u48 48),(R Z7356 u110 110),(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3439⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4718,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1505,(R (R Z6719 u24 24) u88 88),Z1505,Z1505⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7699 u110 110),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3718⟩,⟨⟨Z679,(R Z5163 u78 78),Z679,Z679⟩,⟨Z1797,(R Z6924 u104 104),Z1797,Z1797⟩,(R (R (R (R Z2910 u88 88) u104 104) u116 116) u128 128),(R Z4120 u76 76)⟩,⟨⟨(R u91 Z982 91),(R Z5606 u96 96),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z7137 u104 104),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3174,Z4348⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4582,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u27 Z1365 27),(R Z6202 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2573,Z7513,Z2573,Z2573⟩,Z3517⟩,⟨⟨(R u65 Z447 65),(R Z4981 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1531,(R Z6756 u104 104),Z1531,Z1531⟩,⟨Z2786,(R Z7774 u104 104),Z2786,Z2786⟩,Z3810⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5369 u96 96),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u52 Z1834 52),(R (R (R Z6981 u24 24) u88 88) u128 128),(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u57 Z2947 57),(R Z4175 u78 78)⟩,⟨⟨(R u21 Z1043 21),(R Z5715 u96 96),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R Z2141 u44 44),Z7205,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R Z3259 u128 128),Z4410⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4618,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1393 91),(R (R Z6456 u24 24) u88 88),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2633,(R (R (R Z7642 u24 24) u88 88) u128 128),Z2633,Z2633⟩,Z3613⟩,⟨⟨(R Z509 u76 76),(R (R Z5091 u78 78) u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u27 Z1570 27),(R (R (R Z6824 u24 24) u88 88) u111 111),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2805,Z3863⟩,⟨⟨Z909,Z5431,Z909,Z909⟩,⟨(R u101 Z1892 101),(R (R Z7015 u104 104) u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2981 121),(R Z4232 u79 79)⟩,⟨⟨(R u21 Z1105 21),Z5767,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z2251 108),Z7248,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3318,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4518 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5870,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2335,(R (R Z7333 u24 24) u88 88),Z2335,Z2335⟩,Z3380⟩,⟨⟨(R u72 Z186 72),Z4698,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1483,(R Z6548 u110 110),Z1483,Z1483⟩,⟨(R u52 Z2661 52),(R (R (R Z7675 u24 24) u88 88) u110 110),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3668⟩,⟨⟨(R Z640 u5 5),(R (R Z5144 u78 78) u96 96),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1735 u38 38),(R (R Z6905 u24 24) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u52 Z2860 52),(R Z4090 u76 76)⟩,⟨⟨Z934,Z5508,Z934,Z934⟩,⟨(R u37 Z1969 37),(R (R Z7109 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z3137 121),Z4306⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4554,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1331,(R Z6070 u104 104),Z1331,Z1331⟩,⟨(R u121 Z2525 121),(R (R Z7387 u110 110) u128 128),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3446⟩,⟨⟨(R u72 Z380 72),Z4724,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1509,(R Z6725 u110 110),Z1509,Z1509⟩,⟨(R u101 Z2734 101),(R Z7740 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3743⟩,⟨⟨Z689,(R Z5183 u78 78),Z689,Z689⟩,⟨Z1814,(R (R Z6947 u24 24) u88 88),Z1814,Z1814⟩,(R u121 Z2931 121),(R Z4132 u78 78)⟩,⟨⟨(R u52 Z999 52),Z5640,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u57 Z2076 57),(R Z7165 u111 111),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3193,Z4360⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4588,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1379 91),(R Z6212 u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2585,Z7528,Z2585,Z2585⟩,Z3563⟩,⟨⟨Z460,(R Z5020 u76 76),Z460,Z460⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z6767 u24 24) u88 88),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2793,(R Z7789 u111 111),Z2793,Z2793⟩,Z3817⟩,⟨⟨(R Z878 u85 85),Z5378,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u108 Z1853 108),Z6990,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2952 57),(R Z4184 u78 78)⟩,⟨⟨(R u21 Z1055 21),(R Z5724 u96 96),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u108 Z2157 108),(R (R Z7227 u24 24) u88 88),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3266,Z4424⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1398 27),(R (R (R Z6463 u24 24) u88 88) u104 104),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2644 u116 116),(R (R (R Z7647 u24 24) u88 88) u111 111),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3619⟩,⟨⟨(R u27 Z522 27),(R Z5100 u78 78),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6829,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,Z2830,Z3879⟩,⟨⟨Z914,(R Z5443 u96 96),Z914,Z914⟩,⟨(R u101 Z1896 101),(R Z7029 u111 111),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4244 u79 79)⟩,⟨⟨Z1138,Z5778,Z1138,Z1138⟩,⟨(R u108 Z2257 108),(R Z7256 u128 128),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3327,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4530 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5982 u24 24) u88 88),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R (R Z7338 u24 24) u88 88) u111 111),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3390⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4704,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1496,(R Z6584 u111 111),Z1496,Z1496⟩,⟨(R u52 Z2665 52),(R (R (R Z7680 u24 24) u88 88) u111 111),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3691⟩,⟨⟨Z663,(R Z5148 u78 78),Z663,Z663⟩,⟨Z1761,(R Z6911 u110 110),Z1761,Z1761⟩,(R u52 Z2865 52),(R Z4104 u76 76)⟩,⟨⟨(R u27 Z945 27),(R Z5587 u96 96),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1973 37),(R (R Z7115 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3144 121),Z4318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4566,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1350,(R (R Z6122 u24 24) u88 88),Z1350,Z1350⟩,⟨Z2541,(R (R Z7503 u24 24) u88 88),Z2541,Z2541⟩,Z3460⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4732,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1513,Z6734,Z1513,Z1513⟩,⟨Z2768,(R (R Z7754 u110 110) u111 111),Z2768,Z2768⟩,Z3750⟩,⟨⟨(R Z695 u16 16),(R Z5189 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1819,(R (R Z6971 u24 24) u88 88),Z1819,Z1819⟩,(R u121 Z2935 121),(R (R Z4146 u78 78) u96 96)⟩,⟨⟨(R Z1010 u24 24),(R Z5659 u96 96),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u121 Z2106 121),Z7178,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3207 u110 110) u128 128),(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1383 91),(R Z6262 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2589 u116 116),(R (R Z7552 u110 110) u111 111),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3572⟩,⟨⟨Z472,(R Z5076 u78 78),Z472,Z472⟩,⟨(R Z1551 u78 78),Z6796,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2797,(R (R (R Z7807 u104 104) u110 110) u128 128),Z2797,Z2797⟩,Z3830⟩,⟨⟨Z896,Z5403,Z896,Z896⟩,⟨(R u37 Z1880 37),(R Z6996 u111 111),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2973 121),(R Z4202 u79 79)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R Z5749 u96 96),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z2168 u110 110),(R (R (R Z7232 u24 24) u88 88) u110 110),(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3273,Z4432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4674,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z1402 27),(R (R (R Z6475 u24 24) u88 88) u111 111),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u52 Z2649 52),(R (R (R Z7652 u24 24) u88 88) u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3635⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z5116 u78 78) u96 96),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6842 u110 110),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2839,(R (R Z4050 u76 76) u78 78)⟩,⟨⟨Z921,(R Z5460 u96 96),Z921,Z921⟩,⟨(R u101 Z1901 101),(R (R Z7041 u24 24) u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 (R u91 Z3040 91) 121),Z4264⟩,⟨⟨(R (R Z1142 u85 85) u88 88),Z5784,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u112 (R u108 Z2266 108) 112),(R Z7264 u128 128),(R u112 (R u108 Z2266 108) 112),(R u112 (R u108 Z2266 108) 112)⟩,Z3337,Z4474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4500,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 Z1162 21),Z5816,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z2285 37),(R (R Z7278 u110 110) u111 111),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3353⟩,⟨⟨(R Z163 u8 8),Z4684,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z1429 91),(R (R Z6485 u24 24) u88 88),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 Z2654 52),(R (R (R Z7659 u24 24) u88 88) u128 128),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3644⟩,⟨⟨(R Z589 u44 44),(R Z5125 u78 78),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6858 u104 104) u111 111),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2853,(R Z4074 u76 76)⟩,⟨⟨Z927,Z5470,Z927,Z927⟩,⟨(R u101 Z1938 101),Z7057,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R (R Z3100 u116 116) u128 128),Z4292⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4540 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6053 u24 24) u88 88),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2401,Z7344,Z2401,Z2401⟩,Z3434⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4714,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1502,(R Z6618 u104 104),Z1502,Z1502⟩,⟨Z2700,Z7688,Z2700,Z2700⟩,Z3713⟩,⟨⟨Z676,(R Z5155 u78 78),Z676,Z676⟩,⟨Z1786,Z6921,Z1786,Z1786⟩,(R u52 Z2876 52),(R Z4114 u76 76)⟩,⟨⟨(R u91 Z973 91),(R Z5599 u96 96),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R Z2009 u104 104) u111 111),(R Z7131 u110 110),(R (R Z2009 u104 104) u111 111),(R (R Z2009 u104 104) u111 111)⟩,Z3166,Z4330⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4576,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1356,(R (R Z6188 u24 24) u88 88),Z1356,Z1356⟩,⟨(R u52 Z2557 52),(R (R Z7510 u24 24) u88 88),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3496⟩,⟨⟨(R u65 Z437 65),(R Z4948 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1518,Z6753,Z1518,Z1518⟩,⟨(R Z2778 u38 38),(R (R Z7770 u104 104) u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3784⟩,⟨⟨(R Z745 u16 16),Z5323,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u52 Z1828 52),(R (R (R Z6977 u24 24) u88 88) u111 111),(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u121 Z2943 121),(R Z4168 u78 78)⟩,⟨⟨(R (R Z1038 u88 88) u116 116),Z5703,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z2134,(R Z7187 u128 128),Z2134,Z2134⟩,Z3219,Z4400⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4612,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1389 91),(R (R Z6453 u24 24) u88 88),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u52 Z2600 52),(R (R (R Z7638 u24 24) u88 88) u111 111),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3589⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5085 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u27 Z1559 27),(R (R Z6820 u24 24) u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2802,Z3859⟩,⟨⟨Z906,Z5412,Z906,Z906⟩,⟨(R u101 Z1889 101),(R Z7008 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2978 121),(R Z4216 u79 79)⟩,⟨⟨(R u21 Z1102 21),Z5757,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u108 Z2205 108),Z7239,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R Z3285 u48 48),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4512,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5857,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z2320 101),Z7310,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3375⟩,⟨⟨(R u72 Z173 72),Z4692,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1470,Z6498,Z1470,Z1470⟩,⟨(R u52 Z2658 52),(R (R (R Z7665 u24 24) u88 88) u104 104),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3663⟩,⟨⟨Z621,(R Z5136 u78 78),Z621,Z621⟩,⟨Z1726,(R Z6896 u111 111),Z1726,Z1726⟩,Z2857,(R Z4084 u76 76)⟩,⟨⟨Z931,Z5505,Z931,Z931⟩,⟨(R u37 Z1960 37),(R Z7094 u128 128),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z3123 57),Z4300⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4548 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1328,Z6058,Z1328,Z1328⟩,⟨(R u57 Z2490 57),(R Z7362 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3441⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4719,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1506,Z6720,Z1506,Z1506⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7702,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3719⟩,⟨⟨Z680,(R Z5178 u78 78),Z680,Z680⟩,⟨Z1801,(R Z6926 u110 110),Z1801,Z1801⟩,(R (R (R (R Z2911 u88 88) u104 104) u116 116) u128 128),(R (R Z4122 u78 78) u79 79)⟩,⟨⟨Z985,Z5613,Z985,Z985⟩,⟨(R (R (R Z2035 u8 8) u38 38) u48 48),(R Z7144 u128 128),(R (R (R Z2035 u8 8) u38 38) u48 48),(R (R (R Z2035 u8 8) u38 38) u48 48)⟩,Z3175,Z4352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4584,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z1372 27),(R Z6203 u104 104),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2574,(R Z7516 u110 110),Z2574,Z2574⟩,Z3519⟩,⟨⟨(R u65 Z450 65),(R Z4988 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1533,(R Z6758 u110 110),Z1533,Z1533⟩,⟨Z2790,(R (R Z7775 u104 104) u128 128),Z2790,Z2790⟩,Z3811⟩,⟨⟨(R u65 Z859 65),Z5373,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u52 Z1837 52),Z6983,(R u52 Z1837 52),(R u52 Z1837 52)⟩,(R u57 Z2949 57),(R Z4178 u78 78)⟩,⟨⟨(R u21 Z1044 21),(R Z5716 u96 96),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u108 Z2145 108),(R Z7207 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3260 u111 111) u128 128),Z4412⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1395 27),(R (R Z6458 u24 24) u88 88),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2639,(R (R Z7643 u24 24) u88 88),Z2639,Z2639⟩,Z3614⟩,⟨⟨(R Z510 u78 78),(R Z5092 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1590 91),(R (R Z6826 u24 24) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2806,Z3866⟩,⟨⟨Z910,(R Z5432 u96 96),Z910,Z910⟩,⟨(R u101 Z1893 101),(R (R Z7022 u110 110) u111 111),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2982 121),(R Z4238 u79 79)⟩,⟨⟨Z1112,Z5774,Z1112,Z1112⟩,⟨(R u108 Z2252 108),(R Z7249 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3319,Z4458⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4520 u96 96),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1200 u85 85),Z5871,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2336,(R (R Z7334 u24 24) u88 88),Z2336,Z2336⟩,Z3382⟩,⟨⟨(R Z191 u76 76),Z4700,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1489,Z6564,Z1489,Z1489⟩,⟨(R u52 Z2662 52),(R (R (R Z7676 u24 24) u88 88) u110 110),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3670⟩,⟨⟨(R Z642 u5 5),(R (R Z5145 u78 78) u96 96),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1737 u38 38),Z6906,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2861,(R Z4098 u76 76)⟩,⟨⟨Z935,(R Z5538 u96 96),Z935,Z935⟩,⟨(R u37 Z1970 37),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z3138 121),Z4308⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4556,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1344,(R Z6072 u104 104),Z1344,Z1344⟩,⟨(R u121 Z2529 121),(R (R Z7391 u111 111) u128 128),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3447⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4726,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1510,(R Z6726 u111 111),Z1510,Z1510⟩,⟨(R u101 Z2738 101),(R (R Z7742 u104 104) u110 110),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3746⟩,⟨⟨Z690,(R Z5184 u78 78),Z690,Z690⟩,⟨Z1815,Z6948,Z1815,Z1815⟩,(R u121 Z2932 121),(R Z4138 u78 78)⟩,⟨⟨Z1003,Z5642,Z1003,Z1003⟩,⟨(R u121 Z2096 121),Z7174,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3202,Z4362⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4590,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z1380 91),(R Z6216 u111 111),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2586,Z7537,Z2586,Z2586⟩,Z3564⟩,⟨⟨Z463,(R Z5053 u76 76),Z463,Z463⟩,⟨(R Z1548 u96 96),Z6769,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2794,(R (R Z7790 u111 111) u128 128),Z2794,Z2794⟩,Z3820⟩,⟨⟨Z883,Z5379,Z883,Z883⟩,⟨(R u108 Z1859 108),Z6992,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2953 57),(R Z4186 u78 78)⟩,⟨⟨(R u21 Z1060 21),(R Z5741 u96 96),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u108 Z2158 108),(R (R Z7228 u24 24) u88 88),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3268,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4636,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z1399 27),(R (R (R Z6464 u24 24) u88 88) u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2645 u116 116),(R (R Z7649 u24 24) u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3620⟩,⟨⟨(R u27 Z531 27),(R Z5107 u78 78),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6830,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2831,Z3881⟩,⟨⟨Z916,Z5450,Z916,Z916⟩,⟨(R u101 Z1897 101),(R (R Z7030 u111 111) u128 128),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4246 u79 79)⟩,⟨⟨Z1139,Z5779,Z1139,Z1139⟩,⟨(R u112 (R u108 Z2260 108) 112),(R Z7257 u104 104),(R u112 (R u108 Z2260 108) 112),(R u112 (R u108 Z2260 108) 112)⟩,Z3331,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4532 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5998 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R Z7340 u24 24) u88 88),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3403⟩,⟨⟨Z247,Z4706,Z247,Z247⟩,⟨(R Z1498 u85 85),Z6596,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u52 Z2666 52),(R (R (R (R Z7681 u24 24) u88 88) u111 111) u128 128),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3692⟩,⟨⟨(R (R Z665 u78 78) u79 79),(R Z5151 u78 78),(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,⟨Z1762,(R Z6912 u111 111),Z1762,Z1762⟩,Z2867,(R Z4106 u76 76)⟩,⟨⟨(R u27 Z954 27),Z5588,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1974 37),(R (R Z7116 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3149 121),Z4320⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4568,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1351,Z6172,Z1351,Z1351⟩,⟨(R u52 Z2544 52),(R (R (R Z7504 u24 24) u88 88) u104 104),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3463⟩,⟨⟨Z406,(R (R (R Z4910 u76 76) u78 78) u96 96),Z406,Z406⟩,⟨Z1514,(R (R Z6736 u24 24) u88 88),Z1514,Z1514⟩,⟨Z2771,(R Z7756 u110 110),Z2771,Z2771⟩,Z3752⟩,⟨⟨Z735,(R Z5190 u78 78),Z735,Z735⟩,⟨(R u52 Z1821 52),(R (R Z6972 u24 24) u88 88),(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u121 Z2939 121),(R (R Z4148 u78 78) u96 96)⟩,⟨⟨Z1018,(R Z5661 u96 96),Z1018,Z1018⟩,⟨(R u121 Z2109 121),(R Z7180 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z3208 u110 110) u128 128),(R Z4380 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4604,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z1384 91),(R (R Z6354 u24 24) u88 88),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2591 u116 116),(R (R Z7633 u24 24) u88 88),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3574⟩,⟨⟨Z475,(R Z5078 u78 78),Z475,Z475⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6800 u110 110),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2798,(R (R Z7810 u104 104) u111 111),Z2798,Z2798⟩,Z3835⟩,⟨⟨Z898,Z5404,Z898,Z898⟩,⟨(R u37 Z1882 37),Z6998,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2974 121),(R Z4206 u79 79)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R Z5750 u96 96),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2170,(R (R (R Z7233 u24 24) u88 88) u111 111),Z2170,Z2170⟩,Z3275,Z4436⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4676,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1403 27),(R (R Z6481 u24 24) u88 88),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u52 Z2650 52),(R (R (R Z7654 u24 24) u88 88) u110 110),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3637⟩,⟨⟨Z567,(R Z5117 u78 78),Z567,Z567⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6843 u111 111),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2840,(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z922,(R Z5461 u96 96),Z922,Z922⟩,⟨(R u101 Z1902 101),Z7042,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4270 u96 96)⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z5785,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u108 (R Z2273 u76 76) 108),(R (R Z7266 u104 104) u110 110),(R u108 (R Z2273 u76 76) 108),(R u108 (R Z2273 u76 76) 108)⟩,Z3339,Z4476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4502,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1164 21),Z5834,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z2291 37),(R (R Z7282 u110 110) u128 128),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3359⟩,⟨⟨(R Z164 u8 8),Z4686,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1446 u76 76) u96 96),(R (R Z6486 u24 24) u88 88),(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R u52 Z2655 52),(R (R (R (R Z7661 u24 24) u88 88) u104 104) u110 110),(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3645⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5127 u78 78) u96 96),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6862 u104 104) u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2854,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨Z928,Z5472,Z928,Z928⟩,⟨(R u101 Z1941 101),(R Z7060 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z3105,Z4294⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4542 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6054 u24 24) u88 88),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2403 u48 48),(R Z7347 u110 110),(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3436⟩,⟨⟨(R Z298 u78 78),Z4715,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1503,(R Z6624 u104 104),Z1503,Z1503⟩,⟨(R u37 Z2703 37),(R Z7691 u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3715⟩,⟨⟨Z677,(R Z5156 u78 78),Z677,Z677⟩,⟨Z1787,Z6922,Z1787,Z1787⟩,(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z4116 u76 76)⟩,⟨⟨(R u91 Z977 91),(R Z5602 u96 96),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z2032 u38 38) u48 48),(R Z7132 u111 111),(R (R Z2032 u38 38) u48 48),(R (R Z2032 u38 38) u48 48)⟩,Z3172,Z4332⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4578,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1357,Z6196,Z1357,Z1357⟩,⟨Z2560,(R (R (R Z7511 u24 24) u88 88) u128 128),Z2560,Z2560⟩,Z3508⟩,⟨⟨(R u65 Z441 65),(R Z4962 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1519,Z6754,Z1519,Z1519⟩,⟨(R Z2779 u38 38),(R (R Z7771 u104 104) u111 111),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3789⟩,⟨⟨(R Z747 u16 16),Z5348,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u52 Z1830 52),(R (R Z6979 u24 24) u88 88),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 Z2945 121),(R Z4170 u78 78)⟩,⟨⟨(R (R Z1040 u88 88) u116 116),Z5704,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z2135,(R (R Z7203 u24 24) u88 88),Z2135,Z2135⟩,Z3252,Z4406⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1390 91),(R (R Z6454 u24 24) u88 88),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2620,(R (R Z7640 u24 24) u88 88),Z2620,Z2620⟩,Z3593⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5089 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u27 Z1560 27),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2803,Z3860⟩,⟨⟨Z907,Z5413,Z907,Z907⟩,⟨(R u101 Z1890 101),(R (R Z7010 u104 104) u110 110),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2979 121),(R Z4218 u79 79)⟩,⟨⟨(R u21 Z1103 21),Z5760,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z2222 u111 111),(R Z7242 u110 110),(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R Z3288 u48 48),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4514 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5863,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2322 101),(R Z7314 u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3376⟩,⟨⟨(R u72 Z174 72),Z4694,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1476,Z6536,Z1476,Z1476⟩,⟨(R u52 Z2659 52),(R (R (R (R Z7666 u24 24) u88 88) u104 104) u128 128),(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3665⟩,⟨⟨Z622,(R (R Z5138 u78 78) u96 96),Z622,Z622⟩,⟨(R Z1733 u38 38),Z6901,(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2858,(R Z4086 u76 76)⟩,⟨⟨Z932,Z5506,Z932,Z932⟩,⟨(R u37 Z1961 37),(R (R Z7107 u24 24) u88 88),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z3132 121),Z4302⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4550 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1329,Z6064,Z1329,Z1329⟩,⟨(R u57 Z2493 57),(R (R Z7371 u104 104) u110 110),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3443⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4720,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1507,Z6721,Z1507,Z1507⟩,⟨(R u101 Z2729 101),(R Z7720 u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3724⟩,⟨⟨Z681,(R Z5179 u78 78),Z681,Z681⟩,⟨Z1812,(R Z6927 u111 111),Z1812,Z1812⟩,(R u57 Z2916 57),(R (R Z4124 u78 78) u79 79)⟩,⟨⟨Z989,Z5615,Z989,Z989⟩,⟨(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R Z7146 u104 104) u110 110),(R (R (R Z2037 u8 8) u38 38) u48 48),(R (R (R Z2037 u8 8) u38 38) u48 48)⟩,Z3178,Z4354⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4586,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z1377 27),(R Z6209 u110 110),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2577,Z7520,Z2577,Z2577⟩,Z3524⟩,⟨⟨Z455,(R (R Z5003 u76 76) u96 96),Z455,Z455⟩,⟨Z1535,(R Z6759 u111 111),Z1535,Z1535⟩,⟨Z2791,(R (R Z7782 u110 110) u111 111),Z2791,Z2791⟩,Z3813⟩,⟨⟨(R u65 Z866 65),Z5376,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u108 Z1846 108),(R Z6986 u110 110),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z2950 57),(R Z4180 u78 78)⟩,⟨⟨(R u21 Z1046 21),(R Z5721 u96 96),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u108 Z2147 108),(R Z7209 u110 110),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R (R Z3262 u111 111) u128 128),Z4414⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4626,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1396 27),(R (R (R Z6461 u24 24) u88 88) u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2641 u116 116),(R (R (R Z7644 u24 24) u88 88) u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3615⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z5096 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u91 Z1592 91),(R (R Z6827 u24 24) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2810,Z3868⟩,⟨⟨Z911,Z5433,Z911,Z911⟩,⟨(R u101 Z1894 101),(R Z7025 u110 110),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2998,(R Z4240 u79 79)⟩,⟨⟨Z1114,Z5775,Z1114,Z1114⟩,⟨(R u112 (R u108 Z2254 108) 112),(R Z7251 u110 110),(R u112 (R u108 Z2254 108) 112),(R u112 (R u108 Z2254 108) 112)⟩,Z3322,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4522 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1254,Z5872,Z1254,Z1254⟩,⟨Z2348,(R (R (R Z7335 u24 24) u88 88) u104 104),Z2348,Z2348⟩,Z3384⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4702,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1494 u85 85),(R Z6570 u104 104),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u52 Z2663 52),(R (R (R (R Z7677 u24 24) u88 88) u110 110) u128 128),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3689⟩,⟨⟨(R Z643 u5 5),(R (R Z5146 u78 78) u96 96),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1759,Z6907,Z1759,Z1759⟩,Z2862,(R Z4100 u76 76)⟩,⟨⟨Z936,Z5582,Z936,Z936⟩,⟨(R u37 Z1971 37),(R (R (R Z7112 u24 24) u88 88) u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z3142 121),Z4310⟩⟩,⟨⟨⟨Z35,Z4558,Z35,Z35⟩,⟨Z1345,(R Z6084 u111 111),Z1345,Z1345⟩,⟨(R u121 Z2532 121),(R (R Z7501 u24 24) u88 88),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3452⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4728,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1511,(R Z6730 u128 128),Z1511,Z1511⟩,⟨(R u101 Z2740 101),(R (R Z7743 u104 104) u111 111),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3747⟩,⟨⟨Z691,(R Z5187 u78 78),Z691,Z691⟩,⟨Z1817,Z6949,Z1817,Z1817⟩,(R u121 Z2933 121),(R Z4140 u78 78)⟩,⟨⟨(R u52 Z1005 52),Z5648,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u121 Z2100 121),(R (R Z7176 u24 24) u88 88),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R (R Z3205 u110 110) u128 128),Z4368⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4598,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1381 91),(R (R Z6246 u24 24) u88 88),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2587,(R (R Z7540 u104 104) u110 110),Z2587,Z2587⟩,Z3569⟩,⟨⟨Z466,(R (R Z5063 u78 78) u79 79),Z466,Z466⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6778 u128 128),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2795,(R (R (R Z7803 u104 104) u110 110) u111 111),Z2795,Z2795⟩,Z3823⟩,⟨⟨Z887,Z5381,Z887,Z887⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6993 u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u57 Z2955 57),(R Z4187 u78 78)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z5747 u96 96),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u108 Z2159 108),(R (R Z7229 u24 24) u88 88),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3269,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4638,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1400 27),(R (R (R Z6470 u24 24) u88 88) u110 110),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2646,(R (R Z7650 u24 24) u88 88),Z2646,Z2646⟩,Z3632⟩,⟨⟨(R u91 Z554 91),(R Z5110 u78 78),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1629 u16 16),Z6839,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2834,Z3891⟩,⟨⟨Z918,Z5452,Z918,Z918⟩,⟨(R u101 Z1898 101),Z7037,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4252 u79 79)⟩,⟨⟨Z1140,Z5780,Z1140,Z1140⟩,⟨(R u112 (R u108 Z2261 108) 112),(R Z7259 u110 110),(R u112 (R u108 Z2261 108) 112),(R u112 (R u108 Z2261 108) 112)⟩,Z3333,(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4534 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6030,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2354 u38 38),(R (R Z7341 u24 24) u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3417⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4708,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1499 u85 85),(R (R Z6606 u104 104) u110 110),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u52 Z2667 52),(R (R Z7685 u24 24) u88 88),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3694⟩,⟨⟨(R (R Z666 u78 78) u79 79),(R Z5152 u78 78),(R (R Z666 u78 78) u79 79),(R (R Z666 u78 78) u79 79)⟩,⟨Z1763,Z6915,Z1763,Z1763⟩,(R u52 Z2870 52),(R Z4108 u76 76)⟩,⟨⟨(R u91 Z964 91),Z5594,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1996 101),(R (R (R Z7117 u24 24) u88 88) u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z3150 121),Z4324⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4570,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1353,(R (R Z6185 u24 24) u88 88),Z1353,Z1353⟩,⟨(R u52 Z2552 52),(R (R (R Z7506 u24 24) u88 88) u110 110),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3489⟩,⟨⟨(R u1 Z411 1),(R (R Z4911 u76 76) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1515,Z6748,Z1515,Z1515⟩,⟨(R Z2774 u38 38),(R (R Z7758 u110 110) u128 128),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3756⟩,⟨⟨Z739,(R Z5192 u78 78),Z739,Z739⟩,⟨Z1822,(R (R Z6973 u24 24) u88 88),Z1822,Z1822⟩,(R u121 Z2940 121),(R Z4152 u78 78)⟩,⟨⟨Z1029,Z5668,Z1029,Z1029⟩,⟨Z2112,(R Z7182 u110 110),Z2112,Z2112⟩,(R Z3209 u110 110),Z4382⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4606,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1385 91),(R Z6370 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2592,(R (R Z7634 u24 24) u88 88),Z2592,Z2592⟩,Z3575⟩,⟨⟨Z478,(R Z5082 u78 78),Z478,Z478⟩,⟨Z1553,(R Z6805 u128 128),Z1553,Z1553⟩,⟨Z2799,(R (R Z7835 u110 110) u111 111),Z2799,Z2799⟩,Z3840⟩,⟨⟨Z901,Z5405,Z901,Z901⟩,⟨(R u37 Z1883 37),(R Z7000 u128 128),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u121 Z2975 121),(R (R Z4210 u79 79) u96 96)⟩,⟨⟨Z1095,(R Z5751 u96 96),Z1095,Z1095⟩,⟨(R Z2193 u44 44),(R (R Z7235 u24 24) u88 88),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3277,Z4438⟩⟩,⟨⟨⟨Z139,Z4678,Z139,Z139⟩,⟨(R u27 Z1404 27),(R (R Z6482 u24 24) u88 88),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u52 Z2651 52),(R (R (R Z7655 u24 24) u88 88) u111 111),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3639⟩,⟨⟨Z579,(R Z5121 u78 78),Z579,Z579⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6847 u128 128),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2841,(R (R Z4054 u76 76) u79 79)⟩,⟨⟨Z924,(R Z5462 u96 96),Z924,Z924⟩,⟨(R u101 Z1903 101),Z7043,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z3052,(R Z4272 u96 96)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z5788,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2276,(R (R Z7267 u104 104) u111 111),Z2276,Z2276⟩,Z3341,Z4490⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23896 ok23896)
