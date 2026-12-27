import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s28027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 9297996768450533867548) (lf 1351717) (lf 1351717)) (node (lf 9298023808194401697948) (lf 990906273405468723) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 16040911047) (lf 8191201130125690634266) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745353863) (lf 3342701) (lf 11745353863) (lf 11745353863)) (node (lf 1053944578930204834) (lf 8855337969871575646252) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 126458200121478) (lf 9445453616455050592264) (lf 126458200121478) (lf 126458200121478)) (node (lf 70926084186161) (lf 9445579732637779984420) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 101715631349897) (lf 98967723868206) (lf 101715631349897) (lf 101715631349897)) (node (lf 11215908654132681343016) (lf 9150666042126304673878) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 66526426882133) (lf 720652913441243148) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523833403) (lf 1071953475720282160) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730829) (lf 8264916047727113371672) (lf 121508719730829) (lf 121508719730829)) (node (lf 16711688377) (lf 936847139119169562) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 6493974571253223391252) (lf 1843297) (lf 1843297)) (lf 116061638501487749844697152))) (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 8264916056523206393896) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 1071977669606621276) (lf 12819226783) (lf 12819226783)) (node (lf 16711983305) (lf 738678305724858400) (lf 16711983305) (lf 16711983305))) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 33538393350157) (lf 8265096203806836424750) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399305) (lf 8117414143935113560072) (lf 14027399305) (lf 14027399305)) (node (lf 2056437) (lf 999889284478255140) (lf 2056437) (lf 2056437))) (node (node (lf 120407194837147) (lf 117661166649416) (lf 120407194837147) (lf 120407194837147)) (node (lf 417827) (lf 806234502379896840) (lf 417827) (lf 417827)) (node (lf 66526963769369) (lf 7674611223571009454092) (lf 66526963769369) (lf 66526963769369)) (node (lf 68726792364093) (lf 1071960072790048828) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10671579287) (lf 9150395792063801491480) (lf 10671579287) (lf 10671579287)) (node (lf 138001394393243) (lf 936847139790258212) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010313249) (lf 7674638249566820237332) (lf 70925010313249) (lf 70925010313249)) (lf 9482761497348356702400))) (node (node (node (lf 1122439) (lf 3490121) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 9150422822457658785832) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197728441) (lf 630578720528236552) (lf 141300197728441) (lf 141300197728441)) (node (lf 68727060930661) (lf 8191201133424225517600) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136283283) (lf 102264782405656) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915460010125) (lf 8265105220901695832128) (lf 103915460010125) (lf 103915460010125)) (node (lf 131956429430984) (lf 74774039166984) (lf 131956429430984) (lf 131956429430984)) (node (lf 8121131061) (lf 8191291210914331230250) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237069845) (lf 138554572243056) (lf 51129237069845) (lf 51129237069845)) (node (lf 6936804533563976614036) (lf 1112479277309526028) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709890978005) (lf 8191201122429109239820) (lf 123709890978005) (lf 123709890978005)) (node (lf 115457138711704186634616894) (lf 1153030364848816198) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10625612834976808796184) (lf 9150539907251877609496) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570860061) (lf 990890336124108848) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345375905) (lf 8781587009179482718228) (lf 141302345375905) (lf 141302345375905)) (lf 3178765))) (node (node (node (lf 92919001325703) (lf 3244383) (lf 92919001325703) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 9371954888128416448552) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15302557896) (lf 5903651732698609958920) (lf 15302557896) (lf 15302557896)) (node (lf 132507192058031) (lf 8191345248612301635616) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429642899) (lf 123155906297886) (lf 14429642899) (lf 14429642899)) (node (lf 12819243183) (lf 9371909869724328706120) (lf 12819243183) (lf 12819243183)) (node (lf 16443416725) (lf 8117234002149041668108) (lf 16443416725) (lf 16443416725)) (node (lf 974935) (lf 7674737344151785357360) (lf 974935) (lf 974935))) (node (node (lf 121506840682651) (lf 8264852997332330070040) (lf 121506840682651) (lf 121506840682651)) (node (lf 2023615) (lf 1153019920293822476) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 8191345237617185357836) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808625) (lf 120953527566424) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1008894837821505688) (lf 6862945485923151052828) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 103916399665325) (lf 135802303381564) (lf 103916399665325) (lf 103916399665325)) (node (lf 64328745918501) (lf 720660608680460314) (lf 64328745918501) (lf 64328745918501)) (lf 3326235)))) (node (node (node (node (lf 286727) (lf 3211569) (lf 286727) (lf 286727)) (node (lf 29140078370853) (lf 8855337961075482624028) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 1112511167710609488) (lf 4362592303) (lf 4362592303)) (node (lf 16175128805) (lf 936833390794637338) (lf 16175128805) (lf 16175128805))) (node (node (lf 1425566) (lf 3285391) (lf 1425566) (lf 1425566)) (node (lf 33538393350187) (lf 8265105209906579554348) (lf 33538393350187) (lf 33538393350187)) (node (lf 48933166964745) (lf 8781388844198808289288) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194321) (lf 891802893421166628) (lf 16175194321) (lf 16175194321))) (node (node (lf 828746454143238280) (lf 109963242962996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132503030849709) (lf 9298240000213807661152) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348761) (lf 6493992581253686394892) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980598971) (lf 891816087560699964) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939724) (lf 9297933715856727310360) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1531963) (lf 1071955127940530202) (lf 1531963) (lf 1531963)) (node (lf 53332690051105) (lf 720657311487754260) (lf 53332690051105) (lf 53332690051105)) (lf 141304224751809))) (node (node (node (lf 9463472261) (lf 3244349) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 7084333443002902364200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738221944865) (lf 130853897093228) (lf 35738221944865) (lf 35738221944865)) (node (lf 16712081577) (lf 7305676353091263610912) (lf 16712081577) (lf 16712081577))) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 59927477723173) (lf 9297996781644673400884) (lf 59927477723173) (lf 59927477723173)) (node (lf 893009) (lf 7674737322161552801800) (lf 893009) (lf 893009)) (node (lf 2056439) (lf 6936768498711723900970) (lf 2056439) (lf 2056439))) (node (node (lf 120409073901723) (lf 139651399532616) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466531) (lf 936847137911209992) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 9445498654650347634700) (lf 14832853203) (lf 14832853203)) (node (lf 141304224768221) (lf 8117504250012521594950) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14966579351) (lf 8412553050711841521688) (lf 14966579351) (lf 14966579351)) (node (lf 9224227824150620029082) (lf 135800692768804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010214945) (lf 7674692292762348781588) (lf 70925010214945) (lf 70925010214945)) (lf 3260675))) (node (node (node (lf 1237127) (lf 3293521) (lf 1237127) (lf 1237127)) (node (lf 92919941079177) (lf 7822284270745919422504) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115288670369) (lf 8781280757807751200776) (lf 106115288670369) (lf 106115288670369)) (node (lf 8389501029) (lf 891800694397911072) (lf 8389501029) (lf 8389501029))) (node (node (lf 117110136348821) (lf 117657945423896) (lf 117110136348821) (lf 117110136348821)) (node (lf 846771849111306380) (lf 9298167925027583557696) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698602707) (lf 9445723832432693313544) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 93465736839210) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888187405) (lf 139654889193596) (lf 18143888187405) (lf 18143888187405)) (node (lf 9002857884217955877012) (lf 936825693676134412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709890928797) (lf 8117459182130410602508) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304358887615) (lf 1071971067906162768) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756967207516225560) (lf 9150548914451132366872) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 35738221912093) (lf 1153019922709741616) (lf 35738221912093) (lf 35738221912093)) (node (lf 9445746397716005126304) (lf 81371108933652) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293453))) (node (node (node (lf 900812293645844612) (lf 3375457) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1342104577880981547) (lf 6862999537914772619308) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 15302557828) (lf 7674539163777948139528) (lf 15302557828) (lf 15302557828)) (node (lf 1144046262788374758) (lf 9445732852826087604256) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1253401) (lf 105564391079976) (lf 1253401) (lf 1253401)) (node (lf 16040452267) (lf 9298239987019668127816) (lf 16040452267) (lf 16040452267)) (node (lf 52232775721031) (lf 6936669403027247153164) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023639) (lf 8117504237917893689392) (lf 2023639) (lf 2023639))) (node (node (lf 103914386186381) (lf 7084306412609045069848) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076653869361316282518) (lf 936830094340128788) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862875) (lf 999876090338721804) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023743041) (lf 1153043558988234840) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1008911880453062808) (lf 9371702679952213475356) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100906021021) (lf 936857586157355078) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876195) (lf 7305649328194964455450) (lf 1876195) (lf 1876195)) (lf 3277089)))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 9297915704756752678942) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 1112519963803762768) (lf 8523341855) (lf 8523341855)) (node (lf 16175128777) (lf 8781587012478017601562) (lf 16175128777) (lf 16175128777))) (node (node (lf 1812111379) (lf 3391859) (lf 1812111379) (lf 1812111379)) (node (lf 24741897609229) (lf 9150593961442522431532) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399367) (lf 765686710691774472) (lf 14027399367) (lf 14027399367)) (node (lf 17248952529) (lf 8191291207615796346916) (lf 17248952529) (lf 17248952529))) (node (node (lf 32437539397651) (lf 138550545711156) (lf 32437539397651) (lf 32437539397651)) (node (lf 864788446912544936) (lf 9298276037806919712880) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332287332425) (lf 738667310608580620) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846250171) (lf 936852083834486844) (lf 16846250171) (lf 16846250171))) (node (node (lf 18144022454295) (lf 7084360455804573614104) (lf 18144022454295) (lf 18144022454295)) (node (lf 34638576050203) (lf 936847139521822752) (lf 34638576050203) (lf 34638576050203)) (node (lf 70925010329681) (lf 7305649324896429572116) (lf 70925010329681) (lf 70925010329681)) (lf 141303956250849))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 11745435815) (lf 8264952085320225423400) (lf 11745435815) (lf 11745435815)) (node (lf 70922862469153) (lf 5682227753418909384712) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117019166727536808) (lf 765699904831307808) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 83417800140907063963435012) (lf 3211649) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915728511147) (lf 8855337974269622157364) (lf 103915728511147) (lf 103915728511147)) (node (lf 892941) (lf 936823495189987336) (lf 892941) (lf 892941)) (node (lf 2056403) (lf 7674692304856976687146) (lf 2056403) (lf 2056403))) (node (node (lf 981886983952621714) (lf 138552827412566) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538661720085) (lf 999897532694511624) (lf 33538661720085) (lf 33538661720085)) (node (lf 16846151899) (lf 792710506137124876) (lf 16846151899) (lf 16846151899)) (node (lf 139104664395965) (lf 9445669823322025230406) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 18144022470681) (lf 8855301930079440338968) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738222026797) (lf 936847140192911402) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345490653) (lf 7674737328758622568468) (lf 141302345490653) (lf 141302345490653)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3178841) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 9298023796645367906344) (lf 101716705222821) (lf 101716705222821)) (node (lf 7121298999747529801888) (lf 6272559592575707807752) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 62129856897071) (lf 936836690671697952) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822230218758660702340) (lf 138548666662936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 61026184060971) (lf 9372026958916594040896) (lf 61026184060971) (lf 61026184060971)) (node (lf 1744981) (lf 1152996279988355080) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 1071950177185398826) (lf 16980549845) (lf 16980549845))) (node (node (lf 51129505521677) (lf 6862891440528599253016) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515687) (lf 98415686647820) (lf 1515687) (lf 1515687)) (node (lf 1008927827197329564) (lf 8117504218126684389388) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 9445881521099734106302) (lf 8781641085360360095824) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 123705863954589) (lf 9150593950447406153752) (lf 123705863954589) (lf 123705863954589)) (node (lf 68723570810909) (lf 1112503469786923068) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 999880488385232916) (lf 15504023779) (lf 15504023779)) (lf 3277077))) (node (node (node (lf 1155085) (lf 3375461) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 8855247897879028072492) (lf 129204361732267) (lf 129204361732267)) (node (lf 1468220762355195910) (lf 693629116653715464) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1144045712696983726) (lf 7674611236765148987428) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 48929945329673) (lf 131952670539816) (lf 48929945329673) (lf 48929945329673)) (node (lf 1450033) (lf 9372081006510169096264) (lf 1450033) (lf 1450033)) (node (lf 122609976631447) (lf 6051252709085342334988) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872528070710259286072) (lf 9445669811227397324848) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 103914654638229) (lf 8486258962213521129496) (lf 103914654638229) (lf 103914654638229)) (node (lf 3825541145) (lf 98416223682580) (lf 3825541145) (lf 3825541145)) (node (lf 122610245099679) (lf 9445804899425009385484) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889525345) (lf 999920070803832924) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 6644080675) (lf 8264916049926136627228) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472877) (lf 1112511167039520838) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876133) (lf 7674611231267590848538) (lf 1876133) (lf 1876133)) (lf 3227941)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 8265006123018195828766) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114341567) (lf 16576774232) (lf 17114341567) (lf 17114341567)) (node (lf 15503794345) (lf 999883786920116250) (lf 15503794345) (lf 15503794345))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 59926403964941) (lf 9298239971626505338924) (lf 59926403964941) (lf 59926403964941)) (node (lf 13490512009) (lf 8117360100739585015816) (lf 13490512009) (lf 13490512009)) (node (lf 1153054011731607728) (lf 990882084149723172) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 1270046982769180699) (lf 123158187999296) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1080969475564880040) (lf 806221308240166920) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 48933972287513) (lf 8781388846397831544844) (lf 48933972287513) (lf 48933972287513)) (node (lf 70926889492541) (lf 8191345264005464424508) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10805829783) (lf 8264952076524132401176) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559979) (lf 135800424333344) (lf 105016045559979) (lf 105016045559979)) (node (lf 70925010313305) (lf 7674611227969055965204) (lf 70925010313305) (lf 70925010313305)) (lf 9482770506747171700928))) (node (node (node (lf 1220741) (lf 3211591) (lf 1220741) (lf 1220741)) (node (lf 11745419399) (lf 7084387486198430908456) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744817) (lf 6493884492663606050824) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040943787) (lf 792721501253402656) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840616371454885892) (lf 92369177608216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915460059277) (lf 8265006138411358617658) (lf 103915460059277) (lf 103915460059277)) (node (lf 131956429430984) (lf 8781587002582412951560) (lf 131956429430984) (lf 131956429430984)) (node (lf 1728691) (lf 8191246174918057443370) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 131956697071716) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916265447589) (lf 1153019920025387016) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 8781442889593360089100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548161054572732) (lf 999907976175927366) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 53328528793625) (lf 9150485864056349065240) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504349) (lf 846775148047990832) (lf 33539064504349) (lf 33539064504349)) (node (lf 141302345490593) (lf 936830092259754004) (lf 141302345490593) (lf 141302345490593)) (lf 3227913))) (node (node (node (lf 9740205152082650513412) (lf 3195229) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11342749833) (lf 9298059825442386935848) (lf 11342749833) (lf 11342749833)) (node (lf 9445602264933327044768) (lf 7674512142180183867400) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1648386740367253550) (lf 999887084515426336) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 10671562903) (lf 109961632350236) (lf 10671562903) (lf 10671562903)) (node (lf 105015240155307) (lf 8855392028460266979400) (lf 105015240155307) (lf 105015240155307)) (node (lf 121510330785941) (lf 6493920523659648335884) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443416757) (lf 8117414165925346115632) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569877) (lf 8412417942723020161048) (lf 51131384569877) (lf 51131384569877)) (node (lf 1466535) (lf 999897532962947084) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 9445669791436188024844) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 9445732879214366670928) (lf 2105473) (lf 2105473))) (node (node (lf 123705863938201) (lf 9298239960631389061144) (lf 123705863938201) (lf 123705863938201)) (node (lf 95509714830349899516968988) (lf 999902483382517820) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504007331) (lf 6051252716781923729434) (lf 15504007331) (lf 15504007331)) (lf 3195163))) (node (node (node (lf 10470137988) (lf 3539303) (lf 10470137988) (lf 10470137988)) (node (lf 129205167055019) (lf 8855301941074556616748) (lf 129205167055019) (lf 129205167055019)) (node (lf 126458200129735) (lf 7674566185375712411656) (lf 126458200129735) (lf 126458200129735)) (node (lf 70926084202577) (lf 7674638258362913259556) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 88520954929289) (lf 102266124582956) (lf 88520954929289) (lf 88520954929289)) (node (lf 62126769446959) (lf 9150666041026793046100) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108003719927611542) (lf 7674566187574735667212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410315284664) (lf 990888682293264432) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719763613) (lf 7084324427007554584600) (lf 121508719763613) (lf 121508719763613)) (node (lf 12416622745) (lf 1112477079225761818) (lf 12416622745) (lf 12416622745)) (node (lf 1008928926708973726) (lf 8117261028144852451348) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70926621089857) (lf 1071978764487721054) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 15235063971) (lf 7379508363183486566428) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971869) (lf 114355115524147) (lf 139100905971869) (lf 139100905971869)) (node (lf 61029808136231) (lf 792718204060696602) (lf 61029808136231) (lf 61029808136231)) (lf 3162411))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 155653) (lf 155653)) (node (lf 24741763391523) (lf 7822284264148849655836) (lf 24741763391523) (lf 24741763391523)) (node (lf 9298023808194401632412) (lf 990906279244038224) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16040911015) (lf 846761399589240858) (lf 16040911015) (lf 16040911015))) (node (node (lf 11678236806) (lf 3162479) (lf 11678236806) (lf 11678236806)) (node (lf 1053944579064422562) (lf 8265096202707324796972) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1646665) (lf 7674584199774221926408) (lf 1646665) (lf 1646665)) (node (lf 62129722499121) (lf 7674737337554715590692) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 6789122479188201341064) (lf 102266258800686) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11216124826914795126824) (lf 9298239994716249522262) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 48934106603545) (lf 8781370831999322030092) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114833147) (lf 1153018270220910640) (lf 17114833147) (lf 17114833147))) (node (node (lf 6936696433977169445004) (lf 8412490000317058220056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12416524441) (lf 936833392875012122) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051161) (lf 7305631310497920057364) (lf 53332690051161) (lf 53332690051161)) (lf 141304359002353))) (node (node (node (lf 1409392645) (lf 3522875) (lf 1409392645) (lf 1409392645)) (node (lf 6641602578041397330052) (lf 8855211866882985787432) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 122057804054622) (lf 17114325167) (lf 17114325167)) (node (lf 16711983273) (lf 8117306070738196004896) (lf 16711983273) (lf 16711983273))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 59927477755949) (lf 9150593962542034059310) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 8191201120230085984264) (lf 1925339) (lf 1925339)) (node (lf 2007267) (lf 9445732855025110859812) (lf 2007267) (lf 2007267))) (node (node (lf 102814874558611) (lf 131954818023496) (lf 102814874558611) (lf 102814874558611)) (node (lf 417811) (lf 806237800914829320) (lf 417811) (lf 417811)) (node (lf 66526426767385) (lf 765688908372852748) (lf 66526426767385) (lf 66526426767385)) (node (lf 114852675792889672658419772) (lf 1153024867290677308) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12819095707) (lf 9297969744653746339864) (lf 12819095707) (lf 12819095707)) (node (lf 138001260044443) (lf 1112503468176310308) (lf 138001260044443) (lf 138001260044443)) (node (lf 70925010280529) (lf 792714904183635988) (lf 70925010280529) (lf 70925010280529)) (lf 3162371))) (node (node (node (lf 10134560903) (lf 3178833) (lf 10134560903) (lf 10134560903)) (node (lf 31338833158153) (lf 9297996775047603634216) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557105825) (lf 8117197971152999383048) (lf 106115557105825) (lf 106115557105825)) (node (lf 62129722662957) (lf 846764698124124192) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117108525703317) (lf 105563317338136) (lf 117108525703317) (lf 117108525703317)) (node (lf 846773498580123812) (lf 9371909865326282195008) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430150867) (lf 8191345235418162102280) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 936842188229836842) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537051025421) (lf 139654083887216) (lf 33537051025421) (lf 33537051025421)) (node (lf 9002857885867424759972) (lf 806241099718197260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733455517) (lf 846753703007846412) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304358985967) (lf 990906273405534288) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10625756950164884652056) (lf 8265105198911463276568) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738221977645) (lf 1112510066051481648) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564942032) (lf 9445669795834234535956) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195149))) (node (node (node (lf 92919001325701) (lf 3277151) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 9372026945722454507560) (lf 1400875) (lf 1400875)) (node (lf 14228717700) (lf 6493947543058389352456) (lf 14228717700) (lf 14228717700)) (node (lf 140203907735727) (lf 990879886200242208) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546503) (lf 139648580960286) (lf 10671546503) (lf 10671546503)) (node (lf 16040468655) (lf 8855446071655795523656) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653364884) (lf 666609717912698892) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2040055) (lf 891809490490933296) (lf 2040055) (lf 2040055))) (node (node (lf 86322065875085) (lf 6346436649659320827928) (lf 86322065875085) (lf 86322065875085)) (node (lf 1368215) (lf 1153057303689166860) (lf 1368215) (lf 1368215)) (node (lf 1576329145255452758) (lf 990868891083964428) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 70927023808609) (lf 1071977664975962200) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 8265006124671624773784) (lf 7084306414808068325404) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100906021045) (lf 1071960077420576828) (lf 139100906021045) (lf 139100906021045)) (node (lf 1603345246266892386) (lf 8117288053041151606810) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3178785)))) (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 9372026939125384740892) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592287) (lf 114361222660176) (lf 4362592287) (lf 4362592287)) (node (lf 16711999717) (lf 8117504225823265783834) (lf 16711999717) (lf 16711999717))) (node (node (lf 11678236806) (lf 3309935) (lf 11678236806) (lf 11678236806)) (node (lf 26941055131661) (lf 8855401020266358947884) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852041) (lf 6494019600652427411464) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194289) (lf 9445624768634053771300) (lf 16175194289) (lf 16175194289))) (node (node (lf 828750302635278472) (lf 117659824472116) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132503030849705) (lf 9372026976508780085344) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526426882121) (lf 6936714439023520940044) (lf 66526426882121) (lf 66526426882121)) (node (lf 17114816747) (lf 936852082492309564) (lf 17114816747) (lf 17114816747))) (node (node (lf 8117414155484147122316) (lf 6641611576436974796824) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 34638710399019) (lf 1112519960179884058) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332690018385) (lf 8781370836397368541204) (lf 53332690018385) (lf 53332690018385)) (lf 141304224686305))) (node (node (node (lf 10000343173) (lf 3277117) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 6862999535715749363752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 70922862567473) (lf 135805658841196) (lf 70922862567473) (lf 70922862567473)) (node (lf 16174882985) (lf 7674611234566125731872) (lf 16174882985) (lf 16174882985))) (node (node (lf 46731190542357) (lf 3539325) (lf 46731190542357) (lf 46731190542357)) (node (lf 59926403915789) (lf 7822284277342989189172) (lf 59926403915789) (lf 59926403915789)) (node (lf 663565) (lf 8117459179931387346952) (lf 663565) (lf 663565)) (node (lf 2023651) (lf 7674638261661448142890) (lf 2023651) (lf 2023651))) (node (node (lf 981871590655615122) (lf 123159664394326) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466515) (lf 1112503466297262088) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 6936768482219049484300) (lf 16846135515) (lf 16846135515)) (node (lf 139105067049149) (lf 8191291226307494019142) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14966841503) (lf 7822284261949826400280) (lf 14966841503) (lf 14966841503)) (node (lf 9224218816401005428890) (lf 1153019921904435236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 106390194929471084095537184) (lf 8117414150532183326740) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3293443))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 11342766245) (lf 8265006128515753967656) (lf 11342766245) (lf 11342766245)) (node (lf 141300197695665) (lf 9445363544462503018504) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693613) (lf 936836689329520672) (lf 7315693613) (lf 7315693613))) (node (node (lf 6641530511650192507012) (lf 123155503644696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 846773498580074636) (lf 9371954901322555981888) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430134419) (lf 999873891315466248) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 1153014971685863466) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537319477269) (lf 5829873772398985314328) (lf 33537319477269) (lf 33537319477269)) (node (lf 93696104730989123072213014) (lf 936847138179645452) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218653) (lf 891789699281633292) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358756543) (lf 1153035862406791248) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10625756967207516209176) (lf 9298122867041077215256) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723839311901) (lf 1153057306105086000) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564843680) (lf 1071938082557329428) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3178773))) (node (node (node (lf 7379454317793297612932) (lf 3440993) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342104577746755618) (lf 7084360466799689891884) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1630279) (lf 693629115311538184) (lf 1630279) (lf 1630279)) (node (lf 1080995317913796782) (lf 1071944679627259936) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 18143619768329) (lf 109962437656616) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040452263) (lf 9372026963314640552008) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 7674539165976971395084) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872528070710259515480) (lf 8191291214212866113584) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 121506572230797) (lf 7379454317788934766616) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515577) (lf 1112503467102568468) (lf 1515577) (lf 1515577)) (node (lf 123710025195679) (lf 9445732841830971326476) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023611969) (lf 130849266565208) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1335331) (lf 6641602571436743295004) (lf 1335331) (lf 1335331)) (node (lf 106115557138589) (lf 1112503470458011718) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789605) (lf 7674584209669826576410) (lf 15369789605) (lf 15369789605)) (lf 3326241)))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 7895981169550786134046) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575611) (lf 1153035865829670992) (lf 12953575611) (lf 12953575611)) (node (lf 16175128745) (lf 9445669799132769419290) (lf 16175128745) (lf 16175128745))) (node (node (lf 5570207763) (lf 3473779) (lf 5570207763) (lf 5570207763)) (node (lf 59926403964965) (lf 9371954890327439704108) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646791) (lf 6936768480020026228744) (lf 1646791) (lf 1646791)) (node (lf 17248952497) (lf 936838889694953508) (lf 17248952497) (lf 17248952497))) (node (node (lf 32437673615379) (lf 105565599039546) (lf 32437673615379) (lf 32437673615379)) (node (lf 8855301943827497320616) (lf 9372063014101892137072) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 66526963769429) (lf 8117306059743079727116) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846119099) (lf 990895278289256508) (lf 16846119099) (lf 16846119099))) (node (node (lf 52229017165851) (lf 7379508360984463310872) (lf 52229017165851) (lf 52229017165851)) (node (lf 67623924883483) (lf 1112503467907874848) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332689952801) (lf 7674584206371291693076) (lf 53332689952801) (lf 53332689952801)) (lf 141303956250817))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 15503532199) (lf 8412526037910170271784) (lf 15503532199) (lf 15503532199)) (node (lf 96718788228421268288241712) (lf 5903588682303826657288) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1117024664419893416) (lf 9445498665645463912480) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 83418980732527781374738436) (lf 3342721) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318390292621) (lf 8855401024664405458996) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 8117504215927661133832) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 846770195682263082) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (node (lf 64325524299797) (lf 98415418376200) (lf 64325524299797) (lf 64325524299797)) (node (lf 14967070875) (lf 8117360102938608271372) (lf 14967070875) (lf 14967070875)) (node (lf 1153060609606975708) (lf 999907975236354118) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 35736342749213) (lf 7896107267041817853976) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026781) (lf 1112503468578963498) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025212065) (lf 891794095985967124) (lf 123710025212065) (lf 123710025212065)) (lf 3383707))) (node (node (node (lf 22541666164743) (lf 3227993) (lf 22541666164743) (lf 22541666164743)) (node (lf 11879653541) (lf 9371810772940340330536) (lf 11879653541) (lf 11879653541)) (node (lf 9445602264933595545776) (lf 6493920521460625080328) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826438291503) (lf 8781587015776552484896) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7822230220957683957892) (lf 139648178307096) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 61027123585067) (lf 9298276011418640646208) (lf 61027123585067) (lf 61027123585067)) (node (lf 51133264076821) (lf 5682263784414951669772) (lf 51133264076821) (lf 51133264076821)) (node (lf 16980549813) (lf 7305757426680649449520) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384602653) (lf 7084252369413516525592) (lf 51131384602653) (lf 51131384602653)) (node (lf 1515671) (lf 135799081992204) (lf 1515671) (lf 1515671)) (node (lf 1135030266232520860) (lf 8191291194421656813580) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9445881521099733975230) (lf 9445723872015111913552) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123705863954585) (lf 8855464059666025971736) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570745373) (lf 103366106218556) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772459235) (lf 9445732846229017837588) (lf 15772459235) (lf 15772459235)) (lf 3293461))) (node (node (node (lf 1206988891270258692) (lf 3457381) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 102815948431523) (lf 9297969755648862617644) (lf 102815948431523) (lf 102815948431523)) (node (lf 1468229558448218118) (lf 6272613635771236352008) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1974385) (lf 8117333094534983532580) (lf 1974385) (lf 1974385))) (node (node (lf 48930482233353) (lf 136350717116456) (lf 48930482233353) (lf 48930482233353)) (node (lf 62125695688749) (lf 8265105231896812109908) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976533143) (lf 6272613637970259607564) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249018101) (lf 990888681219489840) (lf 17249018101) (lf 17249018101))) (node (node (lf 121506840682645) (lf 8855193843688383250456) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120639529) (lf 135799619026964) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612319) (lf 5903651739295679725588) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889525313) (lf 9445732885811436437596) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 2886000675) (lf 9297933718055750565916) (lf 2886000675) (lf 2886000675)) (node (lf 139101174472861) (lf 108863664521286) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443547813) (lf 6936768489915630878746) (lf 16443547813) (lf 16443547813)) (lf 3260709)))) (node (node (node (node (lf 89070240841860) (lf 3408183) (lf 89070240841860) (lf 89070240841860)) (node (lf 125905692565667) (lf 6862963506918730334248) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325103) (lf 999920075568562268) (lf 12819325103) (lf 12819325103)) (node (lf 16712081637) (lf 1071941381092376602) (lf 16712081637) (lf 16712081637))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 33538393350181) (lf 9298276000423524368428) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712329) (lf 792708308456046600) (lf 1712329) (lf 1712329)) (node (lf 958563) (lf 90167201955876) (lf 958563) (lf 958563))) (node (node (lf 1270046982634954770) (lf 136352327729216) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1080969475564863656) (lf 1112466082901360648) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 66526426865689) (lf 9445471633052583362572) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926889361469) (lf 990895279363031100) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12819112095) (lf 8412526029114077249560) (lf 12819112095) (lf 12819112095)) (node (lf 138001528627387) (lf 806237802793877540) (lf 138001528627387) (lf 138001528627387)) (node (lf 53332555800609) (lf 8117333085738890510356) (lf 53332555800609) (lf 53332555800609)) (lf 9482770506747171569856))) (node (node (node (lf 1351813) (lf 3227975) (lf 1351813) (lf 1351813)) (node (lf 15503581351) (lf 7379535391378320605224) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744801) (lf 6936606350433440595976) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772442795) (lf 792721502595579936) (lf 15772442795) (lf 15772442795))) (node (node (lf 83418980840616371656237060) (lf 94568200896536) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103915728511141) (lf 9298023806540972556346) (lf 103915728511141) (lf 103915728511141)) (node (lf 15034097864) (lf 9445669789237164769288) (lf 15034097864) (lf 15034097864)) (node (lf 9224480056518695862450) (lf 891806191956049962) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521691) (lf 131956831289446) (lf 51129505521691) (lf 51129505521691)) (node (lf 101716973625493) (lf 806229005090111500) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810525) (lf 9445525676248111906828) (lf 1810525) (lf 1810525)) (node (lf 1153060609204125884) (lf 8781650087062056714310) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 53330676293663) (lf 7896161310237346398232) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860085) (lf 1112492473865175088) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474257) (lf 8117504222524730900500) (lf 141302345474257) (lf 141302345474257)) (lf 3260681))) (node (node (node (lf 79791760605869319544422404) (lf 3342685) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416589993) (lf 9371846801737359360040) (lf 12416589993) (lf 12416589993)) (node (lf 9445602263833815416992) (lf 8117233999950018412552) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13503584177088541540398) (lf 87968178700320) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10268893319) (lf 117658213859356) (lf 10268893319) (lf 10268893319)) (node (lf 11879702699) (lf 8265105225299742343240) (lf 11879702699) (lf 11879702699)) (node (lf 14295916693) (lf 6936642381429482881036) (lf 14295916693) (lf 14295916693)) (node (lf 991351) (lf 846773494217146416) (lf 991351) (lf 991351))) (node (node (lf 51131384569869) (lf 8855139800492854706200) (lf 51131384569869) (lf 51131384569869)) (node (lf 1466519) (lf 98415686811660) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 990868890010189836) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841401) (lf 1071971067906326608) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123708011454621) (lf 7084261378811794538524) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187757) (lf 1112511166368432188) (lf 106115557187757) (lf 106115557187757)) (node (lf 1053968771944571042) (lf 6493974574551758274586) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3244315))) (node (node (node (lf 11543879812) (lf 3195245) (lf 11543879812) (lf 11543879812)) (node (lf 837765199746654370) (lf 9150449846254446313516) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 117661167575174) (lf 8117288043145546956808) (lf 117661167575174) (lf 117661167575174)) (node (lf 70926084202545) (lf 792723701618835492) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 88520954912905) (lf 105564659515436) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695672361) (lf 8855446079352376918102) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553853078) (lf 720652912099065868) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 9445723854422925869104) (lf 2056315) (lf 2056315))) (node (node (lf 103914386137229) (lf 7379472332187444281368) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711622837) (lf 806234503587856410) (lf 16711622837) (lf 16711622837)) (node (lf 1144037465621479582) (lf 693635713723482132) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70926620958785) (lf 1153043558988349534) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 11476983971) (lf 9297969746852769595420) (lf 11476983971) (lf 11476983971)) (node (lf 139100905906333) (lf 114361222496336) (lf 139100905906333) (lf 139100905906333)) (node (lf 13208400242012121219110) (lf 9445525683944693301274) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195179))))) (node (node (node (node (node (lf 286725) (lf 3522863) (lf 286725) (lf 286725)) (node (lf 55528088969251) (lf 8265006121918684200988) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298023808193998979228) (lf 1112510068198965328) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15503777959) (lf 7674737332057157451802) (lf 15503777959) (lf 15503777959))) (node (node (lf 1294470) (lf 3211631) (lf 1294470) (lf 1294470)) (node (lf 1417261) (lf 8855392013067104190508) (lf 1417261) (lf 1417261)) (node (lf 48933703852103) (lf 8117306057544056471560) (lf 48933703852103) (lf 48933703852103)) (node (lf 70926083956785) (lf 8117459195324550135844) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 720660063086346376) (lf 102266661453876) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11216124835161333678124) (lf 9372026971011221946454) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 53332287348809) (lf 9445453618654073847820) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599019) (lf 7674737350748855124028) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117288054694580748428) (lf 8855211858086892765208) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711622809) (lf 1112503467505221658) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051153) (lf 7674566191972782178324) (lf 53332690051153) (lf 53332690051153)) (lf 141304358904001))) (node (node (node (lf 2483134469) (lf 3178813) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 9297933724652820332584) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325151) (lf 135804585082974) (lf 17114325151) (lf 17114325151)) (node (lf 15369576617) (lf 738678307067035680) (lf 15369576617) (lf 15369576617))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 59926672416781) (lf 7084387492795500675124) (lf 59926672416781) (lf 59926672416781)) (node (lf 1917146) (lf 846751503984590856) (lf 1917146) (lf 1917146)) (node (lf 2007251) (lf 1071946878650515492) (lf 2007251) (lf 2007251))) (node (node (lf 120409073885339) (lf 136352864600136) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482931) (lf 846775145363636232) (lf 1482931) (lf 1482931)) (node (lf 103971162662587912732344344) (lf 8117333081340843999244) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 114852675792889672658288700) (lf 9445804925813288452156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14966579355) (lf 7896044216647034552344) (lf 14966579355) (lf 14966579355)) (node (lf 7010609527555859234970) (lf 990882085961695268) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332287299617) (lf 792714905525813268) (lf 53332287299617) (lf 53332287299617)) (lf 3195139))) (node (node (node (lf 11208302727) (lf 3211601) (lf 11208302727) (lf 11208302727)) (node (lf 10920724719606218145828) (lf 9371783751342576058408) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 141300197728433) (lf 8190984947447971807240) (lf 141300197728433) (lf 141300197728433)) (node (lf 8389533805) (lf 7674737335355692335136) (lf 8389533805) (lf 8389533805))) (node (node (lf 117108257235077) (lf 109961363914776) (lf 117108257235077) (lf 117108257235077)) (node (lf 792728653582860428) (lf 8855446067257749012544) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698586323) (lf 990866692060708872) (lf 14698586323) (lf 14698586323)) (node (lf 7852564565) (lf 8781587021274110623786) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129237069837) (lf 138555109113976) (lf 51129237069837) (lf 51129237069837)) (node (lf 9002857885867424759956) (lf 1112485874379390988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 139103053766813) (lf 9445579719443640451084) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304358985951) (lf 999913472794493008) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 87046201075363972919820312) (lf 8412679151501408124952) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 35738221977629) (lf 98418102730800) (lf 35738221977629) (lf 35738221977629)) (node (lf 1013431976714698912) (lf 990873288056700948) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244301))) (node (node (node (lf 756688309476966532) (lf 3318163) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 10994520702001000833058) (lf 9298275998224501112872) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 15302459524) (lf 6936669400828223897608) (lf 15302459524) (lf 15302459524)) (node (lf 140203773485231) (lf 9445723845626832846880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429708439) (lf 94569274638376) (lf 14429708439) (lf 14429708439)) (node (lf 11745452199) (lf 9150593976835685220424) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 5903651734897633214476) (lf 1761367) (lf 1761367)) (node (lf 2089207) (lf 9445624775231123537968) (lf 2089207) (lf 2089207))) (node (node (lf 103914386186389) (lf 6641584554839210524696) (lf 103914386186389) (lf 103914386186389)) (node (lf 2023591) (lf 891811142442729492) (lf 2023591) (lf 2023591)) (node (lf 1576312652513853470) (lf 8781641047976964751372) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 70927023808577) (lf 1153042459476590680) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1008911880453079196) (lf 8264898035527627112476) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 103916399599773) (lf 1153024870713393212) (lf 103916399599773) (lf 103916399599773)) (node (lf 1603340847750594596) (lf 720660610022637594) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3211553)))) (node (node (node (node (lf 1161947396767268868) (lf 3260721) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 88253503491431971867082756) (lf 6862945487022662680606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 135803645558864) (lf 8523341883) (lf 8523341883)) (node (lf 15504023753) (lf 8191291202118238208026) (lf 15504023753) (lf 15504023753))) (node (node (lf 1204243) (lf 3342703) (lf 1204243) (lf 1204243)) (node (lf 59926672416811) (lf 9371909854331165917228) (lf 59926672416811) (lf 59926672416811)) (node (lf 1477224663142154248) (lf 7674611221371986198536) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 141303419363537) (lf 936838888352776228) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 828750302635262088) (lf 123157382692916) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132504104607919) (lf 9298276029010826690656) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106505241) (lf 7305649320498383061004) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114816731) (lf 8117504244514963456060) (lf 17114816731) (lf 17114816731))) (node (node (lf 8117414157133615890572) (lf 8264925054926368129048) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33539064422427) (lf 1112482577186635808) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010329689) (lf 9445453623052120358932) (lf 70925010329689) (lf 70925010329689)) (lf 141304224686273))) (node (node (node (lf 11074084997) (lf 3309885) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113757855876) (lf 7084360464600666636328) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862567457) (lf 140749501890668) (lf 70922862567457) (lf 70922862567457)) (node (lf 16711753897) (lf 765699903489130528) (lf 16711753897) (lf 16711753897))) (node (node (lf 46732801155093) (lf 3359103) (lf 46732801155093) (lf 46732801155093)) (node (lf 59927477723149) (lf 8265006135112823734324) (lf 59927477723149) (lf 59927477723149)) (node (lf 893021) (lf 8191246156226359771144) (lf 893021) (lf 893021)) (node (lf 2023635) (lf 8117360119431282688042) (lf 2023635) (lf 2023635))) (node (node (lf 981886983952629915) (lf 131955757547606) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1482805) (lf 990890333439754248) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 7305703363693911605260) (lf 14832853147) (lf 14832853147)) (node (lf 141304224719069) (lf 936857581392625734) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8191210140627843104918) (lf 7896071238244798824472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548349) (lf 806241101731463210) (lf 1548349) (lf 1548349)) (node (lf 106390194929469984315408416) (lf 8191201126827155750932) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (lf 3318163))) (node (node (node (lf 1630343) (lf 3473751) (lf 1630343) (lf 1630343)) (node (lf 11879653543) (lf 8486367057400671240232) (lf 11879653543) (lf 11879653543)) (node (lf 141300197695649) (lf 5682263782215928414216) (lf 141300197695649) (lf 141300197695649)) (node (lf 13429788193594314358828) (lf 8117504229121800667168) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7822122132367603810436) (lf 131951596797976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433647) (lf 9150666030031676768320) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 9445732839631948070920) (lf 14698569875) (lf 14698569875)) (node (lf 16712114357) (lf 990885383758381098) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129505521685) (lf 6346382606463792283672) (lf 51129505521685) (lf 51129505521685)) (node (lf 1515699) (lf 936825696293617676) (lf 1515699) (lf 1515699)) (node (lf 139103053717661) (lf 9445624755439914237964) (lf 139103053717661) (lf 139103053717661)) (node (lf 140203773386943) (lf 8191345275000580702288) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88521357631641) (lf 9371909843336049639448) (lf 88521357631641) (lf 88521357631641)) (node (lf 33538661785629) (lf 891816092325429308) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214430625952) (lf 1153002877057957908) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3195157))) (node (node (node (lf 900812294652502150) (lf 3490145) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 96218878664867) (lf 7896017206044386557996) (lf 96218878664867) (lf 96218878664867)) (node (lf 56630687899719) (lf 8117261021547782684680) (lf 56630687899719) (lf 56630687899719)) (node (lf 1144046262788374702) (lf 1153009474127888416) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 18143619751945) (lf 117659019165736) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040583343) (lf 9298276015816687157320) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151126) (lf 8117261023746805940236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13872528070710259515448) (lf 936845486764720176) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121508719730843) (lf 7822176175558769311768) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362543157) (lf 990890334245060628) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 1071933684510982156) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889590897) (lf 140746079174744) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 2617548835) (lf 6862963500321660567580) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472885) (lf 135802974306374) (lf 139101174472885) (lf 139101174472885)) (node (lf 15369789605) (lf 8117306067439661121562) (lf 15369789605) (lf 15369789605)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 8264916051025648255006) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 120958292295768) (lf 12953575599) (lf 12953575599)) (node (lf 16711999689) (lf 84669643816986) (lf 16711999689) (lf 16711999689))) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (node (lf 33538124898317) (lf 8855473077860397006892) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490512009) (lf 7674638242969750470664) (lf 13490512009) (lf 13490512009)) (node (lf 16174948529) (lf 8781587017975575740452) (lf 16174948529) (lf 16174948529))) (node (node (lf 10404224882845128286226) (lf 123157785346106) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1080961229026328744) (lf 9372081028500401651824) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53332287332377) (lf 8191093036038052151308) (lf 53332287332377) (lf 53332287332377)) (node (lf 2072701) (lf 999902477678215228) (lf 2072701) (lf 2072701))) (node (node (lf 10805829787) (lf 7822230218754297856024) (lf 10805829787) (lf 10805829787)) (node (lf 94905178124558541550665770) (lf 1112510064977739808) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010329633) (lf 8117306064141126238228) (lf 70925010329633) (lf 70925010329633)) (lf 141303956119745))) (node (node (node (lf 1155205) (lf 3547567) (lf 1155205) (lf 1155205)) (node (lf 11745419427) (lf 9150395800859894513704) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421873) (lf 6051162634893771505672) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040943843) (lf 6936768493214165762080) (lf 16040943843) (lf 16040943843))) (node (node (lf 83418980840616371656237074) (lf 85772107743256) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 103915460059301) (lf 9298167918430513791028) (lf 103915460059301) (lf 103915460059301)) (node (lf 1513271053890756680) (lf 8191291192222633558024) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1859795) (lf 9445579735936314867754) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 138553498501216) (lf 18143888236565) (lf 18143888236565)) (node (lf 93091568025198314593337380) (lf 135798813720584) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569883) (lf 8191147079233580695564) (lf 14698569883) (lf 14698569883)) (node (lf 1153060609606975676) (lf 108858899628102) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 53328528793629) (lf 8265042148516679974936) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311931) (lf 98417700077610) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345490641) (lf 8117459186528457113620) (lf 141302345490641) (lf 141302345490641)) (lf 3178761))) (node (node (node (lf 9740061028098481635332) (lf 3277145) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 101716168319113) (lf 7896107275837910876200) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445602264933595545760) (lf 6936642379230459625480) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1648386740367253606) (lf 9445669802431304302624) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 7822230220957885309060) (lf 94568469331996) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11142328850567594852390) (lf 9372062987713613070400) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327403610133) (lf 5903624713299868942348) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443547861) (lf 7674692308155511570480) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537050976269) (lf 7895909108658213191704) (lf 33537050976269) (lf 33537050976269)) (node (lf 2023609) (lf 990890333708189708) (lf 2023609) (lf 2023609)) (node (lf 1135028616763703452) (lf 936825695555420172) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445881518900173848766) (lf 999913473734066256) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123708011454623) (lf 9150611964845915668504) (lf 123708011454623) (lf 123708011454623)) (node (lf 95507501207548606221221916) (lf 990895284127760444) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15369789603) (lf 1071938082557493268) (lf 15369789603) (lf 15369789603)) (lf 3326229))) (node (node (node (lf 95118293049477) (lf 3359079) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167038635) (lf 7084387488397454164012) (lf 129205167038635) (lf 129205167038635)) (node (lf 118210990497927) (lf 6493974564656153624584) (lf 118210990497927) (lf 118210990497927)) (node (lf 70926084202605) (lf 765702103854563364) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 88520954929301) (lf 139649252048936) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737416622121) (lf 9150548947436481200212) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951430) (lf 6493974566855176880140) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283577) (lf 96764271722544) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914654638221) (lf 9150341748868272947224) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526453) (lf 1071955127537877012) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 6936669407425293664276) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889394241) (lf 1071977664976093276) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6644129827) (lf 6862999529118679597084) (lf 6644129827) (lf 6644129827)) (node (lf 103915996946589) (lf 135802974470214) (lf 103915996946589) (lf 103915996946589)) (node (lf 1892455) (lf 7674638252865355120666) (lf 1892455) (lf 1892455)) (lf 3309861)))) (node (node (node (node (lf 872488965) (lf 3522871) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 7084324435803647606824) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819325087) (lf 120958292426844) (lf 12819325087) (lf 12819325087)) (node (lf 16175112393) (lf 1153006175593005082) (lf 16175112393) (lf 16175112393))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 9372062976718496792620) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399305) (lf 9445525674049088651272) (lf 14027399305) (lf 14027399305)) (node (lf 111830139851395718072385586) (lf 1153011673150980132) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 87421711769747) (lf 138551351017536) (lf 87421711769747) (lf 87421711769747)) (node (lf 434227) (lf 806225706286743560) (lf 434227) (lf 434227)) (node (lf 66526963769417) (lf 6494019602851450667020) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329366109) (lf 9445723861019995635772) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14966595743) (lf 8486313005409049673752) (lf 14966595743) (lf 14966595743)) (node (lf 103916399583387) (lf 806241101328810020) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010313297) (lf 765693307761541140) (lf 70925010313297) (lf 70925010313297)) (lf 9482770506746634698944))) (node (node (node (lf 1105927) (lf 3260743) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 8264979106917989695528) (lf 1384489) (lf 1384489)) (node (lf 106115557171377) (lf 7305541231908302716936) (lf 106115557171377) (lf 106115557171377)) (node (lf 16846250155) (lf 9445525687243228184608) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108257235091) (lf 95667712540696) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318390243469) (lf 9298167921729048674362) (lf 97318390243469) (lf 97318390243469)) (node (lf 16107839688) (lf 990866690986934280) (lf 16107839688) (lf 16107839688)) (node (lf 8389599349) (lf 936842186887659562) (lf 8389599349) (lf 8389599349))) (node (node (lf 15944730714125) (lf 138553901154406) (lf 15944730714125) (lf 15944730714125)) (node (lf 134702591025317) (lf 806232303625043980) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725987057693) (lf 7674692288364302270476) (lf 68725987057693) (lf 68725987057693)) (node (lf 2089087) (lf 9445732873716808532038) (lf 2089087) (lf 2089087))) (node (node (lf 35736342732825) (lf 8265096191712208519192) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064438813) (lf 936847140595564592) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890896033) (lf 8191291198819703324692) (lf 123709890896033) (lf 123709890896033)) (lf 3293449))) (node (node (node (lf 9740205152083657170950) (lf 3162463) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879653513) (lf 9150593959243499175976) (lf 11879653513) (lf 11879653513)) (node (lf 15369674953) (lf 666607518889443336) (lf 15369674953) (lf 15369674953)) (node (lf 140203907735787) (lf 1071944679627096096) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429659287) (lf 126454307012636) (lf 14429659287) (lf 14429659287)) (node (lf 131403519221931) (lf 8855401035659521736776) (lf 131403519221931) (lf 131403519221931)) (node (lf 16443482325) (lf 7674512144379207122956) (lf 16443482325) (lf 16443482325)) (node (lf 1040503) (lf 8781496952580097933360) (lf 1040503) (lf 1040503))) (node (node (lf 88521223397525) (lf 9297861658262689251352) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564839) (lf 135799082156044) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 76973062422540) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023841393) (lf 1153035862406955088) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 123708011454617) (lf 8264852999531353325596) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187741) (lf 103361341259827) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 7305631313796454940698) (lf 1876069) (lf 1876069)) (lf 3277083))) (node (node (node (lf 11544002701) (lf 3244397) (lf 11544002701) (lf 11544002701)) (node (lf 1053937981860438178) (lf 9298023798844391161900) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 126457260597382) (lf 720650714417987592) (lf 126457260597382) (lf 126457260597382)) (node (lf 62129856716849) (lf 7674692301558441803812) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 101715631349909) (lf 123156845821996) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446957) (lf 9150593984532266614870) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 8117288045344570212364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523849851) (lf 999895881548021808) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506572181645) (lf 7822194189957278826520) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953526441) (lf 891811142845382682) (lf 12953526441) (lf 12953526441)) (node (lf 1144037465621446814) (lf 6051252713483388846100) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926084087873) (lf 1153052355081388140) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 15235113123) (lf 7084387479601361141788) (lf 15235113123) (lf 15235113123)) (node (lf 7084401006900703232156) (lf 114357195964496) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16040911075) (lf 7674692296060883664922) (lf 16040911075) (lf 16040911075)) (lf 3244331))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (node (lf 29140078338083) (lf 8855301932278463594524) (lf 29140078338083) (lf 29140078338083)) (node (lf 4362592315) (lf 999913478498795600) (lf 4362592315) (lf 4362592315)) (node (lf 9076870067985174806694) (lf 891797395863027738) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1425542) (lf 3260783) (lf 1425542) (lf 1425542)) (node (lf 26941055131685) (lf 9150539918246993887276) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120453641) (lf 738665112927502344) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248952559) (lf 8191246171619522560036) (lf 17248952559) (lf 17248952559))) (node (node (lf 828750302635278484) (lf 105565196386356) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11216124835161333661736) (lf 9150666047623862812768) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 66526963769431) (lf 6272631652368769122316) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599003) (lf 8191246184813662093372) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939732) (lf 9150359763266782461976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9150449853405299277976) (lf 98416626335770) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329693) (lf 8117288049742616723476) (lf 70925010329693) (lf 70925010329693)) (lf 141304224751857))) (node (node (node (lf 2483200005) (lf 3195197) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 9371720700947792756776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 1153057309192093790) (lf 1581121) (lf 1581121)) (node (lf 16712081609) (lf 6494019613846566944800) (lf 16712081609) (lf 16712081609))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 33538124849165) (lf 8264979113515059462196) (lf 33538124849165) (lf 33538124849165)) (node (lf 761937) (lf 9445579717244617195528) (lf 761937) (lf 761937)) (node (lf 2007219) (lf 1153011673151143972) (lf 2007219) (lf 2007219))) (node (node (lf 102815008776339) (lf 138551887888456) (lf 102815008776339) (lf 102815008776339)) (node (lf 1532083) (lf 891811141637423112) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 765688909715030028) (lf 14967087323) (lf 14967087323)) (node (lf 114852565098911132447113276) (lf 936857580050448454) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122608365592731) (lf 8264979098121896673304) (lf 122608365592731) (lf 122608365592731)) (node (lf 9224227824150620029098) (lf 98417297424420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 70925010280481) (lf 9445525680646158417940) (lf 70925010280481) (lf 70925010280481)) (lf 3227907))) (node (node (node (lf 13355786375) (lf 3244369) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824421) (lf 7379562412976084877352) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197728417) (lf 630578721870413832) (lf 141300197728417) (lf 141300197728417)) (node (lf 7584194605) (lf 891800693055733792) (lf 7584194605) (lf 7584194605))) (node (node (lf 117110136316053) (lf 116558433779736) (lf 117110136316053) (lf 117110136316053)) (node (lf 846773498580123788) (lf 9150593972437638709312) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14295916691) (lf 8781641045777941495816) (lf 14295916691) (lf 14295916691)) (node (lf 7852564533) (lf 9445669807928862441514) (lf 7852564533) (lf 7852564533))) (node (node (lf 51131384569883) (lf 139654620758136) (lf 51131384569883) (lf 51131384569883)) (node (lf 9002839869819446395028) (lf 891811141905858572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103322218709) (lf 7674737324360576057356) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358887647) (lf 114356457766992) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625756967207516225564) (lf 8855401009271242670104) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311925) (lf 135801498075184) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564941984) (lf 999880487445659668) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260685))) (node (node (node (lf 900803497552822404) (lf 3342687) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1342097980676988962) (lf 9372080988917983051816) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 125358554284164) (lf 7305604282303086018568) (lf 125358554284164) (lf 125358554284164)) (node (lf 140203773452463) (lf 999887085454999584) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429642887) (lf 98967321215016) (lf 14429642887) (lf 14429642887)) (node (lf 12819226795) (lf 9150666034429723279432) (lf 12819226795) (lf 12819226795)) (node (lf 48934106587207) (lf 6493947545257412608012) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023655) (lf 936845485422542896) (lf 2023655) (lf 2023655))) (node (node (lf 121506572230805) (lf 6862945483724127797272) (lf 121506572230805) (lf 121506572230805)) (node (lf 2023575) (lf 936847138716516372) (lf 2023575) (lf 2023575)) (node (lf 1576329145255452702) (lf 9445723834631716569100) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 70927023743073) (lf 122053039210584) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1008911880453079192) (lf 9297915703657241051164) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100906021037) (lf 1153057306910392380) (lf 139100906021037) (lf 139100906021037)) (node (lf 1603345246266892324) (lf 6272631660065350516762) (lf 1603345246266892324) (lf 1603345246266892324)) (lf 3244321)))) (node (node (node (node (lf 1106053) (lf 3309873) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 7084306415907579953182) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228243487) (lf 1071971072536854608) (lf 4228243487) (lf 4228243487)) (node (lf 15504023721) (lf 936833392136814618) (lf 15504023721) (lf 15504023721))) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 33538124898341) (lf 8855446056262632734764) (lf 33538124898341) (lf 33538124898341)) (node (lf 1477229061658451976) (lf 8117333079141820743688) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 141303419363505) (lf 8117504231320823922724) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (node (lf 106114751766697) (lf 9372063005305799114848) (lf 106114751766697) (lf 106114751766697)) (node (lf 66526426882073) (lf 7674584201973245181964) (lf 66526426882073) (lf 66526426882073)) (node (lf 17114816699) (lf 8191291220809935880252) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 6862999526919656341528) (lf 1302559) (lf 1302559)) (node (lf 67624059232299) (lf 846775146974248992) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332690018337) (lf 6493992585651732906004) (lf 53332690018337) (lf 53332690018337)) (lf 141304224555201))) (node (node (node (lf 1122437) (lf 3326269) (lf 1122437) (lf 1122437)) (node (lf 6912598055) (lf 7379508369780556333096) (lf 6912598055) (lf 6912598055)) (node (lf 35737953509409) (lf 5460866824533992112136) (lf 35737953509409) (lf 35737953509409)) (node (lf 1117024664420122792) (lf 8117333092335960277024) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 46732801187861) (lf 3383707) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390292645) (lf 9298023803242437673012) (lf 97318390292645) (lf 97318390292645)) (node (lf 761869) (lf 891787500258377736) (lf 761869) (lf 761869)) (node (lf 2056419) (lf 792727000153718826) (lf 2056419) (lf 2056419))) (node (node (lf 981886983818403986) (lf 136353804124246) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339638464533) (lf 1112510063367127048) (lf 31339638464533) (lf 31339638464533)) (node (lf 14967070931) (lf 7674638245168773726220) (lf 14967070931) (lf 14967070931)) (node (lf 141304224522429) (lf 8781587036667273412678) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1318945) (lf 8265006119719660945432) (lf 1318945) (lf 1318945)) (node (lf 35738222026805) (lf 891811143919124522) (lf 35738222026805) (lf 35738222026805)) (node (lf 123710025212113) (lf 846758101054357524) (lf 123710025212113) (lf 123710025212113)) (lf 3326211))) (node (node (node (lf 13355901063) (lf 3539287) (lf 13355901063) (lf 13355901063)) (node (lf 11342766217) (lf 9150449844055423057960) (lf 11342766217) (lf 11342766217)) (node (lf 141300197630113) (lf 5903624711100845686792) (lf 141300197630113) (lf 141300197630113)) (node (lf 1957999) (lf 8191291205416773091360) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309074) (lf 136349643374616) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941189349415) (lf 9298239982621621616704) (lf 26941189349415) (lf 26941189349415)) (node (lf 981902380739747986) (lf 1071931485487726600) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16980549861) (lf 999892583013138474) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537319477261) (lf 6641530511643681980440) (lf 33537319477261) (lf 33537319477261)) (node (lf 1564857) (lf 1112503466565697548) (lf 1564857) (lf 1564857)) (node (lf 1135030266232520916) (lf 936825694213242892) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9445881521099734106334) (lf 990906274479308880) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 106113677910173) (lf 8855446045267516456984) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570810925) (lf 936852088599216188) (lf 68723570810925) (lf 68723570810925)) (node (lf 6913040483) (lf 990873289130475540) (lf 6913040483) (lf 6913040483)) (lf 3227925))) (node (node (node (lf 900812294652502148) (lf 3514795) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 102816082665643) (lf 8264952087519248678956) (lf 102816082665643) (lf 102816082665643)) (node (lf 1468229559387750471) (lf 8191047997842755108872) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1144046262788341934) (lf 6494019616045590200356) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 48930482233365) (lf 123156577386536) (lf 48930482233365) (lf 48930482233365)) (node (lf 8781505959783715651750) (lf 9372062992111659581512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609976631495) (lf 693631315676971020) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466033208) (lf 8781587024572645507120) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88521223348365) (lf 8264898033328603856920) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120639541) (lf 1112510064172433428) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862815) (lf 1152998479011610636) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889590849) (lf 1153052355081388120) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 2885984291) (lf 7084324429206577840156) (lf 2885984291) (lf 2885984291)) (node (lf 106115557073053) (lf 990900781685899334) (lf 106115557073053) (lf 106115557073053)) (node (lf 2007269) (lf 738675008532152346) (lf 2007269) (lf 2007269)) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 9371720695450234617886) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 12953575583) (lf 12013371480) (lf 12953575583) (lf 12953575583)) (node (lf 16711999657) (lf 990876587665358874) (lf 16711999657) (lf 16711999657))) (node (node (lf 5570256915) (lf 3375481) (lf 5570256915) (lf 5570256915)) (node (lf 59927477723179) (lf 9150666019036560490540) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027399367) (lf 792708307113869320) (lf 14027399367) (lf 14027399367)) (node (lf 141303419117745) (lf 9445669804630327558180) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1270031589472165906) (lf 138550948364346) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1080969475564880044) (lf 9372081032898448162936) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526426865737) (lf 738667311950757900) (lf 66526426865737) (lf 66526426865737)) (node (lf 70926889492573) (lf 103361341489212) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122606352326811) (lf 7896017195049270280216) (lf 122606352326811) (lf 122606352326811)) (node (lf 94905178124558541550665754) (lf 98417028988960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800657) (lf 738671709997269012) (lf 53332555800657) (lf 53332555800657)) (lf 141303419248833))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 15503515811) (lf 9297969753449839362088) (lf 15503515811) (lf 15503515811)) (node (lf 106115691421857) (lf 6272523563778688778248) (lf 106115691421857) (lf 106115691421857)) (node (lf 16846282987) (lf 7674638256163890004000) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980840614172431630340) (lf 86871619387416) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 95119232770189) (lf 9298239976024551850036) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353737) (lf 936823496532164616) (lf 132506252353737) (lf 132506252353737)) (node (lf 1859763) (lf 7674737340853250474026) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 139653010145376) (lf 18143888236557) (lf 18143888236557)) (node (lf 93091568025198314593337364) (lf 1071955126732570632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846119067) (lf 792710507479302156) (lf 16846119067) (lf 16846119067)) (node (lf 1153060609606779068) (lf 990900776921169990) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 35736342749209) (lf 8855337958876459368472) (lf 35736342749209) (lf 35736342749209)) (node (lf 33539064504365) (lf 1071955129014272042) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025113761) (lf 891794097328144404) (lf 123710025113761) (lf 123710025113761)) (lf 3211529))) (node (node (node (lf 9740205143286557491204) (lf 3178845) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416524453) (lf 9150485872852442087464) (lf 12416524453) (lf 12416524453)) (node (lf 9445602264933595480224) (lf 7305577260705321746440) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1648379043718676526) (lf 990879885126467616) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 10268893331) (lf 105563585773596) (lf 10268893331) (lf 10268893331)) (node (lf 97318524510375) (lf 9372081002112122585152) (lf 97318524510375) (lf 97318524510375)) (node (lf 14832804051) (lf 6051198665889813790732) (lf 14832804051) (lf 14832804051)) (node (lf 16443547829) (lf 846773492874969136) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237020685) (lf 8264843990133075312664) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564851) (lf 1112510063635562508) (lf 1564851) (lf 1564851)) (node (lf 1135030266232471708) (lf 8781587004781436207116) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9408965512754617893054) (lf 8781650092559614853200) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 106113677893785) (lf 9150666008041444212760) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899919622172) (lf 1112510066856788028) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772475619) (lf 1153002877058121748) (lf 15772475619) (lf 15772475619)) (lf 3162395))) (node (node (node (lf 94568470126724) (lf 3457383) (lf 94568470126724) (lf 94568470126724)) (node (lf 102816082649251) (lf 8265006130714777223212) (lf 102816082649251) (lf 102816082649251)) (node (lf 127008023044231) (lf 6936696422425988169736) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129856946225) (lf 6936768495413189017636) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 84122774184073) (lf 98967589650476) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695688745) (lf 9150593983432754987092) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951382) (lf 7305631306099873546252) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018041) (lf 1153018270220746800) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506840682637) (lf 6641602569237720039448) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622761) (lf 806232304564568090) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621479638) (lf 7674539170375017906196) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70926621089889) (lf 1153042459476721756) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 11476967587) (lf 7084360458003596869660) (lf 11476967587) (lf 11476967587)) (node (lf 139100905971885) (lf 1071965574978715718) (lf 139100905971885) (lf 139100905971885)) (node (lf 61029808365639) (lf 8117360110635189665818) (lf 61029808365639) (lf 61029808365639)) (lf 3375401)))) (node (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 125905692598437) (lf 7379472340983537303592) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325179) (lf 135804450865244) (lf 17114325179) (lf 17114325179)) (node (lf 16175112361) (lf 7674584212968361459744) (lf 16175112361) (lf 16175112361))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 59926672416805) (lf 9372080991117006307372) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646729) (lf 7674692286165279014920) (lf 1646729) (lf 1646729)) (node (lf 2023669) (lf 990882085223497764) (lf 2023669) (lf 2023669))) (node (node (lf 102815008792731) (lf 139650862661696) (lf 102815008792731) (lf 102815008792731)) (node (lf 483379) (lf 806229004821676040) (lf 483379) (lf 483379)) (node (lf 53332287234073) (lf 6936741460621285212172) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727329366077) (lf 999902478617788476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 122608365609119) (lf 8855247886883911794712) (lf 122608365609119) (lf 122608365609119)) (node (lf 138001394393259) (lf 846775147242684452) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555735073) (lf 6936768486617095995412) (lf 53332555735073) (lf 53332555735073)) (lf 9482770504547611443392))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 22542605918217) (lf 8412553059507934543912) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115557171361) (lf 7674476113383164837896) (lf 106115557171361) (lf 106115557171361)) (node (lf 1126030764498763946) (lf 7674692299359418548256) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 117108525670547) (lf 98966247473176) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915728511117) (lf 9371846814931498893376) (lf 103915728511117) (lf 103915728511117)) (node (lf 16107962577) (lf 999873890375893000) (lf 16107962577) (lf 16107962577)) (node (lf 8121131109) (lf 8117504234619358806058) (lf 8121131109) (lf 8121131109))) (node (node (lf 33537051025429) (lf 136355548954736) (lf 33537051025429) (lf 33537051025429)) (node (lf 134702859460773) (lf 806234502648332300) (lf 134702859460773) (lf 134702859460773)) (node (lf 12839492374438441811996) (lf 8117414146134136815628) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70927023726687) (lf 1071965570348187718) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53330676293657) (lf 8855392002071987912728) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860077) (lf 1112503468981616688) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345474209) (lf 936830093601931284) (lf 141302345474209) (lf 141302345474209)) (lf 3326217))) (node (node (node (lf 9740205152083657170948) (lf 3211615) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12416524425) (lf 9298167911833444024360) (lf 12416524425) (lf 12416524425)) (node (lf 15369674885) (lf 8781316786604770230280) (lf 15369674885) (lf 15369674885)) (node (lf 132507192090799) (lf 1153009474127724576) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546515) (lf 117658348077086) (lf 10671546515) (lf 10671546515)) (node (lf 11879702695) (lf 9150548940839411433544) (lf 11879702695) (lf 11879702695)) (node (lf 14832803989) (lf 666609716570521612) (lf 14832803989) (lf 14832803989)) (node (lf 974951) (lf 9445579739234849751088) (lf 974951) (lf 974951))) (node (node (lf 88521223397517) (lf 9371648634557661675544) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564823) (lf 1071955127001006092) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 1152998479011446796) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023841345) (lf 999920069864292440) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 864779649745649816) (lf 6641584557038233780252) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472891) (lf 103366106382396) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162520101) (lf 7674566195271317061658) (lf 59930162520101) (lf 59930162520101)) (lf 3293467))) (node (node (node (lf 94568470126724) (lf 3309933) (lf 94568470126724) (lf 94568470126724)) (node (lf 1053944579064430763) (lf 9371810775139363586092) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1035945575462789254) (lf 8781370829800298774536) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 70926084186193) (lf 846766897147379748) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 101715094446217) (lf 131952938975276) (lf 101715094446217) (lf 101715094446217)) (node (lf 62126769446953) (lf 9371954913417183887446) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348821) (lf 8191075021639542636556) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615675) (lf 9445732861622180626480) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730837) (lf 7895981166252251250712) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953526425) (lf 936833390257528858) (lf 12953526425) (lf 12953526425)) (node (lf 1144036915530088606) (lf 6272613642368306118676) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 116061638510497148122693696)) (node (node (lf 8338730055520019054755) (lf 8264979100320919928860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9298023808194401697964) (lf 135803645395024) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007367) (lf 8117414153830718210074) (lf 15504007367) (lf 15504007367)) (lf 3260715))))))
set_option maxRecDepth 524288 in
private def p28027 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20d440e50518f3a41443cf47d9914a1f62848c2e921491fa684887e8a1bf437c0a381531bbd437e72681391c151bce37987a0a1bb08b483982c6a19f14cc0d290ce97af1edc3e1c8a50f852f565ea8bd706d1436e21890d98e2e247286bc03f003a4356079848900ad434e01d84649f0f0c9c7c350d18a4e1542867c12b219b005404250cb832a40aa864c70d0ea53ea67d48306a18f299452f876314cd0b9e1738368a18b0dfc840810aa18701040158064a1831edc02b50bf86fe420408143a9864e10741d450bd81e6015a85dc721123942e62da8ff69233247c48c876312353f8e3748fe2a0a7414c04450b7864e0ea285ac38d1c6142ce2d08ac889f31ba427c47d78fae02cc45187caa16310ac1eb50af89861aea856c6a50e6942ae2f88468a14f1a1c85350a98dee0da2853c6f70f31429631c866ca14700c40b1809b01a54286709838d1d8d4176174863920b9427e09c8ceaa13b3e24412509b8112426633284a4a12f127c80250958272052c6bb5093a10e016a848c8890f75423e06c9002a11b03cc02e508b8b1e03cc0e150898166421e3db87cd914a1f3202fc7b700b5017602f800100b9421624d906ca10703a40f3508186be114283fc3070f731ee444a880aa0f341e42a7507d89ba135c830507b8f8e40f40e5507989ba41de26b90629fcb1ba47f2489b8d1212e23e7c8950f9d21ae44d886aa0eb40742bc80850986012427c507383ee08a2838c63b094941be31e863b0d7541b634884b8a0d71f5c45187e2a0d301040434ff18a4e3fc2833c041005201a2832c84b0fd720c43f55063894a418631b86350d75417e38d8f36a0bb0a0c00b808aa0b70b1c4f7505981da007c82bc09101613f7629390331fba15ea82ac5bd09751d363a6857aa0a7197c25250518d921ce2827c033056e01fa826c709074d412e2c780f3039541260fb8222904f22944134ff394860ebc51b47f980b63fcc3fc504786fe1142822c5c11fed03ee07d8066a08709046865041856e3eda415c889105540fe34387430cd940f644487e8a0771fe4451880690b3229442c50398c72129281bd021001e021281ac5270af540ce29387470b6215ea818c2e90c723f32817c6d10e6940b601a85f108c940ae04d873aa053010404250278c720a0a812c09b204714cc095502182ee01e280fc80f1091407637486e50afd406e37486e50aed40661968228a02f007402c47dd91121f7280ac68f0cd9404e017806aa0230ad4807c1f7044d10ee21d844d06d1396619583290035165e72c85970b4a398272ccf5f0b3e3962806c10100cd402e300849308f9203e432880ea01306742bc5007a00e40242c585971ee540268038f530b063d62803c58d0b4616647a650058072137c231500380d2019c1c18106a00306640cd83689fff00bc232487f90ca21fa7fec4a30af1197632e84a49ff7038427b48198dca107c40c47538dca1d4a1f3c3e70e121cd27fcc09b00350e9619383a49fef1a3425f417182f205c42714ff589b61aea7f9c8a30f693fc62d98552874b10741d246f98dc61be27f7c7c500b23f7e44a87b89f330df403248ad9fbe22b243dc8a510f520ce3718f98866f20cc19b4fed8186041a1cbc31f072d22be45788ac9fd70d7c22c4fe983b6115a400c865100209a27f3c4ab1de13f960728fe3898613e244ec4b11e05205644e8814903f22bc40f4fe190260cda7c9c2911d251fde34286810cf63d6a122c24506963e4c3fb481782b233b23d8c7b1102d0cde18e83369fbf22bc44b489b913a226a1a4c32506913f7638187349fb70c941ba83449027204c44c4fd9828233926d5c7c3114a1f926bacd75028a36aa43bc88f10ed20ce41988139152204a40cc70f0ea51ece3d98819069521d645788749ae705446b94fd78dae0d1a7eac145026e361a1a1c32506850d1e19283469fa705e439a4d1d9fa23abc1558d1c9fa30a441498d369d530ab47544395863e0e52737ce7b1a120a647374fcf8e061d427e6c1f704f93f2e4c3851312f91f4644487d08e7714b40954341864a0d0239bc73b0d421cda7e4c9e3145a0ee451c4fc78dd2037426184f69f8b0c9c1d24fc38da21ce222dca4f1492144c525410d8d421ac42714105821a0d4c082445788b60d3c22b4b0b95962c2c3bc8b0e96232b34588875f16253f060b984df0aa13efe0bb8fbd806a01e27ddc16f08953ee6061844b806201e221cc44b08720da27dbc03300f53ed6018817d00f13ece01a84649f6300d403d49c193820d7c3aa4faf86fa0e0c0f34fad81ba042a4e0c6e509ee1ac43a749bd937a27044e484ff13a126f67d589c30a0226f27d5c5070a2626ea2bac0e50aea109427b86b10ea53ea63e188a5101108ce042808700d2019c0728421070608ca7d3c8a30ff13e9615e807a8d9f1b3c35d47ad8f5a20023fac8650fe93e8e29786ba8ff722943fd4fa18a6612927cfc68909793e7601f80589f370b441334f998d921be212ec25d00d1224645488909f2f1fb441bc8a3106d3e563f788a50f6d20461a588111f2722bc40c4f918c0211f27c7c0ed03853e363fc88a30f813e2e07c83689f13228c3eb47f1912a1fc2436c86f10d908ce373823306d13e1e20f870f07513e1611d86069f07037427b4f8184b609341b4443386da0ebc2194f7f8b9e17ea10ec219043a006a375c6db0dd5) (q (ReplayFast.packedGroup 6 0x43dc01a8bcf038a2f4464fc047092a08ce23d823308f92f4687b91b31b52327c00f8d3d1c7e43dc01a81c51e1603bc5e78bd11bfa024473e8fb308c6134426e84d701661f2c7c4918b1e1e149c25285d30d7618f4026847b08fa13cc052801b046e17c40ff4e7d892607160e290f7006a34f40209029093e13fa3d5c58f09d21f648a244ffa11e019a13ac51109fe11c20e2cf0521ee00d46d48d3d1c7e327c00f80ed038a37f40b5852d00fe1294785834b0f7640f48cd873b025a005413a8711234e022a0e2cc9f1a7a38fc0e28ed51e0a00fc6d480ed003e43dc01a80911e1604141a584890f6e1ed43e688370166134423184690c4217c43128e7d048211c42808974838b3c1464f803f1b52007c87b80351a7a38fc0e28dfd02d614b403f8285057a0acc73e8eb103de3c2c1a587b70ff61e94135808d071204ba0e2cf05193e00fc69e8e3f1b5203b400f90f7006a2f3c5e880911f4a01ec73e828505663ac40f7800d0f4a1eac3e887dd207a20e43d680b30162462c8c484d1065a3c3c7858105010e0224231846909120124025818f035618841b48f81070e11c421384ff038946de2ee87150c9946d62f88228a36705ac7de51b18fba00328d7c495200946b62748a88a3570da407f90c2a353039427d50e3849e438a87fc08521fe021a42dc37906891f563ea885aa34f106c1d351a580320234114832d0161468e17582ed06d10b9e17282e6a34306a40d58368a1ff108487f519f899613e28cec167013604ba8cdcd3d1c7e063c0d281c30b1e3c3a81fc34b007e13a481f5199825e465e38883a6a32b149c2a744f189e2133a8c9c4ef099d464629384a4a31f023400580d3065a08528c6c34f0359462e0c98116a3130b3416d82671d61461e024804b06d143ae0d190eaa30b026c7d58555025e068c4185183883e1c3c1d35181a0d6070a8bfc017045145f63a385cca2f72f5c1a5517589a645d28bcc105116945de04880b2a2eb03bc0595173820a23128b8c1fd0bb545be27291530d7545b60768056a2d708c41775169806a01fa8b3c7ad0f550e461c8839304ad45060f79140a2cb1b341bd86f8a2c706748145161a1de457e8009028a2bb1b641a1515b8dae0d228acc52d0949455e274847081ab0354106515585d20a0a1d1c537074604ba8a9c09d099d454600c8226a29f139423840d5865a033e06a8011019d453629a86baa297229417190ef033606648008f8108920c628a4c13d2231451e3d687d2a28b217c2b2514385d2021a890c02f22413e3601281ef00e63e347cd51418f5a099a89fc377068944f61bb86d906891d5e3818756a277107c3878756a273013416d8086a26f43a42525135810a01241b45133898613da898c2851f613e2e0808f8aa25f1e9c3ed8114a25b106c85b512b8aca44a6431883ca24f13440595125906e1ed2891c03101a5131e26380a4a24312540238066a02f1d1c2bb4fd58122050408b4d3da02e34f47de90171a7a3c440bb8fd4a23f1c4c1d4511d86d2446e06f80e3003544660488116a22f07bc13351158c0211e2889c027042e02e42ee84d108d14446023801aa21f118c0338fc708f5432e2748996a09b033436b822106f20d0a81fc7b5106e11c27eac4ad1e190dc61b880648bd707e42f545f38bda17cc35d4fd18122046a7d5c09b02553dfe01c84df08d12706171808691533e0418c48a78926401207ac0f501fa0da22f5c5eb0bfa176a452c2e30111228e026808a912b14a429585ed0d75224e026900a911f01340424245803a0912119c0410465222631b903e91070a1c7e8486f827a3f5241ac6e513811d062908faa8de31b7c7bf45fb8dbe17ea276c6e109d91b6e36d86f08ddb1b6c37646ef8db61bba36ec6dd0e810cd618e83348867101c219415d82ba432a418c3272099208e41a8822900b20d440247af90621eba417c831105d200e41888028fc320c43f047d590621f523d2c8a50f491fbe45287ee908321bc4204873911e21ca432c8a9114d20b6432882c90ab222442a47a7912a1e9a429c89510a520ee44a883a8f47228c3d1485d9146220a3d4c8a310b91a76449869c801b1ea400647a58f4a00323d7c7af00191eae3d5800c8f4f1e9c00647a38f460032886c15f00f13fee2658ffa9f9f1b947e745758dca15d23a7c6e50e9d0eae19383aa8eaf1b943ab47518dca1d421d3c327074d1d563728754814b0cac0524345864a0d127c2c6e71f09181e373860683ff0ca40ff4f838dd23e0a27ac6e909e913f637484fc89ef1ba427b44fb8dd213ea885c2db032a0222884c6590ace221e44388639112218a883c2af1f9944161298226a20700ec26e91018be611a2874c52b21d143ee15790faa1ff0b7c1b4488b90ca222a87ec5e90bde1aea87dc2db03ee09ec7e6863d0752022287cc73f0cb1402629385b3201143de80b8d3c86e3010c1b8501789623c421b8c04506d1091680b805706e2091287ac01f01e2015a879c1770f7f00a403c406f90621efa036c06d001e01ba878c63905ba09f286ac5bb097d224601f9016903703cc2cd81ca869700fc86a425786961a74448881a845b095c1b44225845a004c11250ef80960bac04350ed898a14e2875c1a106d143a629486baa1cf0014872c00900a9438e12f8368a13f438c0a7909ea1c733e40a18ddea1c31eb43ef481d8696) (ReplayFast.packedGroup 6 0x5ec03f529583fe006a938c04d24e14a4e008812ea5230e34135528f80821efc0e6808287ab04540db83d4a51b0b8c901528ba19e172a944c18f084e071a446c80311193f4e2a785510d4a1ac47e9528780b6421c058528584f600640975283801e01ea940c02900f549fe3ef87ad04d501de0ba82bf00ed49f61c68147023549ee0b587bea4f30ddc1a0527782ea01da7e6c2b51f9949d60268f90a4e705948125109810a021c0c782cd221149c6424884311161ea42b38563031e13940458481059a17d432d526f805e119a936c3f10e6d0cfe113822503f20cfc35d526b88520c1a895c489007e13a48958470a4d3053c03942659f123e9c08c826523cb063c8f25267808213fc8145265893e3ffa378c49108c108be11786f0a4c700fc23952618b5e12ea92fc4310b4e072a32ec70b0cb9497604281e70092012c21d525b8922118a92cc0a3099d49462d2848b01e6494425a5257833a223a8ecc16b23b12aae0d28130940712ac6ae438f8956311a12bc38f04ad26ae01a84688157280c4d580ab1555476e8ed84b4955702a455552558d0a12d24d5c9ab12a5253e198894ea4a712ac68049ab932202bc4d55251a3b60172927c04d08f549361bf8454a49700fc8ab517f801e45fa924c2710949491e00c8228a48b0ec44834a0392a627dc0568a02a48705541538072a483151c3688732a47f15bc2128754a47b060403f40c588fa13e205ec0c5017a006a91dc5f3247300ec2344aa587920f341de8aa494d329a453a89eb075e27ba53aca6907660ee45354a6993da29a41e28a74a46f0a541508ea91d5d45c6193832522e148d64e88d36a43f487c69646f38e5a1bca754c2991d512b7e0638ade81af036c06b801aa46705cc26f803901a51986330847ca2470c941959122a46312a4599522f82f248b63978556a2e305e4223872f080117f62f485fd22e148ae2548d36a4531f0c0394ae580462b92913c0e1003548962548d5c9cef12a46b44afd89461a1c2fe866a95cb452409e87dd0f8e01ca56fc6d9068d26f64de8d2a95b70ab41558e7693a3274476d82a71cf52746150829d1cfd272614d8d169373108420e9026936727244d989d1136a141c4dc49d18a1e142457249b393922b6c4d9852115bd27264e88afd138614744e44afd8a46147c57e49d18a0a142c28689d090d322bc4344d0b854a0a7c1518d0aa44726244c2864113053c463608f1095ef1ec44554af58dce1b943344af3894601fc0098280937b0aa46844741809e11f2281c4a916e102664de80990e8214242818af68e832bd428a8afc8133146c3a0850f15e500de01b80cf019a0c9404c522189623d1a90fcd3509d234c280ac7472029038e07180d900cd47fe09791ff025548760c082bf00f9200640087dea437058439d41978a66065c2bc4c9f805e327a73ec02f1cf907a601a846281fb03f422481e8a43306540425217807e11c290ac39d025d484e35f86eaa42314cc096520f8036396411a83688e0f1c1438384a4a41b0bb40cd8088a4170b4413452098932011c7c8520782ee1542883c639220d48162de84be8ddf1b0437750b7882642da901c04d010d3f3e3c184230cc63f3a32ec65d0ea11c0e3818752a217125c23084630c12003c23e5105807607dc2f8910485670acc7d850fba21643ea7d2c0331f4948067fe8577084a1d42117c1f3045e099a76aced51f5547fe20e8830a2971a2c8a551f58a4e15e28ecc52d0aa145b6251855083eb07140fa84a919494066024843897bb16c480b44eb806205f403f44e7803e45b20fad01923ea120c0e284a709523c240fa8fb51e3513562708ff483eb071478b85a503ea007c6d741f5807e0d2c3db87b50f7620dc81e84710dc213ac2738f1b01e63acc7de8bdd1b5e1f643e6813302d647640e580b30162380c3d284d506da046c0fa81f3072147f60b18faaa3f73f7c1a551f5a032071425384a923ea390a8fcc38923ef14b409751f59f7e3c6a8f9c6e30c5d47c623882750a1202ca8f7c19d010947b62558d2aa3d71ad431f51e989a242ae01d90aaa3cb0b340445019a3ca071205bd019016d479e26b86baa3cb12a48f1c4ab1a8547860f787a4a3bf03c405951dd889e0c6a8eccdaf1e3602448ec51db80de212a8ecc16b1c05475e3a3857ca3ab07bc10851d39076211a8e8c4ab038947264e0804b2391473e25481c4a39b454c83051cb833a22928e4c8a505c640042248251062117462e8847ca38f16c42a951c5826601e28ccd1990949470e2aa87050c7d4556231847b09ae13da812c1a52049413601a904c84431b5c11050f78c7245520e2d0f7038a47060998fbca37f0954124821d013302641b451bd892640b20e2d0f7038a3ef281fc3a70e2212925e7c489207d06a60d48084838b43dc0e2817d179d46ee0038054a37314c48d3c63d0949413604d90a3209a01fa110c2210685466e814842120d1465e0d59028a3130a3413351458c723e82119c0470465443e0058266a11f05ac03c4f1186de1bb2786cf0d01653c3e2a985510da21c1435d4f0d800e015a785c09123153c16387841f0ea13b5620e812e9d631ea42b24e7d808212548874e3f834a40a26fec855107936a626184e29a7b061c7de4bd1806a2f44159807a97a3069429980850112129400a82e1232e04c20e2c1c5179f3c342568f10838b))) (q (q (ReplayFast.packedGroup 6 0x4e660a580b2a72f03cc0768db8a6af03bc9ab5395a07a20329c9c4e5242d4a9e0a392a6a72312949c7c71107554e3609c932f871a4cba9c5c13f1fa14e260be8550a6e70b349b9538780620ae494b4fad928e034c06683791f594e16214889ea6ab0b449aa51c78a4e471a9c1c18f02314e063008480a6ff0fdc069500f80660adc807537d8b62153a9bdc17d0aa9227e1688289060921de43b889e90eb15b42e5433983ee0ad419c822a90e321d443846718dca1b9c17486390ce14de61af836305dd4dde20b83ef08a14dd63a385b10f3d20064008114a6e70a1c88b537183020b0a9b7c72f0b62155a9b6c165025d4dae2748564a6d303641b4412781be049a9b3c293222d165e2c98596a6cb106c177535585124d529b1c5a509694ace0d292b2a60f0ba483450cd834a433409842f78f5a1fd48ea82f7222d22064178880a1471fd423acfdf260d0d0e85181630a5a13ac23a8342a6c3002c05c535f85da06ac045535d886216540e3424b865a02ea116c24b04594d6e0b593598a5a15529abc14b03951f5e0768f0b026a02443eb5293851204e41c6920b21c24cba2b2c1930ac92bce15c839d02d22bcc949807ea6ab10a41c6830525a2201a98fc16b0a5a04b28bbc533263d107644791772405049e20e812703594d4e2188306a6a31cb487452a58a5a4a928cec52d23394d3e0a781551b09378e020802d1cb135ce1708089082e0c5a437c86f1ae605240ab8de29ae721bc6b98d78a2a300448a8534d852a0a9c738534b831a4c7c0c441a9809206a29a4c1a5268f022c00a8130a68b110c20250ff809643fa9a1c2e101114d06026888f033243fa99fc6e70dd20134240533d832a04b299dc14302aa313299cc2e10336020a99bc44904b60c6a99ac5850b3a39a2999cc5918d23c2c65a53319be23c2c760532184a24c82997c19302314cb61958327025d4cae2c985a91ee54ca60d28084a64f05840ca90cd0e75453629b914c81f7010407d512d850244b413e52a5a056059c952532583464662991c19d01114c8619c8224a63f026c0985135a00244d298ec6e901ca0da28f9c6e723e54c6e3d187b481ef03dc861527d81b2041a83ac88f20e92a96144927c94eb2a9453a504da09a26aa7c6c28b1f19204e1b78812833f16e40cf5269803a49a291bc3ad246d2b6e1528ada9d530a9475452c7881a4b1a2fec63b0bf948be2df922ea20b0abc88246ef86de1bba98cc1411fa13fee0d58423011503261f580c895bf0de456f494981ba3f8a2f5c6350bd5251e3748ffa923f251c48f876f12914c5e3d187b500b10c8618f8321052a09aa98ac6770cad4c4e29393118b661542006c7d100194c3e07680b0a61b122c87a502b82ce40aa985d16704d54c2624a8ffea60712747ff530186460c843d14d45890e498a1ccc52d02da155216cc2b107320b6413d41cd839a351297fc58f09d2159297ec5af097d03ee01580faa3fb187c25e517788420bba792c3850df10976017849f04b9329e2d28be581de070a0e6c1cd17ca127c65341cd97ca07346534f238fe21ff278ecbd700b920c683886ba868713ac0be8031013614b48fe90a3025e03342aa86d3083a20c41bc82b706853c2e09a8f0a9dbf058c8124eb58c7209fa740c13522ed2f9679191cf09362f9476f8be78d2a12f25f2d2ff1a8a00d4791849b25f23ecc2318e810bba17bc2f48021053e090497e8f2526063ad4791930117ce2f94252863d0d76135c78e530780aa4c160048210a6070b448ea83030fe2202a980cbe717ca43a478e52fd9a8a00d424d84631f6617bc7918be717ca1a2497e84b8a5ff351401a8f2317ce2f9433986771e4a126c25c8fb308c617bc97ecf1d25f7135c2a09062a5f3126c97b4d459e4612c46a252f78be2434a335c66b0cde109431b856f0ea54bd62ee8460a5e7124c0fa52f181da041445c52ef894e0712976c49109794bae2a084a4a23f00bc24a8462825304a488f52e9898613d2973c041205200bc24e84bb03a7074c03352e5853a01ca0e6cbe517ce00a40e687bea5c701a430f92649e3b12b478e41cd808240a48348067039a038a96ec41b1061204e96e88131e214b862e084bea20f0b7488352df8dfe1c92376c13d0282358a35fc6d9018e216a1b9c6bf06e61bb2443c40d110d4b763608334903f1b4c1a147898f120e044194397903e0e5a96dc2ab053239c296cc6c30e491d562118754a5af1bf436e52d5883619b2969cd5d095a356a968cfa704d14b3e2588e14a59b16cc0f152cb895e3712964c72f0aa54b1e38086dc910f1c042af86dc8d9b105c22a437b86f61b341a1447587ee1552064c6d901923f6a07fc0e708ea3f8a071c42100ce01a407184ff01fe08c41b4419f8e96067c2bd465b8cb6221c2b1527d871a49f4870920aa58b0e0c1b452c387de115a3bfc42b0e361dfa960c02d0672095411152bf83024a8a95ec16b00fd4aee0f78f9aa42b14b490a52b98e621aea95ac52725694ace296816d256524663138918a56f013400d52b58b5e15ea959c39d02594ac60f7826aa55f058c225526b853649aa951c03325454ab68309190a55700cc160807aa55300cc03c52a7871a49f40058264a54b068c04d9198a5470b0403f4f8f829a3e3a950c38304c14a7e39486baa53b16dc25d5119826a446294dc19d206d4a661bc8340a52f) (ReplayFast.packedGroup 6 0x10266aa823f895a3542103c4b11b7d08162588203895e3d3a02fc62f272e500408280211f26355466e8d4f040a017c099813519d6080c5e78d52840700840d292b324220d2c69083890f6e0a4c3fd92b080bf353c244803f047e1a4c6ac85a700be102467582031a420ac44a6897b130218742a589830c922622101c0910042185202fc021050a0a4c69082db250a33ac0488203040e08243d2805e8407008405892870f96080c3d1440982da4a2c4ab423f89122d2c5a7803f047e19d432286471ab2102439784450bde17a44ae837302da354c675858f032644aa11fc9b712b605b467580910f020a4c3258d2113a60b6c312823e8f0300844c282b11a4218560f787a52181102633a8d590e5e488c1588d2108120244675816d12ba19044ac440983de008401f87a50f4e20e43fe92630ca24d9a1b9d0e90b62153c3ce84d70e8a1aea11fc28512e60c4c10483eb133d0816244802119ba2d345a48d55038a052c1548331040a19cc3498d59279e169c2168719105e20a441f88b30f9e485c3c085010175081619882a9004200fc235864f0682264c4cf89770cea0b2416d898b0ca2267430692630c3218544cd8839107e25944d0820506e6190441387af047e090c44b83d9011e10243d9434186921b5c1a04f93a72e008401f9445244212c41a58bcf1b7e1edc3da8f5502921f0c3e680731f264acc70780910f46081c0585445804207147d582a700e650f63e28fdf06964882317d44328790d061bd834906820ddc31786a306a2181aa21d401288312aca1fc4a9188d50f6a1e9401196d2b960c98ae4a87b5004a1dc4b1187d449e8938460a87316a433c84b48ac713a4925873f107a218c2b1543781220e343d387fd256150d6147929087ab04cc90e816b038a31a4147833101220e3495887fd0ffe1f3c3ee882b07aa5012a19c533034a04aaa18c00d280945de0d29176a85f1c649f55325a11e14b40b58011264a1ceaa16c2bf02d201f2a15c25720ad22069e788810c994a664a6929913d5095e19881ef004e1f4c3e587f50f5a1e8c10a820d26ce09ac049808f0bbe178411f824305a6095a942c52d02da4a12188c2af062150a63978398a84f4b9ca0547ab9e16064c3d5486790ce3c2aa12c02f1cb15086a1094238952129c79b54219e5212b4796541f8952129c7b8541d9eaa12b47a6541b895a3932a0cc4ad1e85505e7de802b00ce030c0f4541582720e3493f932ea1c343847e8541380824862a08c4ad09523ca2a07c0912809242e19884e91215219e2b287e110cd49f6032835124f950360c78084a81700bc24e93bca81312a42588d0ea80f1ac439a5405804e052c19880b0a807037427d5401808209723f6c38d03de0a3c93f8fd08f530cc410a446f83de0cc414782150fda3e9c41b87a904ce11bc3298562a7cb163c4305297857e4a5a9f0c29323a9218627481930aca04e442f88610fb220ec9f28116a7a30a5c9e851ab96e62dc41b44dff8b1a44226bcc7d910be159a3f9c21501761f443f9406da53201b26bac13d1bfd30ae0a893e082b730a46158368828735d40a1815b1af103de07b91aaa7ff04dc0a48d7aa7fb2e5c5cc8368a7f71cbc9df52b98e564ae27c9d2db1f263b0a995c59f26554fe62d08f4ca7ef05446dd53f5856209f29f9c6a30c7d4fc61e389f2a69b4d340e253ef86fe041a26cc4d9013a033299dd33b18ca04f462a53ed885a169c0e353eb885a0f5a9f3d3e71d25091e128824706d14fa61ee8130a7cf0a9c0e249f9866227e29f2c00722ad08e6907823906d1014e106800700a602c2942c39d25092a4628d851515214f8e08d800b04d54a460f79290a623149c0b9931095ff13a42c6873f15fd43462d790d0a7c304dc70b53df847618ba9a7ce63028a37921f1c3e301a5298e39f8a62834f069c3a64faba69e07120b2c1651f5518ce37386e30c654f761b38355020d4f5e1928329044548560b69214a3e747cc9eb483390661be43658554a7b710f418c53d988720c629ebc229276b0c949da53d58e5e060a9e9c2dd214943c60b6873a87530ea487853d1871a09ac0058114a79f1c6421683d89e473c8c8ea43a985c6409c84882b10e1e0ea29e6c837242d4f2e31f84a4a6430aec9904311a1f6110c16d831097172e245c58368a7930b74158831290b71b5c42d447f808e11fa16bc24705ae0c429e3c7190c994f1640c84008dcb1b9433753c3864a0c9c1fe431b88860c6a9e0c6e30dca1e7a260c5c109810c6e15d831aa1ab1a4486a53bf8a5a05b42a953bd8082038e83480e3205146160b3852d230941b62dd906ca6b3059c9ac51958b5e465206ac00901a941767c3905ca29f20dc8a79008a6d7163c9b553bba776155205bc00b03d602da968c38d25a14d262999348a7771cbc2e5536f82fe4dba916c17f24594ee620d826f05dd4cf60b0852d26794ede87588a290d307e400d46dd85d2022a2d5c6dd10d216aa9dac37506d14ece14e828b1ce949de0199276883b013423e9203047610729d5d3ab22194ec6078814101654ebe1c6920aa75b067404546678cc6199c31753ab801e486219dc33b019d49de1609276a7531ba4372857ca1c7438c7c5806ca74f0674819521b832a486a9d2c26f0589415e09c80ed0662415a9d1c62b201d4e862158e54a73f05ec951539d895a3a3a9cdc677113d)) (q (ReplayFast.packedGroup 6 0x12a468b432f890e1edc3da8fdf0ff620dc4238d45095212d43288d17051e445a102c7fb106e211c88b8d450ca212d2075c0eb065e0d04102805f0c9e0e2c16d82b10962302c606833e87172ecc5d8832086830cbc0758341220a071400e84b127ce3d1c8bd9268868312c4761432f865e355219fc03902fe401426f8f7f0c3a17a42f7862521d20c4c2aa83ed25720274069432f847e017c0758d21220a343c0108b4b169e401426f8f7f090617a42f78d4f21d20d2c5e787b51aa620dc8dc916f242d0c8e27284ce81d7098c02f864f01d60c8c2588c0b181a0c84101432380be03ac131864f169e2d2c6aa823f064305fc26f8f7f0bd217bc87491c30949091607f823e81d70714075801d052a50f493440eb81d635541228d0e85a7401411f4245838a0a5c11f802100be071413184df230a353c6758243871a4ac408ad1fb0ff903ae0e2805f05e2080407f840901d6122491040ff8be23dfa075c03f003a0a5493487c90f821f143d688371fbe0c8493180570dbe17e4075824505a60e2c134408f80624a5a02fd401011e0cfc63e833f011e362402f811501fe023c19f8e251f62008401f82b3050a0afc7188e43040e37947de816b0417129c731408f81fe045402f82b304160cfc04794010427129c662408f811e129c6e7408f890e00fc076801f09ce1edc3da8fdf0f9a1fbc41b88471a8a485c25386df0bf217dc74f8ecd03de0d043d2865105a60c8c049808f096a16942c984ed109a213c439881d065e090c1068213050a178c362882f00f90d063fd81ef2262099a19fc4a90229082e07f811500be0acca00820b090e12a419f420b80be03fc08a82b3280212a4105833f9f7a3174643921d026605ac6388ca50fda3242105c33f2366365c010921d04161ff48fd8dc8867f00fc2738fdf108e50e47de803f09ce1edc3ec87cd243a11ac327816b067e03b400f921d020a23140fa833120ae22fc70e869306810cfe0b581331cea37bc73f838d1fa1082e6d78d7b1b2e50d46ce4115822a082a10ad39d1d25082e07f805f056650046c28c791c3e38ac01f801f006a3ec414282bf1ca207141038ddf211e506a103c1ef286d0456a00811518b2082c10384891b71082e6df84ad1b75081e02f811516d603fc6c98fb1057e07146df82851f7a04cc1598d99280231645b3846b0c9e05ac6bb838d25621ff43ff883b0fba20ac90b932f09ca36f40d48207285e370a103c527094a500434985b1068215dc8fa84251f0e1c2c7c0863f020a4e5c2f4898f12ce082c4d4411581fe017ca008115040e095c24180ff00be0acc00f80ed1f7a3ec40f48fb302660a1415f84d10bba071410a8e931d860cc40f787f2842b4e7419880bb0fa61fd410a81ef095a3afa103c2b32802081c6418c8d07aa3ef2103d21d038a0acc01f801f09123ef47d8816b050a3a347a38ebd17fa2fe4a158e08822b03fc02f82b3280204547de8fb102660a1415f818717a2081c12bccb3095a32da103c1c5003e03b41038e931d863d3c7aa83310b12095c2ee846f09d23d1a12bc01f135613447a380bb249620dc3e5420781da007c0e2846b0c9e4e7419884ad18023afc7a68207017613440f489ab0c3a04142e28f430682163c4cc4207807e1f2c12b88370dbe498a08ac0ff00be0acca00921d1f7a3ec4142811519060f54646411582d607140a5846b0c9e00fc00f80ed040e0cfc29384a5022a0cc4317854d09ba04141a4899313461174324899a8c5f07a44d5861d0bd204141a0863f133e1c1c32289a2822b007c01f81c51ce237ac1c680911fa21f7c3ed887f0f5a1f3c41d82690166498c90b865109a213944d581150bba4f1c74b433f81da007c01f814b067e18bc048905728621f2c0f78f89266118be198801f007e37c47068b8316fe07bc12b80bb09a226ac2ee8e09042a3e5c925433f9bd63a4478587db1076492c74642079d263b0c70781ef012250c208acdeb0122149c2d88ffd0aee063c7c381150fb6041474687cf23e2269a07fcfa500bf18bc103805f0f4e094c66e8b4b19f22d3c01d85f1220a11a426b80ff0266052c09a81c519d60aec19f83a10a5a454409740ffa1a6120c01d846909ae1344a008105187e337467c80ed0f020aec3d98527094a20a40d29329002a03fc0988951a30615fa414c1c51a4233ac0c1838d271e25423d9cd4f08d6354c27a858f09d225542a489c28f031e0466e47a78c5e081c2044781803e03b4112832d01761f443dd87808497069404542078c5e500410384b1196d081e10384890c5e4882103c62f040e1e9c00e803f00be094c076814909ce1edc3e187cd00e60a142f89239044a134412547a78c5e192a3cec533034a15e2317c4ab280250fc45984ab280204143ce8487007e03b427387b51fbe20dc42387b280bf017c3178d0f09623a4a317d4010c5e12ac61a462fa802121c08284ab19ae33c468880ed003e16941a58bcf1fbe345442384a72872344c3d38d1a80bf18bc02f8829116712ac440c4a91a0120be09980ba905350040828487004212ac3c087b51fbe20dc42384a919c6121c01f80ed0f6712a4a1c84a71ac635746b785a522ae35a43d3c5b111951e762548ce28f0300fc1a584e719bd192e2588e5080bf017c72884b119f1191e293937c8c2b064c6bc8f0a888b052c19882a90e32220202fc05f040a) (ReplayFast.packedGroup 6 0x16447a1459da00e3da47a2859d1ebd131e1b183510211047606f811d017e131a551c527202e3f948194aa1810e1084042416f82de1efa4e9c193211526a626580e10149200e36586f88fc31f8440193e2934f0ca419382af04f5267601d82530f01260e2548062926b013423e491583de0e34013809123624c62486c32906564ada1fec327064a0afc1fe483b922a24341dd893480c7018c36f80cb06b20d5c1a6835b064a2ccc5e2883b174e098412084ab16b63ef44738fbb02ea46ac1988bde9077032c2558b5b1f7e3eec35386b90be2138c4d5406390762e9c7d280629077260c065835906ae0d341ad84ab16b601dc9d582b317be2e1c7dd8bb5107646aa1fec44307f9014e004805293270b444c7d03b060520ee19383251075260e01a8062905f00ec11545038be208aa0fac329064e43da065c0cb105d018e2558b5a80c3018c030801a836b0f1451540cb836a4aac41580410195056e09a8ca6819707d40ad82f113060d341ac82612462056c1ad834d036a032c08182410a06262e07688b8930712a45d346f385723ec20dcc48709cd06d637981b5094e12a40ad82f106ae0d34228835b172e30745998429109a2dc408180ed118506d62548bde836306d40dc81b1140906d64d781b512a5241e1938325109f241c48983bb1239213626f87f2905700d472c47a9804e1ea23f6c2bf030d1e0619483252369056e0ad81f589522e5a0adc82f109a1e04415815b05c6480c159940103ea2c745998fb5095a2cb20fac7811f620afc35986a70a063ed439c87ed109e07d40798bd2909f0c9c192884f01e622fc46083bb11a1213e2538c14909b1e04415815b1382003c17192030566500435986a7069a0d6c19380a702063e947d882bf109a10cc8478b3118462f6460d873901da1c84468484d864e0c9442680ed117e23040fa833116f60e345cd41f589662f340fa8487118921361938325163e2c8c5908b2510770cc41c6890482b70c9c0ad8433094e207460d415b86520cac0ad818f1076013401a801a90770acca0084b3069a0d6c193884d107603ac5be8baf1306040c5b280ed11820e345e6921d109d260e7da884f894e2fba41dc4b3109a0d641ab834d06b62e2c5fb848710763ed42538c20907721345fb803f05662edca00834d06b60c9c0818b7501da139c46087b7071a1f645f18fd5243a260a0adc35906ae0d341ad883b0952056a41dc88f096603ac2548bf290571e04259835706b6156441581ad094e213c452888f13063ed441d8193171203ac5be4983984203ac5f7483b911e2134a00834d06b6040c45b80ed1075213e1ab835b0ab206b4a008983109e064c2c984ab111e2d1c8958b50930712ac59d484f89562c62426d401166e03ac593483b96ea03ac5b2482b9076129c415483b8f4e05ac417c4ab09522d6a415c781280212ac5aa882b255e2db2415cb2d0b261564259834d06b6029c07681030b8a232a414c3290656444240ec16b0f4d1fce0be9122886714cc866433786da0ebc19b84328fdb0d341ad810a8f8303bc45f47b38d864b7a225c17b08951bce194832b006a1bca065c34d06b60c94195817b0062042c06547a78a5a4cb23c0c4a917891bce020801a8dbf0104a1246c5819a0de4069464b809a493c23e89470c0a4a52169c4a905a50dce24590bc85a7017c27684b106e6124c16943a181360e849b646498e5e07121b9c4a906e5191624992f68c5f039427b44ed8962351a11fc4b1047d11be88780b286e75004a1d8373096233721b9c05f0c9e12c45a78b4b1a8e124c026924f08fa17fc1b98133029a052c09a8d51038a33ac29684a5056218fc35887070e223c3c2aa812f025a15b404f913286e712c400f80ed047e500402f8d47009a124c927846f08fa17fc3028b4b169e13b427984ef020a18bc6ac86930b620dca317c04d092611f49278675111e063c0d2856d038633ac4e787e5012218243e6912689db193c02f8d47009a124c927846f08fa17fc2728d53128e13b42fcc1c31d621f8a276c18f0326228c67582db0a5a04c425287110c7d11be2378d510b36353a237c581092611f42ff860516962d3c2378d5309e613bc6a785a71ab21a4c1b9c4390de61aec383837288df163c6a74409a7aa153a1eacf530b123d62158c2db05624a1212bc18f075e0702105c4a918f9017e12b805f1f6a03ac1ea820b1ca10f5612b805f1f6a03ac190c4a92835095e12b84ab01d6192c12bc0eb042b220467c40eb80be500407582151f6a090e12b84a9042508560759443280203aca1d8cb681d703ac02f8031252e3ed41598fa51f624abc14282150952129c74f8f610486008408a42439d9a3a7c78d92911c2d08560e28fb1050a4abc7da821500420c847618f470486383a190c021095a382c75f82431e8503ae07584ab01d60c8419f438b894e358a19fc4a7065f12a46b1432181d6017c80284df1efe18842f8832f06420e2c1ea80211a0e2d0459f833e8717348c5a88b53067f0b6c158833e86433dfc2f884df0c9e098c912838b00422d0459f83208717121c1a58bcf1fbe211ca1c84a91ade4dbc6b4432fa8020cbc912838b07ab1694243834b179e1ed47ef8837108e351490b9439095212d43288d6f1ad2349c2d882db15421404551432f890e00fc235826303ea48942d280f3065e015c1c5c0210683)))) (q (q (ReplayFast.packedGroup 6 0x1b7c64f4c0b801e423a56cc0e515b10386070919e9723032c5c8439180c6302a18fc31f0721336e00f9286994b007c7864ca38006463a4c9c011234923962518f0e8cb7161c32d44c78e16129212ec25d038a3c5c6bc8ca5098e264c7d988e509123c24610c9350c1212f2472cd791842264c4729173098e00d44c9846311ca3ee44624c21898e264c7d9803504ba071423186d509a223946bc8ca51e2e01e47dd813302be05dc94e8daf09c6380c2eb801f0986024405987cb106e493c7848be18912492a4c9c25d09360712472c4c71af2329478b80f301e233c472144c784ba071497c8d43098e30846bc8ca51e2e03c46d780f31c8609740e2900509be12449888f091946175a263cd4304ba071426384af17363c6a263cd79194a336c76d8e7f04820b2c4c98d431b5a3c5c5f0845d098e122478488e50c1e24d25f0cd79194a336c76d8e7f04820b2c6a18dad04ba071478b849b098e12247848bdfa2164bb24c9cd4319b609740e28e010596264c24d84609327264c26e8c20932735e46528cdb1db6380473f82411b5a09740e28f1717c22f7c24d8465001e00e46d780f1098e12247848f9108f611f479084c30bfe138c87486bb20da12940e6863d0cf63acc4c992ba898f287c4bd84c72541380612e92f9038936b612e81c519b64be44e840c18182006a6bcc25d038a2f845ef94269a8343442eb4cf19f7636ba66dc25d17b20712653c4db21f9119e34a92ec87c7126c94e425da3c60f8c6538ca504ba329c652928107c6329c6529309092a119c161821f20cd119e67883e3194e329488f84d709ba2f845ef8047261212542e890e9234e1aea12ec04704b9089601785f104b2119c11286bf2025329e78b84ab1a86122c6538e4301e601441f184a71e36124c7da9172994f336c6784b4d832a223a1f1c4ab1a8600d42538f1b07c6408472143e38956350c1f191c1194d0f8e78b85a51e12121425a84a71e3612ac6a1803507c613442318f170b4a3c2424284b3093e32945a685d71a823c848c8863925e50bde14382f69a83127c2558d43096619f476d82b325e50f8e78b84a71e363c2424284ab1a8600d41f18ca5007e03cc6a08daf21ea007c3db87cd1d02423c7014d41894e3c6c2598f091e2e12142d283e3194a2d342eb85270956350c674c17d1efe137c9bd85510bde16c43838734969b2d348958daf031e33a21f1c4ab1a8600d41f18d23893e118a1f1c4a71e363c5c2558d4309be36bc1f185d702b646cc70143e3894e3c6c26f84d709ba12ac6a18be117be149c8d99401232e3ec40d484a520d20294830827105de0d441f14ca79a46329c6524d23908e3f7c78b84a71e363c24242803f217a43d40108daf01fe39fa653c84b0fd63c5c2538f1b0956350c0208fb51b5e50346534cf1894e3c6a674c1c5090e00fc8158e0319d2390c0c98b491e2d33a60e28cdb89563efc6a14ca39e2e2d4c6d78ca3003a3ed46a14ca39e2e2d4c6d7803f0912455c41f806f09d211ac2ac8bcf00ae390c07485bd02e6481482a81e10c4e46a44958521125d30862578f1a983743bc9069134982b3c2c2c9813501da4602600cea91d660a2c76d4bfd808240348b04bdb893e40b22ebc5d717b607125fcc2c31f612fde010824100b12fbe7cd800506952f9e4e090ef20312f6e2548f1e8baf175c5ed8f1897cb10c40e64bdb895a3c7a351c6b50d46138a5ecc49b17cd226e24d889a97a7124482a4bcd8d1248122ebc5d71c822ede2de8bb5893612ea094d1430c720ba400b84a5011204a48134baf89be00e492d45d78bae2e6e24d900495f3127425d45d78bae35047de849b097615240f445d78bae38040d7807103063c546d68135035e2f6c5ec80ef281645e22ebd3271c823c5457c8ca301e6175c7838489093640148b94af9a4f62be22ebc5d702d62be657c8d40971714b4252802f008e2e2c8aa847b0e22027c5c4c0e50261175e5ed8bd90bad013e027809f08f6039439d45d78a5a129424885d70b762e243888b8b0022003c39d847b01ca44cc27b90ad0aa92e2e248846524b61b542e991e6971314b4096812f0022005406f9154970f1d0489945d7892212942a985510da21c1c26b86bb0bae24d257cc4b11e3d2b662b691328983128434884c0937f2b644df852315f12e0e15293b296ff35bc69d86771ae1074e814804103a52b6e33184230ea1274656d89d096fb0a741528e9e96f72c545888b17962a2c5a569cad316222c545bd4ad38ec21da43ae8ad2962f1dcc58b4b158ef21d9458a4b7b8ec21d6c5674b158ede2c525bac35b0d7213da5b6c84111412d962c78be48687137c1a14b5389122d3601f924b224a43d21d0c53707412d268ab912925fd056e0c9815b20d63c2a0bfc17f07312d1e1c4920a9677127494e4b3782d2433a598c1811f792cb699481a50866012c9b28088964f149c9244b23834a15ea587c00f08c52b2e0f48a75a0fa4642534c73708ae2472330c66109790eae1d58713272127f600e807293ef05a4951477d8082022a1f1c04100522a84907906882ff05fc04d83e323391dde13b81fe8ecf29a453a876713ea0ec44fb476787860edc4fe40db81b61d9c5638769161d1d9e3b3877d15a9036e3bc87770ec22b2a06cc0d901b60212590cd3f19b605046744b1d963a3d942c28f4a963f1d6c48e4b1d8b0e) (q (ReplayFast.packedGroup 6 0xc944b38a33145628c451a83c11772277c29081d712c9259e0d783bb07a228fc51e8a4113c22ee40eb852112cd367e1938325145a0eec51c4d75864e0c947f98327064a0ed41e38a2a9a83042c34c4b8f885610c45c74d1f89223eca59ccb391a3e2c92695c9831695341e2588390982712c45e2417182e23fb25e0c1751f79245e2568bc08cc31244330410b8d120e44254868b0d121a1c36f8d070722042c426c4ad1805042e5948c13177a0d5c1a6835b1f7e21340858459172210c49cb88c2922324441d789169a3f10ac4834d07872212a449ec4b1169524c6493893d08da24c2676c4190ea5334e2638576969321bc5a48ced19c204d467e4c938d5a138a5a4cb491fb233525a4c14d0276334a50aca15053e2d22615cc2b269d2eee20b84150ef92ee6909886b90d616b2376cdcf0dda385a5c5c4a91df12df65be8d63053e344a5a4c28d1a0d2c8620a920e91c72e0c50a45ab86ca43fa2afd3f71b09104637e855f082216aa456c5130ec622b246fc25d1a6e0a2469348ad8dd622b49634561854a0a3468f455d8952398a2adc5610aba238c2ad88de8abb15742af8932942f105c0d6459d942e167249bc697097d051e296854e8287051c49b814302ae35d249bc14716412386634838d1919205e84f81c48ac324dc495856111c1051e5a4881719a6051c6704817827e205a5a4c155028529863ad8a609677012c04244c180960b7c041447f803e134c9d84249969238d41248c9308fe175c2608fbf1f7a3eec76c813302be367c6f9801f01223b5c07884d301661f2c7c488371faa2f840c7888f1da5130676d8d2a88ff3c340e28b491c6a129c76c8fbf23d909265c58d2b169238d41248b3b23a10926124804108fe00bc034447f893a13040e24249969238d45dd8bb908fe0954124915e88ff2e2c695847f23a113065c591ec88ff2d2471a84c1039a127402085d7171600bc9818da708c6019c30f825d059639fc76e8fc708fe3b5c33a8ed3175f13a45454b8b969238d48798ed925ce4bba5a4ced71e0e34ac5a484831c823b648028d9f029203bc5c58ed3035e327c6498105091622d40e292ed097615248854b8b96922eec5dc848509122e2c0e24b499e0e34ac8e88f071a562eec5dc8f0d0bae2d2476989f51717509c6494b49969237cc7868e411db206bc5dd8bb9175e12446cf8b8b01de45ca5a4cf0d0bae3c1c6958e411db204dc6a081931e16462c6cf8007175e2d247694f0d9c822c5476c4d419e0e34ac09b810f1c823b640d787db1fbe1f3c7878d9f0306008c07780911e1a02cc0c984d11a813c3e7838d2b1c823b645d790051da6127486b8c929e1b1f6c3e78f071a5604dc0878e411db206bc053802301de02440c180b309a243442eb8f099f121f8c5b24f079c823b647da8fbd006a367c0b58df31dfe2c542eb81931e161f6442f92ff1da63c0e248925b0a9212ea77fc1c509520972330c6610839198e33182ee9df7126c0f44665894615fc7fe8665084616d43a84ef78c6e1292429c8530a493bc62da908499d3149c6744661809a19849014ee589be4e2276dc4b104b93b562d78527033a4bf499192b520ea3ace7e791949d630104877806700d22a8406c92c49cdf072c3f288590a7d38f6385874e9bf709745ec91ce9b4f126c7cf45d9911e17640424833870220ca10bc02100a9083e10b8005041d34ee389912c82331ffc3ee81189a3b126c25e4c9d871a2b6a5e5d38d0fbe1eb49484adba4fe046255acfb903d12abe27089aa8bab17540ff4a93956a0ebc5644a0184ba42d46f24477928e006c23b85d981ce13ea11bc2370bb207fa1aec35d069e098244ec2b922d10f2e2db819d0352022425f83c9079613e21e6c3cd1b4e227469d8fb515b527d600e8bce879b2abc50089f515260f3482a8efa93eb3bc44fa83cd1df63efc5004bc998423eca549c483193a007c5008bc91a7600d477b8a931de212448868ee51f7e37ec01f8efb012243d426987b70f9a4ec2549cbc91a763ef4500817715252f2624d8fe6963b041424588c49403280444e8d3a9403280401a8b1d0936118a58ecaaf193a38f4500803509a22b6c8478dfb0fae3bfc58ac49b24c12b6e1e68efa955f28045e58bc9284d28065008ef09527129c77d4a73a3a612d2500c4a91e0527ee2d784b893eb12ac69d475781de3a021e9c2ed01150f362568f0287971ac42978adb0af50f262bc857d0a622b6a1e2c3c507920f4c1e68aae87930f1453e83d114d50f161e483cb078a29ca1e7c4230ead0efe1df825d0e2e3c4a1dfc7190e363d821dec3bd076e0f3c1e68a00877b0ef44fa83d315510ef61df83bd13f52a36076939895131b047f08f10942f15648038b1c942b34747374a1394262a2450a85611525284e5468a130ab6285a546c55d0abe2a32588c7b316222c545684ea986a20d8c0854e7f84ba342c4e88d2a88ff011c24a802f224201a47e3860f08fd39f687490769c8700fc24393169c8312b412e4e1d804209047ce4e03805e1254023806a982b458c73e4c0183263052569d23718011ece39e8ad285af0eec3d940eb835e03aa157c2af05ad38060e793768faf007c3eb4597835e165a2cfc59f266936be99f93409b5b058c8264233921a08ca6bcc28725750ff60ba83fc9a87026c76a478180761e023bbc2350eed33c636f9426993f) (ReplayFast.packedGroup 6 0x4322217c4550d9a104c096442188424472208c42126d1103636183c70669039e3658f24808b039c9134043881a011402190e2881b019c034824f1f150f462c683d087ff0b6c45143fd8c4a25b21abc983109906d61ab81b487a312242b1435780ea34720dac10b1a0e06d2194c327065614cc55542f581da0cc445f42d793062ca20dac983036a2d2c24d8983036a2d2c03a84bc85571cfc30a41b597b200d435986a7064e0c940da83fd1f7e3e947dd82b300f20e440e28c030e722e845b38bb102be1c841988b81071a2aa20dac40d17d200d4a0082b31f62017c7d2807917620a1415f8c0f174204cc0e288a503de063c0da8c9d170106d60e2839116522e4435986a7069a0d6c192881d255e300c39c8b6702061c8407683311345048616d89a682170f440da407d8f662dec56b407580ea042c16b8bc505ea04845ce82ab05522d0c03e824885eb042c16b82f502422e7217ac2d702162ef40658bc500ea0a14155829305522d0c5d6824902ea07d49e184470d310b5e16b812100ea0a1417a829f05462cfc5cf807d1742032c0ba916880fb042c03a82850d661a9c1ab834d064e0c94348807c85eb0b5c090810b00ea0a1435986a706ae0d34193832507222e9c5ad86910536097403ec07d030205d4399845907fd0b5e0908075054a0a745d3412180ea0a1419483250f02187c417410b8d2a01d41428fb100ea042c1c884a917420aac5a5410b872212a41c88075050a0ca4193803b27ae3e941858b4b04f60a645d8407582420e4425480750d2a042c17a805f05ae2fa4206c03512190bd603a869505ea2e8420681c507fa24f2206c93d28022ca401082b310564eac7dd8bb1007a2e041038b66877316cc0ce903486df0134927861109010bd64ce807485af0b4c5c8410b821604840b8c983181d048634a807582e2042c33986b306ae1ae41ad8121185201d43488751185a0b5c17a819d264616dc27c83c885eb2fcc35c835b184613f439f893309d2305a16bd2572406125c61182cd20aa24d4927873f183a17d4272865a80eb0484206807516b60d5c1ad8359069a4ff40b88691185a1164218835706b60d641a693fd095e307436f849b25f240145998ba704c22dc4081824101da25a2090c1210d2205c2090c4b100ea05c416b8bb50b7a048216bc07506ae1acc085875116c22d7c20681710d4e0d3422c8b3d08620b5c25b82f524c21be45a88b5916ea1cfc5618abf0a162b5217acb6108621acc3538b550e66436216bcb61097610c448c4121895a2d5203ac10b0d6e1acc1ac835706b601d4177863f010e0224252800f00f2048416b902107710b5e1ab810b06b20bbc0448087001e01e409086b30d7214e42b58bb502e101d63798fb11f7a05c41a690410d660d5c35c835b00ea243417a808904e2129416b845108a64eac2e081770f0a14e427c857c85af10441ac840d0dbe0d34130836f120e0b5c474436f88220d640b8840d0dbe0d34130836f085635d43488b3904822eaa208c6b30d4e151439c436f82e210341ac8357069a0d6c348836e85eb042c0b8840d208220ac1ac86b700ea243430386df069a098435986a706ae0d6c0408e010d221d4439a841105ea35d41b7c1cd171e05dc7208bd485eb0c9c19282f506de0b5a208c411120e0b5a208c327064a28a451c8a4d145a294c528865307762f8a206c17107a3304c5a18bc51f7a126c0f484bb0a92245a1e0c49112690ee629381ac86df24041d7890282e305c4315817106b20d3436f82610c3e434a0b8c983036a05c436f836f16510ece215830486df09043c08ba085af2e7c1208b2482e305c40dac983177905c64c18d41072205c41b783b9036a0b5c0e241b5864e0c941e083b303690f06193832513be0ebc4f043b987221acc35383b9038a35d439c817712790ee60ba893c86df0dbc5fd4397895a0e421b7c171172210a40e2842f084e35043ac8327064a0dbc200872f0f161e1c601859b146229744f2814d15110dbe1c8836f030224f21b7c84d07210b5e8b8884c82e30e446a086a7069a1ae41ad8327064a0ee40e283970e2a0b5c31387930f222fec52384011496144428f8a4902e225a216bc397038a1d64193832506de28b451c8a4f1e22226443284ad05ad0dbe3ac8325088e1e143cb8b9111ce0c9c47986c306de3c445448897113222bc43283c11436291451e83ef0dfa278429e872487830b5c0a683d107de289c1e08a2087a327944f483c18b12103496b4397838a1d64193832507a20f0422387850f1a2e445338a43146e28945328701081a0fbc1b78f1113ce2a2444b8135072d0f061e881c50eb20c9c1928a1d145a28e45288a4f0e5e0fec3c1836f1e22300c4f18a531512225c0a08701081a0e5a1dcc3911a820f041dc83d18f261e1c52843b99a820e441e083ad0eb21acc353835706b60c9c19283b91f9228b451c8a51149e1e2c39c87830d823c44525853b0a9a294c44b88a108b62924457886d115a221c2d68559141e06bc0d684b1103a2d2a1dcc3ad0eb20d5c1a68327064a1e143c6879708a2299c5218a3714ca297c1dc8f1113ce225c0e788af110e28421e0c3ad0eb20d5c1a68327064a1c8438f8d9f0f0a1e4c3cb8451035e0f0430e886b07760f445228a3d148228ec4f0851d039e1044506486b946228d4517851d10d61baa1e0c1af064e))) (q (q (ReplayFast.packedGroup 6 0x3c03c8049243a0b8c452868b0a4e27840d5901b20f214f47c089ab063217bc5f387348d831b9c37245a385c622240658563057e270402490ef114a1a2c25987488ac74a0c4e04377857e48f213ad2530aba168c010827506ee00fc2b18e6b056622947da921d264a38c40c78d8904ba151450081ef027e024489745a3916609d47d28a7e862b468444b42bd857a0b8c18a427584ea12a471d43fd8a52135c92c427584ea1a0c92982750d061a1473689570aba0ddc24383fd1c4a292c3da88371cb6485c5f084e51cce14262938bdc87fb157413a86830d0a39b44ab8a7b06ed09d62ae83770d8212ac12084a91a0200d42438a4b1fbe211c25a85810f6a20dc90b84e5173200fc02880cb1cb62f8428485a304ea399c7368527202e39ac1a38e3112d21e0467489ab03d204141fe46c1895622041bb855d14ce29fc25486c122064afc01a803f090e29942f887b70f6a3f7c72d8f7f0c2a1fec41b884717c238c490b84b51cce482c27285810f3a2802532c5f11efe299253fc4a91c49299e1bb855d14ce12a47128e6b1cda29ee2f88e5b13563dfc50e8d8916a6399a533c3770aba00fc24384a91c4a17c472d8f7f0b46476c532cd89261a396a2aec4a70ab9255e341867d1cd51d265f3831904b63e048d087490b8a41422fec5fd207214ac29490e921fa13744d5485189064bda2b1c4b300be0dde2548e48868f0b4412082870ac5088604d8039003506ee244858309d2134c0788850836f1b641bb834683670fdc11041b1836206ec0db81b312ad297e36a90ae94a712a477e4a5186624d843d449458ebe1d944a240bb8a92151c20240b59f7a4dc47d840038176000c05a4a4f8136350c8cc4a4d89ae15423a9d0c9098e1d4a525c4871c3929262578ef8948f12c42558eec948b12549274a4392d243421f0c3e10d7d1c8e1e38722948300747f789fc8d9b0aa43664a3f86a6420251ece5b01da372251dc5a30b323a3a391c6c3081a2bdc3914a39a1be071251bc4a91dc528d62538ef894670fec39b4a3185461b021efc70908260f7c1d34a0f84de283a517c413074d272612e89d1139248d2516d2ab030d101e27c80e50af50e5637f8407076a0e52515c01f151928a6251920083a7074c93346638846198a208c1d90821260e3428982944b0a249d7481d82f220722b0c2a30ac1074e0e984ba8ed31da451248e9a85a2f422b8c3fb11d104961ee812480a713242b840018002014a103c28f040d289e7c492a6844b127c1124a258ce62c5a510c14d22e928762d88aa29437007c98742d3835e0b4a50ac02120ad28461378fc4941f0f948c142298c5a08a2506c41505dd10361b6840c93d749a45eb889093d31b641a449e7801608324f2c1ef0482390a4f0c5311ded165e17388968b13165c7a185891e89277e1a98fea934f1a1c4cec7472149263e6fe8524828333ac66e81411aa1260e33f86791e011e0e3c181cd078a27bc9f8929892db27ac9f889ee92d3149c26e84d70d35259e352940690a314949e6885092cb40f49ab493da3062402499c2db010524662499114882f105c0e78450922f07dc15a92c08a431c2439c45159f9614542908a86920f33cc1468cf492071b0471d49018a662c8a208c5490b990dfe1bf841508220da406e857e91eb105c20a80888f2b1e5479248e98a961e2c39b48e78a9a3f0a471c38301ae018408448af83ae411a187c37d061e1142456c5270aa5225e8c3808a912b228c27c4877997a12b4660465d8cba1292418c8770bf51c3638684a48d3746e441845e7807e03c402d45e58bca1a6c2f348839e4635e23c3c78711c6349c4418d16910f0eec4f5478791c628523c1c7870f0521b67bf8fc122062252435c4b118e121a629587070aa921360ce81e290532c1c584876f158920762df92c8827b04f440e439b87361002408d11f09ae13749848047092a00bc295882b1052174435d46ed805e127c93284630bd217bc26b90e92572154a09ec1570dda12c44088149027a15142de8af918e1204609e8811259d20be39f88f490571ba437384789023204440e8149027a15142588bd31daa381c5a98e18903b12ac09e84b11c1d20460ab86ed814e01c425886ec8fdb14a429590fd08c2137425190e90bfe176c00b847c8f2300ec3c6d1030be217ac73e84688f0f1e1c53e875b14f51e1e3b2875f15351e0e54f8a7f0ede2a720bfc03909be05fa3c0c2b924791c7e29385b11546153a30ac2b703ee185480747018c3e01a2317c707205d15c62b8862e8107486c0ca801501051bf638b88d088ff024423f46f989a24bd2366c29f04911b2e0b1904e8d831acc8988d008d6f05b48fb46b3854a0a7471292f9054a12ac728465b8a5e1292329caa105dd185689f822a8c2313142524607954206b22a2c5451bb24be46ef84a91bc915162a28de48ac7263c6bc4545896233942b1860718c215142418bc91bba12246f046078962339401485630906181a2b1c5450c2231842b18ddb048212c467280350936115425e861f11d518462588ce5093e00d4303cb7916ee4ef22dbc0d7020d16b624f92f68ac737945ec85458952377a29ec5490a86153483c45399f621fb47de445b89ba4bea22cd02727ea3e1a22ac49b08c9102e43486ba862b021c02483151ae6091a18ec31d0816204420641258e26049485b44538832) (ReplayFast.packedGroup 6 0x133c87e8f7f08d2338c007809101160694677466b840a48922f1c0ed19bd173e25482050b46086c2598d170b9e178c2d284851ada35a402f84e9150e34dc623867d005e127c84b936308c6338c42384d101de214a2f1c2051ab9173e68b8d5d090a032c2598d6d16ba017c69b867d26c6211442387fb1fbe35e45258d27188e25a4191c02f1a450bd64b287ba840b168c10284a905e90bdea0085e285eb0bd410d8323019619ac17b85cf1f6a210ca008c5d18e2056c66545cf8b9e178e940871f0169173e3a48035019612cc6658b350bfa173c62e815b18e205ac29692bd094a0b0c83084d7277647622e7c749006a05f426f8f7f1f5a21a42f490fd21d2454a17bc4850b4a00d432780cb007e008454390bd0f6e1ef43da8fdf0f9a1fbc3fd8837108e351425a8c250bfa3b3c1178efd1f6a0ddc4218dd104ba285470c422f83de0084120828705ee08bc10642f584360c8c065866b01960bd460c8cc1093e299a17ac749006a01442e78fb506ee3724082825d06920bd22e7c0210c9e032c60c8ef50bfa292c1208ec90f6e1ed40f782870fde1fec41b91d5041a3514117c5cf0d8e178c438822e8cd73a6c750866b1276321a335cb5317c220f4431936b1b2e0d0c6f743238952086c06586e711d20c8ca0087490a4e032c2598b350dca270445292ad0b62116c00a8875099d0c8e065821b1f6a0c8c242802106961ed441b92171a8a13942fa85090d161b9445282e30cd523a68c8863901690c8e8c886390a4e30646e48ec9004e07bc56587490906127c9568cc109ae00fc0dc87b70f6a1e9441b808d0646485a373ce9b17521d2401a8acb1276169424292ad190e135c01f84690c3a18944748d9703721eec7ef903d108e1b9c5518e7a8dcf3a6c2d28b3924aa09743738ea691d3135c01a852702fa13ac674809d26fe4dea421cc0b13811ee60f782932615081625482048ba709741a4814b13f108162d1821b0ba6081425987b928022a6a3dccfb10f72210c15c825d006a3ed44c1848511d226362d28c9b18ba19f421484b520ca4d5a4c1c035198223a624f84fe90872cc416147b9999e00a47da849f06e713fc05a4205804200fc2438051043612cc7d882851086017c10282b904ba1ee477a85a501e60dcc5e787b51fbe3bf441b88472322351425a943904e233a432883cd020a16c44c64205804200fc24388e90b4a0dcc57b87b70f6a3f7c1028eae91d33b2457a8ef490870a14010803f090e3dac2d28373179e1edc3da8fdf1ef21f643fd8837108e485c25a84e5108616c47be898305660afc4748ed104ba4a4470d48438a4e3b948fa879d1baa063c88c8e1a8ba7086c06584b31d4a3a6c02f85a5090a39ec33e84b51276210c4238c87106e3f7c01f8be109ce3a846cb919102fa3dfc26f85d319d221a49c3863e8f732fdc3dc8b2e967310a49ab4b2f8cfa09049354b2594fe0f342168248964700a48cb8fb5008241a4177916b06a208d42db8064861f2eec1874b17804e081a57cc88d21f12bde5fb867d23b52bd633e83468b4712a41c584a70b450e8626d83a121f924ee5d4849f24ca50040f48a671cf624ec33e8ea495af18e48dc8a7294a3009c14d8a50958712149b145a39586168a3d4c00b0f5124ee014804112752b0e2548ac29277419c033860f0c3e252449d892308da24b2561c0290196307c071c041093e038a2d1c4a70b452afe17186c095470b8c4528fbd02664a2418c4a518296294254fc57b263a15da33fd0fd1551168e10d84b3153e2a8c55f8b2f198a017c7d88cc7057e1a2c2d18ca119921cdc38c867f12812afe01084a90966307c5468fb10b4622947de82bf1eee3d840c7813304ba0d2c3f493ec9547086c5518aab89523312554c9ab155e3fd2551c4a91df22a8c2d28f609547121c52587b70ff63f7c4238aa31eea1ed441b8d450bea008425a92550ce63ddc55487471ee22f3c7b04aa9a12219bc9b98ecc954719f49b18f60953f12a474f4a9d85a2462254dc05f199d2a3602f8f7495130f941894a8780422f3a53fc42917c929ee174827c94e72bd47d184a487b30a6c198871b07b1299e0148eb094cb45f42bf4a01895e398a10dc4ab0952086c68049b98a664fa481149578b3e3992036d27900d9242637d83a691670d244844889895a31f23a4c4dd0bde26aa2aec4850b1629cc8ab427585a200148c4421f9a760a0210dc27504365004105421b8e923ec47de82850e3e22248149069031e0b342ae8fb524f6086c254821e90030e34400421f8a8a06040998a011002362210dcfb10e3e032c05a91031f7a060493d8fb523360104834902921de00d47138b8d1c6214f434189ab0bda086c10f90e92236006c2108065094a42640d689a9070a411c32f857726ea152c5888e3281ef01048df80f6911309d41054801812220023a4c4a90e9113fe0208067200613fc06b826d0ef9216e9408527249241a23a4c2750e923ec415c82b718fa38ec4ab8e250082097401a849f24ca019c03494170c3e216c6c48331121d1d2601a8fbd026615747da908f030215143a48fb117b60b0a440c7cd0fde444a3a4c27518ea31fc6398c4f18ee1c3e512838d21c10ea612d93da85070b8c04489c1002e26e431c828300921a2c7c093d307520c6438781a517ce33b238fc2b9025109d625482748dcf1cbc38f46e59382)) (q (ReplayFast.packedGroup 6 0x42c22aed215014641ba199c1510292373a049c4ab012503363298086812712a4363855d035e024c25980cd00be35b2066c6c7012603346b6867d1a6d0336199855d019a024c6ae8ac3108e3f7c2d680ff188e338c00f834a8d8f0ccc066855d035e032c04984a900762d743c646ad89be43a48e684a48a13149c28485b10e5e1ba483c46ab89aa118a2aec46b043603344288333019a4bdc2f8849f1efe12a40498d5d188e338c01f8b5321ea35a48a787b489930044923438b899213d213bc52d207108be8bb82770ef903ee02086dc819b033407d846b095608bc04986ab071611ac29391cb0ab91aae2558333019a11ac255822f01f6149c327855da64606a480483b905b6129427c870b23d50e2e25382f1036a2d5c8a58d64819b12ac04984a9071612ac049846b045e03ec17881b516ba452c6b68d690d5600fc0668d6f0cf21572066c4ab08d608bc35580931ad216fc6ae8b5309d2162c671892b0072137c0b980e1280603322aec55d1ab91aae07d84ab012612a4a008c468d3b00448ff466b849a096c18a43418d160d02242c33102aa000a1a0c2e30d82452a197d05d212103ee07d84ab012648aa07dc4ab06660d0407d86ab0d5a12a433e848508d608bc049832f0d3a311a197c485012600fc525866b0f6a139441b9009065d1ab604984a91ad91aae25480931ab90d0604983408d3b00bc020849f1ffe1c044914487805e127c10240fb895603ea102c46308ca13742f48e7c81f7024c915846b045e024c0308333068203ec10290090772149c9d385b321324eb40248fe31fa613e207dc093287e024c24384a90cd613a46ae4061805e127c020941320521b7c5fe80fb033243bc033806922861aac35680a503fe0182199c4a9066519ae52585e5a24a485a199c09307150cbe6ae91571ad108160498e7682b70b2c47f40938126056c038846b040a43cc5ed822e840b121424384a91981024e0ad91b30125056e0ad8485094e12a47b0415b80e211ac04993ab065d024e25480931f4a0812049c15b012637e20adc4a902b50bd6293901b14e9056e2f281af00e211ac1178fa50bca06bc2358071045e00cc031809306660bd46d28bdb0be2056c23484d10cd51796199846b03733efc10d4093895211ac2f2821b06661a7410292bf04ba10a419992bf04ba00fc028846b04361b1c07681b902961eec81e81cb0b26169401a80cb08d6024c2f88f67183229d423446c786664afc12e8035019611ac10d82f51af62dcc04985f11b9211a42d2886114ea374234ec69d040a2f6c638469d8bca032c235821b0666081417882f517b6056e34e92bf04ba00d459a8cc10d8e17c40ad846914ea332a34ecbdb18b9081623585e500e208122f2cfbf066701c4235832f09520ccc25385e517b63a7a2f2c71f066608043df817505ea097419885e4866712a401a84a705ea1a7403b8fa50566097470b8cc51b9e3b3474f803f06651a762538e17094e1a7476686e70122331477c803f003e279474f927704ba04fc2f88f6124724c3407884d121111a7601a84a70e3e02446628ef90dc2097409f869d20823a7a38fc4a70dcf0bd46e7469d8482292c14d869c8dcb2f045fc46e182ea227236bc02702b20a6c19889e705360cc488945e5a4ca127c2f240f980821b7c01a9265093e17bc0f4906700ce138c12f80f9251e1ab417346bf8dae26aa34ec3310bef22043db45e58bde22ca239c02723c111c65e0812917f10b7631c82dd20290cee018902085eb3ed417a4333803e081a10fc2b703ee087c252403781ea0cec01b42f580e211ac7dd832e84b31c840e640939f4a17c47bf810522064afc01986152472134497b84830402086c7bf84a904ba1b1c35f816b05ea024c0a58dc91b3a369433e9385203e2b0a049c25d0d8e0bd435f852d007e096400f80ed037225643db87b50bca1f3441b930110e628ac001847108e6023404983330dc217dc39d812f0d3a068c484425984ba372412c8da485eb00fc6ea8f011ed606e421485a505e91afe12e86bf029604e46bd46c7999e263466046bf84ba1afc363866b1b4a19f4372466b807e19aa372cd9d26aa3692363c25d1bf2385412cc4290cfa096456146bf807e375470d866b803e03b435f81b884b3212c3f58849101e16940e580f301de317c6298c5118aa19f444f4225805a17c412c849f24de404c2e982c70449168e93991770a6606944a8432f894e08bc2d1832f0952086c06584a717b63e942f585f1205a331477c89ab1ec2120c01f84d101e619ac12e92a302f605a46e78e170372007c35fd0871d0119ae2d2803f0cd6373c0dc87e9167119ae4d58c1f155e136c554906113c212947b8853727ca385a2d1c4a90b45174e80886bf20e502de00280b68b4708bc2d1838a8b9f054c214881a8b4712a42d185cf17b6084a2e7c21b0be23e94253803f090a16947ba8ef90cfa494425a823d108a211c80787fb1fbe3b340dc834b05a2373c0028267273e0a2412e45a3894e3d82117c21b0b4608142e7866b0952032c2428b5d1a2e08bc6b48a87188e00bc24f909724ca118c67185ef0a7a116c37685d2845f2d7453a822f0646311a117cb5d14ea149c81c8d2703de278424285a50c9e00fc010834b0f6e1ef43da8fdf0fde1fec3d28837108e485c6a284b509ca08bc36382e31a6d1b1e046852716ba) (ReplayFast.packedGroup 6 0x30fc6a78cf90482163c079848f0b8a229c2d58105119a22ec33b82c52072355a247c8cb11de3aa49504245891e01ac23e943b0962351c6a78b53048a3372276c4dd25d20d24536448f80d611f4a1d848f09d9035607480d4891f00fc2588d0f0e3e353a246ca8713ea343a119c0ef0465097e63c82191b0a2d4c7254233a72e32c20bacf431e5232cc5a98dba80d701ac119849f00d607a45ed847d04be1efc0b790f302ea01b40e292e9095a36ec7478f2912163d0a12fc06700d5093e74184e91d19019e24f8fb317b600bc020928120ce505c03384ff049e097c2ea85b680d712c403586771aae2d3c5a5802f093e3ac21b5c04100cd01ae2d6806a83ff188c93241b39a9e00bc07392e908c5039e56e89c70a462c02035c49900d600bc24f8051182a0104033806928063ffc31180e7125901ae2d6806a81cf248c0d9850b127d01ae24f802f047e118c23e86df0ef64ba424f802f212e118c020848f09321b7c1b584d71ffe17bc2f4853b00a201ac36d80e703fe2264432848d05960eb42588d471ab22d3c274872f0d762acc58186fb25b11236540850b151507fe35e8f110a162ac2073cae7160213a4246406b893e00bc84b84630082123c24c86df06d6135c7ff85ef0bd21b8c31186bb00d60e1407381070b6e1ca41b181ff096233e46a3858f09d22bec54585490f2a0b2c13984008db7210445086bd09d213b235ecb011e222aca247cadf036e01aa1b5c4b11a9d06ce49188ff127e123c5b692130db61bac37786bd12720dac48781b31281132e00c84ca89330a7c1528d0e88fb126423e874f01261d947bd8391184a3ce42df85ab09261e8c0bb92071f66154c26b872921f922ce93c8a708a2345c440e8447278216aa282c5bf103a342c1658a8f150214142888a84913f12c46b545058b7e20741658d0b15022a3c28f8505130a3f1c5454887892618045c38918909300d4249890d1f6607a492786838bd204343f640f99f623eec5e08bdb01f20b0a23ec74f08fa294a24cd41f0e9d11f6443874f113e032c01a874906e6126499f804d092619142d5847d03d212942ff84d720de192a24cc0cb0436024c79c8bf11e661a0c656848b24a24d8c11e824110923a1c40785f1257e1e4480785d71e764e1475c423380521264119489f8e9e221c065809309523dec79c889d892607a47d9804d08fa17fc92787ed0e0e130c3058645006a1714086864b09ee1e849c38a3e910f1d3c3b287a3895635a23bdc49f005e118c26b92650bde17a42d68811267e192c3b5d06f09491d96254874f9eaa50743a7803520423d543a78f451dd6393c3b28f570cee0dcc65a80f30ed63a4407f810511991dae7a280f30cee00d414f802104820d1c76087810bae10a4183880910161f347ef834b042e3cac00388a7280a36f21b9cbdb093e425c01a837325011d9672780351dd630246038765196a1e34748829f048200847a28c09180e224c2fe8f2b1d8200fc1a581ef0f6e1ed43d187ef0ff602349f0826b0bba0e247bf89ab1b7a14f404891f71c191d965ed82f68ec71ef402e474f8962354a39cc7391f864402386c3311b71000601080008cf338f4386874e8cb3115c5928ac48b3f0b442cf45918cf2164439f9270840f13a4582400186620a3c103838d027e3f443ef80010fb5167e6bc888d0cb1145628a859e81b7036c3b287630ef61dac58947638eca036c5688763159921d65738aeb0eb62ba2389c713207d1dce3b98874845b08b4024821c91034cfc9db4779a71e1de2329c2a30ca5114e2518452844b2f6c11242838ce20a0a265c011099501862d680608fdb1ba452f44fd891213f2278c35909e11e0e2979192867f12ac19f46158c7229ea050c52f0141179e2028782863b0db418e45ab89261fb22d4c0330c2913f600f85e689e30d8c2d543cb85262f2a1b8d2570795028605084f08433086c72240d980820214550802d06a60d9c06c911b04320dc2265c4cb09f90f4e1e9892689fb011427e459f93022a4454143d587aa167c2d493f91c9d21d617e83cc90a706944dc43d590a60f5472a45a98b2a161c726459f8b52167c2c88e6090e724fc4a1875b128120a6016825506f201921dbca3f27dd0ebe1db83ae8ef3460c96a8fc48ee320a43b88b0d0ef22b223b8c7730ee21db45634871923e251458f891a90c3431c5308a5c909f10943a943d3924a1d6c49443c383460f4a1dbc3c3076e49121e1c9050786244a1dac3b515262af21dac3b5078e0eec55c43b5954e0ed455647b3909e24441da83c712090ef61de89f3110e27b23b2c0db16162c1c3b28ac4876327fc4f883b1140901f63d9807d16221da43b68ad490a74cac4ab47138e260e9a000c7f50f9e0002381c4250e050ebe47b88f9075e23ea428d00519b9212e88d86078c0e0212015c02b1ff1120611b8480908f3ea403940b98662055405c4845854e0a7412440b993ce02e23f5c0250046364a3f4c42911851c7e5f084890e0320fc0378bf68dcf02348fc445388a619b2370c04509f51b765ff8bfb0d750e761ce818c8daf278453946c789d2353a2bdc489112113363e687ef0dad03de983928120d2466c22582eb01ee0b0a221c1c5164a4e8471b43398036133405243118e8e16d42bd42d985120a6c73842af86720b9c7e64251888607dc16c8311055e094489a46538e32))))) (q (q (q (ReplayFast.packedGroup 6 0x34ba11fc4a9047d056e4e4815a84430cb450d406b80d61b6c11082870b0a1c048798372850f088436d839108fa01ac2c2870101262fd47a08caf0e3e3a2401082410e923cd42c5848b1f7e086c079925100ba19f43db87bb1e7e1fbc3fd903d0bfa3aec14381ef23aa445c13585dd059a0be41c489ab1efe072c0e4853d1cfa36dc09a818f15fa04b4703471f8e02024c5fa803507224afc881825d0be203fc79a85a91b6e162c75d8fbf0f1a086c79f8b390cfa4e549c2470181261bbe2558d4a8cb3024c79b4585844201ac27fc093284508861108035091e088436d806b092607a444384ff0b0a19f41028f7c8b0b11f403586db044213fc2c285c509263ecc2f4902d006a0e4444e88490c9639b49c386588dd7317466080ef18f91b760788d888b0b162c2c28f6084431b6c1c886dd0ef60882373c51d151d088636e86db00d6088424988a7095634046238ce301da2c746ae45118b16164c72d42218db601ac110867d0956224c6b642218dba229c32286db0dce311c6b78d1719c616fc288824104ba0b2c4e482208dcf12ac03546dd867e01aa36dc4a900d5149634f8c9289db26ac8db85568673013401a93ab17823eec7d89203111e0b0c138819904da0ce4252448d95c6273c2918b068443288c19888b281f346a42ec40b9809a0882035c0b901f2019c035847d1eba02e407c848d1d26394401a8cb71e8e2a1c7968205091f124c3a48fb303d217a4247448d97b6394465b86451e5a3d1c2c78be116a620e441e8dbf0f9a40f407f8f4f091a36fc9cf85cf03891236079801f09a63a0459c8e0f13ee097207cc0b9091a43cc07c448d817201ac23e8cb709da3a4c12085051e5a3d1c5f0883f00de13f424644ed88fa01ac05c8cb70c8a3cb427680ff0dcd13b67968cb71e9e17c481689ab1e8e120c26884e90b062f8441e88550a4a03c4246cfbb1b7d02e6035847d1aaa1b74749829d004a02e472884ed1e5a1234017849f0dd6425c7ff84631e8e36fc2ee84d10b1e13a40a480ef10ce01cc70787c90f8a1f1c3fa87cf207a29440598b6504ba02340c790f0891b13b47968e51196e12347a344ed8722080c3bd8d551ca23a4c012829d196e090445384931b7e052407680730f921f143fa8fdf0f9e085c004800704221be405940b980d6355436e8e93053a3d741c88c0d08fa1b6c7a780b91e5a1bbc65b802f1e8e13a484b849f24ca36fc23186d50bd243a440e81c505960cc427646ef80d611f47ae86dd0db63d3c05c8f2d1aaa3a4c1208f4717c244942bd40b9982a16fc6aa8e93004a0a7465b8241114e124c2888dbf038a055419880730f921f143fa87cf041e1be405c46dd80d6355423e86dd1ca2191479686ef0b5a32da37dcb39004648a43f246ef93ea3d1a375c06b0407080c6aa46e78dce36fa36ec06b1eba0e44606847d0dba3d3c2df886d1b7e191479685ad196e1b9e5a98f468dbb01ac36dc4af1aa91b1e74783311b7506ce0d986c71a8d19265dd88ae8b6f02a455842458a16275a10ec04100c905d610e90c280d7091403581750a0b3efc27fcfbb109105d62498fb30bde17a40f4803502ea123e26b825f8c8a124c99f890d0c96093e2d5876a82eb12b40ba4205806a243444e41759ea6300c44e406b848a01ac23e8205049e3efc12784ad1f7605d2127c5f1247213448168483006a093c2478749257e03fc0e285a904bd11763f0883e84bf03fc12f939708ba3c9c6d8858f02962ce43f287e70f9a3f7c652445d807e13fc5f084e9107a215422e44ff885203fc5ff8bfb1b723af427387bd101e1e349cd8f48891f093c27f923909a250645f084e9107a2154a0d845d81e6163c292424fa4724ba46548cb118f213a424792bf01fe07140828c5902964f941198c6902d62552102c24500d611f4102824f1f7e4e7422e84ff895a3ca222ec03f0e3e5062127c4ad1f7e32ca102c24500d611f422e84ff040a3a0c746824f1c3e2f845a9858f107a364c43183430aca37aa102c4ff0e92117401a82051efe401426f817d0bd2120c7d685b70c9200fc28246498fe63cc45f590e926f6454c94f45b78fe63d2c5ff90e926f6454c39486dc840b0084120829f0e9200d4082825f272e0814241805d0f6e1eec3f787fb207a16dc4d584d10c922a1c2c78f3117d22fac6d88b390fae071470287810e5e4efc75b8d7908b63cba324d3971e4e36e401f87d71c1205ac3248ebd0f0207141a486bd8296253a324c7fb03de11cc373826a8b6f0a7c2ee860d0c421894108820f12e225d44b981ed03e23c4433b8830840b097c9cb8105006a3ecc0f485dd09a219245438be917d636c43eb8e0502d608147978677068e256c75b814b0b6d19269cb802104823c9c6dc803f042e1edc3e687ef27c2294475e85b78f02071227fc4ff273914163808be089ff11742568f431e522a1c726445d99762cac6548b29196231e4247874908ba3dfc80284df068617a42418c6921d24f94324937a88bb1d246588c790b1e32a4274810518b208cc4338c6909fe1414974845d138a271c4e186410a8e272a282c52d02d647642aa872f0f1e07141a48429015513fe5948b2b006a07a410292e9197219dc4e3448f895a32ca122c2450c8a123c122849309622d2c6ac8b4f1a9e12b46a885ab0a0a19dc93a8d56891f0914035847d096212645a58d0f169e) (q (ReplayFast.packedGroup 6 0x4d5a0dcc0e7040a10741c780931d123cd40dc8f3f05e2084c05a441d81260814377438f81260814a11421381263a2412082f108e20ba410d8f3524a219cc34286dd133a3d020dcc67d048249440dc42058c8a0e3c20e820504250e3e102838e883b018c117403789be05cc01b4205809a402c102433f9692061445a420581ce0814178849308390ac615880f301e2362a158cdcb01da3972143d01b12d108161439041050e018c102822f856200d42db4205850e039c17883391092124c7d9804d267e018c259803108c6174411791b90e0e144410242879126124c031858b01ce4cfc49a924f095635b433e833f08ee35a42538d630b56229c2db8011242a0a1c6ae8499103a122c25a85911add11de0fb803b08ed162e073833f0dba162c2458a028b170bc42558645092627241658d17126a2a041208613143d0cfe19f80630b151b7617884b30ce61a1403546db826e21aa06ac24117ee035402e46bf834a223a34ec68b115119fe396869a8bf312bc6624553a67630c409f8c2e891f14b40b5908f0d3a154a240c04d111e181c07284812235039e24780e70bf2024c51b86450cfe024c51b467f806a06d42db81b50563464401a804d0926229c2c58fb303d224d492785e909ae08dc3f684f300361c1438882b1014917e607384a71715123e07384a9091d16de24989350bfe1194231864b0bde135c127c4931056093a1bbc1792625094612890fa8417024c65740e78b6e129c0738aab0bf23e94254820b006a0ddc2ea8fbf020a317435f867f190d1afe01a83771bf519fe19887c11981196614b8dfa84173efc10545f98b6e129c0738fb5155516dea2080e7894e039c2fc85b7006a12a433f865906ee09740498db72366381c15989c11f4a3aec01e8b171d1119fe0498fb51e6d17e607384a70b6e0acc2598fb1006a3e9415f84a904ba17e47df8fb5211e086c0498db71d763a247038649942a451ca1a45f99f620afc12e8fa505663cdc74f8ecd007e2a349d58fbb1c2e2c5c6e745d58692137435f45b783ae039a23dc021003e3652158c1e902d64c7c45691f715b2005423d40e789560ac494680e68b270cc44bb42b1856212ac073456d97c213a44c742b1894e16dc25481b50ada12ac24989350bfe4cfc2d584a5249e17544538d69050e3404158863f0d621c441ffc947171213da158c8a719c603b42c98493249e13941ff82b1031e09740a585f88adb124c2ea88a7061e0414255924f1aba340424585a5136a15b444745d5892624d42ff933f0b56129492792571b5e44e41a9863f0d6213da2dbc4a90956358a2c5c4931056147e24989692372118c23080110f0643f2288c5110a3e169473345618662336a28fc5111ecd12666ae858b1ad111f620d8712887f3ec422582c2840b212424981e909b624d47d986090c16493c2e284f7040a097c4ef8770886f1b6c2c280f11b010e7e2588cae83af124c0eb439b895a311a187ca3d01e61b72143ccef1a02338c6008d68848b043431f422f89b619fa0ebc935009a00d47d282b303d201e411b81d7111d0196020830f0c920192015c041034a08bc01541ff85420a8c6aa4043805e010c02081fe840704fc38741ff893e4b8a0ebc11d003507162588ef8817712ac05d41b38e321c6c77c416f85420a9412e40b186620554058415b89623a22073c093017712a46a540a98ac22b4c46f406d8a8e036a030c26d0ba9010e64f806d08fa305402190f300c1010e39480430d0a01b40308bc10e9d0186021806d0e01010e394804300c21fda021c5ad00da02a48798c0d072200bc394875901ce05e424f90970dda010c93284630b66151c1a78437017601f47eb93c481cf01b405490f302b502a603687290eb23d3c05487bf1782097439b871b08562b3c7f48b090b323d1a054c20300db16b439480a921e61d645e08737095243cc38f87291782071438c816f0f7e43cc340842b159e075c0ed89d9161201b451d8e8c80db071424f806d15d22adc28f870c815312a414384a9093e12b424c87290d0200bc3b280e715020b2c2588b4b169e354423181ff15020b2c0bc8a09005e118c7ff80a70e521d642db89b70e2a02a47f880bb1562354c0db8e030365039e25687290d0200bc2588b4b169e35446a784630dce039c0ffcadf02f200bc23184d71ffe17a437690fd257207741cd804281cf05e4017846309ae3ffc36a8d4f169e2d2c3948759048a011c70188110ba207fc83186ed2572039c43985b3106909160bc802f08c6135c7ff8b4f16961ca43ac85e90dda4ae42d980bb0366354a05dc17909ae1b543719165100617a41a6843f0d761bb405d8401073e0b12073c0e70a1a0912373c4990d02071416586e708561c6454c878914f11d9625684b110a23542373c1c505961c6454c8a970a8e1b9a2dbc9b715022ba41fd83f70b6e28223a7c7590e6e0974049905f12811ca68b1825e85f30244552425f85f201ac77687290e9e024c771825f092607a212fceed01263b8c01a84d709ba124c12f85ff12691d3e51a8eec8e5301ac17c8eed091f12ac69b447d9dda024c77142f988fa01ac17c87290e9e12a401a8e3700ce123c64a8ee71dc22a1c5a98e7901fe36823a7c4a900d61c7a394c06b05f212a47df871f895a3ba236dc0f30b090be603582f88b0b38e464b80ed1b450be625482878962) (ReplayFast.packedGroup 6 0x2a617880a920b527762d3859b1991136627a940309b12586152828d1319207e55c8a5c87b70f6c51746c58072137c0b3809b02fe4d6407f80d30d8a207a0dec961143206f44ee4b0b8b1e166c4844b0789621b9a581c4ad18b52c0621487211cdd2bf65018865094e1c3477f83cb0f812bde07780f3185d1bae38386ea95d300e424d8ae895eb008400f8cd695d712b442a4ae988aa329c23142458d46091212bc25702612a2625581ef11d104ae095813113722a22571c29112812b760bf92a495ab12c449f4ad38962280a568c93909620852566c4ad127d2b2e011814925c92b1e25789e487430e846154ac5895e311a561c4ad13ed054609d8151131d2ae629d84af15352ace529899c956312b449c4aaf8b4e166c485455f8292157a556c4b119952aae25787948d07124492d868308c92aa60a48a508693456c1a486d913552a9e46688c5918a12dc4654aa3895a321a54dc23f13c92a662888d790e3d2a4e256894e80d719cc3fb806a8fab134c23f87d50a7d25b63fd84ad129e35e44a04739895a24aa399c4ad12a1035601080d480cb0fbc03246eb80761ce2353c01f23bd11e624b8478878b0f144b64487861e1baa21bc051086d094636f848682b310ac0ac412182420942035c2f100d502a617880a8850707d4141422b8d4e08aa278c35109e114d629a925887b3137473e415982b20f6206cc35b01b10a1e29382868d3f1c1c399422b8d3e1a9435084e12475089e113913d04552a462568942951f12c473147a18b8242123cfc4ad1a6d0f3e3cf83cf0f412a362588cc4950b12b46b74a7b895a345a539c4930072118c23291b9194d29c625784a894db12bc4574a698962250252ec23f12251ea625786f98962244a242c4ad13c90a9e05192b881630a9c52e87c90f8a1fd43e784850df21ea40584a6789ae41ba532c4b11c752986258894294bf12c44fb4a5d804a490a058c0250161294e258895094a312c449646d38962253a180c42905360c0235ec16b1dfe1af41a486d30db24d6a119ca1b046622a22c9c0ef0b2529366a68bcf1ad5292e2dd93fa88f34bb43048478947b09042624a3b83d215247de41ff97c220fc03784fc808f011c0ff46c7808e1b1a119c04704650b6602382d88fd7011c3f54443808e110a470c04711c128e60239094946f011c51c4141808e05022afc0470abd205e0238816946b011c9a64a2b808e3eaa50fc04725b5286e02393969413011c9994a05808e4282501c0471eb527fe0238b2a93f3011c5c249f7808e30324f9c0471809279e0238d5693cb011c6aa49df808e301a4ecc0471a9d273e0238e08938f011c5f449c5808e394a4dec04716cd26d60238bfa933b011c61f498f808e33aa4c6c0471a41260e0238d5892e3011c6084965808e30224abc04717fd25560238b9292a3011c65b494f808e3a4a4a1c0471e5925060238ec2927f011c7aa493b808e3d7249cc0471ca124b60238dbe9257011c7764929808e3d1a493c0471ddd247e0238ee69237011c7744919808e2efa48bc0471aa1244e0238f4e9223011c601490f808e3d0a485c0471ea524260238f4c920b011c6a948ff808e3d6247dc0471c9d23e60238f4491ef011c65a48ef808e2da2474c0471b31237e0238dbc9167011c6e048af808e36ea454c04718b122860238cdc913b011c6e14899808e2daa443c0471b0921ce0238da090db011c6dc486b808e3d22432c0471ead218e0238cb890ab011c7a84851808e3baa420c0471c6d20f60238e54906b011c7264831808e392a415c0471e9520460238bb28fe7011c6bb47e1808e37c23ebc0471c1d1f060238e108f47011c6f54795808e382a3c6c0471c251e260238c688f07011c702477b808e37d23b8c0471d791dae0238c8c8ecb011c755474f808e3afa394c0471d6d1c7e0238ec08e23011c763470f808e38aa386c0471d891c160238f2e8e03011c79546ef808e36c2376c0471d051b9e0238d468dbb011c7944697808e3c9a342c0471dc119f60238bea8c23011c7984605808e3a322e8c047196516de0238cba8b4b011c63c4591808e32c22c5c047192914460238e9089ff011c73c44f3808e3a5a271c047190513160238e1e896b011c73844b3808e3a3a255c0471b2512a60238d0e894f011c74a4499808e2e8224ac0471745122e0238d2e88ef011c5a744218d2e4b8220ec0351e063ef2019d0f3204200cc64342f78e3629a20d9c24903660f32049c02d03ee0b9448b842080c7342c4de4047894e12ac0318093193e011c254806317b6352a023c4a9008e018c9048d4b05ee3cda1c7c1a514ca1e72065c85b1645011e04980468177010404281ab010e45ac93e82ee808f107402384b300c6010c0334047883a02ec03185ad00c611dc25980430196011a083c38f0b95011e88f84d709ba4c248d78047092a00bc52289350ef6093c27982370c1e181400d8e031352041c125834f05dd11de27f8c9f00c51076a00806287e346e43f6438f8eb2097a117c38d027e1f82029c4f700a6293202ec01f21120172031c4a900c5086e0768db28427191401a890d045d082e08684e30c7e1842102c4e3098a15fa0dcc68704bd039e1f882c680c70814105841d071e06e495f825d01ce024c102910317ea018c2f880ff1e6a36dc2d48ebb1f7e1e4410d8f3f0852169433e9385272a))) (q (q (ReplayFast.packedGroup 6 0x3492406c28512260a9494089168e73331414282a5053e310c7db8c848aef15dc25244458cea1112399c8731f4a12aa37cc67b14c51b7607680b2836706cc5a8457799a628a20e6c2f1035e14ec39b8457164a436c0e6430184820c02203c6b10a62131c2038576898f14c426346cb895a2f0412e463b85420a543b245f7804a4b92155c5950555176e2588e5a8b9f19d487c4537a5ee253a291c4b11de91386021886288bb3bfc4a082ad13190ce64158aaf1079017602e82f128020ce442a85d114ba0acc3a7845d0dba017c01f93ab16721e542598fbb115e2c5c26acbc11dfd11760eb8a5c874711745f0433980ba2ae40eb83a327560ce2246ca0300be250a1d1c05d15720e8c24681af0a71123602e8ab90746075ca0081571f4a12b44a887d7125a250c4a7803f12290e8e0eb8fbb06732a4402f8a2e823325043eb894f071a0464a1a41f9842a279416989e6836350044a882d310c5058e4f3805f0dcd055e4e2805f043103ae47d886501d61c020a2c157028a1fca04dc493249d01763248339036229740338a5d106a246c42a85d101360414489867702c601743a78347255612ca02ec913115e174407982b915e61e5404881f900ba148a0fcc8551236244c33b85d1130a2ddc42484b30dba090424489630c5625ea0b1c8551236244c33b85d1115e007c41a80f31dfe10a4151814b02c61d3c168939b068e202425991e908dd058e41a8eff1226246c15188550cee1744079816316ee0adc4c241639dfe0d2436388be817311bc3db409b9236174452e8855122619dc04d9387273e1d3c1a384b2813729742e88913123620d44f9885512223bfc214848d02c636b48b484db09c2026c3a78a4f05860b449cd84a30a6e45340fc88070be621742ed85f52629026e76f890902c6026c4f989110d960e8c25986bb150e07f405c86dc891b244c48d8eff054620d421488550cee17440798795146e4d543a7848d09662ddc15b8985218a29e2246c9f3122200841208307101620347ef903d0696412c36e8a731211085e15092688363192419c81b100ce2ae20d8c217091a2ac425681b0843f05345ae41b18b3604144a8892d003e0534563821f0f6e1eec3e6903d08fe288440d8f8f0fae0234213818f02d206c481185c4843f24b400f821e891b085c2258ab8890b19dc1a342178e7212bc10b8ab1090a019c77f8233095a2544496801f10b2087e1a588491285085e257848500ce3bfc2578ab1090a085c10f8a2f095a25444a189410512173c3f287e70ff63f7c5f7421fa37a3bfc517896d0fca173c3994217895e2ac4242848d042e1b2c10f863b0c7a12b44fb839109aa42aa10bceff0e6603cc2e787e71fbe12b44a78217128512362578039121a2ac42cd8485267e124c53981e91f6624d4927806b0b8a18243058fc70919085e120803f042d1336078888686730ce426686f91782245a266c339095e12b45e089e48673010c3248eff0672133448988551236174415184b1122e4eac7dd8fb11f7a1e5445782b7026602443a782d125a22ca2266ca2f095e133439c8eff095a24b44f293ab1f621f5c15b8091154a2502266cfbb15710ce677f88f90f52133402189171226148c48d85d1096622bc36393ab067200d47de82410f2a1b7409984fd012217da266c7391dfe010c2428339006a1ccc5498241095a24b44a184cd0f6e13f247cc7a91f762a6a237c7cd0ff611ba435cfdf0f9e32923f8c24100423f7c3f8930517ed192643580cb280216445ba892911f220c416982b31f4a48747da87710c0a3bfc5b3864891f312c47df89d88c93273c324886c81ab243c25789d8819721ac48f8b6d13b22dd47df883101aa4afc77f8b7b2502032c8d982b711f2273c949877096f720c448f92bf1dfe10a449482a310d619dc5bc877127364d54404880d139e1fec81e86c5241621b41198389029607040c7931e96f30adc5bb84eb16f103565ba8b6d13b22cc448f89290c0a0a7c5b689d916ea3efc435867706e620c477f84290c0a164412083071012202c3e687ef1fbe035443681050466285435e89ce81ab05f480284df090603525bacb75121d01768278133205a17c48558483201e134411e805c96f30414119898496ef40b42f893a296eb12b44944b6d896224a25b5c4af121d09661df82591ec92da625889d896cf181441892a510da041411986bc96bf12b43ca41a78a66069a5aec13b0fe5073685d81cc96b312b4259406380c627225a8c73708ae0f3459290b2969f0e3482089408d9b3bfc36682a309fd2d2e2568d4896872c4462343b385460eca0bbc17725512cf62568dc4925f12b46ae42f7925624e477f842912260bdc49d491d9dfe1cdc22b87211239148e48d829f0965143e2588cc08a1b1434490850f12491436291850d125d11e601a8d1f24b617bc6d4847884534594114491597820acc77f891512812ce67d2891a965f19cc340825e965712b43a741b98eb206e2390c7190e42242a594c7cb215613443534b238962267258fd10307fa1aea58ec04311ed2c4e83e9158962312b46214889911231ea586c4ad18f5276e64080f11b19252e14c8e26837b0c8449c41b18362252c0de89da90b3166c269814d0f6e1eec42c87cd207a14fc00183c7103506f607481bf03792c060a9859b01de134c5804a2f895a280a50cc4ad18d9) (ReplayFast.packedGroup 6 0x27dc0a9810682eb0194071806682a71e9c837915881c75004523404580ca06bc0338071017e1d040718044818b0314071c49f00c9031603280bf00ce04cc0158eff00ba05b4022c05d00820c8c36f802f09ae13740718a45049e01144d485ad018a006a071d4010196017407184b10dbe0c8c4fb892d0fae250c4b487ab127d038e53485ad28021b4c5238f8d15a5019e03281af00ce06bc23b802f0dbe038a05fc065064600ac77f80bf0896137c54d414f820e24244954107854a0a2c4a040d9922a214205fc0650646137c3d4406592a22c8c0158eff1662090a016c61d020d00ae016824305ae27fc01584e30f2200ac01684e300ca3e940d84065805a00ac27190ab005a162c43189510cee0a8c214802b09c6090c0d784d109be08cc454814b00ca2de43b580bf10124e6a05fc2d10ff609d42374065956600b6015802d017e0192060d33f0cf902fe1d6940100820892032d401075a019405f82c3250102fea0084ff00ca0b6425a842909320c8c254814f09be181425587eb0df60a8403985810a221f2417a880f094e4e6c4a74065a80213fc19180650952053c24c849509be25a430284ab05421442032d401035e0dca016c02b005a019443884b314e2500421f4065805a0104191881f1f7a3ec405f80c302e900b6020802d22860172016c02b018206241d681af005a054c0c69401075a0b1c46a402d805a378c020940106460eb40d787bf030e38fc7d8806500ba043429285c520d20f0c7e183a701b2468c414812707690626a008285037e3ec40c441bf850a40c402e41898c76122c144898c824f2c2c2c440c780e612bc01188ae818312cc255940109fe1814580894e80570eb40d78201024e090c1919401008200ac08689e91f8621c41618aa11f620e9c0a9818d077900ae015805d28020804060829b00ba50041d680c105960c8c90492e9035e171418a40c1a802146a015c1af00ba500410083ad00564c1c21f8272805701740d780c70b9a1d1c017804128020c8c10083ad02a60b2c0df802b0da21e2c7e185212122043431b91770cd2062411b80c10ecd00ae1009401075a0b2c14d874700824d7c0d7802f06460e940158189078a429c8ae402b80823fe48bb802b04960e9c3578776837f1d1c020935f28020eb451f8451208e1e5c3c7837506fa42447018fe30e260ef40c685a30311031e02e804126be06bc0179401075a206c0d7805d0dbe50041918201075a06fc39b86d11f861d0c29086a9021a240407b8a3705360b2c0c483b113de031c3b341bf835e50041918201075a0e941db81bf0a374c1c21f41bf875a06bc51b820105360b2c0c481be876f45dc015893c837f0f144f789f1018f031c0df894c874b50041918201075a27a4139818d05360b2c1e242739c7e34f2093c201075a06bc28d832328020edc7da91b31f7a00a42a6807b00ca049c42d82c2824f0eb4100832313d206bc3d98041024e1df420d8a10824f0e94093827300350ede19184df280208041d682cb075a080419189e928020a6c2c884b1075a06bc496892b076e24a22c8c29b075a06bc450848b13b20ede198859308520edc535451b92a22c8c28d83ad04021af416181af12a20aa42c884eb020a22a42ea85928d7b146c2c589510d7a2cbc33b86dd10c51af60d7851b156600d42c584290b2227fc16b8201075a3ed48478233020a22a42ea8789066221144c8899f0f96115c3cb87931f1226644d08a090a2625a44ca451b92a2146c4a882a90ed607bc35e878911c209ac3fe87cf096226747da88458466503c45446bd8d8a254410083ad035e08cc08288a90d7a2c8a0a9c14f02a6245a14dc3ad108a0a6c24542578712095a4a2d3830115116631c845885430a842c786fa922b2a64432490985321d9243dc48b12c22792438d30700b91a6e6bc8a02829b157c0a688a0862b035411f8939128624fc58591ac81430d9c1b1835f06a60c54050869b26f12166258847690ab0b1c509481ba08e3e6422846478e5e0e6432381ac8f2b1e1c1628a968e831d0410a813d110d1d063a0898f026a22823a0c13d026e1fca39ccf091e151b7631c91908ba31f0402f878285bb279c48282dd1305167e16987048ae323ec16988648a370acc5914519a1de0b8c3478be701120c6412d91a08a2f007c36e421f843e1e5409a88ae818b005c11b80c4808b1d040228645046d12de4df84b715ce146c4db44b78a2e14644eb406180c2128425b891b178633c225bd4010943018464c8bd90ba10ece66485d113ba163463d83711985024e25b8ae080c3018402080930c9e017211ac04101271284017930323fa01a2030c0610cee3312030c5d1151a310c662809305e2193c01a8fbd1f620ecc24d8455101212ec25e861b00c215c4348823519920b3404481d1247e4b0c43843b38ba201ec3fd887b25f2126c22a8c85097a17746bc86910c9a323c66482b90e32328211ac093060a2a3462185d1001e01e403d8cc5046a4be424d8c85097a167c3488c8f19920ae41d98ca0846b174424d8455097a186c3488a33128a332208ec661195501862e88a8d18860214043803525f23ef47d8849b08c6115408e801b046a01820b7c0ef24bd024e39c8285250240a48348b7d1bc6206c0b7828b054a3b3460f809290370a149408b7d1bc641a48148d6316ae0a8c1468d3f0126)) (q (ReplayFast.packedGroup 6 0x32440948ccf0f4233440ac85870e7e19ec41388b10efd0546178820104c61b920a6c4a304fa09fc00b83891289051629d80c302660544812814c81eb149c80d90d109862392061c3e30185037627285e481870374061814503b2149c2d99009094a1c2c3a8835f1ff6013427c8fe30a9e0ddc4b340dd828a0ee402e40c38b72037403a84bf067a03740619191032d030e06180dd0d720d6c2dc819d1ffa09c444a40c381ba06d403a80c30b7203d425f8499053e0e4207ac0dd0186458c2dc8145069a0d640da82f104c201d425f817105ae12641c882410cee288a06ec0c3033a16e49d4814501ea08b402e86490a4e40dc0cf8327055e0cf4165828106ae0dc41bd80dd109a14540b989e881bb03741bc859686e30d5c06180f5033a051402e9037064e0abc19e828105963bfc29385b9206a4ea41d78f8724360584051867f07890d5e07a819d028a017419e8527033e16e49d4844d0352165a19ec0f5064e051402e8527033e05140ce8b3b05de4c8a193c5b9033a051407a805d206a1d14293822d24ae4c8c16d81a909f21ad49e542af833a051407a805d206e08b406181790e5e111c91792cd15be25242028401274a228a140c6cd1391038e07182ee847708ec31842398bca2242116c0f5033a16e40a291f500b908a625680ca81eb16e484240c3833a16e49d480c30452495c59d81a9077a497421d81e5045a067c21080f4845b14bc27c40f5a3de005c0078015264606a40ce8b3b1daa0514177823901ea238c820837904464ee415a8433031508a606190ab033a16e49d4803b03b240d4881874524ae081626180e11fc60d6c024840a83b3051402e4197872e2442061c19d0b724ea48fa85790afa14c4297874b018648ec03a84bf1222065c0ec84af1a55065e01d8e588187065c06191ee832f16e40ce91f5028a24dc02e40c3833a16e42be874b032e3ff40a293a923ea15e4298852f03b24c8c024804b002e003c17780c3050244b419385f3055d030e15a805d097e01d43c2925d03ca030c0c541d98096003c0a28fa500f64c8c15b82ee828b06748e591ef009a0124211847121563f8c1ee8205084605147dd91ef009a472c23890ab0a4a306c35180491fc64c8c0ce81d91f5e0f247fe86d70daa1b648bf420588460dc41ab41d988463ef40ec81db23de0124026800f239611c48558fe3028a3eec292920d264601ec00b8015033a306c816822d0be208a41c38667067a0812211c42306e342e41b84423828a2a6c0a287a887bb16e48eb43bd8d7213e20a2d0090b66149c8f78049009a067427c8fe30d4a0ddc7ee854e8283050409e8145115d053e0a7887a86af0e4494d8356876f073c50b412588260f7409290390e250ed602881cd01da03cc6e641cd93b6397a013c3bd1d4607346e983b7199a007c47f83b51cd203b45ec83cd0482009c79e803f00aa1edc3e1841d159635aa20ec49b1f6612f430f92f0804f23fc5ec83cd09360ed473483bd1d460edc66681cd1ba6009c5e48d6a804f0904076801f053a05242fb87c90f8a1fd47ef87cf00aa009c00484d10422177437843b591fe126c82a83b4877b4be447f43b791fe309c67841cd9ef6227c7bd88ff1f763ed45ec844b1cd23dcc0e683cc876b3dcc2568f7a849716dc0158043107900960158673074a06bc97c8691190e326c59a8cd1097610c42c08025188e07a47d98a3b008b17a436a8fbd006a1a4434492f900ea171c1d884a304161bcc02281868417092c10543b1894a196c29890fc838f128c33284c70afd009609b8025053a071c03943a598e228641d28b1500550e961da8c71076231b41d284b118610e966378fb507490ed65ec802a876312b463843a598e20e946318c65085200ac6358c4d01de163c0d781051f7a061c20e80f918ce13a44e189ad0b76115a1d2cfbd030228621b9c6db186204d46174315916a0c5446d432f83261ce218ac4e901de315a188c553267630ea182c10d21d90bd625780ca85b342442998573065d0a8e0d593428537214c51f428982da1c4a13ac8890b4a31f42588c3304ea28ec25d427589361692139cc7d161a2c542d24251834a10cc59b8fa1011209e423e424f8a660694188424b889600c45ec82c300f5071e3e487c7101e40f418291e5038d010ea008042844b2c74a0088f6837f33d42458b4519e230e45258add079a10dc0828d310b4e06c497c82c48363122c4c085af0916198407c921f12fd062659d8089141a07920baca3d1081054e1a880cc820f108c3a940fb9082162c4288bcf0d09038e8b593de819701846634027804e090407691bb0a2d031e4fd85af0c3e25ba062c8eb0c3e248a02cc021007e10a483f8058817f1c1c92040b38aa20fcc2a740678072118a022c4a520e218f430e86aa8057019419180bf00ce00ac36f80c5008a297c589404594da06bc2af80c501c60c8c2688023008a1f243e287c70f5a1f3c81e84af121e03bc059800b018e063c0d28b0b0385031e489808901f60b348c4874e818b038c52f825116d629b40d780710e820c8c26880ef004601143e287cf1d022aaa022c0c7095e2032015c067017e2aa4033817500ca017402280c52802032c05f8a5100ca0c8c26e84d709a200ac77f80ef0046041c3e487c50f8e1eb43e7903d0b5a02cc04692150e7650cc0c78b651229041e01184b100e6) (ReplayFast.packedGroup 6 0x41457b80ab12f225f41f680af12ed02ae07383f70155043e02780cb015a04cc434802502be31142de8551188214a42c680251882032c2de8c47019230e40ec8c37051a057c6228b191636013c5e9923b187a03e416291ac815b032c0548025188e032461c81d9186e0a340af8c4516322c6c02780ad0b7a05e443485510a5231042c689f124760b12056c0a9004a09fc61781d9019230e40af8c4504ea10c40568c311e16064c7c487e326b902b613a8025188e032461c8c37051a013c1cc816d1882041457b894d01ce254a054c02504fe30bc62380c91872076461b828d02be31141638c3b015a312c38c842b0316043c993827508ae16540a580a914fa152c53b410f804a30ec61780c91872311c618831101220e3408d909d0ca502b60c58025021e30c461d81d901920b1c13f8c2f188e30dc61c828d02be3114065804f0b764c9c0a382750e5a10a4056858f188102b602780c9150629dc85f8fdb130202b4537418b804a2d0a087c0251876076406482c704fe30bc6238c39186e0a34065810f01220e3409f811b0fbe1eb45128c490d1a1de44f6818b240a060a13fc0cb009e019e24d806683b3009413f8c4703b22c4213fc4b10bf2076606581d904fe2e6c62e427f896207640658025173630ba0ecc1d901960324012827f096230e414f92f9186909fe06580c9004a311c64d829d25f2321a0ecc0cb02be009413f8c4719960a046388ae503b10a060af827f19962cd459980c919360094623804f264e14b413a9071198205242c786fb04ba0e64153921484ff12c414080cb009e2f7c0539327020a0094620815f188a2c6458d91590c7a14b48388275009e032461e80f90a6a2c7c13f906f05961cc41cc4281819612c40728bcd004a30c40af8c45014e09d41b9832f188103960128c31019230e40af8c450196013c624867705021f7c3ec887f1116217c14586f109220f042ee924f20aa17d4305864d09ca09d432b86550e2a159415582cd0e7a160462588a30f36039450b428b804a057c6228c3d051609d49b58c4085172edc0654281804a30c40af8c4501963c2c0eccbb704e9032e0128ab2809f076452981d902be12c4665849b02be013c23580cb25d2137c660905509d2041424388c884ff13a4077897e809f07641cf81d914a6013c13a849120aa032a027c1d902be2ab413981d90196057c26f84d7092209fc6608c5d249e052419784f705420e9412e816d009d09fe25881d9804a31040ec8275004a26745db80ca84fb150c25241d982be0094622858f035e0764065899d1632032426f84d7185e2bdc082827d187a124492784e509ee219c1a9836318622204296915926f209e41ff427d819600944ce81d91892057c622846b09d24ba44e185bb189619e439f89cc8197076401280cb0736076417a42738192326c01284b11871090e1aa836504c218ca0ecc1d91b4e294a116c68126a508a6064822919220a94645422981920a641458c9a83b300946238b11004a267458c8b1b08b6226a0cfc0251fee26720b8c6a127e5057e061827300564be401280c9033e30e40af8c35053e030c139802b03b2310c2d78b19163605c46258431173630bc0828c4101de169c4d789812586290c16241d9895a057a0cfc4b102bd06762d7919507f614520bbc35306be0d8c32e8a9e82e3030c1398ef1005505460a88cc482bf030c139802b02a22c5466240c981922f644a84151804a2b12086c025073503260128bd91645019638386ce80671c4c0d1841b01110096012803300ca2f6464d406592a200ce01982290066369c12140339f7e0542012c065004a3efc121402580ca030c0128fbb019241140868c5d1982321c0198ccb19a24eac93b92a920823edc662858318e209740998c91050a134c513871b023b215c29f410d80ca0324822810d02ee4aa482092ab02be21dc1d58737095a31b466483b3191e32841c6871908562af40ed8aba821b019406482f108e103260328025019241046438c89095a3efc25040c980ca0bc4372806527563eec93b8177019612b462e825d192231c417c8cce80cb009413a802b02a2019422592af10ee032497c8aa2819309d41d2802b05e2032c650812908520eac647838d01921a3485c84bd1986120c9f2811c8193328466284570e6e332438c8aba80cb054413a802b020a067c43b819d255241040c382510192330c62d80ef021a03e40328caa821b0bc433040c9833e05440ce92a9030e09440b88151033e21dc13a80c919962c042eb40c982a2067c43b84d304ea03bc015819d25523edc820810505e212b412e84290cc2097443b80f9195e13a44dd89ad021a239c06483db1396265c1dd89a4833b0544012819c833f054401292ab033b321c2568c8482e32c0c62e415184ea00ac24d815082b333046658951092e43543448caf01f233444278aff199d019627488c8804b019401281519f7e28ec13a84bb005501960128fbf0936019413a40258486126c01280cb1f3e090a012c4ad02a209d412182f102b24abc01241599f623ef40a8820118ba056415c825d0692061c19882511996090c6608487020a11e407c90cb195d05667de8fb102a209d4121820105e20b0c0b480258936009425e415182a21b2c10082f102b10546121820105e205440acc471019505461d68fbb018605442568ccb18ba)))) (q (q (q (ReplayFast.packedGroup 6 0xacc90e848e833f012c9ec419186a60d7c0d08896831b1c3402f872883171ea40fc418997b205a60eb816882df030402f8abf12e105a62468aeb00be50420b2cb95095a2e620afc319062e091c1644159879e4f0485441518e361c5c12e40938e7e1224274809315fd04ae02481a1010904564fe81490962375a05dc3f9070d015e436811519be094402b80bb24c1045643680bb24c24b2a05dc49b10d9015e6d38bd90186015c030cfbd0de6061a02bc06101863ef40c38ef11f62030c05d81050046045402b83fb07de3474339815102b2057c158812b1c420d1c716415f91a2230c21887171cb5056674e8f6f068e3b2a0a8c1050b0a0f3437e8ef482570ed486d830e8177030c01480ba80c3015c09580611b4e3d8a095c11500ae030c028849b097a395c6e28e990d2a057c7794115a552030c1288a2c821b395c2568e5a81df030c0c280cb815603ba05cc3fb030d015e086800d801a030c06580e5004605444478089010a003c03d8079030e2f640ac92ab05720fbc0828057022a02e46db8dcf1b4a12242cd812b154d02e607281510112030c0658085001e01ec03c8bd9030e0ae4955811500ae0034011888f059a05641f783f507f60f9408280b90b3605946c78d910262122446241659182234445f88c311721c7438b8241066d04561ae8da722d502e623d8db51b36365408a936680af003406180cb01ca008c0a88089059a0214007807b00f2061c5ec815925560ae414283ef07ea0fec1f28133007a041400f816900ae057c05c8091095a059475640b9895a37da02bc01f111e05bc6f48ded1bce122426980b900ad05be44784ad1d0a2e947398489116e234445f88c3014e06440f9831c82d3041401181691cf63a7c73a8def0b361f5446088bf11860e4c218872282d3008c00f815f1df237e426987570fa64504757415f8046090420e400d8186032c072802302a2223c04482cd010a003c03d8079030e2f640ac92ab057200f42a2815f003e02440b48e631c4a38c423f81ef001905a60618169095a388a0b4c01f02d238a47178e27091211fc120909282d3024400f816583de459c9b3415f9b0636046bf8d891afa122412080210ff24d9a0acc0f301e20c3c2568d8682a303947de8bb50196030c0c380e50de615ac2528efb1b4e0912098c8cd0257230c17f88b88237144c46740e5818603940a881310256046a0a8c10d020904c606180cb067d04ae07980f119a9032e05580c904a2032a08dc10d0045039606180e5095e2a3a086c49d0219039625780e5015601c4077c0c90195039e78e89fc81cb01c4061886f030a039407780e7116a4f74678410d805e074a073c0c3020a0394038818510de03bc45a40e5818601c40c2886f16de33c4011810501e622d206ac533094a06943ce857f038e16d478293468197030c21990cf073a2cb2064c0c901aa1afc07382ed05d2039471f824f015614cc0d280c3094a197c0e380e1286604c406581250e2605941f28105021a22ec46888c30ee62332086c10d0045039e06a80c90a66039c24184a50cbe12f2073c0d505da0ba40648e3f049e02ac29981a50186129432f81c701c250cc098871302ca05a41f280e70936046a091c1a909f1046e082802312f62a0421b84870d020732087c0f30bc5043607980ed167a121a073c903120e1acc4a540e58a660ca40d285af256a464413b879d0e9a426431a9349051203d2064c533019240e421990cf02da00ca06ac1a5011103260618533034a0e3c0648035228a224c0709433026205a4389918306be0bb40d38fe30b9a07a434380e4819302ac06181a501120ba40a78533071e4074194889301c250cc09880c901ce173406a8901141e297447e85990671039e37b81a92345032606180ab034a02241748533071e224c07094330262032c17582ed203a0ca406489010b9a1a1c3cc837f137211441ba829b031a3f8c01c80d081970fa496e40c98a66069484d40ab8a66069406180ab26520054007804d009204c45ec805d05c60e3c27c8fe30d62032c34580e5083e451406440e58cde183423440cb81564ca4024804d01862f64299805d071e3f8c58740c9834a14cc098901d065219ac09583a6815710cc8678123015502b60568efe815f221c49682d3116502b614a845c815750cc0b681a50a6604c404482db0065018e4e880628153480c0c782cd1001029e048801f007e4c6c87a404fa276156a011c04f0962054402784b1004500961cc816d25720ff405191a90e75008e0118c5d1736032a011c0ab01960764027822902be032401280ad0046029c13a85bd20aa481405780a902b102be90285bd01122cec0c485d90cc605e442a40a783b2013c1148ae50749008e056804f0046029c0ec8229019603249938275020a05240548c9b198201cc6d5858f01de232c0e588b50b760392056c04f02be2ab2055c0cb01562f3413a40ab84e602ac0278023014e076411480cb02be03240d7814900e604143e3903d015e2b941d28661015a03e42c780ef062a072c072c16d14fd02be0af8cbf02de3332056c50f009d02ae86a80ca815312c4027c1d9019603240128c47187230dc146827f185e02a40278c4b021a310c2dd8a4b033e0392027c025188e2c44054802504fe30bc62380c91872076461b828d009e02b4099810f04ea0dcc21883991882) (ReplayFast.packedGroup 6 0x3c8e2869d276a4934213808d071a2d7c00c85450f463bfca0080231f6a27843f980ed06621d2439a89a2811b0f5c4128f891f4e09ac9e881ef0f45020e41e8a050e2213cc3c6813903de2b6a029c08d00a6020c0b1809f93ca11dc17881b50f2208fa046c08d131a014c041816313b2500401186e713ca00644c782f1036a12a414981ef00420854079803f150e0d2c48287b70f761fec3d2903d04d60e3408981111dfe070c2cd85a7122e14244c1408d80a6020c0b182e313b25004011821501e61b9c02f847705e206d400c910727a612a422c8021150e005c1a5890505ba4d7c04587bb0b4e19ac0c7903d0392070c21393c9102d020e02986e72802008c4ec8489007e11dc17881b5018624145f0883f00de020c4c682db050604844f3805d09520f440108983089e16fc18c805b847a096c126805b2002420a041c0530dce2764a008023018624145f088390fde20fc01f89e5047e020c450803909be3dfc0b980ff0bba12a401081ef0526328c3d7408393ca014c37389d92802008c061890517c220fc03788390032263c01f809109fa11cc11e84a906363bfc14b822e80f30d4c8c64053809a279423b82f1036a4a34447920309e22a844f381f9033240040618449120a01744ec805300f205644c14079809a1cfc33a8dfe80a7030c482804d0b0216fc4c1873f0cea4422027c3d113b100661788bd9036a014c1a0805d00a60654260815d267a486c04181610022006404f82e100f2013c129831b215617c411384c923e60f840ef404f80a6020c166921b011a24cc0ae82f117b206d41a08b4d2756030c02794010046028c01f80ab1306279c4f2898d114212a448285cf08e62212055c07900a6020c17082cd169a030c90d809f011a013c99e83891266065426082f117b206d41a09401004602ac1428a1f266e27dc1b440ab803a028c01f84b11282253c0f7916704d1028e38286110e021ca44a186ed0b9e22349b3407980a62d345ec93ab014601e437340a380a6020c184830b24360064008819502c20c340ef809f28020574084837904462f64046933d071224cc9d58023007e01e44f2898d15ea1ee4254407980a6020c90d8011032a058418681df013e0794a00815d02120d5417881b501464cf403c808306120c2c90d8019002206540b0830d03be027ca00815d02120de4111838501d2013c061933d103224cc5ec9345146a179a03cc5470e1243f4234405381b6014c5ec815700f2013ca008023015619242e580eb034e04ac4fa81f880a7026c03c804f17b202ac2e5888f034213dc89986a50d6204b439a816d00a504b60278bd90156172c0a340db809e0b8c34580db009a180445193810aea19ba06dc2f117b206d4171868b0d82064403c88430a5a013ca008023015604b40b4866f0c0606240b3919d268e43ac27d85cb01b6041421e862f01322da4494416783121a2c171804f00f214b4055812d02d242444218bd92802008c1ef80db8b96036c0b341898d160b8c02780790a5a02ac09681690cda18dc33786c105e206d4364861720c21cd4051816d0d6e20cc1f3831282d32064381934682cf20f401389830c2227d4415412d8d160b8c02780ab00f22f6436085cb0259057e43a815f15e21d84576415f8eba1db4577412d8a5a0bc40da907880f302ac5ec805d00f204b45ec804f07aa172417881b505c61a2c360819108a6057c33790910c06059c1a7843d06ea1cdc77f87131075059e02782f1036a43ac1b4843508264d2c217415f809e10643a94079825a013c1788bd9036a0624171868b0d8227042b190ef032223d400782bf24da4ed477f83d50b9201e4092883a825b2f64096868b02d22f64096868b031504b65ec816f05e206d402e82e3032222940d1869c82572f640b38156823f12b449d40af84661332027c2f117b206d4027805d0d1e0b8c3608191138222940cf81a31f01013e8d98bd928021b140968233038e04ac324804f0156008c0fc811f015e27d40a4816702be50a444784d1031e2b64845924f0fce120c435415f82be160477f9401004601c49348a2b023e1f1c4fa903d0386063c44781678b3e12320afceff050a3ec40fc80ad055a44e4246412d838e04ac5ec815703ae2b42095c1c717b2210c568852d094a18d481c9401038e2f64362810505e206d434782e30d822c4c0c88843009e16040558023046604ac09684fb0f2200941fe82c91dfe28ac056906124d21cb43e38989207a072c21383c7062649e44bb412d8a5a40e402688a30786063c3238eff145602b40e18dab24d104ae5ec94010d8a08cc0e3810505e206d434782e30d82064442180ab112614b481c898d13ca24144ec84a50c6a2c4c27d87910dce009425484e905920a4c4bf411f8ae224fa027c1a7038e02ac5ec804f02ce05b408f812b28020414324812d009a2a842789203267e0bc40da81cc825b5004011815701d603cc2c788ca823f0bc40da82e30d1e2704877812b0d82022400b84390346047c87b815e809f0bc40da804f0342068c09682e30d1e27043608f81033d04b602781a3034202ac17881b5025a4cfc90184f1039b10e43498158825b2f6432481c701565004011815701d603cc2c788cb0d8a0412027c52d038e02ac5ec888f0e7604b400a84cb1382013c07541c797b2065422788a500ba05842df81e4834f)) (q (ReplayFast.packedGroup 6 0x12f40078039010a021c56c836f00c6030c93080d501ca03bc08286a3169222d40378f8511b2236c23688dc80c72ed424d8461097a1a4405f8455001e021c03a803900223ecc97c8da700c6171c2a4854109ae1374252809b013e006413c8367025e181a04fc001154245ac11d80cc81370004371880320de054a031c087010a16f490c81d503a20c14252824504f209c4201806302862352047c0011f7a15247d880c327563eec37281d1060a4924044408d8aae4d442a840638002018a041c84f020e022203cc8cf1196141c464407180ea150c29e905306ce0d840d6406f8436391a02fc95912b619044ae405b80022dfa027c9470135001e39f8093040d000600084b1000d006626e8a66800f016c233805b0002006449487d700be01745018007018624fc447818f009e24ec2c6873f0ace217c45387d9229224b2027c2f1036a016c0038daf00be01742df806f009e24b2037c05f00b6001c89c8941111e063c0268087059a00643eb805d125200040389401004604f404891490fb61f3c35384d1245e09740568800800f017c02e80190fae0bc40da805b267e50040118001127204dc003893f00de24b4048807909a225a428b89410fa21f1c4fe82910c8a253a03cd40100de041402d805f00ba24e4003893f232224a401180f300321f5c000813705e206d499f80791276169c32284930a3e253c927893508c225040b884ef0bfe182430582910d76019425b89fd098e1da483d40798a4e000403880190b6210248b6406f80be0174453805a800f00643eb8001026e5004011805f00ba24a400e832f13a6064c49687e50fce40143ec8fdf0906045c00390bc80bf4a3402dd4010046000400e82f100be016c0378bd9036a27dc4a1893f007e12240618939091a04dc25790bd12261edc3c885270f86253c81c8ae313f901de2d785270aed016e02d806f97b224a202dc0012802008c178805b17b206d44a189f5068224e202dc05b17b2280a02dc5592802008c5ec894317c20f4441c883f12761fec037869300ba12342df844f2802008c4a18489007e27dc17881b500b6477418c8285059a0b6c17082df1282056488b82670332253c0f581e70076035a02dd4010046000400e805a80bf00645ec87d6809f05cc07e400197b2000201ec0b3017500de01e8813006d00f64ea89870c86275a01bc9771336190c4cf4001803200f401b804f0566000403c805f16b201dc0478eff146e0aa404f80a3240602ac34788a50e42063c0418b5f095a0e340468834813f0acc595405f80f20acc00c82f1243a3ed477f805f098a12d43d187331472196404f811d0152223a04fc0190f460acc25a838d0d1e2294279818f0e320236216808c80bf01e4159868b013e1c3402f87292406028e1848fb0813f487477f81d7015501e603c921d1dfe1a2c0514079929e0acc4a081ef127200643eb8913027601dc0478eff01460a3c1c6868f04ca24ec412815127d501de00c85388003013c01b800100f21352000c037009e3efc15980192802008c5af8bc11f7e3eec0008efe809f00f4a00802300ee279c0fc80c3120a1a4c4c1809f009e1b9a04fc03d0d26260c03b81f9018624144f289e7006e12a4339920322720b344c68af926cd01de345803c806f3e9404f80771dfe00647d2898f13ca11dca00802303f204844c684ad122e00dc37380d101fe2282068c0c3120a0e3414b813f0746276201bcfa500ee3bfc00c898f08ee07e4090898d13ca12b448b838d052e0bc40da804d240613c499c82cd04d21ffc3ee80372716228203bc03d1f4a11dc17881b5057601dc8e480d10dce36bc99086090c3a24d2068c03d1f4a279c03b80c3120a50040118693009e260a03bc03d1f4a1a2c0fc4053958627ca01ec0531f4a014c01e8019006a408403b8eff00f22d7c029803d006a408403b8eff00f20acca0080231f760006256874f09660004457407985660064a0080230fae25044a780011f7624b201ec2b3003200f40688fa501b600f40b782b305e206d400c80eb091a1f5c4a08939129e22944e090ef03de01e402483691ae60a1415f94151dfd03ae06d803d0566006408c81571f620afc77f8afd00be03aa08ec4a700be1bb208cc03d02de0bc40da8019023103ae10c87290f060f2c37640db807a05bc17881b50032036c075811985c622944e090ef00f201241b48a17084a0c64337860f0c323eca06dc2b3003203467d28035090100f600c803d1dfe48740478538807b3e9401e82b30032028c06884c5096a129c3d1829700be04e4376888f2406063c1668801095612b47da84b281a30acc0eb818d015702ac0ab82a92802008c0f7838d04d61ff43e78a1501a2017c4598fb515d503463778fb5282102ae00c85d081470acc00c848d0fae24e44478139031e046201ec4f102de0bc40da82a303520da4159801905c622944e082bd0a32063c00a800f007a0ea477f85630d3a0a1492693b50106471405187d7128224e44a78b17125a3ed4068891309a21c6c2d08a270239028e00c89c1001e13c40b782f1036a0a8c0d4836905c60af41d48eff238a0acc28c88a5031e158c14280832802008c051870f0fc212d4256874f1f6a23a450a83310fa620b49e740a389e205bc17881b5054606a41b482e3057a0ea477f801905661464452818f1382158c14280830e32) (ReplayFast.packedGroup 6 0x3f1c0374011801e08d40118241003a0a7c00980450936001c0d780630bba043c0828025045a00446ad8d6716aa338400686911ac22d4c6a48893126a493c3418d650c16117c33b84b68023001c00782350046090414f80630bba01140878025045a06bc0828021093641b46af80110d1249d44fd8a4c8023126c836800f053e0114008868100b5004624d906d00c6177411a8023001e09040128021008a17bc2f48007060e10c45b18b611ae243a444184a51a5200648378463017600446a684cf0696122406e40258042202440587ef08e90076009800f008a018c24d8007035e08d40118d631aba401483680f3020a338c6b785a7018e35a45a98d4b112624d46b686790c1e182437c4013801e011403192f9000e06bc11a80230bba0074258801300ce2e6c5be8e9f1ec2307460f824101e6018410b807307420972009c4b1046a008c00e800f008a018c97c8007035e1774243801316fa3a7c199807304820182009c23500c6001c0d78487020a008c00e800f0bde17a497c849b20da004c0128ba71d4a3a6c5d48ea71b2e43a433d84310b4e05242528aa7039612243f28e890f8624d4039860b0c122e0c00c84b6804b004c24d906d046a018c00381af090e0414011801d001e1774120829d004a0184039811502924ffc2d38b7116e637548ac80c70cf6220c01e8d9d1b6e006405d40618f92428c3e240259ed63db46e4867b086205244234013800208d40318007035e121c00785e925f2126c0118689113649d412189fb0b02004c120829d00c23d9c60b8dc915ca0f6405880251c29018601e8bf31e7236dc1ec8ae502921bec7038025804a097201ec03f13ea122404f8dd080273a2474d89f51d41003e000849b001e0f3401e906d008a12b4009403d8002003c1e6849b20da0114030400f80020114007803d00c3292469b403d801e01142568001002712c4699400f8002003c0098045007a12c469c403d8002003c009849b200a042c02280630bde17a497c8007035e08d401186891136090c2c08437020a43a481c82c50f0e12c40d840138002011424d8007046a008c69b8f010d1249d44fd8ee31dea27d477e400f80021d6402292f90936001c0d782350046193c030808f200a003c69b8e7b1b4a052407680b10492004c01e86791dfa1cfc1558df902da04144af403d8002126c80280631b4a4be473d80451a6e001c11a802301da02c412485e90bde042c5e390e9094a06bc4fd85af00ee041404d8ef48027000424d806325f20114030808f200a003c6d28e7b1a6e001c11a802301da02c412485e90bde042c5e390e9094a193c0d782850f0e00642318011002648546fc82ab1dfa27ec2d78a43232a0284082861b0c3e00f41f482e704f5003e000849b00c6177497c804500c2023c802810b0bde17a400384b1168a342466c90e9088a129412480a30f0e024c00c87cb08c63e24008800f242a339c88c82ab031e34d495a808b1d6627ea051c001000e018c2ee804525f212c4684849b00c2023c8028cd9088a09242f485ef02162d1487484a50c9e1d640d780a31a6a0aac673855d037d028e00080630bd217bc0858045168a43a4252849b200a001c0d7823513f616bc03b8d31020a026e30d860901ea05dc0ce89351fc5024e000800700c6177402292f90962342424d8061011e401466c8445049217a42f7810b168a43a42528235004603b40d787870032118c008921519ce04d415590591a6a08244fd85af1a62041430d861f0135023e00081c51a65018625780010f3e01160008007035e3ec47de849b097a1a4496180630c1201d425d85ef03d202a42a48da7184217a497c82350046082c2e382b92372094459287ed00c2011455a88c301e6020c4988bec800f02cc003849b25f212ec04781e8810709641df8f6c800f369c05980c3093612ec2e0808300c612f430d9055046a008c05192f90bde187c304869f126a03e49698007017e03346a54007800219cc0688093048234d41e680071a71024e68c8d150126346a068c001208634b2066cb4b017f122452b8a5b14b229543ad84e9004d02ee03189352216183c4b940b3846a008c05180b319f602cc24d84bb14760432059c49b097612f43488063016607a451d85c704a2059402240b3846a008c05180631a02126c25e86911a0a369c6818609126a33dc2568cfd07a2498467f40ab824603e2054c78b0a8e1a7a051c063014602a405580c309364be42f787a1097612f482a861f0c36020c34f85810ce6182449a80f90a1a02cc0628921124a0f4c1208501004e15b474540b3891202b4120815a815b23b428588f2815712c405480a309364be471282410156226c93a8e490af61ed425788371cc62f842d78e66815702a4258806325f238941208b99172e1acc051801d0bba39ac4418e3101563924244803f047229042748133095e399c5218e628157018c25880a925f238941208e6b0936014449a860f0c1202ac082830f12e612bc33d8e6320da39b2055cb9b140102a66d380a30152000453240a98002018c06184b10152126c3d084bd1dfa0f34304893507a23b8a054c0011e01028e000852300c64be424d8da7097a187c34885db018619e42588e9b1ed63db47b38241105d027e0a48a40813725d44b5851d12dd01be33b897280c7369c9818023176a126c22a8fb308c2))) (q (q (ReplayFast.packedGroup 6 0xd2c109801c811b001c006c10f0019016e0da8007012629d48c8863900b5019685580b480b7028c85580b50085014e0649191034a00042198279011100b647a80b2804b014c012802d14c21b9a016cfbb004a014c00e82190056250c34b805b0e52019407f8f7f200a1bb42ee84830482008401693e080cb014c012942080b7014c0128943270e504402980250432007477f84290056271c060874901fe3dfc80284df02fa0d0c37685e90c4a1e0c12090e90272278c772809d26f5014e44988a700b9010e258800c80631acc10a402d8fea03cc3b14025804a3bfc032802d001a010c0518093036a02fc01880ad018a018c0298f7f200a0d0c0be84eb0e9203fc2f4861d00ce016c87481392072281c33a80a080a7026c2e680f4806300b40518031095a026a018c75900ca00b40068093036a3dfc80284df02fa17a430e808d0b62031a012c065005a00340218031017e00ac01f805108d605ec9c3939f00fe00940078285004207bc04f80f301f60d2c76f87b70f76019c3fd87a5207a09ac0898111038616042cd85a7013602b426f922c807300845fb8f9527c100b6016805d00a60ba401c89a701c900e602180bf0072014c9c38eff085200b402c40538072014c0684083895a242a02cc0db01b9014e016803900ba010c05f846b273e42ac2f58eff0dd6136c214805301ca171497483d500c62b245608721010613a449f4053845600b44f0819700a61aea01cc065153600b602180bf0056019401f8f7f200a1774241802d1a5603fc254802104822fdc3db87ef0bd217bc30e862513ca23c49f086770216263456b89e6805b03fc06780390c9e01640be84df224613ac8028f7f0086125402d87490bd243a47728555005a1cac31f9190819f00e402c817d09be448c2758343200a3dfc02180bf056e4e1c24a894f0f463bfc33b842902721d242f4861d21d2281c7728555013b1e3c031403980b205f426f912309d600e415b84950bfa129a01cc05902fa137c89184eb1efe00e423580ff092a129c02d87490bd21ab487480e126fe155202cc4eb050a05f426f9123200a120c7bf85dd0072010c05f802b007e00841208bf70f6e1fbc10791d5065a034c04e8059102221a487e405980b205f426f8043017e00ac1208f7f0bba13ac1429005090600fc5fb87b70fde083c19680cf01d2008410881f103da47543da88370fe21f9c405912306864e1c77f84290602498c2fd8879100a0b5420781c1027227e42fe87c080b313ac1428f7f0bba010c05f802b004209048028483007e2fdc3db87ef23aa1ed441b87f1101621f40be84df24c604549c38eff0602194402c4115928219dc276822d005a16c438840658f52043c02180bf005600fc802848300ca090414e89eb0962290477f813702fe1f5a032c0650da5043e25880a280cb03fc3d4404380861ea47dd804315720192086c09b095a028a032cfbb122d010e07f88f9067611ac0218859021a00e40b980c309b20192086c32b064a48ca032cf7f0bde17a426f817321d215548a98064808723e44a790050906010c011803f0186028c49f8bf70f6a20dc5f08928817f2b444aa8b91021a008c7da80be821b01cc49c810d0e1e0a3401f81bd1efe40142ee848301fe1314083802123aa3e545fb40bf817e0172086c939064201cc9c38eff146200e44aa8b911efe05f480284df06461774827848300461314083803f17ee1edc3da87ef106e083c19680d30bde0274418906f22ae464447d40118a4e0e2a003c011095e001a02bc0571b8d00060008b2c8217000459740d980020362071c00101c500b6000802c820f00040ba40fd8002437207dc00101f503e6000814e81ef00043ca40f5800206ca075c00109c1039600081b881bb000417b40db8002247206ac00114190346000843e819b000437240c78002097a062c001088502fe00080f6816b000405a40bd800228fa05dc001082d02ce0009046815b00041e640ab80024de2054c0012585028e000892a81430004493409f8002247a04dc0011235024e0008918811f0004439407780021a62039c001108101be00082ee80cf00043bd40638002115a030c001058d016e00082c2808b0004165403d80020b12012c0010ec90076000868480270004130400f800213fa006c0010915001e0088045125e000400782350046004c12080110a76011403185e925f2126c00381af01e60074012804d126a493c30786090972171c006803900ce24341f882c50f0e08dc05e8962804b00740088045150a0004008853b046a0094006806709b6018c2f7801d0d3e001c01180f3001e004c120804525f2126c01e8243095a2d6c6a583b115d21224837870b02be0b143c38f2512f500f6008853b046a003403384db0936018c339861b0c3e02ac05680c4804b018c2f780110a76007434f80070b36003c11a8023002609040108045093606bc2e38a4d0972226c30d861f0cf2218200ec49b0d2212f2009c011008a4be453d4011801e011403185ef0bd24be424d8007035e08d40118013002234445a08d17167e344c07990e9200a41b425281051a361a042d38aa70912343449a860b0c1212dc4fd845f0032192a008c013001e011424d8007046a008c03185dd0482007414f801100ce2e6c6ad80f3004a08b46b386911de235845438d49112624d49278d650c1e) (ReplayFast.packedGroup 6 0x37426b8f83018a4bdc06d8005008200e48a18649008613a458340438052030c06380db01d61cfc324858d0eb2001457d8a8b160a10442a381dd008a3c142004039807a1ca45d78770806f24d4131828d007a03dc5408a8b152a142c2368696805300a40018007006d00a60038029006f047425880428067021c5938606805300a4847807b0082046c042827104da4644425401f81822d4c4b2400b82aa03c40734009815a24140ff86e6800b00a48104003800e000c00480cd000a02d41904009806a000c003800d001201747df92bf01421c3c4e28eff0406423c2a24009800a000c003800901860c84061800a8013000c00380091f7e002e4aa8b910f210026003800500060c84002800717824eac95480331dfe1bac00480dd001a00942ce87210b862af45848a05085642ac5648305039e414a004c00701c900160018007001a0e444a089f701a224e401a8bc127563efc0668eff0fae244c5a7809127162a943ed8a030f9e306c494847f0202045a001c00701f2000c4a08005129e07bc01580d1003e00340128929021a250c543834b014e24fc3db87d70ff6032434d400580560344076801f001a19148558929128613441a58b530f6e24fc3e687fb1d021f5c06481a5140601745a3931e8007001c00280cf01f2020c001812b01ca002401b400581f2001c0418003000a002c0728037805606bc0068025020a02d401b898b04822d6201bc0b50d0e1d1c0648035004219bc11880130dee0df47de8fb101721e62010c6190c1e1192005c00701f2020c001812b01ca002606481af00560034012902d0be219148558687020a287407f8009030e1bac02f400984021d641d682c12546488c1f983f9024218b401b4005825601cc04780050f22048a002c09301ea0394015800d0482008404680250ab2032404e88930136015c01f834b09121edc3dd80390fde1fec3d2903d0bbe1784106936704d6025c04a8113059e044418f836d0381000e003802b01d2020c00380350056015400180cf003e1914855805d0c921ca4268910316a60d2c38f87b70b621f342038e81022a1e743f0400380aa020c003802b001a03e4002800300ca00ac00f800d205a1914855805d0c92120c38284d1257e42345a98eff0f6e1eec432842902961f3481e91910b6207047408067031e1f04389931e800700ac002801f006a08f400485f10c8a42ac02e86490e0a134495f8b5306963bfc43287b70f76052c29387cd0ff640f400189931d0202dc13582570f810026015823d000a00d40068677205a120c00484e70f6e1ef43e687fb101e2a749c2800b03d63bfc16092a3044604cc1104009801a00247cd8fa7100e4e1477f92bf00b90016015800d016619dc816864500ba1924241809b257e00fc77f93851012202c3fd8fdf153a001485e406585a219dc181880910161fec7ef90e71539015604180070056003407c8065025a0154067848501650156003802b01f2020c032812d0042009406c812f00aa00fc0868728825f001c00680d90e1a19dc07c808300ca00ac3de880f060e10a477f802500ba0434324872f03021ca45a991c70e3d0366003802b01f2020c032812d004200d400681ef090a04bc3db87ef0ff64f8410685dd0662119477f849300ba1924382872f03022d4c8e380d8825f00ac0128055007e0434382412d8056003425a84a7012619dc168801f0606202440587fb1fbe439454e40658056003412084b5094e024c33b801f095a12cc10986490dda2d4c1a585110f7a16c44078065270a3bfa095c0e90055048e25680ae8107001c091800d025610c4041412b835e3ec47de80a9005606bc012810501d2230a091c1af1f623ef4054802b004a060477f810501d204663f4800c822f045c08c40f9a262001c07c4121930a25e417f89628003069406480c3004a3bfc029810500020224219826f008e22ea08ec02b042900b606188b5005a235a037c351069e01ba08dc041010d040e00389d880a30144081410980a20422082c0510209004e028801280470dac011406980d2008a08cc21d004504060808022822f095401140c5893e008a017c02f004500a60148022808301040114059818a016201cc241007104563748204814f1224053403380660eaa087c0250d8d0436109884882174cfc2d540318062003207fc025043d03ee012874081eb0094544406b80d60032023c047001903ce012814081d3009450d40e18fee0032034c04100d10376085800c81b7030c11240d385d23ad2068c0251259033e01288e8817f009446f40b3804a22ca057c025115d02b601288a08147009444e40a1804a221a04fc02510d9027601287f2813700943774093804a12aa047c0251379023601288ee80e7009444c406786be06ac7f18ffc80cb060439788ac80b723247f181e91356231c310811a80a7009402880ae808700ac49c401d8dea1e6a007c5690ade426a006c007021a001c0518007001a01cc7df8042801b001c0868007001a084c003800f004a023c015801f00a206bc07d809e801f023404989ab0bba07a424180070146016c0508025011e014c0338091232200ac0768051035e3ec47de81811dfe019413882b72406003c00e9405088a1f2c0568621106e16c404f810527260262049c007004a023c01580ed00a6019c00f84d11d021f443dd809f011a)) (q (ReplayFast.packedGroup 6 0x743c6400f8002004401580ed001e02ba00ac01f030a001446b800d0352030c012802d116a1104028400d8002017400480c7001a1a1c08f400d8012000400a890a800b001c00c800d08523bfc002801a803f0004065401b80020064003802b004a06bc02e80e9020a006c07780c901e622d200dc001003206bc00380250056041407485c5024e232a00cc0070023004400980010012030c02e80e50496242c41580a31306009c0dd85050c210056072805c802700043d44011800e00040de400f895a0342005c2b90005002600380010016244c004823e80172ae4004cfb100123ef455c80010012244c7de823e80130004005800914b9002e55c8009800200343ac8003056e0ae40948eff0e6e038403b842b0012030c0058151159e076c58485871599002e00087371dfe0094489810f06921c8455b400980021d6402c40058de6000a000c00700160014012800d020a006c0088001117603e402380311dfe003c45a801901f614b486792152072013c3248009054a0082007c011000a002c00d8025020a000445d80471dfe003400780131172090425482a5129d004e00280110016006c0128105001a000445d80f9008e3bfc0078013119a01d40b6862b0c3e18a4309893508c2135c2a4828700e213d44d9864880270bec17e82f31172230c45e837d05ca004a007c8bb01f2003401d81f7001e233417e88c307d6140a007c03b0be24bdc315901080030014008800b00360094082800d0a76005400f8201000201841d683fb07de0f941fa88d11186230445f86c30dfe10343d888ab0e4a1c9c3ac86810ebe1dd446688d3119601dc00785ca8003002c0068005004a041400d8011002a007c01d82b503ee04a40c18649000201ac466864521564bdc37085490c4e01e200fc0050a76011401e83ad07f60fbc1f283f504c6234446188c1117e1b0c37f836d072a2084411881511560cd4392872704821a043b788b9119a18a44674015800a0044005801b004a041445a80fb0a5a007c022803d242a00549248086803f002c002801100360094082801f116a03ec8678ad10046040c3228008804712c4010c14901a1007e005801115a20066002800b00220094082801b116a006407d90cf003e02b405f809f13ea191404d401f800a002c0088025020a006c45a801901f6433c0a481030c8a00ba00cc00d048212a40838149012500467de801f001600d400c8010803f00d4012807f021a004200dc0e900a620c200cc04d02d6000c019888f240609b488d401182d604cc005803500061e0400c802506923bfc0028105001a006c27280112072192402980230852008405e806309f616c402d88ca80370064001800b000a0094082801b2322007c32489b512ae17f200fc16b026600d40018781004a0d2477f800d000a014c01184290042007c0728062803f01ac00f80770f261e5c03c402380a602842a28219020e1314048803f09121582010c9910232028419884c4803f3bfc00680c70eb210ac03189b08037002c0018025000a041431c86491f62000c01a8271010e0124044800500a61e0477f800d0e92006c26b8549003e046403c83810175007e5c8895520dd006e0b581e9135618743108625026202641db85b10151006601a80030f02009488185f10b51002e00580c3000a001c7df803b2206009401480210c92007c0118e590036128c01b801900de17c497b803900ee18ac40e834501f900e603780c70eb21d5440180e3082a01b403e4037a156002a00dc00b0076008c72c8005000e0084324801f2206006c23485ed226d006e13e92eb09ae008c00280070042192400f8029004a002c01d801b00de02ac0849159014a483c590819b03c5006e26b803b1cb2001c01281f7003600dc8ac80a501be078201bc1f701ae0b9c052837907064cf413790488047001400380210c92007c014800b0076030c0268049010242ac01184d7006e006417384a50a5615042a185f303c23ebc2e94037800e002c85580290102012c0248021004a001406a806f0212079c2a481de8043001c00580c3000a00e40268021004600da01cc00b0076001c0028e59004200de00f87908053480c7df80070016030c01080370052034201bc007000a00bc01b8b5315a900de0038a60805f24145a986e6803f030c00f80728047023c4ef8b53138d00860038649136a255c3c8400b9f7e002c0118020805312c40564023800e002c7df8005001a008c12094088047008c00380c3001603747df8005001a00a42548009053e013449a85f5010e0b34181880724ea217498a89e6805312c400540238016001c7df8005001a12c425480c30482124c004400b9f7e001c002800d0186034449f892913ca253c120829d16a6250c0058eff0046124c0038929018624fc068800516a6250c1c892750216207403b4023800e001406889291f7e27944a7800d04820a740058eff02f2030c49f8b531286031c3ac849324ea493c501806b0cf2251c39f921b027a282a005c0f10162120c0054005805e0012010c4b1020500160208e59005200140618007001a031401280db08c6119497b80690046135c2f486230042187c0db8f83126a00dc4fb85371252250c4f283d9053a13a40358042806f031449a80290186135c7c192f7001a001c00280dd006e00e4152829f095100e600380290186) (ReplayFast.packedGroup 2 0x1c0048001004a00340618013002200ac0078003122e260c0a280148007000402e8001000a0034061800320720b643438058800b000402e8001000a0024008800315e603fc006800b22d246e400781f505d2185406990390ce2005c0fd81fd024a0fa4297808b23421aec0c7856b0ae607043f287d9029a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28027 : (runProg 6 (evenMask 217) (s28027,get4 s28027 0) p28027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h71 h72 h98 h103 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z5136,Z883,Z883⟩,⟨Z1549,Z6605,Z1549,Z1549⟩,⟨(R u116 Z2626 116),Z7348,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u71 Z343 71),Z3817,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R Z1093 u69 69),Z5469,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6792,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2874,Z7521,Z2874,Z2874⟩⟩,⟨⟨Z608,(R (R Z4813 u8 8) u72 72),Z608,Z608⟩,⟨(R Z1222 u8 8),Z5832,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2226,(R Z6943 u118 118),Z2226,Z2226⟩,⟨(R u57 Z3118 57),(R Z7685 u118 118),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z717,Z4959,Z717,Z717⟩,⟨(R u91 Z1427 91),Z6262,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2435,Z7190,Z2435,Z2435⟩,Z3290⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,Z5320,Z927,Z927⟩,⟨(R u91 Z1596 91),Z6666,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2687 116),(R Z7404 u108 108),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1109,Z5552,Z1109,Z1109⟩,⟨(R u116 Z1863 116),Z6833,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2931 121),(R Z7558 u118 118),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z648,(R (R Z4860 u8 8) u72 72),Z648,Z648⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5974,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2242,Z6963,Z2242,Z2242⟩,⟨Z3178,(R Z7730 u118 118),Z3178,Z3178⟩⟩,⟨⟨(R u71 Z761 71),Z4988,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1483,Z6370,Z1483,Z1483⟩,⟨Z2451,Z7230,Z2451,Z2451⟩,Z3316⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3658,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1001,Z5360,Z1001,Z1001⟩,⟨Z1645,(R Z6724 u108 108),Z1645,Z1645⟩,⟨Z2764,Z7439,Z2764,Z2764⟩⟩,⟨⟨Z495,(R (R Z4739 u8 8) u72 72),Z495,Z495⟩,⟨Z1138,Z5725,Z1138,Z1138⟩,⟨(R (R Z2063 u72 72) u102 102),(R (R Z6866 u108 108) u118 118),(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u57 Z2950 57),Z7607,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z678,(R (R Z4899 u8 8) u72 72),Z678,Z678⟩,⟨Z1354,Z6048,Z1354,Z1354⟩,⟨Z2356,Z6987,Z2356,Z2356⟩,⟨Z3234,(R Z7795 u118 118),Z3234,Z3234⟩⟩,⟨⟨(R Z798 u8 8),Z5026,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1510,Z6470,Z1510,Z1510⟩,⟨Z2481,Z7270,Z2481,Z2481⟩,Z3372⟩⟩,⟨⟨⟨Z175,Z3753,Z175,Z175⟩,⟨Z1036,Z5402,Z1036,Z1036⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z6764,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2839,Z7474,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4777 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u71 Z1182 71),Z5767,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u98 Z2163 98),Z6911,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7652,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z701,Z4930,Z701,Z701⟩,⟨(R u91 Z1389 91),Z6098,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,Z7022,Z2401,Z2401⟩,⟨Z3269,(R (R Z7820 u108 108) u118 118),Z3269,Z3269⟩⟩,⟨⟨(R Z825 u72 72),Z5076,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1531,(R Z6524 u118 118),Z1531,Z1531⟩,⟨Z2559,(R Z7300 u108 108),Z2559,Z2559⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3546,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z894,Z5153,Z894,Z894⟩,⟨(R u27 Z1558 27),Z6612,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2674 116),(R Z7370 u108 108),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z3823,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1097,Z5481,Z1097,Z1097⟩,⟨Z1827,Z6804,Z1827,Z1827⟩,⟨(R u116 Z2891 116),(R Z7536 u118 118),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4828 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1231,Z5848,Z1231,Z1231⟩,⟨Z2230,Z6947,Z2230,Z2230⟩,⟨(R u121 Z3138 121),(R Z7702 u118 118),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z721,Z4964,Z721,Z721⟩,⟨Z1447,Z6286,Z1447,Z1447⟩,⟨Z2439,(R Z7199 u118 118),Z2439,Z2439⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3601,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,Z5329,Z933,Z933⟩,⟨Z1620,(R Z6702 u118 118),Z1620,Z1620⟩,⟨(R u116 Z2691 116),Z7414,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,⟨Z1113,Z5596,Z1113,Z1113⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6848,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u121 Z2935 121),Z7567,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z660,(R (R Z4867 u8 8) u72 72),Z660,Z660⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5998,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),Z6970,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3187,Z7770,Z3187,Z3187⟩⟩,⟨⟨(R u71 Z768 71),Z4996,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1496,(R Z6392 u118 118),Z1496,Z1496⟩,⟨Z2455,Z7240,Z2455,Z2455⟩,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3694,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1018,Z5364,Z1018,Z1018⟩,⟨Z1649,Z6729,Z1649,Z1649⟩,⟨(R u38 Z2770 38),(R Z7458 u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨Z504,(R (R Z4743 u8 8) u72 72),Z504,Z504⟩,⟨(R Z1146 u118 118),Z5736,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u121 Z2102 121),Z6873,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2973 121),(R (R Z7615 u108 108) u118 118),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z682,(R (R Z4903 u8 8) u72 72),Z682,Z682⟩,⟨Z1358,Z6069,Z1358,Z1358⟩,⟨Z2368,Z7003,Z2368,Z2368⟩,⟨Z3246,(R Z7801 u108 108),Z3246,Z3246⟩⟩,⟨⟨(R Z802 u8 8),Z5033,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1514,Z6490,Z1514,Z1514⟩,⟨Z2485,(R (R Z7275 u108 108) u118 118),Z2485,Z2485⟩,Z3378⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3758,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5431,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6771,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R Z2853 u103 103),Z7482,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨Z565,(R (R Z4788 u8 8) u72 72),Z565,Z565⟩,⟨(R u71 Z1190 71),Z5784,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z2175,Z6921,Z2175,Z2175⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7661,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z705,Z4941,Z705,Z705⟩,⟨(R u91 Z1393 91),Z6203,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2411,(R Z7028 u118 118),Z2411,Z2411⟩,⟨Z3273,(R Z7826 u108 108),Z3273,Z3273⟩⟩,⟨⟨(R Z829 u72 72),Z5087,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1536,Z6570,Z1536,Z1536⟩,⟨(R u116 (R u98 Z2570 98) 116),Z7311,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z906,Z5206,Z906,Z906⟩,⟨(R u27 Z1572 27),Z6624,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2679 116),Z7375,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3835,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1101,Z5491,Z1101,Z1101⟩,⟨(R u98 Z1845 98),(R Z6815 u118 118),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u116 Z2902 116),Z7541,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z624,(R (R Z4836 u8 8) u72 72),Z624,Z624⟩,⟨(R Z1248 u72 72),Z5869,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2234,(R Z6952 u108 108),Z2234,Z2234⟩,⟨(R u121 Z3149 121),(R Z7709 u118 118),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z725,Z4980,Z725,Z725⟩,⟨Z1461,Z6318,Z1461,Z1461⟩,⟨Z2443,Z7206,Z2443,Z2443⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z967 91),Z5345,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1626,Z6715,Z1626,Z1626⟩,⟨(R u116 Z2697 116),(R Z7420 u118 118),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z480,Z3888,Z480,Z480⟩,⟨Z1123,Z5613,Z1123,Z1123⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6856 u108 108),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u121 Z2940 121),Z7580,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4881 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1324,Z6010,Z1324,Z1324⟩,⟨(R u101 Z2316 101),(R Z6975 u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3203,Z7775,Z3203,Z3203⟩⟩,⟨⟨Z778,Z5008,Z778,Z778⟩,⟨Z1502,Z6418,Z1502,Z1502⟩,⟨Z2464,Z7257,Z2464,Z2464⟩,Z3339⟩⟩,⟨⟨⟨Z141,Z3725,Z141,Z141⟩,⟨Z1026,Z5371,Z1026,Z1026⟩,⟨Z1653,Z6751,Z1653,Z1653⟩,⟨Z2813,(R Z7465 u118 118),Z2813,Z2813⟩⟩,⟨⟨Z509,(R (R Z4749 u8 8) u72 72),Z509,Z509⟩,⟨Z1152,Z5749,Z1152,Z1152⟩,⟨Z2117,(R Z6882 u118 118),Z2117,Z2117⟩,⟨(R u121 Z2978 121),(R Z7630 u118 118),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z686,Z4909,Z686,Z686⟩,⟨(R u91 Z1380 91),(R Z6074 u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2377 u102 102),Z7010,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3259,Z7806,Z3259,Z3259⟩⟩,⟨⟨Z807,Z5039,Z807,Z807⟩,⟨Z1519,Z6504,Z1519,Z1519⟩,⟨(R u121 Z2516 121),(R Z7284 u118 118),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3417⟩⟩,⟨⟨⟨Z247,Z3775,Z247,Z247⟩,⟨Z1072,Z5439,Z1072,Z1072⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6776 u118 118),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2858 u103 103),Z7493,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z580,(R (R Z4795 u8 8) u72 72),Z580,Z580⟩,⟨Z1201,Z5788,Z1201,Z1201⟩,⟨Z2209,Z6932,Z2209,Z2209⟩,⟨(R Z3077 u52 52),Z7666,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z709,Z4947,Z709,Z709⟩,⟨(R u27 Z1402 27),(R Z6222 u118 118),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2421,Z7036,Z2421,Z2421⟩,⟨Z3278,(R Z7834 u118 118),Z3278,Z3278⟩⟩,⟨⟨(R u1 Z840 1),Z5095,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1541,Z6584,Z1541,Z1541⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7324,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z910,Z5261,Z910,Z910⟩,⟨(R u91 Z1586 91),(R (R Z6644 u108 108) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2683 116),(R Z7389 u118 118),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1105,Z5504,Z1105,Z1105⟩,⟨(R u116 Z1854 116),Z6823,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R Z2909 u118 118),(R Z7546 u108 108),(R Z2909 u118 118),(R Z2909 u118 118)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z4852 u8 8) u72 72),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1252 u72 72),Z5954,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2238,Z6957,Z2238,Z2238⟩,⟨Z3173,Z7718,Z3173,Z3173⟩⟩,⟨⟨(R u71 Z755 71),Z4984,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1475,(R Z6340 u118 118),Z1475,Z1475⟩,⟨Z2447,Z7219,Z2447,Z2447⟩,Z3312⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3644,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z979 91),Z5352,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1641,Z6719,Z1641,Z1641⟩,⟨(R u101 Z2742 101),(R Z7427 u108 108),(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z484,(R (R Z4735 u8 8) u72 72),Z484,Z484⟩,⟨Z1129,Z5656,Z1129,Z1129⟩,⟨(R (R Z2058 u102 102) u103 103),Z6861,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R u121 Z2944 121),Z7600,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z674,(R (R Z4890 u8 8) u72 72),Z674,Z674⟩,⟨Z1344,Z6026,Z1344,Z1344⟩,⟨Z2325,Z6980,Z2325,Z2325⟩,⟨(R Z3209 u118 118),(R Z7788 u118 118),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z784,Z5018,Z784,Z784⟩,⟨Z1506,Z6450,Z1506,Z1506⟩,⟨Z2471,(R Z7265 u108 108),Z2471,Z2471⟩,Z3353⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3743,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u116 Z1031 116),Z5380,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1657,Z6756,Z1657,Z1657⟩,⟨(R (R Z2830 u39 39) u53 53),(R Z7469 u108 108),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4758 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1176,Z5757,Z1176,Z1176⟩,⟨Z2150,Z6905,Z2150,Z2150⟩,⟨(R u121 Z2982 121),Z7637,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z690,Z4915,Z690,Z690⟩,⟨(R u91 Z1384 91),Z6082,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,Z7015,Z2382,Z2382⟩,⟨Z3264,Z7811,Z3264,Z3264⟩⟩,⟨⟨Z816,Z5052,Z816,Z816⟩,⟨Z1526,Z6514,Z1526,Z1526⟩,⟨(R u121 Z2529 121),Z7293,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3443⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3792,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1083,Z5460,Z1083,Z1083⟩,⟨(R (R Z1812 u97 97) u103 103),Z6785,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2867,Z7504,Z2867,Z2867⟩⟩,⟨⟨Z596,(R (R Z4801 u8 8) u72 72),Z596,Z596⟩,⟨Z1210,Z5811,Z1210,Z1210⟩,⟨(R Z2220 u108 108),Z6938,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R Z3101 u108 108),(R Z7675 u118 118),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z713,Z4955,Z713,Z713⟩,⟨(R u91 Z1423 91),Z6236,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2430 u103 103),Z7182,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3282,(R Z7846 u118 118),Z3282,Z3282⟩⟩,⟨⟨(R u65 Z866 65),Z5117,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1545,(R Z6601 u108 108),Z1545,Z1545⟩,⟨Z2613,(R Z7340 u118 118),Z2613,Z2613⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z5139,Z884,Z884⟩,⟨Z1550,Z6606,Z1550,Z1550⟩,⟨(R u116 Z2627 116),(R Z7350 u118 118),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z3818,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨(R Z1094 u69 69),Z5474,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1818,Z6798,Z1818,Z1818⟩,⟨Z2875,Z7531,Z2875,Z2875⟩⟩,⟨⟨Z612,(R (R Z4814 u8 8) u72 72),Z612,Z612⟩,⟨(R Z1224 u8 8),Z5833,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2227,Z6944,Z2227,Z2227⟩,⟨(R u121 Z3132 121),(R Z7686 u118 118),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z718,Z4960,Z718,Z718⟩,⟨(R u91 Z1428 91),Z6263,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2436,Z7193,Z2436,Z2436⟩,Z3292⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z930,Z5323,Z930,Z930⟩,⟨(R u91 Z1597 91),(R Z6678 u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2688 116),Z7405,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1110,Z5569,Z1110,Z1110⟩,⟨(R u101 Z1901 101),Z6834,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2932 121),Z7560,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z650,(R (R Z4864 u8 8) u72 72),Z650,Z650⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5978,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2243,(R Z6964 u108 108),Z2243,Z2243⟩,⟨Z3180,(R Z7731 u118 118),Z3180,Z3180⟩⟩,⟨⟨(R u71 Z764 71),Z4989,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1493,Z6372,Z1493,Z1493⟩,⟨Z2452,(R Z7231 u108 108),Z2452,Z2452⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1003,Z5361,Z1003,Z1003⟩,⟨Z1646,Z6725,Z1646,Z1646⟩,⟨Z2766,(R Z7441 u118 118),Z2766,Z2766⟩⟩,⟨⟨Z498,(R (R Z4740 u8 8) u72 72),Z498,Z498⟩,⟨(R Z1143 u118 118),Z5731,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u121 Z2093 121),Z6869,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2953 57),(R Z7609 u118 118),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z679,(R (R Z4900 u8 8) u72 72),Z679,Z679⟩,⟨Z1355,Z6054,Z1355,Z1355⟩,⟨Z2362,(R Z6989 u118 118),Z2362,Z2362⟩,⟨Z3239,(R Z7797 u108 108),Z3239,Z3239⟩⟩,⟨⟨(R Z799 u8 8),Z5029,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1511,Z6472,Z1511,Z1511⟩,⟨(R Z2482 u108 108),Z7271,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3373⟩⟩,⟨⟨⟨Z181,Z3754,Z181,Z181⟩,⟨Z1042,Z5414,Z1042,Z1042⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6767,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2841,(R Z7476 u118 118),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4783 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u71 Z1184 71),Z5770,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2166 u108 108),(R Z6914 u118 118),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7657 u118 118),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z702,Z4937,Z702,Z702⟩,⟨(R u91 Z1390 91),Z6100,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z7024 u118 118),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3270,(R Z7821 u108 108),Z3270,Z3270⟩⟩,⟨⟨Z826,Z5077,Z826,Z826⟩,⟨Z1533,Z6526,Z1533,Z1533⟩,⟨(R (R Z2562 u34 34) u52 52),Z7301,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z5189,Z898,Z898⟩,⟨(R u27 Z1559 27),(R Z6618 u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2675 116),Z7371,(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3824,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1098,Z5484,Z1098,Z1098⟩,⟨Z1836,Z6806,Z1836,Z1836⟩,⟨(R u116 Z2892 116),Z7538,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4830 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1234,Z5849,Z1234,Z1234⟩,⟨Z2231,Z6948,Z2231,Z2231⟩,⟨(R u121 Z3142 121),(R Z7705 u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z722,Z4966,Z722,Z722⟩,⟨Z1449,Z6288,Z1449,Z1449⟩,⟨Z2440,Z7200,Z2440,Z2440⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z5340,Z934,Z934⟩,⟨Z1621,(R Z6704 u118 118),Z1621,Z1621⟩,⟨(R u116 Z2692 116),Z7415,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z472,Z3879,Z472,Z472⟩,⟨Z1114,Z5599,Z1114,Z1114⟩,⟨(R u38 (R u37 Z1909 37) 38),Z6850,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u121 Z2936 121),Z7570,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4876 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6000,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6971,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3194,Z7771,Z3194,Z3194⟩⟩,⟨⟨(R u71 Z770 71),Z5003,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1498,Z6398,Z1498,Z1498⟩,⟨Z2458,Z7242,Z2458,Z2458⟩,Z3325⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 Z1019 116),Z5366,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1650,Z6730,Z1650,Z1650⟩,⟨(R u38 Z2772 38),(R Z7461 u108 108),(R u38 Z2772 38),(R u38 Z2772 38)⟩⟩,⟨⟨Z506,(R (R Z4744 u8 8) u72 72),Z506,Z506⟩,⟨(R Z1147 u118 118),Z5737,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u121 Z2106 121),(R Z6875 u118 118),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),(R Z7617 u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z683,Z4904,Z683,Z683⟩,⟨(R u27 Z1377 27),Z6070,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2371,(R Z7006 u118 118),Z2371,Z2371⟩,⟨Z3247,(R Z7802 u108 108),Z3247,Z3247⟩⟩,⟨⟨(R Z803 u8 8),Z5034,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1516,Z6492,Z1516,Z1516⟩,⟨(R Z2486 u108 108),(R Z7276 u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3412⟩⟩,⟨⟨⟨Z191,Z3760,Z191,Z191⟩,⟨(R (R Z1067 u5 5) u53 53),Z5432,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1765,(R Z6772 u108 108),Z1765,Z1765⟩,⟨(R Z2855 u103 103),(R Z7486 u118 118),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z570,(R (R Z4789 u8 8) u72 72),Z570,Z570⟩,⟨(R u71 Z1193 71),Z5785,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2179,Z6924,Z2179,Z2179⟩,⟨(R Z3073 u52 52),Z7662,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z706,Z4942,Z706,Z706⟩,⟨Z1394,Z6204,Z1394,Z1394⟩,⟨Z2412,Z7030,Z2412,Z2412⟩,⟨Z3274,(R (R Z7830 u108 108) u118 118),Z3274,Z3274⟩⟩,⟨⟨Z830,Z5089,Z830,Z830⟩,⟨Z1538,Z6572,Z1538,Z1538⟩,⟨(R u116 Z2571 116),Z7312,(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z5214,Z907,Z907⟩,⟨(R u91 Z1580 91),Z6626,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2680 116),Z7376,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3839,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1102,Z5493,Z1102,Z1102⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6818,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u116 Z2903 116),(R Z7543 u118 118),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z630,(R (R Z4838 u8 8) u72 72),Z630,Z630⟩,⟨Z1249,Z5870,Z1249,Z1249⟩,⟨Z2235,Z6953,Z2235,Z2235⟩,⟨(R u121 Z3150 121),(R Z7712 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z728,Z4981,Z728,Z728⟩,⟨Z1467,Z6320,Z1467,Z1467⟩,⟨Z2444,Z7207,Z2444,Z2444⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z971 91),Z5346,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1628,Z6716,Z1628,Z1628⟩,⟨(R u116 Z2698 116),Z7422,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z481,Z3892,Z481,Z481⟩,⟨Z1124,Z5628,Z1124,Z1124⟩,⟨Z2011,Z6857,Z2011,Z2011⟩,⟨(R u121 Z2941 121),(R Z7585 u118 118),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z671,(R (R Z4882 u8 8) u72 72),Z671,Z671⟩,⟨Z1326,(R Z6018 u118 118),Z1326,Z1326⟩,⟨(R u101 Z2317 101),Z6976,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3205 u118 118),(R Z7777 u108 108),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z780,Z5013,Z780,Z780⟩,⟨Z1503,Z6420,Z1503,Z1503⟩,⟨Z2465,(R Z7258 u108 108),Z2465,Z2465⟩,Z3341⟩⟩,⟨⟨⟨Z149,Z3727,Z149,Z149⟩,⟨(R u116 Z1028 116),Z5372,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1654,Z6752,Z1654,Z1654⟩,⟨Z2824,Z7466,Z2824,Z2824⟩⟩,⟨⟨Z510,(R (R Z4750 u8 8) u72 72),Z510,Z510⟩,⟨Z1163,Z5750,Z1163,Z1163⟩,⟨Z2130,Z6901,Z2130,Z2130⟩,⟨(R u121 Z2979 121),Z7634,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z687,Z4910,Z687,Z687⟩,⟨(R u91 Z1381 91),(R Z6076 u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2379 u102 102),Z7011,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3260,Z7807,Z3260,Z3260⟩⟩,⟨⟨Z810,Z5043,Z810,Z810⟩,⟨Z1520,(R Z6506 u108 108),Z1520,Z1520⟩,⟨(R u121 Z2519 121),Z7286,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3418⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z3780,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1073,Z5441,Z1073,Z1073⟩,⟨(R (R Z1788 u33 33) u39 39),Z6780,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2859,Z7495,Z2859,Z2859⟩⟩,⟨⟨Z583,(R (R Z4796 u8 8) u72 72),Z583,Z583⟩,⟨Z1205,Z5789,Z1205,Z1205⟩,⟨Z2214,Z6933,Z2214,Z2214⟩,⟨(R u116 Z3089 116),(R Z7667 u108 108),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z710,Z4948,Z710,Z710⟩,⟨(R u27 Z1403 27),(R Z6224 u118 118),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2424,Z7173,Z2424,Z2424⟩,⟨Z3279,Z7836,Z3279,Z3279⟩⟩,⟨⟨(R u1 Z842 1),Z5100,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1542,(R Z6590 u118 118),Z1542,Z1542⟩,⟨(R u98 Z2587 98),Z7332,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3574,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z916,Z5315,Z916,Z916⟩,⟨(R u91 Z1590 91),Z6654,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2684 116),(R Z7395 u118 118),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1106,Z5506,Z1106,Z1106⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6826 u118 118),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u57 Z2916 57),(R (R Z7549 u108 108) u118 118),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z4856 u8 8) u72 72),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1253 u72 72),Z5956,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2239,Z6958,Z2239,Z2239⟩,⟨Z3174,(R Z7720 u118 118),Z3174,Z3174⟩⟩,⟨⟨(R u71 Z758 71),Z4985,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1477,Z6350,Z1477,Z1477⟩,⟨Z2448,Z7221,Z2448,Z2448⟩,Z3313⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3645,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z980 91),Z5353,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1642,Z6720,Z1642,Z1642⟩,⟨(R u101 Z2745 101),(R Z7431 u118 118),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z485,(R (R Z4736 u8 8) u72 72),Z485,Z485⟩,⟨Z1132,Z5661,Z1132,Z1132⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z6862,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2945 121),(R Z7602 u118 118),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z675,(R (R Z4894 u8 8) u72 72),Z675,Z675⟩,⟨Z1347,Z6038,Z1347,Z1347⟩,⟨Z2329,Z6981,Z2329,Z2329⟩,⟨(R Z3210 u118 118),Z7789,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z787,Z5021,Z787,Z787⟩,⟨Z1507,Z6452,Z1507,Z1507⟩,⟨Z2475,Z7266,Z2475,Z2475⟩,Z3355⟩⟩,⟨⟨⟨Z165,Z3749,Z165,Z165⟩,⟨(R u116 Z1033 116),Z5381,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1658,Z6758,Z1658,Z1658⟩,⟨(R Z2831 u39 39),(R (R Z7471 u108 108) u118 118),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4760 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u71 Z1177 71),Z5761,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R u98 Z2152 98),Z6906,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7640 u118 118),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z691,Z4917,Z691,Z691⟩,⟨(R u91 Z1385 91),(R Z6090 u118 118),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,(R Z7016 u108 108),Z2388,Z2388⟩,⟨Z3265,(R Z7815 u118 118),Z3265,Z3265⟩⟩,⟨⟨Z819,Z5062,Z819,Z819⟩,⟨Z1528,Z6516,Z1528,Z1528⟩,⟨(R Z2537 u97 97),Z7295,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3445⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3811,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1089 u69 69),Z5461,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6787,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2868,(R Z7509 u118 118),Z2868,Z2868⟩⟩,⟨⟨Z602,(R (R Z4802 u8 8) u72 72),Z602,Z602⟩,⟨Z1214,Z5819,Z1214,Z1214⟩,⟨(R Z2221 u108 108),(R Z6939 u108 108),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3105,Z7677,Z3105,Z3105⟩⟩,⟨⟨Z714,Z4956,Z714,Z714⟩,⟨(R u91 Z1424 91),Z6238,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2432 u103 103),(R Z7185 u118 118),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3283,(R Z7847 u118 118),Z3283,Z3283⟩⟩,⟨⟨(R u65 Z868 65),Z5125,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1546,(R Z6602 u108 108),Z1546,Z1546⟩,⟨(R Z2616 u52 52),Z7342,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3543,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,Z5141,Z887,Z887⟩,⟨Z1552,Z6608,Z1552,Z1552⟩,⟨(R u116 Z2630 116),Z7362,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z3820,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1095,Z5477,Z1095,Z1095⟩,⟨Z1823,Z6800,Z1823,Z1823⟩,⟨Z2879,Z7533,Z2879,Z2879⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4826 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1225 u8 8),Z5834,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2228,Z6945,Z2228,Z2228⟩,⟨(R u121 Z3136 121),Z7697,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z719,Z4962,Z719,Z719⟩,⟨(R u91 Z1430 91),Z6264,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2437,Z7194,Z2437,Z2437⟩,Z3299⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z931,Z5325,Z931,Z931⟩,⟨(R u91 Z1598 91),(R Z6680 u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2689 116),(R Z7408 u118 118),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨Z1111,Z5587,Z1111,Z1111⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R Z6836 u118 118),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u121 Z2933 121),(R Z7564 u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z654,(R (R Z4865 u8 8) u72 72),Z654,Z654⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5986,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2245,Z6965,Z2245,Z2245⟩,⟨Z3181,Z7732,Z3181,Z3181⟩⟩,⟨⟨(R u71 Z765 71),Z4994,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1494,Z6379,Z1494,Z1494⟩,⟨Z2453,(R Z7235 u118 118),Z2453,Z2453⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1011 u52 52),Z5362,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1647,Z6726,Z1647,Z1647⟩,⟨(R u38 Z2767 38),Z7453,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z500,(R (R Z4741 u8 8) u72 72),Z500,Z500⟩,⟨(R Z1144 u118 118),Z5734,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u121 Z2096 121),(R Z6871 u118 118),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2954 57),Z7610,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z680,(R (R Z4901 u8 8) u72 72),Z680,Z680⟩,⟨Z1356,Z6056,Z1356,Z1356⟩,⟨Z2365,Z6991,Z2365,Z2365⟩,⟨Z3240,(R Z7798 u108 108),Z3240,Z3240⟩⟩,⟨⟨Z800,Z5030,Z800,Z800⟩,⟨Z1512,(R Z6482 u118 118),Z1512,Z1512⟩,⟨(R Z2483 u108 108),(R Z7272 u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3375⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3756,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1063 u5 5),Z5415,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6768,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2847,Z7478,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4784 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u71 Z1186 71),Z5771,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z2170,Z6917,Z2170,Z2170⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7659,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z703,Z4939,Z703,Z703⟩,⟨(R u91 Z1391 91),Z6198,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z7025,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3271,(R Z7822 u108 108),Z3271,Z3271⟩⟩,⟨⟨(R Z827 u72 72),Z5081,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1534,Z6530,Z1534,Z1534⟩,⟨(R (R Z2564 u34 34) u52 52),(R Z7304 u118 118),(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3548,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z904,Z5196,Z904,Z904⟩,⟨(R u27 Z1566 27),(R Z6620 u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2676 116),Z7372,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z406,Z3825,Z406,Z406⟩,⟨Z1099,Z5487,Z1099,Z1099⟩,⟨(R (R Z1841 u34 34) u52 52),Z6810,(R (R Z1841 u34 34) u52 52),(R (R Z1841 u34 34) u52 52)⟩,⟨Z2893,(R Z7539 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4831 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1236,Z5850,Z1236,Z1236⟩,⟨Z2232,Z6950,Z2232,Z2232⟩,⟨(R u121 Z3143 121),Z7706,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z723,Z4972,Z723,Z723⟩,⟨Z1455,Z6300,Z1455,Z1455⟩,⟨Z2441,Z7201,Z2441,Z2441⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3603,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,Z5341,Z935,Z935⟩,⟨Z1622,(R Z6706 u118 118),Z1622,Z1622⟩,⟨(R u116 Z2693 116),(R Z7416 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z475,Z3880,Z475,Z475⟩,⟨Z1115,Z5601,Z1115,Z1115⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6851,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u121 Z2937 121),Z7572,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4879 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1307,Z6006,Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6973,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3196,(R Z7773 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z773,Z5004,Z773,Z773⟩,⟨Z1500,Z6402,Z1500,Z1500⟩,⟨Z2461,Z7243,Z2461,Z2461⟩,Z3326⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3721,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 Z1022 116),Z5368,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1651,Z6748,Z1651,Z1651⟩,⟨(R Z2775 u53 53),Z7462,(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨Z507,(R (R Z4747 u8 8) u72 72),Z507,Z507⟩,⟨Z1148,Z5747,Z1148,Z1148⟩,⟨(R u121 Z2109 121),Z6877,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2976 121),(R Z7620 u118 118),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z684,Z4906,Z684,Z684⟩,⟨(R u91 Z1378 91),Z6071,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2374,Z7008,Z2374,Z2374⟩,⟨Z3257,Z7803,Z3257,Z3257⟩⟩,⟨⟨Z804,Z5035,Z804,Z804⟩,⟨Z1517,Z6498,Z1517,Z1517⟩,⟨(R Z2487 u108 108),(R Z7277 u108 108),(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3413⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3762,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1069,Z5435,Z1069,Z1069⟩,⟨Z1773,Z6773,Z1773,Z1773⟩,⟨(R Z2856 u103 103),(R Z7487 u118 118),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨Z576,(R (R Z4791 u8 8) u72 72),Z576,Z576⟩,⟨(R u71 Z1194 71),Z5786,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2193,Z6926,Z2193,Z2193⟩,⟨(R Z3074 u52 52),(R Z7664 u118 118),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z707,Z4943,Z707,Z707⟩,⟨(R u27 Z1395 27),Z6210,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,(R Z7034 u118 118),Z2415,Z2415⟩,⟨Z3275,(R (R Z7831 u108 108) u118 118),Z3275,Z3275⟩⟩,⟨⟨(R u1 Z833 1),Z5090,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1539,(R Z6576 u108 108),Z1539,Z1539⟩,⟨(R u98 Z2577 98),Z7314,(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,Z5215,Z908,Z908⟩,⟨(R u91 Z1584 91),(R Z6630 u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2681 116),(R (R Z7380 u108 108) u118 118),(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3854,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1103,Z5499,Z1103,Z1103⟩,⟨(R u98 Z1848 98),Z6821,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u116 Z2904 116),Z7544,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4842 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1250 u72 72),Z5871,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2236,Z6954,Z2236,Z2236⟩,⟨Z3158,(R Z7713 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u71 Z752 71),Z4982,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1469,Z6328,Z1469,Z1469⟩,⟨Z2445,Z7209,Z2445,Z2445⟩,Z3309⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3620,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z973 91),Z5349,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1634,Z6717,Z1634,Z1634⟩,⟨(R u101 Z2738 101),Z7423,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z482,(R (R Z4733 u8 8) u72 72),Z482,Z482⟩,⟨Z1126,Z5636,Z1126,Z1126⟩,⟨(R (R Z2036 u8 8) u39 39),Z6858,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u121 Z2942 121),Z7587,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z672,(R (R Z4887 u8 8) u72 72),Z672,Z672⟩,⟨Z1329,(R Z6020 u118 118),Z1329,Z1329⟩,⟨(R u101 Z2320 101),Z6977,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3206 u118 118),(R (R Z7779 u108 108) u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z781,Z5014,Z781,Z781⟩,⟨Z1504,(R Z6438 u118 118),Z1504,Z1504⟩,⟨Z2469,Z7259,Z2469,Z2469⟩,Z3351⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3729,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1029,Z5374,Z1029,Z1029⟩,⟨Z1655,Z6753,Z1655,Z1655⟩,⟨(R (R Z2827 u39 39) u53 53),Z7467,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z511,(R (R Z4753 u8 8) u72 72),Z511,Z511⟩,⟨(R Z1174 u7 7),Z5751,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨Z2133,Z6902,Z2133,Z2133⟩,⟨(R u121 Z2980 121),Z7635,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z688,Z4913,Z688,Z688⟩,⟨(R u91 Z1382 91),Z6078,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2380 u102 102),(R Z7013 u118 118),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3262,(R Z7809 u118 118),Z3262,Z3262⟩⟩,⟨⟨Z813,Z5044,Z813,Z813⟩,⟨Z1521,Z6510,Z1521,Z1521⟩,⟨(R u121 Z2523 121),(R Z7290 u118 118),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3420⟩⟩,⟨⟨⟨Z290,Z3784,Z290,Z290⟩,⟨Z1077,Z5443,Z1077,Z1077⟩,⟨Z1800,Z6781,Z1800,Z1800⟩,⟨Z2861,(R Z7498 u118 118),Z2861,Z2861⟩⟩,⟨⟨Z592,(R (R Z4798 u8 8) u72 72),Z592,Z592⟩,⟨Z1206,Z5793,Z1206,Z1206⟩,⟨(R Z2217 u108 108),Z6934,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3091,(R (R Z7670 u108 108) u118 118),Z3091,Z3091⟩⟩,⟨⟨Z711,Z4949,Z711,Z711⟩,⟨(R u91 Z1421 91),Z6226,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,Z7177,Z2427,Z2427⟩,⟨Z3280,(R Z7840 u118 118),Z3280,Z3280⟩⟩,⟨⟨(R u1 Z849 1),Z5115,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1543,(R Z6592 u118 118),Z1543,Z1543⟩,⟨Z2594,Z7335,Z2594,Z2594⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3579,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z921,Z5316,Z921,Z921⟩,⟨(R u91 Z1591 91),(R Z6662 u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2685 116),(R Z7396 u118 118),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1107,Z5507,Z1107,Z1107⟩,⟨(R u98 Z1857 98),Z6828,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u57 Z2929 57),(R Z7551 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z645,(R (R Z4857 u8 8) u72 72),Z645,Z645⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5962,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2240,Z6959,Z2240,Z2240⟩,⟨Z3175,Z7722,Z3175,Z3175⟩⟩,⟨⟨(R u71 Z759 71),Z4986,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1481,Z6354,Z1481,Z1481⟩,⟨Z2449,(R Z7224 u118 118),Z2449,Z2449⟩,Z3314⟩⟩,⟨⟨⟨Z88,Z3647,Z88,Z88⟩,⟨Z989,Z5356,Z989,Z989⟩,⟨Z1643,Z6722,Z1643,Z1643⟩,⟨(R u101 Z2746 101),Z7433,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z489,(R (R Z4737 u8 8) u72 72),Z489,Z489⟩,⟨Z1133,Z5691,Z1133,Z1133⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),(R Z6863 u108 108),(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2947 57),(R Z7605 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z676,(R (R Z4896 u8 8) u72 72),Z676,Z676⟩,⟨Z1348,Z6042,Z1348,Z1348⟩,⟨Z2345,Z6984,Z2345,Z2345⟩,⟨Z3211,Z7790,Z3211,Z3211⟩⟩,⟨⟨Z789,Z5022,Z789,Z789⟩,⟨Z1508,Z6462,Z1508,Z1508⟩,⟨Z2476,Z7267,Z2476,Z2476⟩,Z3357⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3750,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u116 Z1034 116),Z5400,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u98 Z1752 98),(R Z6761 u118 118),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2834,(R Z7472 u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4763 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1178,Z5764,Z1178,Z1178⟩,⟨(R u98 Z2160 98),Z6909,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7641,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z698,Z4919,Z698,Z698⟩,⟨(R u91 Z1387 91),(R Z6092 u118 118),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,(R (R Z7019 u108 108) u118 118),Z2389,Z2389⟩,⟨Z3266,(R Z7816 u118 118),Z3266,Z3266⟩⟩,⟨⟨Z822,Z5066,Z822,Z822⟩,⟨Z1529,(R Z6521 u118 118),Z1529,Z1529⟩,⟨Z2541,Z7298,Z2541,Z2541⟩,Z3446⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3813,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R Z1091 u69 69),Z5462,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6790 u118 118),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2869,Z7514,Z2869,Z2869⟩⟩,⟨⟨Z603,(R (R Z4806 u8 8) u72 72),Z603,Z603⟩,⟨Z1216,Z5820,Z1216,Z1216⟩,⟨Z2222,Z6940,Z2222,Z2222⟩,⟨(R u57 Z3106 57),(R Z7679 u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z715,Z4957,Z715,Z715⟩,⟨(R u91 Z1425 91),Z6258,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2433 u103 103),Z7188,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3284,(R Z7852 u118 118),Z3284,Z3284⟩⟩,⟨⟨(R u65 Z875 65),Z5127,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1547,(R Z6603 u108 108),Z1547,Z1547⟩,⟨(R u116 Z2621 116),Z7345,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z888,Z5144,Z888,Z888⟩,⟨(R u27 Z1554 27),Z6610,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2646,(R Z7367 u118 118),Z2646,Z2646⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z3822,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1096,Z5478,Z1096,Z1096⟩,⟨Z1825,(R Z6803 u118 118),Z1825,Z1825⟩,⟨(R u116 Z2890 116),Z7534,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4827 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1227 u8 8),Z5847,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2229,Z6946,Z2229,Z2229⟩,⟨(R u121 Z3137 121),Z7700,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z720,Z4963,Z720,Z720⟩,⟨Z1446,(R Z6282 u118 118),Z1446,Z1446⟩,⟨Z2438,Z7196,Z2438,Z2438⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3599,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z5326,Z932,Z932⟩,⟨Z1606,Z6688,Z1606,Z1606⟩,⟨(R u116 Z2690 116),Z7411,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨Z1112,Z5591,Z1112,Z1112⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6838,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u121 Z2934 121),(R Z7565 u118 118),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z656,(R (R Z4866 u8 8) u72 72),Z656,Z656⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5994,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6968 u118 118),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3183,(R Z7769 u108 108),Z3183,Z3183⟩⟩,⟨⟨Z766,Z4995,Z766,Z766⟩,⟨Z1495,(R Z6390 u118 118),Z1495,Z1495⟩,⟨Z2454,Z7237,Z2454,Z2454⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1016,Z5363,Z1016,Z1016⟩,⟨Z1648,(R Z6728 u118 118),Z1648,Z1648⟩,⟨(R u38 Z2769 38),(R Z7454 u108 108),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z501,(R (R Z4742 u8 8) u72 72),Z501,Z501⟩,⟨(R Z1145 u118 118),Z5735,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u121 Z2100 121),Z6872,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2955 57),Z7611,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z681,(R (R Z4902 u8 8) u72 72),Z681,Z681⟩,⟨Z1357,Z6066,Z1357,Z1357⟩,⟨Z2367,Z7001,Z2367,Z2367⟩,⟨Z3245,(R (R Z7800 u108 108) u118 118),Z3245,Z3245⟩⟩,⟨⟨(R Z801 u8 8),Z5032,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1513,(R Z6484 u118 118),Z1513,Z1513⟩,⟨(R Z2484 u108 108),(R Z7273 u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3376⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3757,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5417,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6770,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2850,(R Z7480 u118 118),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4786 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u71 Z1188 71),Z5783,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z2172,Z6920,Z2172,Z2172⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7660 u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z704,Z4940,Z704,Z704⟩,⟨(R u91 Z1392 91),Z6202,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2406 u39 39) u45 45),Z7026,(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3272,(R (R Z7824 u108 108) u118 118),Z3272,Z3272⟩⟩,⟨⟨(R Z828 u72 72),Z5086,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1535,Z6532,Z1535,Z1535⟩,⟨(R (R Z2567 u34 34) u52 52),Z7307,(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z905,Z5197,Z905,Z905⟩,⟨(R u27 Z1570 27),Z6622,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2677 116),(R Z7374 u118 118),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3830,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1100,Z5490,Z1100,Z1100⟩,⟨(R (R Z1844 u34 34) u52 52),Z6812,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z2894,Z7540,Z2894,Z2894⟩⟩,⟨⟨Z618,(R (R Z4834 u8 8) u72 72),Z618,Z618⟩,⟨Z1238,Z5851,Z1238,Z1238⟩,⟨Z2233,Z6951,Z2233,Z2233⟩,⟨(R u121 Z3144 121),Z7707,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z724,Z4979,Z724,Z724⟩,⟨Z1456,Z6306,Z1456,Z1456⟩,⟨Z2442,Z7203,Z2442,Z2442⟩,Z3306⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3604,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u27 Z954 27),Z5342,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1623,Z6714,Z1623,Z1623⟩,⟨(R u116 Z2695 116),Z7417,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z478,Z3881,Z478,Z478⟩,⟨Z1122,Z5606,Z1122,Z1122⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z6853 u118 118),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u121 Z2939 121),(R Z7575 u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4880 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1321,Z6008,Z1321,Z1321⟩,⟨(R u101 Z2313 101),Z6974,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3200,Z7774,Z3200,Z3200⟩⟩,⟨⟨Z777,Z5005,Z777,Z777⟩,⟨Z1501,Z6414,Z1501,Z1501⟩,⟨Z2463,(R Z7245 u118 118),Z2463,Z2463⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1025 116),Z5370,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1652,Z6749,Z1652,Z1652⟩,⟨Z2806,Z7463,Z2806,Z2806⟩⟩,⟨⟨Z508,(R (R Z4748 u8 8) u72 72),Z508,Z508⟩,⟨Z1149,Z5748,Z1149,Z1149⟩,⟨(R Z2112 u97 97),(R Z6881 u118 118),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2977 121),(R Z7624 u118 118),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z685,Z4908,Z685,Z685⟩,⟨(R u91 Z1379 91),Z6072,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2376 u102 102),(R Z7009 u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3258,(R Z7805 u118 118),Z3258,Z3258⟩⟩,⟨⟨Z806,Z5038,Z806,Z806⟩,⟨Z1518,Z6502,Z1518,Z1518⟩,⟨(R u57 Z2490 57),(R Z7280 u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3415⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3763,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1070,Z5436,Z1070,Z1070⟩,⟨(R (R Z1786 u33 33) u39 39),Z6774,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R Z2857 u103 103),Z7489,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z578,(R (R Z4792 u8 8) u72 72),Z578,Z578⟩,⟨Z1196,Z5787,Z1196,Z1196⟩,⟨Z2207,(R Z6929 u118 118),Z2207,Z2207⟩,⟨(R Z3076 u52 52),Z7665,(R Z3076 u52 52),(R Z3076 u52 52)⟩⟩,⟨⟨Z708,Z4945,Z708,Z708⟩,⟨(R u27 Z1398 27),Z6212,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2418,(R Z7035 u118 118),Z2418,Z2418⟩,⟨Z3277,(R Z7832 u108 108),Z3277,Z3277⟩⟩,⟨⟨(R u1 Z836 1),Z5091,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1540,Z6578,Z1540,Z1540⟩,⟨(R u116 (R u98 Z2581 98) 116),(R Z7317 u118 118),(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z5221,Z909,Z909⟩,⟨(R u91 Z1585 91),(R (R Z6642 u108 108) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2682 116),(R Z7385 u118 118),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3858,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1104,Z5503,Z1104,Z1104⟩,⟨(R u116 Z1850 116),(R Z6822 u108 108),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2905,Z7545,Z2905,Z2905⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z4847 u8 8) u72 72),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1251 u72 72),Z5872,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2237,(R Z6956 u118 118),Z2237,Z2237⟩,⟨Z3172,(R (R Z7715 u108 108) u118 118),Z3172,Z3172⟩⟩,⟨⟨Z754,Z4983,Z754,Z754⟩,⟨Z1470,(R Z6338 u118 118),Z1470,Z1470⟩,⟨Z2446,(R Z7212 u118 118),Z2446,Z2446⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z977 91),Z5350,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1635,Z6718,Z1635,Z1635⟩,⟨(R u101 Z2740 101),Z7426,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z483,(R (R Z4734 u8 8) u72 72),Z483,Z483⟩,⟨Z1127,Z5648,Z1127,Z1127⟩,⟨Z2054,(R Z6860 u118 118),Z2054,Z2054⟩,⟨(R u121 Z2943 121),Z7597,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z673,(R (R Z4888 u8 8) u72 72),Z673,Z673⟩,⟨Z1330,Z6022,Z1330,Z1330⟩,⟨(R u101 Z2322 101),(R Z6979 u118 118),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3208 u118 118),(R Z7784 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z783,Z5017,Z783,Z783⟩,⟨Z1505,Z6442,Z1505,Z1505⟩,⟨Z2470,(R Z7262 u118 118),Z2470,Z2470⟩,Z3352⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3742,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1030 116),Z5379,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1656,Z6755,Z1656,Z1656⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7468 u108 108),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4757 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1175,Z5752,Z1175,Z1175⟩,⟨(R u98 Z2148 98),Z6903,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u121 Z2981 121),(R Z7636 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z689,Z4914,Z689,Z689⟩,⟨(R u91 Z1383 91),Z6080,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2381 u102 102),Z7014,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3263,Z7810,Z3263,Z3263⟩⟩,⟨⟨Z815,Z5051,Z815,Z815⟩,⟨Z1524,Z6512,Z1524,Z1524⟩,⟨(R u121 Z2525 121),(R Z7291 u118 118),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3441⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z3789,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1079,Z5457,Z1079,Z1079⟩,⟨Z1811,Z6782,Z1811,Z1811⟩,⟨Z2863,Z7501,Z2863,Z2863⟩⟩,⟨⟨Z593,(R (R Z4800 u8 8) u72 72),Z593,Z593⟩,⟨Z1208,Z5799,Z1208,Z1208⟩,⟨(R Z2219 u108 108),Z6937,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u116 Z3096 116),(R Z7672 u108 108),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z712,Z4953,Z712,Z712⟩,⟨(R u91 Z1422 91),Z6234,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2429 u103 103),Z7180,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3281,(R Z7841 u118 118),Z3281,Z3281⟩⟩,⟨⟨(R u65 Z862 65),Z5116,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1544,Z6594,Z1544,Z1544⟩,⟨Z2606,Z7337,Z2606,Z2606⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z922,Z5317,Z922,Z922⟩,⟨(R u91 Z1592 91),(R Z6664 u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2686 116),Z7403,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3862,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1108,Z5508,Z1108,Z1108⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6831,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u121 Z2930 121),(R Z7554 u118 118),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z647,(R (R Z4858 u8 8) u72 72),Z647,Z647⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5966,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2241,Z6960,Z2241,Z2241⟩,⟨Z3176,(R Z7724 u118 118),Z3176,Z3176⟩⟩,⟨⟨Z760,Z4987,Z760,Z760⟩,⟨Z1482,Z6358,Z1482,Z1482⟩,⟨Z2450,Z7227,Z2450,Z2450⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z992,Z5357,Z992,Z992⟩,⟨Z1644,Z6723,Z1644,Z1644⟩,⟨(R Z2748 u118 118),Z7436,(R Z2748 u118 118),(R Z2748 u118 118)⟩⟩,⟨⟨Z492,(R (R Z4738 u8 8) u72 72),Z492,Z492⟩,⟨Z1135,Z5716,Z1135,Z1135⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),(R Z6864 u108 108),(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z2948 57),Z7606,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z677,(R (R Z4898 u8 8) u72 72),Z677,Z677⟩,⟨Z1351,Z6046,Z1351,Z1351⟩,⟨(R Z2352 u45 45),Z6986,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3219,(R Z7794 u118 118),Z3219,Z3219⟩⟩,⟨⟨Z796,Z5025,Z796,Z796⟩,⟨Z1509,Z6464,Z1509,Z1509⟩,⟨Z2477,(R Z7269 u118 118),Z2477,Z2477⟩,Z3359⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3752,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 Z1035 116),Z5401,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u98 Z1758 98),Z6762,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2836,(R Z7473 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4776 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u71 Z1180 71),Z5765,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u98 Z2161 98),(R Z6910 u108 108),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7642,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z699,Z4920,Z699,Z699⟩,⟨(R u91 Z1388 91),Z6094,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,(R Z7021 u108 108),Z2392,Z2392⟩,⟨Z3268,(R Z7818 u108 108),Z3268,Z3268⟩⟩,⟨⟨(R Z824 u72 72),Z5075,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1530,(R Z6522 u118 118),Z1530,Z1530⟩,⟨Z2548,Z7299,Z2548,Z2548⟩,Z3447⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z3816,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1092 u69 69),Z5463,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R Z1815 u97 97),Z6791,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2873,(R Z7519 u118 118),Z2873,Z2873⟩⟩,⟨⟨Z605,(R (R Z4809 u8 8) u72 72),Z605,Z605⟩,⟨Z1219,Z5822,Z1219,Z1219⟩,⟨Z2224,Z6941,Z2224,Z2224⟩,⟨(R u57 Z3112 57),Z7681,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z716,Z4958,Z716,Z716⟩,⟨(R u91 Z1426 91),Z6261,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2434 u103 103),Z7189,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3288⟩,⟨⟨Z878,Z5131,Z878,Z878⟩,⟨Z1548,(R Z6604 u108 108),Z1548,Z1548⟩,⟨(R u116 Z2623 116),Z7347,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28027 ok28027)
