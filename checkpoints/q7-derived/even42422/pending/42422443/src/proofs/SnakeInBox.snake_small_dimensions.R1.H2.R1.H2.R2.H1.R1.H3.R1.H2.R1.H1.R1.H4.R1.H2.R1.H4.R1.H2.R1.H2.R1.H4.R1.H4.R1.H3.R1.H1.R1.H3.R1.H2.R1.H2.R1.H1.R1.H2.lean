import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s28031 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277083) (lf 999883785980543002) (lf 155653)) (node (lf 1351717) (lf 8264925057125391384604) (lf 1351717) (lf 1351717)) (node (lf 96718788228420168508112928) (lf 9371981927318366765128) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 9076870067985174806694) (lf 720652908340822028) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1269899) (lf 3309933) (lf 8781541981979301953572) (lf 1269899)) (node (lf 59927477755949) (lf 8486403080700132130846) (lf 59927477755949) (lf 59927477755949)) (node (lf 128657491869834) (lf 999897532694511624) (lf 128657491869834) (lf 128657491869834)) (node (lf 1144045712696787118) (lf 7305703363693911605260) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 14429642887) (lf 954855489308098600) (lf 9445723866517553774662) (lf 14429642887)) (node (lf 93091568025198314593337380) (lf 1035920280788975656) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769429) (lf 16577708126) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315284664) (lf 11006148622) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230797) (lf 8264843990133075312664) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311931) (lf 864793390553235514) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862875) (lf 693629115311538184) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023841345) (lf 8117288049742616723476) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1204363) (lf 3359035) (lf 96767761055776) (lf 1204363)) (node (lf 99517145063557) (lf 9150539909450900865052) (lf 99517145063557) (lf 99517145063557)) (node (lf 9445602264933595545776) (lf 9298276022413756923988) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6778593321) (lf 6936642381429482881036) (lf 6778593321) (lf 6778593321))) (node (node (lf 2214699017) (lf 3391869) (lf 122058407919676) (lf 2214699017)) (node (lf 1062952877965025444) (lf 1116979577060458526) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16040845519) (lf 999897532962947084) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 8781541968785162420236) (lf 2056437) (lf 2056437))) (node (node (lf 101715631349897) (lf 1116988374428614702) (lf 9445804943405474496604) (lf 101715631349897)) (node (lf 1515699) (lf 7896107278036934131756) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 1112511168515915868) (lf 6376087579) (lf 6376087579)) (node (lf 16846119099) (lf 15972810766) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414155484147122316) (lf 864774698855563288) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103916399665325) (lf 9150620990736868098106) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690051105) (lf 9445453616455050592264) (lf 53332690051105) (lf 53332690051105)) (node (lf 116061638510497148659695712) (lf 8117360107336654782484) (lf 116061638510497148659695712) (lf 116061638510497148659695712)))) (node (node (node (lf 1155205) (lf 3162443) (lf 7305757417884556427296) (lf 1155205)) (node (lf 11342766215) (lf 9298275991627431346204) (lf 11342766215) (lf 11342766215)) (node (lf 56630687899719) (lf 1144037459111051360) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846266603) (lf 8707556834106585333772) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 1026904287253135384) (lf 140752253354076) (lf 46732801155093)) (node (lf 3288719405) (lf 837761897184313384) (lf 3288719405) (lf 3288719405)) (node (lf 51133264076883) (lf 120958292295694) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121131093) (lf 720657306387382286) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043618171440365453450) (lf 1144019867797536832) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 3825639465) (lf 7084360467899201519662) (lf 3825639465) (lf 3825639465)) (node (lf 105181121531399715726983244) (lf 8707493781512778776584) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 141304224719037) (lf 1062958370958917646) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1318945) (lf 9298122867041077215256) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697964) (lf 1008911877164236864) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 17248821469) (lf 130851011411976) (lf 17248821469) (lf 17248821469)) (node (lf 3195139) (lf 8781650059574266019860) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4899151881) (lf 3162463) (lf 8707863089876363362336) (lf 4899151881)) (node (lf 97318121824393) (lf 8264952079822667284510) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646791) (lf 630578718045208584) (lf 1646791) (lf 1646791)) (node (lf 130307833233580) (lf 7305649320498383061004) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6641530511650192507012) (lf 85771236016156) (lf 1071953475720118320) (lf 6641530511650192507012)) (node (lf 97318457409704) (lf 7896161319033439420456) (lf 97318457409704) (lf 97318457409704)) (node (lf 1108007568553951430) (lf 1112510064575086618) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443416757) (lf 84668301131790) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537319477261) (lf 1117018061242564708) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622825) (lf 864790092018352180) (lf 16711622825) (lf 16711622825)) (node (lf 1135030266232520860) (lf 5682263782215928414216) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138711704186634747966) (lf 1153051255569743886) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863954589) (lf 8412426952121298173980) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325103) (lf 9372081002112122585152) (lf 12819325103) (lf 12819325103)) (node (lf 15906676963) (lf 9445624753240890982408) (lf 15906676963) (lf 15906676963)) (node (lf 3162383) (lf 10335485978) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 155659) (lf 3326241) (lf 8781641055673546145818) (lf 155659)) (node (lf 55528894341157) (lf 7379508363183486566428) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744817) (lf 9372062992111659581512) (lf 141300197744817) (lf 141300197744817)) (node (lf 6913040425) (lf 846753699786244108) (lf 6913040425) (lf 6913040425))) (node (node (lf 774704907278172292) (lf 3285391) (lf 9445804912619148918820) (lf 774704907278172292)) (node (lf 59926403915789) (lf 8412679154799943008286) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 806229005090111500) (lf 1695823) (lf 1695823)) (node (lf 62129856946225) (lf 8707655913298387664908) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 48930482233365) (lf 92368305782824) (lf 9445804931310846591046) (lf 48930482233365)) (node (lf 103916265447589) (lf 1144006672785473576) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426865689) (lf 135801497911344) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523849851) (lf 90165859352590) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506840682645) (lf 7379409281792660979736) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860077) (lf 8486457139288823463994) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025162911) (lf 8781343808202534502408) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023743073) (lf 9445453623052120358932) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 872488965) (lf 3375425) (lf 120957017227296) (lf 872488965)) (node (lf 125906229436549) (lf 8412724189696705167388) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602263833815416992) (lf 1026938370301657174) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8120770601) (lf 8707529812508821061644) (lf 8120770601) (lf 8120770601))) (node (node (lf 1225005489071439884) (lf 3359103) (lf 120959567364166) (lf 1225005489071439884)) (node (lf 8707709976289488437388) (lf 8264916056523206393896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1687752) (lf 1112519959240359948) (lf 1687752) (lf 1687752)) (node (lf 2056439) (lf 1062926485121859596) (lf 2056439) (lf 2056439))) (node (node (lf 828746454143238280) (lf 1135006071473012788) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2023609) (lf 9298113870836938735660) (lf 2023609) (lf 2023609)) (node (lf 14832853147) (lf 630578715562180616) (lf 14832853147) (lf 14832853147)) (node (lf 70926889492541) (lf 96762929217550) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 52229017165851) (lf 8486403077401597247512) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021037) (lf 9298276008120105762874) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332555800609) (lf 738665111585325064) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304359002305) (lf 846758099712180244) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1105927) (lf 3293515) (lf 891800693055733792) (lf 1105927)) (node (lf 11745419399) (lf 6862945487022662680606) (lf 11745419399) (lf 11745419399)) (node (lf 98531217821735768159698950) (lf 1035953266137808996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941613) (lf 87970325725196) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371656237074) (lf 1134990678310223896) (lf 130857722298476) (lf 83418980840616371656237074)) (node (lf 3288703017) (lf 8412580081105698816040) (lf 3288703017) (lf 3288703017)) (node (lf 14295916693) (lf 135805524606990) (lf 14295916693) (lf 14295916693)) (node (lf 8389566517) (lf 891794094777597966) (lf 8389566517) (lf 8389566517))) (node (node (lf 18143888236557) (lf 1117002668079775816) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543129) (lf 8486367060699206123566) (lf 4362543129) (lf 4362543129)) (node (lf 105181121517887267174711324) (lf 693629111150690312) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 139104664527069) (lf 122052099637262) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 35736342749209) (lf 1026904285441196056) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592315) (lf 8486529200181396406336) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564941984) (lf 8117360100739585015816) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3383707) (lf 87971265249306) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92919001325701) (lf 3318163) (lf 103365099356196) (lf 92919001325701)) (node (lf 101716705222793) (lf 9297969747952281223198) (lf 101716705222793) (lf 101716705222793)) (node (lf 630851) (lf 98415417606152) (lf 630851) (lf 630851)) (node (lf 1957999) (lf 8781388846397831544844) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 756691608145297438) (lf 8707863098672456384560) (lf 7822230220957683957892)) (node (lf 434227) (lf 9298113868637915480104) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 1112492472791433248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 1153006175592333326) (lf 974935) (lf 974935))) (node (node (lf 51129237020685) (lf 1117019160754192486) (lf 51129237020685) (lf 51129237020685)) (node (lf 105016045559963) (lf 9150548929844295155764) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 6493920521460625080328) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304358985967) (lf 6493947549655459119124) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 106113677893785) (lf 6420223628153316507676) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325167) (lf 963880278936961096) (lf 17114325167) (lf 17114325167)) (node (lf 134706081079461) (lf 1071931485487562760) (lf 134706081079461) (lf 134706081079461)) (node (lf 3440913) (lf 140747824168986) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 9445804907121590779930) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 9150395794262824747036) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557105825) (lf 963886876006727764) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121016393) (lf 999876089398542348) (lf 8121016393) (lf 8121016393))) (node (node (lf 3154370575) (lf 3424627) (lf 120958090969136) (lf 3154370575)) (node (lf 130304007577765) (lf 9371909846634584522782) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 1112485874379390988) (lf 7449862223) (lf 7449862223)) (node (lf 8657969261) (lf 846753701665669132) (lf 8657969261) (lf 8657969261))) (node (node (lf 84628054144109948558278664) (lf 954857688331354156) (lf 1153042459476590680) (lf 84628054144109948558278664)) (node (lf 134702322458773) (lf 9297942734051098345516) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426767385) (lf 990900781685899334) (lf 66526426767385) (lf 66526426767385)) (node (lf 17114833147) (lf 1153011673150554126) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914386137229) (lf 711652311524687896) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311917) (lf 8412724206189379584058) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194702) (lf 6493974564656153624584) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889590881) (lf 103364025614356) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 140748226822176) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 1026906484464451612) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369576581) (lf 8486529217773582450784) (lf 15369576581) (lf 15369576581)) (node (lf 13282196226605658472488) (lf 6051225687487578062860) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 10134659219) (lf 3506559) (lf 140750776959046) (lf 10134659219)) (node (lf 61027123585039) (lf 9297933724652820332584) (lf 61027123585039) (lf 61027123585039)) (node (lf 6107619411) (lf 98417028366350) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 9445723834631716569100) (lf 2056403) (lf 2056403))) (node (node (lf 32437673631771) (lf 102263910432826) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 9298167914032467279916) (lf 1564839) (lf 1564839)) (node (lf 14698569883) (lf 6051162634893771505672) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792889672658288700) (lf 1071953475719790606) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521357615255) (lf 8265096191712208519192) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557073053) (lf 8486403099391829803072) (lf 106115557073053) (lf 106115557073053)) (node (lf 12987084341976450695200) (lf 9445471630853560107016) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224751809) (lf 8781541973183208931348) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 10134560903) (lf 3277145) (lf 8781541979780278698016) (lf 10134560903)) (node (lf 1384489) (lf 9297915704756752678942) (lf 1384489) (lf 1384489)) (node (lf 963883583378350214) (lf 1144039658134306916) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 110016382146554406048989228) (lf 720652912099065868) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516071190675) (lf 783712106397941788) (lf 891809489148756016) (lf 99516071190675)) (node (lf 7583703081) (lf 7896107275837910876200) (lf 7583703081) (lf 7583703081)) (node (lf 1098999269653364884) (lf 140754065293326) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114405) (lf 1071938082556772366) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025429) (lf 1135023663659057236) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526453) (lf 1116988373153480750) (lf 12953526453) (lf 12953526453)) (node (lf 123709890977949) (lf 792708304429236232) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513900345131228) (lf 999920069864292366) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 53330676293663) (lf 1134990677303492632) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228341807) (lf 9371972915721065496640) (lf 4228341807) (lf 4228341807)) (node (lf 15772475619) (lf 7305757404690416893960) (lf 15772475619) (lf 15772475619)) (node (lf 3293449) (lf 8117288053041151606810) (lf 3293449) (lf 3293449)))) (node (node (node (lf 900812293645844612) (lf 3539297) (lf 122056797306916) (lf 900812293645844612)) (node (lf 828755251310133384) (lf 837756399626174494) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 876635) (lf 12013600776) (lf 876635) (lf 876635)) (node (lf 69826438324327) (lf 108861046964236) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10268893331) (lf 864777999202385950) (lf 8781541995173441486908) (lf 10268893331)) (node (lf 1482931) (lf 8486511172588747358248) (lf 1482931) (lf 1482931)) (node (lf 48934106603545) (lf 990890335050367008) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023639) (lf 846764694902669326) (lf 2023639) (lf 2023639))) (node (node (lf 88521223397525) (lf 139647305891952) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126004373065261234) (lf 9298167918430513791028) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825364451415) (lf 8191020976244990836744) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099734106334) (lf 8117261028144852451348) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 864779649745649816) (lf 8412471988117571960860) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862567473) (lf 1008916275210747976) (lf 70922862567473) (lf 70922862567473)) (node (lf 1892455) (lf 9445723832432693313544) (lf 1892455) (lf 1892455)) (node (lf 3227925) (lf 8117360110635189665818) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 8117306070738196004896) (lf 1335429)) (node (lf 125905692565667) (lf 8486403079600620503068) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197695665) (lf 1026937270790029396) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584129097) (lf 5903624713299868942348) (lf 7584129097) (lf 7584129097))) (node (node (lf 3288457229) (lf 3506553) (lf 140749300564016) (lf 3288457229)) (node (lf 103915460010125) (lf 1026907583976079390) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827023) (lf 76971719942156) (lf 1827023) (lf 1827023)) (node (lf 1007733) (lf 891789697939456012) (lf 1007733) (lf 1007733))) (node (node (lf 88520954929289) (lf 1135001673426501676) (lf 8781650099156684619868) (lf 88520954929289)) (node (lf 9002839869819446395028) (lf 7084387488397454164012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103972048137830297449857048) (lf 135804584968280) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 17114816747) (lf 720910) (lf 17114816747) (lf 17114816747))) (node (node (lf 6936696433977169445004) (lf 756688307798474776) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570745373) (lf 1026922977138868282) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371950412022486253726) (lf 8117288043145546956808) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926621089889) (lf 130851816718356) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 8117360113933724549152) (lf 11074084997)) (node (lf 3154452519) (lf 9150620974244193681436) (lf 3154452519) (lf 3154452519)) (node (lf 15302459524) (lf 9150621011627589025888) (lf 15302459524) (lf 15302459524)) (node (lf 7315742819) (lf 7305604284502109274124) (lf 7315742819) (lf 7315742819))) (node (node (lf 14161240211) (lf 702645114081869848) (lf 15972810840) (lf 14161240211)) (node (lf 130853696299174) (lf 783718701655769128) (lf 130853696299174) (lf 130853696299174)) (node (lf 14698602707) (lf 108863664209934) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 8781713105571002810380) (lf 1728691) (lf 1728691))) (node (node (lf 120407060603027) (lf 1026926277485690944) (lf 120407060603027) (lf 120407060603027)) (node (lf 2023591) (lf 9150611975841031946284) (lf 2023591) (lf 2023591)) (node (lf 68725987057749) (lf 7305541231908302716936) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067180253) (lf 1071960072789655566) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 999887088878043286) (lf 9298113859841822457880) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 139100905971885) (lf 8265105220901695832128) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025212065) (lf 9127526408) (lf 123710025212065) (lf 123710025212065)) (node (lf 1157564759124410560) (lf 1071938082557329428) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 1071944679627096096) (lf 13356032135)) (node (lf 3288670217) (lf 9371720695450234617886) (lf 3288670217) (lf 3288670217)) (node (lf 5973286983) (lf 1135043453861691504) (lf 5973286983) (lf 5973286983)) (node (lf 139104127639781) (lf 8781370831999322030092) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 117108525703317) (lf 954848892238331932) (lf 8781541988576371720240) (lf 117108525703317)) (node (lf 106114751783081) (lf 900812291967615016) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641372183) (lf 806232304564568090) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549845) (lf 10334978062) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569883) (lf 1117015862219309152) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526441) (lf 9150422829054728552500) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218653) (lf 990866690986328072) (lf 139103322218653) (lf 139103322218653)) (node (lf 9335178535360133824700) (lf 1062971565098647566) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509830169) (lf 6346391615862070296604) (lf 6509830169) (lf 6509830169)) (node (lf 12953575611) (lf 1135012667536048192) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 8117459179931387346952) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 9445471640749164757018) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106507) (lf 3178861) (lf 8191147092427720228900) (lf 106507)) (node (lf 33538393350181) (lf 8486367051903113101342) (lf 33538393350181) (lf 33538393350181)) (node (lf 1695883) (lf 1112492471180820488) (lf 1695883) (lf 1695883)) (node (lf 110621361578709332299202606) (lf 129751768203276) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10671546515) (lf 86870747643934) (lf 1071965570348023878) (lf 10671546515)) (node (lf 1482805) (lf 8486529186987256873000) (lf 1482805) (lf 1482805)) (node (lf 66526426882121) (lf 1153019921635999776) (lf 66526426882121) (lf 66526426882121)) (node (lf 8120901689) (lf 999887084514967566) (lf 8120901689) (lf 8120901689))) (node (node (lf 86322065875085) (lf 1144050653250650179) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 1144013269855240244) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 84671522357256) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9408965512754617893054) (lf 6493974571253223391252) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1335331) (lf 9297915703657241051164) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241712) (lf 9150611991234194735176) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1108016365720846534) (lf 9445795890026731372552) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3473689) (lf 7305757414586021543962) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 548869) (lf 3326235) (lf 1153006175592841242) (lf 548869)) (node (lf 29140078370853) (lf 8412499009715336232988) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691421873) (lf 1117002666804641864) (lf 106115691421873) (lf 106115691421873)) (node (lf 7584145509) (lf 738667307118739468) (lf 7584145509) (lf 7584145509))) (node (node (lf 1155085) (lf 3342701) (lf 9445624768634053771300) (lf 1155085)) (node (lf 59926672416781) (lf 9150485867354883948574) (lf 59926672416781) (lf 59926672416781)) (node (lf 7315628109) (lf 1112511162878771208) (lf 7315628109) (lf 7315628109)) (node (lf 1144045712428351662) (lf 792710506137124876) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7895918115861830975622) (lf 1008898684836642856) (lf 8781650087062056714310) (lf 7895918115861830975622)) (node (lf 93091568025198314593337364) (lf 9150620980841263448104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287332377) (lf 15839158380) (lf 53332287332377) (lf 53332287332377)) (node (lf 136905708437688) (lf 792723697592205326) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121508719730843) (lf 702645112269930520) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504365) (lf 9298023806540972556346) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025195679) (lf 8117261021547782684680) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023808625) (lf 8191075026037589147668) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1335435) (lf 3522875) (lf 103364830920736) (lf 1335435)) (node (lf 125906229469349) (lf 8265105201110486532124) (lf 125906229469349) (lf 125906229469349)) (node (lf 9445602264933595545760) (lf 8486511197877514797142) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8121098313) (lf 7305577262904345001996) (lf 8121098313) (lf 8121098313))) (node (node (lf 3288440841) (lf 3416479) (lf 129754989428796) (lf 3288440841)) (node (lf 1062946280693858444) (lf 1134993975838375966) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101190345) (lf 1112511163147206668) (lf 15101190345) (lf 15101190345)) (node (lf 2007267) (lf 9445624755439914237964) (lf 2007267) (lf 2007267))) (node (node (lf 6789122479188201341064) (lf 1135002772938129454) (lf 8781713150650979549278) (lf 6789122479188201341064)) (node (lf 1564857) (lf 8486403088396713525292) (lf 1564857) (lf 1564857)) (node (lf 14967087323) (lf 1071977669606621276) (lf 14967087323) (lf 14967087323)) (node (lf 9372081034554964132026) (lf 17180917774) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8117414157133615890572) (lf 9298023787849274884120) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916399665309) (lf 1116994970223247418) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329689) (lf 90169080578056) (lf 70925010329689) (lf 70925010329689)) (node (lf 116061638501487749844697152) (lf 8191147083631627206676) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 8117414157129253093408) (lf 11074183301)) (node (lf 15503532199) (lf 9372062967922403770396) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821735768226848834) (lf 9298276029010826690656) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943843) (lf 8781343810401557757964) (lf 16040943843) (lf 16040943843))) (node (node (lf 46732801187861) (lf 1035911486507892760) (lf 129757271130206) (lf 46732801187861)) (node (lf 3288719401) (lf 9150422822457658785832) (lf 3288719401) (lf 3288719401)) (node (lf 64327672078421) (lf 135804450734094) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121131061) (lf 738671705165299726) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043618172539877081226) (lf 1026930675532202056) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3825639449) (lf 8264979110216524578862) (lf 3825639449) (lf 3825639449)) (node (lf 105180088500219139439820828) (lf 8781280757807751200776) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 141304224653533) (lf 1071965570347876366) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 18144022470681) (lf 1008889886931681304) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401697948) (lf 9150593972437638709312) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101304993) (lf 140746616209416) (lf 15101304993) (lf 15101304993)) (node (lf 3318163) (lf 9445732846229017837588) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869319544422404) (lf 3211615) (lf 8781650066171335786528) (lf 79791760605869319544422404)) (node (lf 101716705222821) (lf 8412526032412612132894) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490512009) (lf 806221308240166920) (lf 13490512009) (lf 13490512009)) (node (lf 138554371817644) (lf 8117306059743079727116) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 7822122132367603810436) (lf 1116978478823964700) (lf 8191345257408394657840) (lf 7822122132367603810436)) (node (lf 105564995961004) (lf 8265096200508301541416) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553951382) (lf 999897533902471194) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991351) (lf 990876586591076366) (lf 991351) (lf 991351))) (node (node (lf 51129505521677) (lf 1135032459752079460) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622809) (lf 9298023803242437673012) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616763703452) (lf 5903624711100845686792) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138711704186634616894) (lf 1153052355081388046) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 106113677910169) (lf 9150296715071022415900) (lf 106113677910169) (lf 106113677910169)) (node (lf 12819325087) (lf 954873079682203720) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 990866690986934280) (lf 130307497681061) (lf 130307497681061)) (node (lf 3211535) (lf 120956614574106) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3195173) (lf 9445723842328297963546) (lf 286739)) (node (lf 88253503491431971867082756) (lf 7896017197248293535772) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744801) (lf 8265105231896812109908) (lf 141300197744801) (lf 141300197744801)) (node (lf 8121098343) (lf 891789696731037708) (lf 8121098343) (lf 8121098343))) (node (node (lf 85771370446980) (lf 3309935) (lf 103365904662576) (lf 85771370446980)) (node (lf 59927477723149) (lf 8486466131094915432478) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 1112473779751305228) (lf 6375989319) (lf 6375989319)) (node (lf 8657969263) (lf 8781442889593360089100) (lf 8657969263) (lf 8657969263))) (node (node (lf 48929945329673) (lf 1116985075893731368) (lf 999920069864292440) (lf 48929945329673)) (node (lf 103916265447573) (lf 9298275998224501112872) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769417) (lf 1112511165563125808) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389615707) (lf 999889283538255886) (lf 8389615707) (lf 8389615707))) (node (node (lf 103914654638221) (lf 7822131139562495524888) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860061) (lf 9150539925943575281722) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862863) (lf 9445426594857286320136) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023743041) (lf 8707601874500905631764) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 122056528871456) (lf 1409359877)) (node (lf 6641602578041397330052) (lf 9150593952646429409308) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 1035945569556414550) (lf 581699) (lf 581699)) (node (lf 13282196226605658701896) (lf 8781316788803793485836) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 1225005489071423496) (lf 3383707) (lf 122059079008326) (lf 1225005489071423496)) (node (lf 1433647) (lf 8486276985408123666472) (lf 1433647) (lf 1433647)) (node (lf 1835214) (lf 1153057303689166860) (lf 1835214) (lf 1835214)) (node (lf 2023651) (lf 8191345237617185357836) (lf 2023651) (lf 2023651))) (node (node (lf 828750302635278472) (lf 864793392365174842) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 14967070931) (lf 5460866824533992112136) (lf 14967070931) (lf 14967070931)) (node (lf 70926889361469) (lf 990888681219162126) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 52229017165839) (lf 900803495874592792) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138605) (lf 9372062984415078187066) (lf 106115557138605) (lf 106115557138605)) (node (lf 70925010313249) (lf 8191093033839028895752) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358969569) (lf 8117414150532183326740) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1006706695) (lf 3359063) (lf 8117459193125526880288) (lf 1006706695)) (node (lf 15503581351) (lf 7822176178857304195102) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 9150621013826612281444) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 6493974566855176880140) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 83418980840616371454885892) (lf 711654512359882780) (lf 140753327095916) (lf 83418980840616371454885892)) (node (lf 4362477613) (lf 8486367057400671240232) (lf 4362477613) (lf 4362477613)) (node (lf 16443482325) (lf 130853897093134) (lf 16443482325) (lf 16443482325)) (node (lf 7852564533) (lf 81369766199310) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477275) (lf 1008922874092453972) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120705081) (lf 9150449847353957941294) (lf 8120705081) (lf 8120705081)) (node (lf 105181121531399715324264476) (lf 720650709317566472) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 139104664527037) (lf 129749620555790) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 53328528793625) (lf 9298185917435860516888) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592303) (lf 1026926275673751616) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 8191147077034557440008) (lf 15504023779) (lf 15504023779)) (node (lf 3178761) (lf 6493974574551758274586) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110512261243017) (lf 3342687) (lf 108862657576996) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 9371756724247253647390) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 745549) (lf 806229004821676040) (lf 745549) (lf 745549)) (node (lf 69826572574827) (lf 9445471633052583362572) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822230220957885309060) (lf 774706006654812190) (lf 8781650074967428808752) (lf 7822230220957885309060)) (node (lf 483379) (lf 8265105207707556298792) (lf 483379) (lf 483379)) (node (lf 53332287348821) (lf 891811143248035872) (lf 53332287348821) (lf 53332287348821)) (node (lf 2040055) (lf 738678302235164686) (lf 2040055) (lf 2040055))) (node (node (lf 51131384569877) (lf 136348770959472) (lf 51131384569877) (lf 51131384569877)) (node (lf 138001394393243) (lf 9298122882434240004148) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701911) (lf 6936642379230459625480) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985919) (lf 6936669407425293664276) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 123705863938201) (lf 7379454319987958022172) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325151) (lf 9150548940839411433544) (lf 17114325151) (lf 17114325151)) (node (lf 15906676901) (lf 8191345235418162102280) (lf 15906676901) (lf 15906676901)) (node (lf 3457297) (lf 6936768489915630878746) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 90170691190816) (lf 1106053)) (node (lf 88255274414894044227608580) (lf 9297969746852769595420) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197728433) (lf 9150548947436481200212) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121016361) (lf 1062926485121253388) (lf 8121016361) (lf 8121016361))) (node (node (lf 81605370723245044522893318) (lf 3252619) (lf 122057602613296) (lf 81605370723245044522893318)) (node (lf 103915728511117) (lf 8412724190796216795166) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989263) (lf 1112492471449255948) (lf 6375989263) (lf 6375989263)) (node (lf 70926084186161) (lf 8117414146134136815628) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 84628054252200188107194376) (lf 1008900883859898412) (lf 1153043558988234840) (lf 84628054252200188107194376)) (node (lf 6936804533563976614036) (lf 6862999537914772619308) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048137830297584173128) (lf 1112519963132674118) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16980599019) (lf 11811553294) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 9150296712871999160344) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311901) (lf 8486511182484352008250) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161194654) (lf 6936696422425988169736) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889590849) (lf 108861583835156) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 6936768493214165762080) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 9150611967044938924060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674885) (lf 1026943867859796064) (lf 15369674885) (lf 15369674885)) (node (lf 13282196226605524254760) (lf 84671790792716) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 10403094675) (lf 3539327) (lf 14764703832) (lf 10403094675)) (node (lf 131403519221927) (lf 6862972514117985091624) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 135800423710734) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 8707863078881247084556) (lf 2056371) (lf 2056371))) (node (node (lf 85232590831888008332066826) (lf 1116994971498381370) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564823) (lf 9371954890327439704108) (lf 1564823) (lf 1564823)) (node (lf 16846119067) (lf 76974940848136) (lf 16846119067) (lf 16846119067)) (node (lf 141304224768237) (lf 891816085010481166) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 105014166282395) (lf 8412670144302153367576) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472877) (lf 900825486107148352) (lf 139101174472877) (lf 139101174472877)) (node (lf 12987084341976316444704) (lf 96766150443016) (lf 12987084341976316444704) (lf 12987084341976316444704)) (node (lf 141304224555201) (lf 9445624759837960749076) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208302727) (lf 3342681) (lf 990879885126467616) (lf 11208302727)) (node (lf 26940786647049) (lf 7895981169550786134046) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035941177416278150) (lf 9298276031209849946212) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 110016824881924623630434348) (lf 8117288045344570212364) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 117108525670547) (lf 837755301926486044) (lf 8117459201921619902512) (lf 117108525670547)) (node (lf 7583834161) (lf 8265042157312772997160) (lf 7583834161) (lf 7583834161)) (node (lf 1761367) (lf 806229005626982420) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 1153002877057400846) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129237069845) (lf 1026938372113596502) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622761) (lf 7084387492795500675124) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766869) (lf 846751500762988552) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345131196) (lf 1062970465587003406) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214830105) (lf 1143997876692451352) (lf 2214830105) (lf 2214830105)) (node (lf 4228341791) (lf 1035933474928508992) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 8117414143935113560072) (lf 15504007331) (lf 15504007331)) (node (lf 3326217) (lf 9445453626350655242266) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7379454317793297612932) (lf 3211625) (lf 129753378816036) (lf 7379454317793297612932)) (node (lf 828759099802173576) (lf 9150422816960100646942) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 99740291233317385855844362) (lf 792708304630841352) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 110621361578709332567834702) (lf 9395961868) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10671562903) (lf 1008893187278503966) (lf 990895278289256508) (lf 10671562903)) (node (lf 1532083) (lf 1008898683024703528) (lf 1532083) (lf 1532083)) (node (lf 53332287348809) (lf 1112510064977739808) (lf 53332287348809) (lf 53332287348809)) (node (lf 2039929) (lf 891800691847462926) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 1135043454868357240) (lf 88521223397517) (lf 88521223397517)) (node (lf 9224227824150620029082) (lf 9371954894725486215220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451359) (lf 8707529810309797806088) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881521099734106302) (lf 8781343814799604269076) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1008911880453079196) (lf 8486258964412544385052) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 70922862567457) (lf 9150593976835685220424) (lf 70922862567457) (lf 70922862567457)) (node (lf 7449927751) (lf 8707863076682223829000) (lf 7449927751) (lf 7449927751)) (node (lf 3277077) (lf 8191147086930162090010) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 8191093047033168429088) (lf 1138823)) (node (lf 125906229436579) (lf 9150485866255372320796) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695649) (lf 9298185950421209350228) (lf 141300197695649) (lf 141300197695649)) (node (lf 7584129065) (lf 6051198665889813790732) (lf 7584129065) (lf 7584129065))) (node (node (lf 2214715401) (lf 3187075) (lf 108864268189756) (lf 2214715401)) (node (lf 130304812884133) (lf 9298185920734395400222) (lf 130304812884133) (lf 130304812884133)) (node (lf 1958095) (lf 98415686647820) (lf 1958095) (lf 1958095)) (node (lf 1007667) (lf 8117459182130410602508) (lf 1007667) (lf 1007667))) (node (node (lf 88520954912905) (lf 1026916381881040942) (lf 9445732885811436437596) (lf 88520954912905)) (node (lf 9002857884217955877012) (lf 8264979109117012951084) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 129754385449048) (lf 1794139) (lf 1794139)) (node (lf 17114816731) (lf 14764703758) (lf 17114816731) (lf 17114816731))) (node (node (lf 8117288054694580748428) (lf 8412526029114077249560) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 95509714830349899516968988) (lf 9150611983537613340730) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1843297) (lf 8191075019440519381000) (lf 1843297) (lf 1843297)) (node (lf 70926621089857) (lf 140747421515796) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1122437) (lf 3260743) (lf 8191147090228696973344) (lf 1122437)) (node (lf 6912598055) (lf 1116978477548830748) (lf 6912598055) (lf 6912598055)) (node (lf 125358554284164) (lf 9298194964217533874272) (lf 125358554284164) (lf 125358554284164)) (node (lf 8255283307) (lf 693631314334793740) (lf 8255283307) (lf 8255283307))) (node (node (lf 7748434236364146507923) (lf 711652313336627224) (lf 17180917848) (lf 7748434236364146507923)) (node (lf 130854635831471) (lf 7084360464600666636328) (lf 130854635831471) (lf 130854635831471)) (node (lf 14430134419) (lf 135802974158862) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 9445795892225754628108) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6862900449933387776138) (lf 105562445316160) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 2023575) (lf 1035922479812231212) (lf 2023575) (lf 2023575)) (node (lf 53332555767837) (lf 630578720528236552) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180221) (lf 108857557303310) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 999903581619609754) (lf 8265105198911463276568) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 139100905971869) (lf 9150548936441364922432) (lf 139100905971869) (lf 139100905971869)) (node (lf 17248821471) (lf 120955406614536) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124213952) (lf 1153002877057957908) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 891803995751907463) (lf 3277149) (lf 1153009474127724576) (lf 891803995751907463)) (node (lf 89462576903014139050622984) (lf 6862972508620426952734) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 48933166964745) (lf 1144050653250650224) (lf 48933166964745) (lf 48933166964745)) (node (lf 130307900350637) (lf 9445453618654073847820) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 99516071190661) (lf 963856091493089308) (lf 990888681219489840) (lf 99516071190661)) (node (lf 106114751766697) (lf 9150485872852442087464) (lf 106114751766697) (lf 106114751766697)) (node (lf 103367511432038939215151126) (lf 16577151002) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 792718200033984526) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888187405) (lf 1135030260728823904) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 9297996781644673400884) (lf 12953526425) (lf 12953526425)) (node (lf 139103053717661) (lf 999873890375286792) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445872510601273245884) (lf 1071978764487606286) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 53330676293657) (lf 6641539521041959993372) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575599) (lf 1144019866925006912) (lf 12953575599) (lf 12953575599)) (node (lf 7315693667) (lf 8191246156226359771144) (lf 7315693667) (lf 7315693667)) (node (lf 3260685) (lf 96767358402586) (lf 3260685) (lf 3260685)))) (node (node (node (lf 122891) (lf 3195245) (lf 8781442902787499622436) (lf 122891)) (node (lf 26941055082509) (lf 9150449838557864919070) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925339) (lf 891811141637423112) (lf 1925339) (lf 1925339)) (node (lf 1144045712696983758) (lf 130851279847436) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14429642899) (lf 1116979578335592478) (lf 8191345269503022563398) (lf 14429642899)) (node (lf 31339638464533) (lf 1026913081534218280) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106505241) (lf 12013830180) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950812216) (lf 1062937480237678606) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914386186389) (lf 1144052853146370172) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026805) (lf 9298276004821570879540) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 6493947543058389352456) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2105473) (lf 6936696429023057936404) (lf 2105473) (lf 2105473))) (node (node (lf 11208532131) (lf 7822194192156302082076) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288241696) (lf 1035937872975020104) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1108016365720846502) (lf 9445804897225986129928) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162395) (lf 8117414153830718210074) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155655) (lf 3522845) (lf 8191345245313766752282) (lf 155655)) (node (lf 55528357437477) (lf 9150368772665060474908) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115691421857) (lf 1144024264971518024) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121016421) (lf 9395355660) (lf 8121016421) (lf 8121016421))) (node (node (lf 3020136461) (lf 3162479) (lf 8707863092075386617892) (lf 3020136461)) (node (lf 33538124849165) (lf 8265096195010743402526) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241755149) (lf 1112519958971924488) (lf 6241755149) (lf 6241755149)) (node (lf 7584211053) (lf 8117360102938608271372) (lf 7584211053) (lf 7584211053))) (node (node (lf 1253401) (lf 1026913083346157608) (lf 9445732873716808532038) (lf 1253401)) (node (lf 93091568007182266614972436) (lf 1116985074618597416) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426865737) (lf 16577822828) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754200477880) (lf 846766893925957646) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88521223348365) (lf 6641539518842936737816) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860085) (lf 8265096210403906191418) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025162959) (lf 8191047997842755108872) (lf 123710025162959) (lf 123710025162959)) (node (lf 70927023808609) (lf 8707583860102396117012) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1335443) (lf 3309885) (lf 108862389141536) (lf 1335443)) (node (lf 125905424130181) (lf 9150548916650155622428) (lf 125905424130181) (lf 125905424130181)) (node (lf 9445602264933595480224) (lf 1008923971792142422) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121098281) (lf 8117234002149041668108) (lf 8121098281) (lf 8121098281))) (node (node (lf 3288604685) (lf 3441021) (lf 140750105870396) (lf 3288604685)) (node (lf 1062952877965025420) (lf 9298275992726942973982) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15034073288) (lf 1112518859728715788) (lf 15034073288) (lf 15034073288)) (node (lf 2007251) (lf 990868890010189836) (lf 2007251) (lf 2007251))) (node (node (lf 720660063086346376) (lf 1144009972192886830) (lf 9445804944504986124382) (lf 720660063086346376)) (node (lf 1515687) (lf 8265096202707324796972) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 1153043562411065438) (lf 14832853203) (lf 14832853203)) (node (lf 2072701) (lf 846773490995822606) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 7896107267041817853976) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 1135009369001164858) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690018337) (lf 6936714436824497684488) (lf 53332690018337) (lf 53332690018337)) (node (lf 141304359002361) (lf 8707655917696434176020) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1220741) (lf 3244363) (lf 8191201133424225517600) (lf 1220741)) (node (lf 11745419427) (lf 9372080982320913285148) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 9372063005305799114848) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846282987) (lf 9445426597056309575692) (lf 16846282987) (lf 16846282987))) (node (node (lf 83417800140907063963435012) (lf 83572212760600) (lf 130856782774366) (lf 83417800140907063963435012)) (node (lf 4362477615) (lf 9297996775047603634216) (lf 4362477615) (lf 4362477615)) (node (lf 51133264076821) (lf 122057803939854) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566565) (lf 9932275726) (lf 8389566565) (lf 8389566565))) (node (node (lf 1286173) (lf 109960491827272) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 9371783754641110941742) (lf 8120639541) (lf 8120639541)) (node (lf 105181121531399715726983196) (lf 9445363544462503018504) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141304224653501) (lf 1153030364848504846) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214846493) (lf 9150593950447406153752) (lf 2214846493) (lf 2214846493)) (node (lf 9298023808194401632412) (lf 9298167925027583557696) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345474209) (lf 7305703361494888349704) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326211) (lf 8781713109969049321492) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92919001325703) (lf 3244383) (lf 9445804910420125663264) (lf 92919001325703)) (node (lf 97318121808009) (lf 810734801861902366) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512009) (lf 630578722608611336) (lf 13490512009) (lf 13490512009)) (node (lf 1135037413930598572) (lf 8191093036038052151308) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822230220957885309074) (lf 1134992877333479452) (lf 8707854091473201627184) (lf 7822230220957885309074)) (node (lf 105564995961000) (lf 8412670153098246389800) (lf 105564995961000) (lf 105564995961000)) (node (lf 1108003719927611542) (lf 12013797408) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040503) (lf 999883785980035086) (lf 1040503) (lf 1040503))) (node (node (lf 51131384602653) (lf 1144039659006836836) (lf 51131384602653) (lf 51131384602653)) (node (lf 11585104751533025091634) (lf 8486403092794760036404) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1135030266232471708) (lf 6051198663690790535176) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 115457138711701987074490430) (lf 5903651739295679725588) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 123705863954585) (lf 9297870667660967264284) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325179) (lf 8265105225299742343240) (lf 17114325179) (lf 17114325179)) (node (lf 15369789605) (lf 999873890375893000) (lf 15369789605) (lf 15369789605)) (node (lf 3260687) (lf 122056126218266) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 8707863086577828479002) (lf 548883)) (node (lf 88255274378863047984037892) (lf 8486313007608072929308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557171377) (lf 8412679184486756958292) (lf 106115557171377) (lf 106115557171377)) (node (lf 7584145481) (lf 76971719639052) (lf 7584145481) (lf 7584145481))) (node (node (lf 94567463469188) (lf 3457393) (lf 108863462883376) (lf 94567463469188)) (node (lf 103915728511141) (lf 963857189192777758) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731143) (lf 806232303625043980) (lf 7449731143) (lf 7449731143)) (node (lf 7584210993) (lf 9445525676248111906828) (lf 7584210993) (lf 7584210993))) (node (node (lf 48930482233353) (lf 810742500255236140) (lf 1062970465587003480) (lf 48930482233353)) (node (lf 103915996881045) (lf 8264925065921484406828) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287234073) (lf 1112510066856788028) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389615675) (lf 1062939679260966926) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506840682637) (lf 7895918115857467949080) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977645) (lf 9298113878533520130106) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862815) (lf 6051252706886319079432) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023611969) (lf 9445471637450629873684) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 129753110380576) (lf 2483101701)) (node (lf 8412526040113757855906) (lf 9371954881531346681884) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369674953) (lf 9150621006130030886998) (lf 15369674953) (lf 15369674953)) (node (lf 13282160192310947151912) (lf 9445399575458545303564) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 1204243) (lf 3408255) (lf 129755660517446) (lf 1204243)) (node (lf 61026184060943) (lf 774711502401011752) (lf 61026184060943) (lf 61026184060943)) (node (lf 1835208) (lf 135799618306062) (lf 1835208) (lf 1835208)) (node (lf 2023635) (lf 8707854071681992327180) (lf 2023635) (lf 2023635))) (node (node (lf 828750302635262088) (lf 954865384912748602) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1466535) (lf 9298122878036193493036) (lf 1466535) (lf 1466535)) (node (lf 16846151899) (lf 5682227753418909384712) (lf 16846151899) (lf 16846151899)) (node (lf 68726792364093) (lf 999895880608120846) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52228882915343) (lf 9150485864056349065240) (lf 52228882915343) (lf 52228882915343)) (node (lf 106115557138589) (lf 7896107289032050409536) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010280481) (lf 8707601867903835865096) (lf 70925010280481) (lf 70925010280481)) (node (lf 141304358772929) (lf 8117459186528457113620) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 8191246169420499304480) (lf 4764803079)) (node (lf 15503515783) (lf 8264898036627138740254) (lf 15503515783) (lf 15503515783)) (node (lf 127007083520135) (lf 1117018059967430756) (lf 127007083520135) (lf 127007083520135)) (node (lf 110016824881924623630630988) (lf 6936696424625011425292) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 83418980840616371656237060) (lf 756690508633669660) (lf 140753461313646) (lf 83418980840616371656237060)) (node (lf 7583703085) (lf 864783494948585512) (lf 7583703085) (lf 7583703085)) (node (lf 14832803989) (lf 135805658841102) (lf 14832803989) (lf 14832803989)) (node (lf 7852433461) (lf 990873288056143886) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521691) (lf 1026937272601968724) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825541145) (lf 8486403089496225153070) (lf 3825541145) (lf 3825541145)) (node (lf 123709890978005) (lf 738665108095483912) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664395965) (lf 130849266401294) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4362346527) (lf 1035911484695953432) (lf 4362346527) (lf 4362346527)) (node (lf 4362592287) (lf 9150611986836148224064) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 8707655911099364409352) (lf 15772459235) (lf 15772459235)) (node (lf 3211529) (lf 6936696432321592819738) (lf 3211529) (lf 3211529)))) (node (node (node (lf 756688309476966532) (lf 3490145) (lf 11006574628) (lf 756688309476966532)) (node (lf 828759099802173604) (lf 8264979101420431556638) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 876621) (lf 806232303356608520) (lf 876621) (lf 876621)) (node (lf 69826572574823) (lf 96766418878476) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237015) (lf 783713205909569566) (lf 8781713125362212110384) (lf 1237015)) (node (lf 417827) (lf 9150548923247225389096) (lf 417827) (lf 417827)) (node (lf 48934106603593) (lf 98417028825120) (lf 48934106603593) (lf 48934106603593)) (node (lf 2089207) (lf 10737680398) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569869) (lf 136347495825475) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001528610971) (lf 9371909858729212428340) (lf 138001528610971) (lf 138001528610971)) (node (lf 53332690001951) (lf 7305577260705321746440) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358887647) (lf 7305604288900155785236) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123708011454621) (lf 7822176177757792567324) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 9371909869724328706120) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 8707854069482969071624) (lf 16443547813) (lf 16443547813)) (node (lf 3522833) (lf 7305703371390492999706) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3375401) (lf 6936714450018637217824) (lf 1138821)) (node (lf 125905424130211) (lf 7896107269240841109532) (lf 125905424130211) (lf 125905424130211)) (node (lf 141300197728417) (lf 8412724220483030745172) (lf 141300197728417) (lf 141300197728417)) (node (lf 6912811049) (lf 1152998479010840588) (lf 6912811049) (lf 6912811049))) (node (node (lf 1006739465) (lf 3424633) (lf 129754184122416) (lf 1006739465)) (node (lf 130304812916909) (lf 1008893185466564638) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449731087) (lf 891811141905858572) (lf 7449731087) (lf 7449731087)) (node (lf 8657969201) (lf 8707709956493916209164) (lf 8657969201) (lf 8657969201))) (node (node (lf 88520954929301) (lf 1026915282369413164) (lf 1071986461069115480) (lf 88520954929301)) (node (lf 9002857885867424759972) (lf 7084360466799689891884) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103971162662587912732344344) (lf 120958292295768) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980599003) (lf 12616957966) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730837) (lf 9297870665461944008728) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810925) (lf 1008908578629353530) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371954918371161129118) (lf 7305631303900850290696) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889525345) (lf 9932832788) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 7305703374689027883040) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 9298185919634883772444) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15302557896) (lf 9298185957018279116896) (lf 15302557896) (lf 15302557896)) (node (lf 1925227) (lf 6493947545257412608012) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 3211649) (lf 14898937944) (lf 14161191059)) (node (lf 131404458762415) (lf 7084333443002902364200) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 135801497583630) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 8781650055176219508748) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897477251082) (lf 1135009370007896122) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 2023615) (lf 8486529189186280128556) (lf 2023615) (lf 2023615)) (node (lf 9224371956933029675162) (lf 6493884492663606050824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224768221) (lf 103359999082510) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606352326811) (lf 954846691403137048) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472861) (lf 9150485886046581620800) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101321437) (lf 103363220307976) (lf 15101321437) (lf 15101321437)) (node (lf 141303956119745) (lf 990873288056700948) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13355786375) (lf 3178845) (lf 999887084515426336) (lf 13355786375)) (node (lf 3288670245) (lf 8264916051025648255006) (lf 3288670245) (lf 3288670245)) (node (lf 1035945575462789254) (lf 1117019159479058534) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 110016824868412175078228012) (lf 8191075021639542636556) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 86321931657349) (lf 864776899690758172) (lf 8191246178216592326704) (lf 86321931657349)) (node (lf 97318524526761) (lf 8412616109902717845544) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232775721031) (lf 98416223518740) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712114357) (lf 720660604922314766) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025421) (lf 1026943869671735392) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 8264979113515059462196) (lf 12416622745) (lf 12416622745)) (node (lf 139103322218709) (lf 891787497707782152) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345000124) (lf 1071977664975962126) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362346525) (lf 9298275989428408090648) (lf 4362346525) (lf 4362346525)) (node (lf 8523341871) (lf 9150620994035402981440) (lf 8523341871) (lf 8523341871)) (node (lf 15772442787) (lf 8781496930589865377800) (lf 15772442787) (lf 15772442787)) (node (lf 3178765) (lf 90170288537626) (lf 3178765) (lf 3178765)))) (node (node (node (lf 900812294652502150) (lf 3228009) (lf 7305703376888051138596) (lf 900812294652502150)) (node (lf 828759099802157192) (lf 9371783745845017919518) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1794255) (lf 792708309194244104) (lf 1794255) (lf 1794255)) (node (lf 110620845065368920025317422) (lf 120955675049996) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893319) (lf 1026907585788018718) (lf 990900775847395398) (lf 10268893319)) (node (lf 1466531) (lf 9150593959243499175976) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 999897534305124384) (lf 66526963769431) (lf 66526963769431)) (node (lf 8658034777) (lf 87966836064270) (lf 8658034777) (lf 8658034777))) (node (node (lf 103914654638235) (lf 1135043453861691459) (lf 103914654638235) (lf 103914654638235)) (node (lf 1126003273486450842) (lf 1116991671688364084) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825364418591) (lf 8781316786604770230280) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099733975230) (lf 9445426601454356086804) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1008911880453079192) (lf 756690506821730332) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862469153) (lf 8486529204579442917448) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407143526599) (lf 8781650052977196253192) (lf 131407143526599) (lf 131407143526599)) (node (lf 3326229) (lf 8707655920994969059354) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 8707601881097975398432) (lf 1204359)) (node (lf 99517413531813) (lf 8265096193911231774748) (lf 99517413531813) (lf 99517413531813)) (node (lf 141300197630113) (lf 1117009263874408532) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121000009) (lf 81373255860236) (lf 8121000009) (lf 8121000009))) (node (node (lf 3288457225) (lf 3219847) (lf 12617187388) (lf 3288457225)) (node (lf 130303739076749) (lf 9371972897029367824414) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 990890333708189708) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 8191246158425383026700) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715631349909) (lf 1035923581135798318) (lf 8781713149551467921500) (lf 101715631349909)) (node (lf 466967) (lf 9297996777246626889772) (lf 466967) (lf 466967)) (node (lf 6376104027) (lf 140754065293400) (lf 6376104027) (lf 6376104027)) (node (lf 17114816699) (lf 14898937870) (lf 17114816699) (lf 17114816699))) (node (node (lf 8117414157133615939732) (lf 8486313005409049673752) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557187765) (lf 9371972912422530613306) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332690051161) (lf 8707583853505326350344) (lf 53332690051161) (lf 53332690051161)) (node (lf 70926620958785) (lf 7305703368091958116372) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 8707655924293503942688) (lf 10000375941)) (node (lf 11342766243) (lf 1134992876326748188) (lf 11342766243) (lf 11342766243)) (node (lf 15302557828) (lf 1117015860944175200) (lf 15302557828) (lf 15302557828)) (node (lf 16040960235) (lf 8117261023746805940236) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 864774700667502616) (lf 122060555403356) (lf 1220629)) (node (lf 130854635823270) (lf 7822257249148155150376) (lf 130854635823270) (lf 130854635823270)) (node (lf 981902380739747986) (lf 12013207566) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2007157) (lf 9445804899425009385484) (lf 2007157) (lf 2007157))) (node (node (lf 8043492070650799079562) (lf 1116998270033264704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361316282518) (lf 9150620983040286703660) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 8117197971152999383048) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067049149) (lf 990900775847247886) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 999903581619609750) (lf 963853890657894424) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 139100905906333) (lf 9371909865326282195008) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321377) (lf 122054918258696) (lf 15101321377) (lf 15101321377)) (node (lf 1157564758855778496) (lf 8781641052375011262484) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1122313) (lf 3293533) (lf 8191345248612301635616) (lf 1122313)) (node (lf 97318121824421) (lf 7822230222052832739358) (lf 97318121824421) (lf 97318121824421)) (node (lf 4899528713) (lf 1144052852273938544) (lf 4899528713) (lf 4899528713)) (node (lf 139104127590573) (lf 90169349013516) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136316053) (lf 1008892087766876188) (lf 999895880608448560) (lf 117110136316053)) (node (lf 864788446912544936) (lf 9298059825442386935848) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976631495) (lf 1112492472388780058) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443547861) (lf 846761396367736846) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537319477269) (lf 1035953267949748324) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711688377) (lf 8265006135112823734324) (lf 16711688377) (lf 16711688377)) (node (lf 1135030266232520916) (lf 1071931485486956552) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2089087) (lf 1153043558988234766) (lf 2089087) (lf 2089087))) (node (node (lf 6510092321) (lf 7895918118056491204636) (lf 6510092321) (lf 6510092321)) (node (lf 12953575583) (lf 9298276011418640646208) (lf 12953575583) (lf 12953575583)) (node (lf 7852630117) (lf 8707754990291166740488) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 103364428267546) (lf 3293453) (lf 3293453)))) (node (node (node (lf 221195) (lf 3244397) (lf 8117414159328276348964) (lf 221195)) (node (lf 59926672416805) (lf 9298023791147809767454) (lf 59926672416805) (lf 59926672416805)) (node (lf 1794187) (lf 98415418212360) (lf 1794187) (lf 1794187)) (node (lf 1144045712696983726) (lf 140746884644876) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671546503) (lf 1134993976845107230) (lf 8707854103567829532742) (lf 10671546503)) (node (lf 33538661720085) (lf 9150611973642008690728) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882073) (lf 12013928496) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754200477940) (lf 1071944679626637326) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 121506572230805) (lf 5829873772398985314328) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026797) (lf 9372062981116543303732) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424395685918) (lf 6936669400828223897608) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023841401) (lf 7305631310497920057364) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15235063971) (lf 8264916049926136627228) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288176160) (lf 9150620998433449492552) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1108012517094375590) (lf 666609712007069708) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3195163) (lf 8117459189826991996954) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 548871) (lf 3490079) (lf 8707854079378573721626) (lf 548871)) (node (lf 55528894308389) (lf 9297942725255005323292) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 9298276015816687157320) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040457) (lf 792710503452491788) (lf 6913040457) (lf 6913040457))) (node (node (lf 81000834017453136196747268) (lf 3260783) (lf 9445732855025110859812) (lf 81000834017453136196747268)) (node (lf 59927477723173) (lf 9150539910550412492830) (lf 59927477723173) (lf 59927477723173)) (node (lf 7315496973) (lf 98415686041612) (lf 7315496973) (lf 7315496973)) (node (lf 70926084202605) (lf 8191147079233580695564) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 18143619751945) (lf 1035920282600914984) (lf 8781713137456840015942) (lf 18143619751945)) (node (lf 93091568025196665124454420) (lf 1134999473396514856) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48933972287513) (lf 15972810803) (lf 48933972287513) (lf 48933972287513)) (node (lf 2056315) (lf 891802890870751246) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638229) (lf 7084261376612771282968) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064438813) (lf 8412670162993851039802) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862871) (lf 8707556831907562078216) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023808577) (lf 8781370836397368541204) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 729663413244969092) (lf 3350935) (lf 10738139168) (lf 729663413244969092)) (node (lf 125906229502117) (lf 9371909845535072895004) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602264933327044768) (lf 9150593984532266614870) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7583899689) (lf 8191020978444014092300) (lf 7583899689) (lf 7583899689))) (node (node (lf 3288604681) (lf 3539325) (lf 13288276038) (lf 3288604681)) (node (lf 1062952877763625100) (lf 6862963506918730334248) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15034073288) (lf 1071955127001006092) (lf 15034073288) (lf 15034073288)) (node (lf 2007219) (lf 999876089399148556) (lf 2007219) (lf 2007219))) (node (node (lf 828750302635278484) (lf 1026919680415924276) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515671) (lf 9150539918246993887276) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 1112519965682810988) (lf 16846135515) (lf 16846135515)) (node (lf 70926889492573) (lf 891809487940616206) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18144022454287) (lf 8265042148516679974936) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399599773) (lf 1144016568390123578) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010313305) (lf 7305649318299359805448) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304359002337) (lf 8781442893991406600212) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1351813) (lf 3260747) (lf 8781496943784004911136) (lf 1351813)) (node (lf 15503515811) (lf 6641584558137745408030) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 9372081019704308629600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1126030764565946594) (lf 6051252709085342334988) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 83418980732527781374738436) (lf 1116976279800709144) (lf 140752387571806) (lf 83418980732527781374738436)) (node (lf 7583703087) (lf 9371783751342576058408) (lf 7583703087) (lf 7583703087)) (node (lf 14832804051) (lf 135804584968206) (lf 14832804051) (lf 14832804051)) (node (lf 8389566549) (lf 792714901499052046) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888236565) (lf 109958679560259) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543145) (lf 8412580084404233699374) (lf 4362543145) (lf 4362543145)) (node (lf 105181121531399715726917660) (lf 666607512983814152) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 141304224522429) (lf 120952453791758) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2214846489) (lf 9298167903037351002136) (lf 2214846489) (lf 2214846489)) (node (lf 9298023808193998979228) (lf 9371954901322555981888) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821409) (lf 792708307113869320) (lf 17248821409) (lf 17248821409)) (node (lf 3547567) (lf 9445804903823055896596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370119) (lf 3277151) (lf 96768029491236) (lf 110511187370119)) (node (lf 101716168319113) (lf 9150395795362336374814) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646729) (lf 1112466082901360648) (lf 1646729) (lf 1646729)) (node (lf 138554371768492) (lf 8707601870102859120652) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 7822230218758660702340) (lf 1144000076588236828) (lf 8781641067768174051376) (lf 7822230218758660702340)) (node (lf 105564995944616) (lf 9150539916047970631720) (lf 105564995944616) (lf 105564995944616)) (node (lf 1108007568553853078) (lf 1112485875721568288) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974951) (lf 1071941381091704846) (lf 974951) (lf 974951))) (node (node (lf 33537050976269) (lf 126453166243942) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 8265105214304626065460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 81372987424776) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 84672327663636) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123708011454623) (lf 9371657643955939688476) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819226783) (lf 8486466154184659615816) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 1062924286098604040) (lf 16443613413) (lf 16443613413)) (node (lf 3326223) (lf 129752707727386) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548899) (lf 3260709) (lf 8781713113267584204826) (lf 548899)) (node (lf 88255274414891845003001860) (lf 810733702350274588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557171361) (lf 8486466160781729382484) (lf 106115557171361) (lf 106115557171361)) (node (lf 7584145449) (lf 990868890009583628) (lf 7584145449) (lf 7584145449))) (node (node (lf 94568470126730) (lf 3482023) (lf 11811881008) (lf 94568470126730)) (node (lf 97318390243469) (lf 9150548917749667250206) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302181903) (lf 1112477078286237708) (lf 5302181903) (lf 5302181903)) (node (lf 70926084202545) (lf 7305757406889440149516) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 84626873552489231146975240) (lf 837764098019508268) (lf 1071977664975962200) (lf 84626873552489231146975240)) (node (lf 134702859460757) (lf 9150368781461153497132) (lf 134702859460757) (lf 134702859460757)) (node (lf 66526963769369) (lf 135802974306374) (lf 66526963769369) (lf 66526963769369)) (node (lf 8523833403) (lf 1071946878649925646) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719763613) (lf 8264852997332330070040) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311925) (lf 9150548933142830039098) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699579551) (lf 87970057289736) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889590897) (lf 96766955749396) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1409392645) (lf 3473729) (lf 130852622024736) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 8486529180390187106332) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295834757) (lf 1117010363386036310) (lf 14295834757) (lf 14295834757)) (node (lf 13282196221107966115880) (lf 5903651734897633214476) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 1812111379) (lf 3441023) (lf 130855172161606) (lf 1812111379)) (node (lf 61026049777679) (lf 9150359772062875484200) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839167571) (lf 98416625664014) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 8781641047976964751372) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 1026922978950807610) (lf 1269787) (lf 1269787)) (node (lf 1466519) (lf 9371909854331165917228) (lf 1466519) (lf 1466519)) (node (lf 14967070875) (lf 5903588682303826657288) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658419772) (lf 1062946276330831886) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614550765582) (lf 7896161310237346398232) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139101174472885) (lf 8265042170506912530496) (lf 139101174472885) (lf 139101174472885)) (node (lf 12986944728738600517664) (lf 8781388844198808289288) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 141304224751841) (lf 8707754996888236507156) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764852231) (lf 3227993) (lf 8707755003485306273824) (lf 4764852231)) (node (lf 8486285992611741450374) (lf 9150341752166807830558) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575865450695) (lf 1135032458745348196) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 110016824881924623630630956) (lf 7305631306099873546252) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 86321931657363) (lf 774704907143184412) (lf 8117414165925346115632) (lf 86321931657363)) (node (lf 4362477609) (lf 9150449844055423057960) (lf 4362477609) (lf 4362477609)) (node (lf 16443416725) (lf 140749501890574) (lf 16443416725) (lf 16443416725)) (node (lf 16980582645) (lf 999880487445102606) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944730714125) (lf 1035944471856726100) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639529) (lf 1035923579323858990) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218715) (lf 9126920200) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104127525053) (lf 140746079010830) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6509830175) (lf 1116976278525575192) (lf 6509830175) (lf 6509830175)) (node (lf 8523358271) (lf 9298185939426093072448) (lf 8523358271) (lf 8523358271)) (node (lf 15369789603) (lf 8781442887394336833544) (lf 15369789603) (lf 15369789603)) (node (lf 3260681) (lf 720660608680460314) (lf 3260681) (lf 3260681)))) (node (node (node (lf 900803497552822404) (lf 3514795) (lf 120957285662756) (lf 900803497552822404)) (node (lf 792726454291169416) (lf 8412553054010376405022) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 876611) (lf 1112477078017802248) (lf 876611) (lf 876611)) (node (lf 69826572574767) (lf 103363488743436) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5838725143) (lf 837756401438113822) (lf 8117459208518689669180) (lf 5838725143)) (node (lf 417811) (lf 8412724196293774934056) (lf 417811) (lf 417811)) (node (lf 66526426882133) (lf 135800424169504) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023655) (lf 792721498568917006) (lf 2023655) (lf 2023655))) (node (node (lf 85837127663781805736230924) (lf 138547794247792) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 855787295844221082) (lf 1008905280094470196) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701855) (lf 666607517547266056) (lf 69825498701855) (lf 69825498701855)) (node (lf 140204578824415) (lf 693635712381304852) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 123708011454617) (lf 8264898035527627112476) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221944865) (lf 8486511190180933402696) (lf 35738221944865) (lf 35738221944865)) (node (lf 1099008066820260004) (lf 8781641045777941495816) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195157) (lf 792718202718519322) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 7305649331493499338784) (lf 1204357)) (node (lf 99517413499043) (lf 8265042150715703230492) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115288670369) (lf 9150593983432754987092) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121098341) (lf 5682263784414951669772) (lf 8121098341) (lf 8121098341))) (node (node (lf 2214715405) (lf 3449251) (lf 130853695766576) (lf 2214715405)) (node (lf 130304007577741) (lf 9298167906335885885470) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695943) (lf 1112497969007476748) (lf 1695943) (lf 1695943)) (node (lf 13577380161132323242032) (lf 8781496932788888633356) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 84122774184073) (lf 1116987274916986924) (lf 8707863122861712195676) (lf 84122774184073)) (node (lf 9002857885867424759956) (lf 9297969755648862617644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297584074776) (lf 122057803939928) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980598971) (lf 13288128526) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730829) (lf 6641584554839210524696) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810909) (lf 9298167921729048674362) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918370892693662) (lf 720650713075810312) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889525313) (lf 122055723565076) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 792721501253402656) (lf 10000343173)) (node (lf 1368103) (lf 1035913683719208988) (lf 1368103) (lf 1368103)) (node (lf 14228717700) (lf 1035951067114553440) (lf 14228717700) (lf 14228717700)) (node (lf 7449976939) (lf 6936669403027247153164) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403111059) (lf 3309953) (lf 15838576728) (lf 10403111059)) (node (lf 104465417232550) (lf 8264925063722461151272) (lf 104465417232550) (lf 104465417232550)) (node (lf 14295916691) (lf 103366105989134) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 9445732841830971326476) (lf 1859763) (lf 1859763))) (node (node (lf 87421711769747) (lf 1008911878976176192) (lf 87421711769747) (lf 87421711769747)) (node (lf 1368215) (lf 1026915280557473836) (lf 1368215) (lf 1368215)) (node (lf 1810525) (lf 6936606350433440595976) (lf 1810525) (lf 1810525)) (node (lf 141304224768189) (lf 990895278289027086) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 855771900802187414) (lf 9150539907251877609496) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 103915996946589) (lf 9371846814931498893376) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345490653) (lf 108860778528776) (lf 141302345490653) (lf 141302345490653)) (node (lf 1157564759124410592) (lf 1062930883168370708) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 13355901063) (lf 3195229) (lf 1062937480238137376) (lf 13355901063)) (node (lf 2751766537) (lf 9297933719155262193694) (lf 2751766537) (lf 2751766537)) (node (lf 1646665) (lf 1144040757645934694) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623227781164) (lf 8707583855704349605900) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 99516339658901) (lf 900805696709787676) (lf 8707755012281399296048) (lf 99516339658901)) (node (lf 106114751783085) (lf 8486403086197690269736) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 1153019920830693396) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 738675003700232206) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237069837) (lf 123152819290179) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622837) (lf 837768494254080052) (lf 16711622837) (lf 16711622837)) (node (lf 123709890928797) (lf 74772696383496) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513899808129212) (lf 1153042459476590606) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362346521) (lf 6198817663272125448220) (lf 4362346521) (lf 4362346521)) (node (lf 8523341855) (lf 1116998268758130752) (lf 8523341855) (lf 8523341855)) (node (lf 1053968771944571042) (lf 891787498916200456) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3195149) (lf 6493992588950267789338) (lf 3195149) (lf 3195149)))) (node (node (node (lf 900812294652502148) (lf 3309929) (lf 792723700276658212) (lf 900812294652502148)) (node (lf 1417261) (lf 8412580075608140677150) (lf 1417261) (lf 1417261)) (node (lf 1925327) (lf 1112485874110955528) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332567638062) (lf 122055186694156) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14429659287) (lf 1035914785042776094) (lf 1062958370959065158) (lf 14429659287)) (node (lf 1466515) (lf 9298167911833444024360) (lf 1466515) (lf 1466515)) (node (lf 53332287348761) (lf 1071955128343183392) (lf 53332287348761) (lf 53332287348761)) (node (lf 8658034745) (lf 990879885126008846) (lf 8658034745) (lf 8658034745))) (node (node (lf 121506840682651) (lf 1144050654123114616) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004372998078618) (lf 1135006070466281524) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664186958) (lf 9445399573259522048008) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881518900173848766) (lf 87970862596116) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1008911880453062808) (lf 9150341751067296202780) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 96716463925156082222497824) (lf 1026930673720262728) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 131407143297191) (lf 9445732839631948070920) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375385) (lf 8781442897289941483546) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 8781388857392947822624) (lf 1335431)) (node (lf 125905692598437) (lf 8412670146501176623132) (lf 125905692598437) (lf 125905692598437)) (node (lf 7121298999747529801888) (lf 1135023662652325972) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8120999977) (lf 6493920523659648335884) (lf 8120999977) (lf 8120999977))) (node (node (lf 3288604687) (lf 3375485) (lf 120958896275516) (lf 3288604687)) (node (lf 130304812884109) (lf 1035914783230836766) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040714439) (lf 1112510063635562508) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 8707754992490189996044) (lf 2023669) (lf 2023669))) (node (node (lf 101715094446217) (lf 95666840666158) (lf 9445795936206219739228) (lf 101715094446217)) (node (lf 93696104730989123072213014) (lf 9298023798844391161900) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241869851) (lf 999920075568562268) (lf 6241869851) (lf 6241869851)) (node (lf 16846250171) (lf 15838576654) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414157133615939724) (lf 9297969744653746339864) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187757) (lf 1035930176393625658) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329693) (lf 8781370829800298774536) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926084087873) (lf 792714904183635988) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 8781442900588476366880) (lf 11074117765)) (node (lf 11745435815) (lf 1144000075715706908) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 1135030259722092640) (lf 1630279) (lf 1630279)) (node (lf 15906726115) (lf 8191048000041778364428) (lf 15906726115) (lf 15906726115))) (node (node (lf 29139004497941) (lf 1008889888743620632) (lf 129757136912476) (lf 29139004497941)) (node (lf 1450033) (lf 8486340035802906968104) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 16576610318) (lf 1744981) (lf 1744981)) (node (lf 8389599349) (lf 693635708220506126) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618172539944263818) (lf 1135012668542779456) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362543157) (lf 1116987273641852972) (lf 4362543157) (lf 4362543157)) (node (lf 68725718556701) (lf 8190984947447971807240) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 999907975236206606) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999903581552459926) (lf 9150548914451132366872) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7084401006900703232156) (lf 8412724209487914467392) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345490593) (lf 129751499767816) (lf 141302345490593) (lf 141302345490593)) (node (lf 1157563659344150720) (lf 8707863083279293595668) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 2751668233) (lf 3342685) (lf 8707854082677108604960) (lf 2751668233)) (node (lf 92919941079177) (lf 7896017198347805163550) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973286921) (lf 9372081032898448162936) (lf 5973286921) (lf 5973286921)) (node (lf 138554371817700) (lf 6493992581253686394892) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 117110136348821) (lf 1026906486276390940) (lf 1062946276331159600) (lf 117110136348821)) (node (lf 864788446912544936) (lf 9371846801737359360040) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 122609976533143) (lf 990890334647713818) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443547829) (lf 891797393312530446) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129505521685) (lf 125353654616164) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416524441) (lf 8486367063997741006900) (lf 12416524441) (lf 12416524441)) (node (lf 1008927827197329564) (lf 1152996279987585032) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70927023726687) (lf 1071986461069115406) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 87046201075363972919820312) (lf 8264852999531353325596) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 17114341567) (lf 9372062987713613070400) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 8781541966586139164680) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 108861986488346) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1155211) (lf 3260781) (lf 8117459195324550135844) (lf 1155211)) (node (lf 33538393350157) (lf 7896107270340352737310) (lf 33538393350157) (lf 33538393350157)) (node (lf 1925259) (lf 990890333439754248) (lf 1925259) (lf 1925259)) (node (lf 1076488969238724782) (lf 6936768482219049484300) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14429708439) (lf 1144001176099864606) (lf 8781641079862801956934) (lf 14429708439)) (node (lf 64324987297813) (lf 9298185926231953539112) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287332425) (lf 12617932860) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153058410315284664) (lf 1153009474127265806) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186381) (lf 6641530511643681980440) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026781) (lf 8265006138411358617658) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025195735) (lf 7305604282303086018568) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023841393) (lf 720657310145576980) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1017911383462019235) (lf 9297933718055750565916) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228421268019740704) (lf 9298194951023394340936) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1108016365720617126) (lf 693631310173945868) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244315) (lf 990876586591584282) (lf 3244315) (lf 3244315)))))))
set_option maxRecDepth 524288 in
private def p28031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24dc0f681ef03ce239446488fd010a24641cf83ab126a24a40708131017e3da2487c479095646a449a87ab010201fc0f685c303ce239447e813111ef3fac71a816d1fe123ce0488f1291a71eac2e3893691a323444698389119d23461c58399121d1eb6465809111a11eae49b87ab0f6a1eb2474c2b7049619ea3d6d20119ce3bbc0408fcb00fe392c23c80951b2216ec25481b9207611940d688f911f61894305861711d247d447b47ab926e1eb49008ce721321eac8e188f3124623f447f877d22ce23ea491d2011dde42646738091124a248c3be8705124123ce9008eef00fe23cc72547ada4023bbc03f8e4b07be1eb421388f391e6451e04a8d90926f11e425548f3802a006c1ad835900d921ee44e887a917f02048f548bda3460c0a0edc363228d074604083dd01fe06da0e5c1cb126e23cc45f41cb8396074445e41cb83b6072a901c36311dd25c63be878f12e125de4bb877f12d5470e1ed91c2a40301fc78980971cd90d9e175813106cd47c6175836691df1bac38248eb810220c61938323036d1eae04091f087f347fc3bd807f237e1eac47788f911f61c341c0834b0d7e0fe44188833114e1cbc31286170c92192c47488f511d6087c15151ff87920f3c47791bf11fd47f641486ff915622a21b0c6eb06c21bfa8fdc6d30df947e629081ad026547de41a8878a3eb090c8d288f4a3e71d3c2b051f187ba109c19381b6a3df119c25351ed896613928f5c3e7056e0cdc0db51e9906220cc453481b912e206a410c8ab104107460e888ba91e707240ed88f2a3cf08fc15b832304d947961f382b6a3c7478c46a81cd1195478e0e281d511e1478604083a52311477e36d80e8a3bb090c2fe51db87b60b6248ec66f0cda247216cc23f05b20ada8ecc6eb0dfd475e3759146a3ab08fc15e51d38d621d528e8c3e90cfd473e23e82f10db60d5418b875501ae03742af513f863e44fc40a51cd82d638f28dfc3e5237d0c0e1748302a3971bb43888770a39323543cd88e0a38b020403f91c51a7a054c69651c582d2053c6c151ab817a020403f91ab010201fc8e251c7810201fc0f683ad033147160ad814702be38f24b7c2f1075e0d4436d8316927725bc3c9878f127525be4b7879b127d470e2138325056d4706040858d037146fe04082f30e3a0dda8dec8e50f1e238248fc91f0f1e248a8ddc82d112b225c44a4931926a1e3c49851b98dae1d528dbc231054d072e0e588f086370bc418d51a981020bcc8d451b58e221d4a8d9c2f106a20c5a8d8c37f02623f328d7c9130f2224620ddc0f307ba06da0dcc1b9066606ea8d5d1ab02d246b60a98e2e8b1f0fac2c74f6b9ed6055c7d547c78f8e20c28d5c08100fe394c7c0814f1fa146a61ec836e8b1f020407f858ea34f1bac36a83570dfd46962e585fca34720ac40cc8a31031207638e87748f931f2440e831e911b223c4464f6582c63d928d0c6df0631467e37683e90eea1ddc35982b3067946763888751052a1d528cdd19b0f2e1dfc4a0519b927e1e2c4bd490d82ae05247c0458f8b1e06fa101c90d040a080c493490d922a081c486431585e20c5218cc2f10631466603f8023002a08c411783b90549419e03f9067212a0a24736519792e625dc3c0893ca32b0a2c84551938e1a0d961758364909722ac42551918e221dca8c7cd330577368c1448dbe85730ae419882baa31b0d7c07b81288fe722243f9518b8a5204f23adc2f306e21aa419e431385e20c4a3abc75b0d421d5a8c4c2f30e2e0dd28c3c6f101ee12cc27151858dd61b444db51838dae1d648c0c6af0bdd45fe179836ea2f71bac8bd49038db21d62480c90312161404480515b8dd6456a214c6ef048e174c2fd412d8d421ac42684125825a0c9c092442588520c8c212517d8e861efc2ae917b86c21b4c3815179978e31043cd8c44a2ef0d7c095833704e145d6191833104e145ce5eb8c590f02316a8b8c189099a157a8b7c18d0082022a8b6c03f22a906160c28876a2d7036443bc07f007a022a20cc35b03c604aa204c41908120cf23e1c7c310ed023603f829d007e02328b4c03d0326022a8b3c35d0e0945960208438a2c31bac8b0516380fe0104046516186c21c128aed15d06661dda439c63310f62274439515f851e02328aec6ed09c61ac43b84275848617fa137c26f064a09d24dbc3610e0526c64d889b7137e13ac4e2515b86c61c0a576cae115da2bd42758ae695c32b8457584ef15c52b8627a850115c126c64d789bb09de26c24d7c4f50a0226ba8acc24b0b9617ea8abc6d10df9455603f808ca2a71f6c8a8c88910b5453e08d80e0902321a4408514d89360af28a5c63d0cc145262978480a28f1b3c380514586be09b241ac89b1069450e00f801900e145063448650a27f22ac40e513d84ca01c289dc49b09511f8644d87e0a27317ac330513782320cf23fdc89b0ff51f8e3fe889d0fc544d644088690fb920363ec8893101921b623b84a689b721bc43644af895e136a06ac0cf01aa009a899c6ef04860cf2898c3e50e3a0dca3b2c66f0f161d92112c215044a009a897c35b03d2049a896c3cd03a20ffa895cc3718aa186c5814c378c06182458246078c06181c6014c0d848617ea4d9c5010a1e13d44d99129181930c661b8c310c1630ca61bc6170c0a30da894c0f709c530b637386e91859449e19f837b07f1) (ReplayFast.packedGroup 6 0xc7e44b831e8f8b209c3e24813904e204a401c82710051fd641387f48fcf209c3f34841913a2102008c89d0021202e44e880a8fd7223c3f5486991462282430c869116d2096434882490a32224428484f912621d2424c893109d20e644988388f83226c3e0484791362212422c89b10c11a76448869c88e7211c2394843908a11ca420c84308e5207e42484728f832104239431f903e0c7a008c7c100211f163e28010a48702040dc41db8dd6076a380c3d50e01477637791dc903b12ec40e51918dda46428d2c6ef2349462e040918aa2af1bac8ab49b78dd626da8acc6ef22b109d63778274827f020409f413b810204ea0a0c0810281050e04081428ee31bb43b8437785e60dda1bac2f306e91de637687788ee71bb43b9413d810204f2047c07f011d022603f80888dfb1bac37e47778dda1dda05dc2f701750c5e17883168bfb1bbc2fe46018dde18022fcc6ef0bf130363778c0c8bf71bbc2fd45ff8dde17fa0ffc2f503fd022e03f808aa2531bc489444e18de21382274c6f109d1138e37884e289cf1bc427351ff879a47fa616c6e31859221e44388679112219a920c0550072099491fc46300e148f637a8632a477011c26592398bda10f291bc75f18b548862939220a46b118c037523389aa11cc2228843113a20da918c4750abd222e434888a8cef1d7c33b522f882e48ae028922aa45b101c15a82e4a457014c19e493b80fe24ea914c5f30c55489e03f818d006a022a3e9c8270fa501de37a8bf280eb01d40098076a44b1b5c3a942358b8212aa116c72d0a8d006611a80190459488e25a8534a443149435d520991fe19523fec89d0ff9216e904885aa43f48747268e37029a3a4a90ed21d0292058c7fd521da086055c7e647d7913a1f5a90dc047087144c61799130a433148c2af52178e361dd290ac72d0ca5484e23384aca42322d43d1520f8dea3a9a717ce2f02c2052c0b28e3c9c5f483c0b681591c5d483e72981551fa10dce179837286e30bcc1b8520d85f2039a272c6f109c9482e25986ba90df00f40bc80b301d1201e4378806934729f40e389a2a2d301fc8b4520991121f3a903c7cd0fdf22743f75205820a07d28fac333083d10660798418a3db011421e51eb898e46f28e1c02f005634e23f8c8930fe116e629185b89013209c40451bda32e12028dac6f123d9465e32286430d7524fe291893f236a16528b7c467219d459e0c4855ea19f170c253503380fe45ba7f9c0390242099c03b4feb8d461abc3ac4f258e2e0dc273fc46700e1339e2cf8546996b171c255497b823601ba4b9c46711d925062dd84aa8fbf209c3ef4857913a215a49fc5230eda16dc2ca493d810202cc8c5493b831a022a2ccc6f10dda1662499c18f03ed200644488008e8300ec03947378e6e1d0435d492b80aa118c229491f851a0b72487c65311ff220442e441b8816106c19e48fd85ee0bd401348f9a26a194a478c25915b123b602284cd086d234e038806f06be049a455c03b087122a6243802f010e44d4328488190d222022cbc35f0255164e2cb84750b25207607d84e28f571bb41f2881c8eeb1bb43ba47058166009a380c7090dca1dfc33787608b7f0bc406b8355062d0dbe04082f306dd0fe60c7818709a10476900807f002a00840a2870511a60fe418580e1023a047c72591471ddd0fe6382837905b2480448787010ef616fc47888fd23fe0ff441488ab11521eac1fc88f911fe1b9438487610cd219bc47647ab85b2243c90087ab028a11f403f891e8b7f1c0448787ab028a0b64900847d00fe16fc48fc56103e6247a2dfd20100fe16fc777891f035a16dc81d45bf8b7e171449581571e5606b4871492b80fe381c47bc1ad1d0d1c0648787ab05b2426438088f7026224ec8df892b126a1e4c499493ba32e24ec49f877d12811c064698705028a005401086eb0e020c3c36980e892771e1c3c9897a926324ec49e89730f2e25aa490c4c90d75243e03f87ab121e42440ab8e6c8e071bac381491f9c96055c81c490f828a11f42b085b508fa05142b080810b8606e2469c7ab028a480423e807f11a6392c70f815311923a1247dc327064606fa47bc8f111fa1e4c47d48d38f560514900847d02ae053c7d088c91ef11eae0a2920108fa020403f8fcb1c6a1eac7f988d31ed205a47f885b98b721582469c14501021eac7f9807f1c6a3b6c9008fcb05b202546bd811b0b7a07da3d5c07f010238d476d92011f961c140a282d9002a006c01085670f563fc40b48f69012a35ec08d81f101c201b4185830d04da0cdc19881be8f5702049008fcb08fa2322382c145240211f404087ab1f96232438247aba40201fc3d58e4b02aa40ca3d5c47d028a01fc3d588c98b8615821b7c3e306dd1eae3d5815902ae39fa3d5ce8502aa433a382c08100fe23da16cc47905b212aa207c05f1b650b6648788c911a642643d5808103da170c16c8cb51db63cac39581571e4a46f4471840f0e090b663d588d31192243c0f681ef03ce426404080150036025449489210f1e25c48de88f9237e0f7c048893105b2247a490c081002a006c4bb88e311f646fc1ef80911266248416cc13105b201b46bd49298dd6459a492cf2b124702546e4490f80fe39b2476c2b911d9232623c88c9095601fc70380811c6a1eac2de81e71d0e06b447e48c9921e1eac04080150042)) (q (ReplayFast.packedGroup 6 0x26b64d68b19070a2c524d6c381071e2c4a32bc0dd135903c607a80f1004d193e327846d0cad4db60c484cd008a03a2938c2f105ee49c29b5c18f0e8e1592109c25505fa084a1b2c82106c92716025804f1a7126fe07d8026935b1b8418c469b8dfe1b941ea93370d361f224d3c9bf138a4dac4d384f513594dae27e84f717e527164df8be5134a143c5f549bf938a4dac4dd850b137d4dae288850d184d271627984f909f6271256ac04f091e024a310c62115a94da63098a36a6cf208444f4b038c4a183c5fe46278c1a188c3138b02a6cb1bbc376867aa6c7013c0258dc480af015c2294c1380860382605c0b101c126c623e832f0df7016c47e44f193621bec60584f709e2305a605cc130a06309a37dc5090df613f46054621a6c61884313861915f918869b18b050c4231329b1c6230c52187457d4ad595aa4d8c5fb861f18054d8e30d862517f12b5656c8adb0c2e2b529b0ce8709aa3a0a9afc49b09494d768a9854281fb03f4079806ea6b708fc8a25359806a4b9a926d24d0ca515ee3af857aa6af065c149808ea6ab005c045535388ce12a247cc48711f2021a9a8c41105c54d3e26a934d809e11129a5d22b00e1112626a8079090a49842ce851d10aa20d442287c1089219c42bb526b8a3e49aa9a4c46722754d1e2629260a68b119c0375343864a04a2185c30b01c14d063bb877106461a848ec533f849617ea99ec52f027d4cee01388fd048a0cf299cc7130e2a120299bc3d50ec14cd6009801f046510ee8c2917b08754cce3de87bb26631b3c4db532f8b8612aa996c70f23e14cae363853f0e614ca60f683ad08454c9e384876087f71e041e783faa64b140437153238db616fa990c63d0cc54c7e388877499cf1474673531d8a464c6e2508480841f10ac10753198be618b631687c310794ba69748976904f0f8c41353178eda1ef298ac47b0cc14c4e0bb85290abd4c4623d855ea61f00f40c98088a61b133c490418d831a4ac2239c4730a8345442a0530b82e206d44bb463f8cce1984389863ea6130a2485152dda4c2147496e520d898e1aea441c41d05cd204e4098882841f449c31b88428023202c008820f015b02b490652bf8bd64afa983c51f10814c162e785cb004e1154229849d10394c0e24e9186a603127422952f78a5e06f28fcc6df25ed207e8fc881ea52f4a5c2bc52ff84c608aa97ec52d0a564b7a97dc881103d4be62968480908720e442152f7844e0c5297ac17924a14bce24f91bca5e300d4977c181011516ae39385ab0a954bb64228854a5d702bc96152e987c60502973c29722a94b963428650a5c7214441d52e18a6614c496fc5e10bce1aea96ed15108e54b6e27f84eb08894b660c092508fff20e43ff48858082221296bc46311d94b5607f84e6a28318dc8a052d38dae17ba968c4910f814b3e1aa83168feb1fd442f51378b4244da966c17d01660502965c48102821c7c1b852c98a461572963c0b509ba12f2962c21b004d4b0e0d4852102654b0602385330a6248fc21e5127891a449a95fc29100311c76951848087cb0f9438e8370823f047c91552bd803e08c295cc4c525714aee05780c6a5730424063525f8c7a020492f528d8bd64a3295bc59f0a814ad601a808aa5670a7401f8088a5630a5c04752af8fe21ffa956c4d508854aae2f98be6a5530d6413652a789aa498494d8442a54b17142b04443891a17cc22152a38c8218fe31f86baa46f1bd491b52a181c2038c3708314a53f1b7c18d529d815e053c448529b9072216294cc4d508894a5e4208862a52b1bd43d05293804a08ba075c5eb24350396075801701c919662f085e7085a48842b1865909014a4629886baa51f0f844135257808a495a946c63d05221982945c33104d948d601d9234a5131cfc35d52878e86197a942c3530dc20c5a941c29722c54a0602385eb087949fe3df87bd24fb1c443bc527b8b9617ea93cc4770cc149de25984e29003200423951378a3a150a090c121226d498628e9260a4eb15e4315c8671075081631882050c5549ce36c87548f9720d43e55271807a03a2937c03f051e0222936c4b7017549ae0578153026549a607c80fd004d499e01e8088a4cb120c39386930cad498e00e806ea4c316742a1525f8942452292ec43724b71b742f752598fc6024a92bc4bf087949564248858a4a70514928c0410115493e3b1869d115d493613b9162a49711ec33d524982e225da91ac0552469491e0b4802f010d49162388546916f05c445b523f8bca17b435d522f823222a28fdc7c707f947e64458674a2bf00ec02a923ea2bb1fec28f8133001a1f02893c5f3088d3c9633a8c37911620f24d7c26505cd25de059813c92e3101c917493f808a133421e490d883a07ca45bc0b301c522a613082690679228e250893e914301e4454489d8dd647ea3b2c3cf0ec9226e24d8cb4912f12844a0489392e225da448c07d23f1223e0a7890c91131bb48ae488580fe457a37dc50f135d12be37484ae8dc71b8c37d47638dca1d8a3b3c6e50ecd1d863728760889310ac224413580fa04d2221c42b0885111e215844690eb181461b46078c0a181a099c07d02650c1e174830686030ba4180430585d20c12049c07b01251116215844490670f24893408780f2021a413c2f31e49208e4198822900b20cc40247ed90661fb234ec8970d39) (ReplayFast.packedGroup 6 0x25828c6d18d12c21b544db518d89ea14042878953129a230406e806b23194f460e090992326469c4b087930f0e1e744b1896512aa16f48e55193a786080403f8023002a249c19f919304660a941bc83f723460c029e1c07f20ce0a8c48a51938d7a1b0c1b089609d2b0afc16282b912350e5e1cb869992be100616382d305a24f0a1cbce95113619a40e0847909564cbc4af93cf0d32258c1cb88df279207b40f088c1127247fc1a4879707fe20a441086ff264e25948df892f0702464a1cbc1c10cd2257c34c896301020e5c8d38961080224e40f382d70756252c47a891b125e0244098838b1db9100635f878f07260d2c2008829105e20ac41087eb10d21894305890512ba0b5410e835312a2090c48d83a104e20f2c497805d0e1a02ac8f881570e610e5e4b1895f0382249c1cb91b712720cfc9e991a327a146de03f8023002a0b6c20891b6a7a71e5c20053d192c6249c1cb86c9028a11fc040807f08f20c041818201017a030c153894d082204b41e191bf06ee46761f086808d3320349c88757125e24e41bc83b9077a0f2449388df067e0fdc416882910361bfc9e883030d321af48ce89650f161d829e8c0bd018625340969094a79f42648cc916112c21e6c3c789392722258a8ccc07f05460a940118015046246641db811d11bd4f2e0118015234e458411853c785820b2c16493c3923624e48ed89049d2b245444d8479095612a4997895f0b7a0b341cc937b213242ec173916112c223dc04288df03d6230428484fd129a254c25984e10896182c4ae48f780fe39f21ccc2cd00fe07b40f388df11ea021447b84110eae258c32583991d2923de040807f1c0e23dc71a537b922a257c1668023002a24e49bd879b20ce25848d38232a6f7257c49c82e70f3645844b051bb8232249c19f82bf22c20b544b0891b0d861e6c1e583ff23764dea406c081075246223e3c8b30f8e0ffa08cc07f023239ca108c80d042136061d583af1b014efe04081b908fa11e40e887b30f5216429a2c7470ac1475e19b82bca3931c3c3b151af835640028cfc559033d0c661a986df04460c62889c6d506ad400e1ee84228397070492181ca86af0d5c3814f6f833614dc3984e3b86ae1b5418a4d81a35e245a6b7d1c911c5046678c80950232005400d93451b71254623f807f06a6087415383150dbe1b6c32f494b873a46a2473c95112b614fc4a548d58e8a198a08cc8d50232409c0f2893691ab4f3c9e348cb8b6a157a08cc07f1ce6232c46a811901ae4f4a46ac0811dc201fc71d93d111970464040807f0236232c7708e3b012a3602465c07f1ce6046406e80d711aa046c9df8157126e232c2de91131e31235623e85c30abd1eb61f0917e82334f540408d6f1ede3b849e593c3278e0d549eb8fff02d224dc2e385bd03de1eb404c8095200623547f78d810232467c47387870f02238c8eb88e4a7ab4f2c1aa847901e607948f781289adf35bc78c5113835a42d26b7d3cb06aa11e46b78129222607948f75113a7960d546b793c3278e4f5c9ec88cb126e4f540d687ad0b8e16f40f7919f22262354473878b11c14f660a781571f694f5e23e85c30ac225bc0f953d5a7964f0c9e388cb126e06b404c85bd21b935be9e58119278e4f540a780951add4f5607993cb02324f0c9e388cb126e06b404a85bd1bc94f2e9e193c706aa049c07993cb27a7409c78c8149034e232a9e5c08127a23b829e1d3cb27854f4604b8fcea787020403f93c2a79f025c78c53cb875a0eec040807f27924f2c0cd53cda79a3bd40d48f48a79b06b40d39054a79711e411a91a7126242ea9e4c47903d612aa9e3c07f1ce54f0e0cc81eb278606829e2c74f0cc547ce0c791f2a787035c23e8355031e0c5c99186e10ab94f06216807092a34f0429d853d12a14f0646c853911c94efe03f8de31d4a02547a353bd8f4a475a9ddc6d322b5221e33c88870aed4ee6901916100e91f8e0d688910fc62b529dbc03527314ebe0cb93ae83030604044474d8e9a1aea9d9c52309324eca9dad15b03ed4ece2da8594a75f00fc9d753b1807e0a648aa53af853202229d6c5bd094d0c4e1aa8312a75711c433953a9809e449a9d3c4c50a294e961428086803f007c2148452a70712349c14f25891a3c949c1492b892e24aa9d1c5cb0bf14e863af86f51811481e031920701891f2e3e58062a73f00d48aa4933882224ca9cec1b303e106c605b81b102794e6e1a98312a733062c0445397861a08aa2f1c5e90bc61aea9cac34d00be096a9c9c35501ba04a29c8c3b30ead4e3e31e931d242e12029c6c29f011d4e2e22d804d09aa49d422253898a3e0534099538782ca168428e848304594e162308434a707013422353818b6a129a9bfc461086d234e232806f08a203dc469537d817212f29aec5bb094912be9ae8086863b1b642684113881a098c17340ef81de12ba088c113063a04429bdc3450dc513a624b849909d14de6020843ca6ef0f7c9b95375820e25fe17e897ea6e70d6c211537186660c8c095536f804a08c295ed2bd00d94d8601d843ca69b123c9a653018a121b0437150958aaa1b643a84b1f8b1a0fac3bb4b1d89ca4c042714b19a47e2c4e023843c96070a2c5894ad796062b6c3058ad6962f322465081ad190d09fe13f919521292c569b08e8096270a1483949ad935a2c7c58b837b1639))) (q (q (ReplayFast.packedGroup 6 0x74e05f81e503b6074c78f80972059074e0f280bf040208e40e88939002a074a0edc2010472074449c80150512074e6af81d7118201ac21c41d1818601fc011801503a2074c48a8233278e419c209895f03b624a44b082bb05121a4473e42bba1961bd485b423984720ba415d80a120590ba611c807f1abe350404d8e12847301fc1448d5f1c0a080e04d8d3283b701fc2818e670d2239aa0e9c0c303a20de48ed891b124e01fc16d83b3073e0ec41518963125e080438683d103a60d9440b41d392c61b2446f847d06020c1c1a291ab12c245ec2b141d180fe46a449781d105b60a920e8c92700fe008c00a891504660e0c087d069261239ba061c353018624e48ed894b123624bc0e88951021e245447a83dd08464efc4af89630c960e2485141d180fe0eac1d783ad122a258c46f80851cf2192c4af40c386a6046403f80c306f207440e988df03b6245410e83b907420a8c4b1892f057e0b541e4870d1236257c3cb83fd105220ac41086ff10d247c4380932b026225944a688f50b1e195c8e08953118213dc4aa41db83a6237c1a981d1010a357a0e9c35303a2030c1bc8119076e0e8c1dd8915125e258c9e381d3061e035c06f88c1129a14241ab896083a71c341e481d311820d2447b41d380fe02040cd835302320494093806b01ee250c4a984f309da25542ab894c83a307340eb81d511ea230446f80f3038b035c09340c3810201fc4a889150186408c0eb81d51182237c0ddc0d70331030e1c8837d12c6478449740bf83ca020403f8905037602fc49c82cf068e074c47a91ff039a030c0e2896303b6074405e819911be0e4c726814f1f99076e1bc83a1076e0fdc49788df10521c34098882123e107460dd80bf127207144b188b303a224bc34d82e483a3073404081d107023f347bd813101ae237a0e2c1cd010220341dc892f03a24c8c8d888de818707940dd80bf1272074c47a81cd23fe24141a382cf00fe008c00a892704620714153837907ee20b4414882b1036208443482030472259406183030d861b244b0896306c64ef2061c92712720734174877b0186258c3c9920312c1030e3bd83bd03b6237c4b080c323561e744a6855512a90ba605e892f01020ba41de88df026246ac3a38fd285d324bc1bc8927010201fc4b183c30d921c347b74239840624bc1bc808100fe1c3c996813111be0ef44b186c90f020c0c39880bd0a6e066a101c379237e0ea41d3896512c6237c36487090f020c0c39885372355074e0f2808103a624bc1f181b701e607120e9c07f03ca06ec0118015017e24e40e98231054e0de449392430ace23ac4828347059e02041e481c501e606dc09383eb017a259410188330ef61e1c3c0896103b6258a101c82d1052206c37f830323921b0c3bd88ef12c107160dd8015120a02fc0e2893883a7490c2b38905068e0b3c040811903a60de41dc83a1076e258c49788df079207541fb88290dfe0e5c4b291c10b1e0fac4aa8953036e13dc07988c083a723ac921847d010201fc1b7892f03a203cc09380d701ba237c0ea837f1c9a232c90e41d1920a00540e2c01b118201b40eb805f1b1d02fe482808100fe008c00a80bf040208c41d5894b054a24bc15f82d705d6246c11c83d1021e23d40e883dd036e254c07680f30dd223041a6913f2729043e0488eed038e073c0e28e95118102fe040807f05460a9c16b83ab073e100c1d8891b124e24bc46f823907a202fc47a8091038a04c476a40bf86820ba404081d1036e254c07680f30dd21f2446087f700be074c05f810e837724140408023002a08bc1bb895d040606ec47a4203810201fc10185031c8e380c0d38e30840724541018b031abe073c0e28e9592aa237c06b91c696070214581828911be0eb48514d5f80fe39224aec915278e0054011822f05ce419a281d013012e3c0227fc4ff128601ac460850f0a06257227fc50b09fe25764b0917b1299247636786fc9167241416791988f5b0de449c91bf07521eb48cd91fb116523de1fb83651051224e337878b0e1e4cda3d6d1bf0752259438089628d3702043d6439987d21dda1cbc78104771c243b141e583ca24e449b85bd0b86171c11d89150732257a11dc1e5127224dc0f388f503de23042e385c30b7a0e5c00a801b2722258c4af8401279e0b5c16d8407236e246c482806d0eee469c048805f1126357a0f2c47909560e5c0f282b907da005400d85bd0b8e08ec460869b05aa2414036895f00be18944b0934112ca1e2c6e1469b91820ddc11f82bd22c24dec19989612176142427e894d24ee254a1bbc915118201fc011801500362414117806d00be463a11dc5c7072e079415c83ed03d6237c11d8915010a4dec47b423b87da020403f8023002a0b54482895f0c4a25848d381db06c608c48ec82a70d420f0c1f0837683cb0e5c74a83ed0382020423c891b079646349e884ab09524cbc4af82e30b7a171c8b091bb12c20d2c3cd83ff105a20a441788950fd608ec46093c903ca237c47a809101523ba40ab8f568477246c98084fd129a254c25984e11112138c225896501da24744ae823b0d354f4648d918d07da0b928c6c3cb072e3a540118015211e4f0c8c69199045d46361cb8e95278608040e0807f0046005423c93d10ef6171c4aa84a7231a249c119833f054a0ffc1bc882d10360c0435e86c3136e) (ReplayFast.packedGroup 6 0x4636208918ca357112c27846eb8dd61bb43de519f83ee03cc0f9519b8e4a1efa48ac28d1229466608d8074a32b135434b519391ce050a8c7c5c70959463614682e6a2ef05140f946e78b824d7a372c6e50dce19ca4a5c17d129545762da92c8a27f16944af43a98b420ea289ec2f101cd425e30f8a30a0db092c2ff50678a52050a223c005088d41163358576a087063c2b2435186a20cf27e5c03f1f953f4e0858153018d207e31b881e9fa323fc3274fcda1a617cc8734fcb85324e627c0c6f10dda164a7bdc72d02b2151a7b7c7a923213d960f283170db6159276ac04d06013a5631b834a9ccf1ff49614e2f8c6e12343e04d618c6e1234420471f87be1dda1bac71f06e9357e0c9855e960707f42eb4ad78c6e194a4d8c76f0e4525ee3ac87b88b6f1db42db87bc816f02dc01349658c6e425a4b1c1910111099e133825f067925860bd814092bf13542bc411781e60cf2058c1170162040a4aec2812429254e28f895287830c341e049558016032a4a9c14d0a8525461cb8855270d0be617c80cc929b1d742ca494b8a52158a2bcc1a90a4215e2487d3870e5a243a4a1c51d0b424a5a49ec3dd083d24e60bc8302926f14a4966488f911e24dc0ad81691fa124de4478f651ee124be11492c49253005c9494927810638bc90e491ba2a6021a48ac30d030e0f1e20883c6920b24140b681691ef5241682181671f0123de0aa81671ac123d628f851d1b0923be14a93c48613098c18441358a4206a409a48eb85ee0bcc0a048e78a664a4246fc6f50a310c26184801891a71b7c18a48cb8e8a4c7a33bc4910ced23062f9868b0ebe315a459c0f3024d0d8e2468362817f1e0405f42138066084a449c6ab2609223603e915c85d3472c17446c589164e2a0edc6c503b521a60a288e69057455c9e5481d891e4d3a13fc37904fd205e14191948c4f189c56b480d865a26c23fbc35126511b06360932481df13ac07747c989324d723e3c5c526d51eb624292468ecb010421b465786aa195a398c0f723691cbe378881c8e1f11dc331470188220b9a364c4990b7a12aa361c52902ee158234dc6890ce91a662e184ac8d2f14742bc4683892e1194254457b8b3e15ea33ec03707a2046c0b8840112e24e722cbd1d10cf5163e26a858988b21bd45f5454f8366101c0f9452f8b963032281c043272d13fe0be893c89ef118c45544ed88ce22aa207c5290306158a201c17506d206cc09d4401880201bc91780708803014c0288121115201d21fec29f22a90fee2d284d5091615e21fbc5b509550f4601b897a879700e489e43c9892e11421e2c03500aa125c46943c382e649421ddc0d1004d0ede2a78480875314742a343a7828e4baa1d1c14725750e8624b846109510e7e263854d23790e5e215851d09161f021c9c45d041d0dfe2ec843486ef14bc985436f8076118c21b4365893212aa1b1c07b009e1164107435789aa11645f3834d896613821a5c51d25a10d2622e9126868f18dc972434589324eb21a0c0af0fc50c3e1d4928e860f1a0c23b867c860702cc09d430189164a62175c0f7024d0ba63bb87ab07be0f1205fc709017e0fea167cfcd035a411215dc70d0e610a8e36583028473020403f82099c5e487a077c56d01dd079637080dd259d076e1ca8209060107561ff81d1a3fa1d8a05fd1e90e5d01ae03580bf12c2074423f865f0f5e24da0e8c0bf03aa258205fc06b08fe197c05f81d101024624497895f080248040ed9099126e1ecc3d3893912ca0d2c1e4870f07fe20a437f88930ec2246c33482b883b71dec3cd87990f0624e44aa8965084a0f7c2de931e817f0744035847f017e07944b081db12be197c20083b321321e6c49c41db88fe076a0f2c06b08fe07540edc7450cbd07568b08015003624140ea920300d907560e88929240624e446082cf081d0746035847f03a2197a0e9c6db062907464af81d1120a074c312896083a71b3c23c84ab0f5e1bf20e8c2bf00d611fc04081d103a602fc16d82d5052a24e448d895f0cbe25448c483cb124e24bc19f837b07ee20a441786ff111a224c4b2847f00d6197c4af864908f212ac2de85c722c2472c4b086690f361a5a0e9c06b08fe19840e8806b08fe020416d82951272197c4a89189124e24bc1bd902283a301ac23f808100fe070405f82db052a24e432f81dd03aa25548cf88de818723ac0ed40bf80d611fc330406b83ca02fc0e8893903a60a8c06181cd03ae07740ea88f51182255446f924311d603cc09385890b2e03644a9826500d625344a184ed20d9030e15182bf03a6079405f80c3124e074449c833f05d20b5415d891b12be23d41e592430472159c4b286e50f161f1c3b242bb85aa0aec48d42e98046005411990128597026477642a383ca02fc34c807f0186074449c8081240240dc7258fcb1dde02546c884ff12aa0a8c47a91ff035a464c2dd903a8547480492188bf0b76246c1e5919283a7079405f81d1127201fc10081d305464f0c165891483b703cc09541d3857e08040f280bf0186249c0e88939067e01fc0e98915054e0b541bc891b12be0f2c0ed87ad07ee24bc41486ff1126259411c88f505770244776423988f2470425541db92be246c23f8479039a075c0ee81d511ea23044aa88df248623ac079917723821624093806b12ca1a044a980d9128619bc85c84ed1299)) (q (ReplayFast.packedGroup 6 0xec3154813902620f2a0ac03b08c60154039481782c6056c7d5427f84fe205a3bfc75d0efd224e3c38892a393120c8e447ad890a1eb2089c28d02254ba605992e8a787056c9e152c78a564b1a058c051016111262488448a5970204965517d8dd645f2443c491110d481e0159206841f123410754138e321202a08c17301151f463e187d09dab116c76a538b805a4e2aa07c4d52557116495553a78b3a4e9aa06c5bb21414e0e22d93829c5f10ac7174817902e428a97dc63725f64502a05c6b50bdd198614e8660a81319ec2cb9216a80f171c9af540587ea4292a01c4770cbd1026172805300a21022a00c49b09554ffe35a86a309a14ff68ab889d23d94fee37a85f308b22ff29fcc49708c2433a9fbc4cd27eb01149bf53f38aae1d929f8c5c1095949de07f814297c7113c02b9276936b2f8c4da851118394fbe19182b6a4c7005c9314bbda7de1dfc9ec8bdf09f22ef29f7c77f27b22eda9f6c11b030e07c29f5c4fd13554fa60b69328a7cf4ea461bcc370ceb1a142f98637091a19d29f2c51f0b3a4f8e0d68b0ca54f116495353e189ea2fba9efc017003a01c29eecf5121c6026475553db87b60f9c0fa53d998ba45cc62fcc5d18bd1dfe3bf917318ba4f623bfc7830f161dfc5ee4c5f8f2e317a62ec79b0f0e31729ecc7830efa2f6262ec79318b9224e3be8785178905f6294817d0abd0dae299836a90df1a9435086df10de14d2315c4f708c601544498cdc87f70c0431583fa874b0e9420752a58e864a929ebd379011e19742b148a18516059c45053d5807622ac21b86dd0b9a17ba24ec49d27a70154229852f00e112f635d84c909794f462338344a79f004c02c927b08714f2e2339274a703064443b53438c6e120c344895ca4eb12649c0526da306240c21e4745853e1d149905245806a0ff271bc5bb26bd337627b925b06dd174e12385d30bf924de9228654874b065405983a5126d2c3624984d524ea4d323dac6d309661342368c35d0da21ed48ec4ab982ae337255ac5eb09d91e7e55a879f17861e2c622479f8f121e7c5ef4ab58f361e643c18bc69553010c18682328b1702640518d4889773a4c71081531c6d0b0625d8aa905822ada25dc2c305922c3209bc337268503e607c813701a649b2169c58b0b02120207dc4bb01f602ea162c2c505a60b1c55a42c595720b14566532d84e24cb419e5291806e0bc417b811b2521453e01b914ea0871d3c821538d83164e329d6c17727594f260b992b485bb0af416e40698ef21eda032c06900ca009a9e2c04705364f125abc38f07022d5a938c4cd24e111c62388548a78f01fc02088fca0cf0bcc17b9066a5ef0a4c0ce48eb86560cbc17982f702764bdc47553c585ea0bc42f5823299b306b466c53c3828a05a40a78cf1275a336267fccfb050a33fa938c19324e11b36366833f06f622f645e8832a77f060c9d653bd86420cbc09553ad8a5223aa9d2c0e306aa03a24b0c6f50f450dae059836b12c14dae0b2936a87830a341e04ad7890e0a2c56b532b84ea4e8c214822ea57f4cac41e4839807a20e217cd28105f24afa7b2c3551ec90be625f82f8a73b1d0c3334349809a0d229ccc48d09aa3b543af93979076219c2bb4393809a12341c95383885614744218ed4a3d3120c8f451c98e4e4722316c5f30d0a117412b85df0c5a4e0a9cac293272305fc047538b88ba013412b87cb224d47de89391f70ca14dee0b5936b8e5a152a9aec6db0635204e3e186308af3204c32843a78af20e9a3d6c1690f5a454c9a3457d891a1d7c2d184d50af94d3e928803700de03643b2532980624e92980c5cd0c8e1a842f752ad8dea2ff22bcc5791007200c435488d911a2152645c4592559322626a83fb0c56110a4b1c5df26510316019815d05fa0312432c0f709cd08460b382fd0422021a41cc29312c504ce26a81a90af214840a5886310ca1ff441c93010265250e6458c890679203e26a89428fe71fcc4075337862601d2996c3dd05c94a860a78ffa81e703cc95051d3820a14527b8c6a523a53dae7b5815502da3dc2995c88b0ce54ca614486370d0a22823a6c73d0e994c96856828920d54c8e2dd8364a593061c18683be9e6f4b2477b81611e6d35ae3138c0317f6184c56c48f791ee35f40a78d6a82834bdc0a0530b8b4e237a984d19f02514c16131825d06790f2602a846507914c060028300a5d74cec124833ca5cb3c541428f0085bf0b7c967c325259d4b4602a846507a14b3e19182bca59b0a54333874b0c7d4b260b1816d1de1246e0b6891b258b1cac67352bb8b6a0d9294cccb919761aea94bc3d905c948662da9218a52702cc948c17101c14a3e04a8d8ea4ff02546c643a5874a03a208fc03700e2047c03a524787be1a02917c141027a0f8c0de521d8566487289ec2f72279487e19d8329024d487615a833c9297126c340482789fe24dc413894a86a30bc41a8497b8d3e1aa4376897aa42b05d40f851ffa4fe4ccc4db86a10ef147f629a8480a3f710741715177a2ee021a56bc72915ad0c261468308923f104448f51e98e4e2b5a8f0c6df259d476e8a88548900301e429088012539115602a8454a3a302546d151c98c6e1a1c32651c78c6e1a1432651c189364cba8dfc475095146f634386370e52059c47c4ad78d0e2b5a8ddc5c3265e062491851b782ce021a8d8c4bf116d) (ReplayFast.packedGroup 6 0x1ad435785348d971754030803d22aa4bd49738885030a1b2a337c64f0baa018401e915525ea4b9c44281850cde1b2e8b580a9899e1b2c21685ef0b9612a42568499037202a415982db0da2189a365c9cb03ae2f3c16d8c4f15fe1894629835d0e0519be045814522aa09dc973888526fe10dc22b84671fc235e47ea8fe71fbe16a412b802d021a120c02680630f9a215c43d89368c9f4bd48b48fe30baa45a432790b3074242f485485a509161164099464fa2d212642548467079d17568b481852052061401e92e725ea40b4030915504ee193c337851d0a3e3f3c2ea877b0dea1a449fe8c588c9f120c42e8855110220d432786550c6e0e848179027204a1a449a48d8f1daa1752337d2e7205a120c04581450a8e409c2d3859d0bab40c4991902a8ba3476c43f44eb86ca06e21ffc7f701cd0f3e78d83cd813636ea19fc1ad1f910c1e245938285ab2a940e389d485672a8c0e389d0815302a44d142a383fe1ad435785d523f9081e4ea89b909de2702054c1cd03ae2652030c03d25ea45548b4883925ce22140c287572646018405482a303723fac3ab91830566081c16a84ab0936125c2fc830705b61ec48958c4a860f29e40488b4885ab1ecc3d782d4840f17c43ab8feb23060acc18382db0f6221d4103430783720b9499882d59696024453d42b385ae0b5418382b3067e2f2c3048acc860f126c25587af17ae2b3c30d8bcc85674cfc1e78bd2854700f4973883922d23fac05480610eae455444282a305ae0b548c18307079a0acc99f83cf9596186c5e442b389360acc25583a10bfa1ebc5ea43cda3060c1c19fc60f0c062b22183cfeb0eae2f5c5e58acd0f5e12ac24d933f0c122f4a151c0a900c200f4973883922d23fac3ab82a307420c1ca0085f8860f1ecc3d382e523ba09d42e8894a854700f4973916910721d5c151849b060e1e9c25542a3910a45a401e92e71072460c3ab932322aa4bd40c2807f03720a8c936916526721c44251830505b61ec48954305a6660b92151c2070f4a1ec43d78bd1168e29dc5e58bbf0cde073c77e4207989a2f3462582db03a3183c57e40a9a2d220e401e92e7110a49b4054888522d200f4973883923061d5c8aa86af03a21ecc16d84ab092e17e40eac1d5040e2bec3028b00840f187c3098c4883a31c444429169007a4b9c41c91830de607443ab40a98de645a441c803d25ce1d5c442807f093612ac3d987a712f602a43ac86b10d661abc38a871325e62d6a0eac6250c16185c57c4111a2d61d92030c0610de60fb48b48839007a4b9c3ab8885230604443ac871103a31ef403f916509464ce2088c03d110a20e4973916901531a849364061a2d220e401e92e70eae1dec97a918922aa22140c280bd0106074441987590d621abc383871100c21ebc71d83650956126c24b9183015204440e6902b03aa2dcc2ba84e116cd07562b7856d09c22db2088c083017a061441c803d22aa4bd48c4916925ce1d5c3bd87590d621abc38387110f5e0d94255849b092e22148c180a9037238ec5308a6b14c607740888a5d09c2297c275856b20a904468bd861b148d02a60dc82bf015204441bd82a321421b2c5498a9d0ad613845444111867e0afc5378a6d14ea1b2c0ee83cf07fe20b4414881b0dfe0c143b082070cde292416a8a5a81530cfc15f83cd039a0b3c1ff837b105a20a4417881b0dfe1fac054809102222e745a286cb05aa0c141038ac682231d843b1866d0ade2d0c99f8b9280c31c4438386b107da45a441c803d25ce1d5c3bd92f52312221415f818500fe1ef42dd8a6500c20f3499c849709c2044416786cd16b22eac5c7833f0aea0752366c37b20562df42ba8b68859f0b3c778411183a629541928323229a0b92030d169107200f4973875707da1c443de85bb25ea06140dc807f030a4bd441c803d231245a4973875707da1c443de85bb117a2994358877b057e02f40419339092e128c2708a83151e1b344c9806109f6044405587eb0ff11b3601e808b017a1b32532d169107200f4973875707da1c443de85bb0ef64bd48c4808b057e061405e81cd03ae22f40dc89930d9b45ac06b8a870d9a299a45ec1b914e520ce36b86d926f10a8e19f88bc83a31d5c3bd9189057e074436b86cf0db631345d18b2f16e907463ab807f0eb21ac438881d10b761ebc62d9339092e06e42708aa1185e07342ba902a83a31d64388870707da1d5c8c4888506ca1ef48c18e3b037207445bc8b6f14ca07742b7902a83a31dec15f833f054629c45d38b95079a44b42b781d085470cfc3bd82bf10660dec41690a110360a8c6198c510ade2a62597c33f10660dec8d182a287c345fc1f0929683230644597541ba2fe0dc40598533259529a61bd8a68a6cf4e04150471da5fa1c7298dc4c9099e18fa93ed2fd0cb61202933c63d263545ce022849908ce13b421b86dd25fa132438e4b5b8d0219ec12585fc96a7011496f8438966711d432c469789aa1a5a401d29b268d1a5e93588030d2d2cbe14f9266965749448b1818b054129669b391f094ab0d4c0e94a5385e20d4c19e439587d249f21c4c39507122d4a391c47508ee1c8a1c6c38d165629542ba8b32871b0e34529856b14b10e362b6856f165d0df61be8391071a2d6a62ec77f22e631745ed5419864a0cdc095541780aa118c01d923500e2461c29784548c57)))) (q (q (q (ReplayFast.packedGroup 6 0x34440588091036092403383510fee209459e8aaf0c1e2cfa412c6f1104a20a43078a390c322e82414ca3b0c322e8a412c9f715862bb41c380851d21206e40d88250c1e242c497482592d624ba40dc969125d202e377921d22b120266b5862718aa185458247e582461ebc3f282e08ffb172c1ec844d0bf91fe650d89f70c2a28e23fbc1ef02551f96091875b0da2085c113829100d628cc31081d1189a1f941ec83bb0fd7019c226805a8fcb1d6c18a8b9b06aa25bc629838b21461a44852841d024d07160f481c482471d6c368831506aa0b6c13282230fca2e6c59c87eb03d2035c09147eba4de28cc1c380851cdd1f96368826506aa04ac368825d04460b6c3ad831506aa0bc40f7840703d210748998a5324de30c43f2860b0f322cd4517808519551f9659b8b991462186604283871925181e303861917fa185c5fd47c586aa049a3d7c0d7225d1d8e3b187af1c2e056471247af82a247323b1c1671ed51d8618b86a501751d6e2ec86ff8da2079458946d183ca0c4c1aa88d323d919be471861f11991836337860d1892188c625460d8c221834626466f97f22fd43058bf68c33186430e8c54883328e430489f68283050409d43d9848e19ba18ac35507b21064368831483a307548958c4d03a2312a337c24d077510661ec835505e21d6c37f83710d5210648d4835507b20dc435083170cde0eea325c64b2145106691584188eb71b442df47198e32323c64f816519251c6638c8d0d02c233ca38cc16302da33a2389c75f188d1bfe37f83d90e2625dc8bf4715812a372a389c47528351c1e042838c8aeb0254771456f87b20dc22b5c56b0ade288c2ba8a2c8adf15bc2b68a268ad7277c4ee856b13cd1bfe1aa83d9062e1b4635083708897112c27246cf8146374a365c09d1a811a5e4fe89ff0a7227ea337c1fb0eb5193e49788d28777036c1dd41df8482077a2eac02b098a3f4a2d5c03f011513ae22c86f5180d128e21f85f309aa11642ff886517cd127622c8b20881313dc03884b308a2115424f852e87c3123c0d6859d0d2d0f3e24e9416875311849bf8557094d0e6e24185aa85df06ac2d0851d05db116458642d58c8a1202159c72719cd0a8e2668d5e838f16940e3421d8dfa455c367865e840f087452a41df847a009a0ecc5cf004d073e38c8770826b13542d1851281bf11846eb40a985da0bbc3e2406da79a3f3c8d78ee080c3061401e92e722d2018406f81cf00da1cb405490a9092e12a423283ce815300f406f806100da1cb48b48f1b009e04d40c292e7011605140e7872921824c8c85e852103520764256859b015242ca0ecc45707f642ca09ac0df00c201b4396916925ea3f8a036c03d25ce45a497a808b028a018406f818522aa073c442806d1fce42fc39590cb264612a425590c308ae166c85b83a1215a04ce245813280db09dc2448499092e3f9c85690bf20e6430c78f872b0b4206a4865806d15aa1f9443381d880db081c000800b0352341468182ab03b2218c43587fd1016202409a809b07020e146df81df04160414128840900d9081e96187fd10c607664af90b6839f40b4396902881bf20e40c2902310724bd406f8fdc839b026c6e940df807a20e403091690742427406f909e838f148405440dfa5ce428c04581450a3e1c9c2d490a52646428484d80a983521164245895f07f6218c0028e6680c3061444288390152018401e92e72146037c2ec85df09da369404d8f0481bf177c80a4061815200f49738885030a018481685df2025018606f80a90bb24bd441c8885030a01fc8b284ed26f2033c25184c900c206e42dd8583090220c40e38333066a0cac19883e72659071e41881b7065e0cdc19d9197057a071a030c0a90bb24594230807f007a022c9bc80d322d24bd4030888509da033c8b581d9004e0acc25181cf054616ec9fe81cc839f073c15941d98566076402d81cf864a073a0ecc2b3064e073e38181cd8c2e0b520e3d00304e20b9206fc18525ea13ac05485d900c2037c0e3916b26f1071e0e681cf038e271a0e6ca9703b2265206fc03d22aa037c16d818525ea13ac1b280a90bb20184776902b09da4de419f8d8f22d6265402f8a5081bf061497a84eb06ca0e6c10380a90bb2018401e808b039a3bb48159379067e037c5348a7c839b0ea45e281cd152d0ea60ee81cf14f90e6e05485d925ea20e48bf888509da45d41f042078152176403080cf174a185c30d8ba9136e2b12067c4cf26f102b63509180815345a441c80ad213e033c01e92e70baa01848aa92f5110a06140548839007a4bd404581450baa4b9c85184831fba147c1cd885d1102081c2d4909c8737120c1d485472142166c1b24207807a10dc23380cf25ce20e485185d522aa09dc32a86351b6a42740868206819f00f40458885030a01fc8b580cf26f24dfc21b8467073502b601e808b110a061403f864f0cde1b2c9bc937f086e119c05680cf073750640ff802701eb03d402d41ff8b9e07fa0ebcb7106f62f12056c03d0d9610dc23385d5015a36e404d8f18815b00f497385d50d9610dc23380ad1b7e026c78f40ad8baa16a428f803d011605148aa82770906151c42e8855110220943fd86550c6a081c0eb81c7073602b49c44207807a10dc9bc806125ea45a4973888500fe271c25184810da24c8c2bf93fd040d1b4643785ef0d9b) (ReplayFast.packedGroup 6 0xc5c0fd86df045e202c01f8814826314ec1818ffb21e604c42808aa4842f0d54077808f0662107c0f1821714ae2a9452891f90c3e2a6a10bc06b029614ec1aa80ef011e0cc420f81e903de07942b281e3062a04c412d8b0b0a02085c1818ffe84b70c540778355011e0cc420f81e303d207bc0f285650a76071412d8303023609646c1425b862a03bc1aa808f0662107c0f181e903de085e10b92511029085e09f8475095507167f8830302764d54205414b80d60d54077831503ca052c6108b8d15d207141c38b2923f2187c60d41c5a1160b4460f414b86aa03bc0478331083e07a40f781e50aca01ac210877b03c60c540a58ae3182e2a145c286bf07a604c41c5870d23e2422c41182c9114e2c9430f81bb23f21f120a5c06b06aa03bc047833108421dec20f81e903c60c540f2853d02962a1c5c583d302620e2c38691f11ff6208c18188a7062e1af40dd414b80d614f41aa80ef011e0cc4210877b083e078c0f78339062a079417886bf02960d3c30f8613038a0e2c0dd908b114a095412c889520fa374c371922b0072046c18b864b0d4a1b7c10b89b2838b07941aa892d170e2e2436f83d9062d06ee1c582ba8297292c55e83d302620e2c3868a59057501ae88983bb06aa03bc0478331083e07a40f181ef03ca01ac0a5881b0376096c4b741bb854a15940e281bb13d227e44eb89ed0a7214040488f4687770d54077808f0662107c0f481ef03ca1b7c18b91131052096e88983d90c9d023e889808e8377187c51a8a0313c2287c29c8091037507165108a41140a18344fb853903770b0c795414b82961064519414b829627c430289f28297184c30f8a2e811f0f740e2808f0376052c18a81e506aa1bfc36f88d3043647e411483170b7e106c12d83ba80d719bc03543dd83ca052c0e2808f03760d540e9896f01de0f748f6841b81b6086c111864f10520eec3fe843687bb07bc3d984248623140487941bb83d206ea047c7af011e45a41ee4123869e1b02047c0ef011e10940f4925081af0c443fc408f86aa07940e282f102460cd420d80d7011d18364f1809114090f762d5831281af035c0ce41c586aa071409183dd066a0c540f282f1060604ec09f8313017214cc58c42a5945628a430f89ee8297048c1ee831506aa051415281ef02960c0c09346078c0e18320a5c2a503de052c0a28123256a4dc2152c14502460f7418a82a50ea60c0c3b0814b9072212c0a581551c91212e71981611f9120e67378fdd0292408a412c47d0abd1f163e2853b0a7a306a3e2cc150a7e30d2047d37923f2023a0fec1fd0d751d860a288770ea70a943e24217828a3d94189933d0ec212ec0448217004d0a9609183dd066a0c541528145062616ac3a94763a1163e840a88ff08ea7051418981e505e2209440a440ba1163e840b38e84854b048c205814507ba0cd407783150606046c152856b030a175c30c908b1fe2055474246198146178e04e8e0e8baf360c69e81551ba515ae08d8185089a15ac2eb8157014635f22ebcd37013a38222b5c16d02b234b404e8dfe889b422c0b681591c690e36571853f15ed0d467ff86f520150a960a281e506aa0bc42b286db03a60a940fe92210abd0a960a281e524624c442b2861906aa074c36d811b03ca0bc43a991cf22ce0eec292922100b6178c2eb844d094d048e1aa80ef083e0d4434f831702360c540f181e9060607bc210812303ca15ac152908b18f21d8c8b480a319250a9634f831719b63e040aa815910721d8c37891690aca1d0c6528c91054a0a041c64839994645a4690456b9f021bc42b58d008ec706143b148339f021bc42b58ca31906028c685482f87b609241a8476186aa03443b0482991c620a408c46d18da21e3c3be8a3e905b1e4451e482991b2140446e4825a58204fa40ac1451eca12ea405c303027624a4189480983f608ba3b1c76310122ae4686480982da0554670476386720cd464f894302b2324a25dc76309763dac0b492a089771d8c25d464b810201fc3b18fab1ff6053c74945bf91c2233c23f85bf0cc6192c47247eb82561f96454811e8eb71154228849f08511b4651e8a410f062912077d11301dd189e4048d6b0c4e18443148b008c9f193c36889f30c1627d2368c62526d1193e4fb8a3b0c1e28e230cc5270abd16fe4688919126a0e1c47243118622184431489f2862327ac3098a1884b710dc03387f6846f036c21e41238dda0f7c1a840ef8b7e048c3ad86d106aa0b8410b822700d618840e88619049a0eec11b912f01dd08de0f188b281df1d6c09186d10b7e0b84113835503a2085c03586210c3209341dd83170da20d5418881290da20c44352875b02461f942df82e1044e193c10b806b0c42074430c823704020afc0f2805d0f8a07bc20e8f6508961fac1a7862504b630646148a991866205442580ee8fd72bec5728aef15c21e6429d91108c9f28c431289f08c331bbc1aa8351080e1fac1dd81268b7f1f9409186d1062a0d5416b83db1036074436f83170b7e0344937864f04920d4440586250c262e7c59d8619146d202e405860b13e62aac30c8abe901727d456086191559193e405864f0c162424497464f920e193a405c6250c26259c32747e582461f9440d81d10dbe16fc405481b87b61bbc125835090171b4493787e507b60b5c091831503ca0d5417886df062e)) (q (ReplayFast.packedGroup 6 0x115c196832b190e016c11e8c9d11fa02044a193e5046e32820f1c467065a0c84023843104e2078a11bcc63093212ac2de8236847b086c643822108c2325419786b909ca326c2338c630d6e0cb42fe86b306564aec65084d5013632348e093ad194e1de40df8b17045108de04d8c8c84532a34548866d1515088610d84a90932328419786b909d20e8419686b7227618046538c95281e326a10dc6a70d7201049e383a125060184442808b043608842ab84d084430cb419784ad08ce016a10dc6b70d4e17bc21e421786560ada103c3a1101907963bf93d917c1078e35b86a7065a0c842308703038b17f40e841bb98e20284672414b812e33da091c2f105ee453a090c46122c9046695a91ef08ce4fca06dc18b24a101ae2f3871c80cf019c1aa806b0255034605080951dd901ae0a5806b07560eb41aa80d11f96022406d91a081a301ac208811900ce071488983ab075a0ebc1aa93930252036c068830d058604840ef826a8243019c9c9806b03c6104408c81c507560eb41d78123047a079404281210dda20ca090c06b07560d54033812901a2036c2088415075a07141d793930232078c091823d03ca081c164909922260214090830d05860aec479834e824701ac1d783ad075607142088067272604641aa8129061a048c0f2820705920552091c2371d0904864f289e313be275c09189d88233019c0e2806b075a0ebc9c9856480cf07140a5806b075a0ebc1aa81bb0236468408c812100ce158423a90ce824315941148319278104660a583550376046c8d0822906321b7c03582f102320484216813180a601c208cc2f106aa01ac1ce83ad0376078c202811b0296468410d822922260714208841507564edc08c831306320ebc10b822121320b640988e851f420e1c18a8366870f053c7f8933d027e485c38390e2826342640f285a706ce021470f84c50dea04c21b3ca1d144613bc51542d986aa4684114831905e2342416c421785e20d54035839d075a06ec0f184050236052c8d0821b0452444c0e28411082a0eac9db811906260c641d7820715da085c86d43138de248ac013872f267a03ea110c14b06aa06ec08d91a104520c6403583ab276e10140e283ad075e0bc416481e50442327c16cd22b1cfd088603583af075a0eac88981c50376105404c93b7059207940a583550236468411483190442330c4178e7e842f3a9404c8f4682330c641d683af00360b6408c8071085a20a448088690592360410b42c39052046443482c31222244c280891683770d5403581bb06250c5618a8a410f2a28ea1a7ca01140e1e4450243158f3220b2189c14b06aa468432b80db08ce10da188d1a50c4d07161aa81ef024e0d540e284670fed071606d81ef038a10da168c7eb024d0b360488b10858739d4848827b20dd0b061ef877485770f6c417933a829b223c0a68e3d1c4a051c72942a59d1a1c9c7444121880a048412fc6ad09a105360a691ad1c3105360af814d1c2d096e0ef826c847b08f449242418482366404a8ef68483025c0508d58847b028c04c8d58846f178c69e41e58d2e08dc0f28b30846f14fc29e8b24840f08dc103853d0a7227b211bcae915ee14ec4fc42218582085c11b8791044108de55782c3161d088655882c31621085e7ab80991d61081e1c689ee83cb14ec59441d588fe009a0e9c47d0ac507161aa80dd024d06ee186812682df124c400414b86aa13b40a582370251055669a82571cbd052e27693928263305c5938ae718420214164853d1d09048e3c882c9213103be04c8ee2811f169c2ce8eb680d70d5418a80ef011e0cc420f81ef03c607a4035812302620c4c12f8128826307942b2823d0482036c06883030236444c098856b004e01fc0b7811c8247023c035835501de0cc420f81e903de108418a81e503a625bc3d88207044203440448123026320a40ef41238662107c0f181e90606052c0aa406b86aa03bc0478331083e07a40f1831503ca01ac09181d312de036c0dd8155127604c20aac303089a46ec0aa41bb8662107c0f181e90606052e08d856b237606ea091c06b06aa03bc0478331083e07a40f181ef062a07942b281230daa38ec18b83030236052c2b581bb8b5605be30c85d682970d54077808f0662107c0f481ef03ca15940f1831502630c0c2b5815482470d54077808f0662107c0f481ef03ca159403584210ef6070418a814b026205bc5cb8ba9158a14ec091416f80d60d54077808f0662107c0f481e3062a14fc0b78ac302aa0b445d1416f80d614fc1aa80ef011e0cc420f81e903c60c540b7815515820b1c1668ab3154e206c8fc81d482df14fc1aa80ef011e0cc420f81e903c607bc18a816f02aa0b2458d91f90c3e2e420aad08b038a04bc0aa8763030a3a120b7c0ef06aa023c1988421083e070429f877b02471404091889909b616ca098c14b06aa03bc0478331083e07a40f781e50aca01ac210877b03c604c429f86c707161c340dd908b113e229c410880502de0c5c36f821704b60c44526861f1525096e077908b06aa023c198841f03c6293c1688aa0842f0f4c1b3416f838202f408d86cf02dd04c61aa80ef011e0cc420f81ef0262310c57b895b042e0f643098c3a842f0d5418b86df0c3e30d2098c14b06aa03bc0478331083e07a40f781e50aca01ac0f18315042e09dc1c381310626) (ReplayFast.packedGroup 6 0x6f2123c247049a009a39ed21728261dd2188c3110c411cc601780ef010d1c76215851d24651c36276853b047d093e029824e8e0f121c1a346ff892e118422893cf089d1bbe28e820e8dc710543df46d5864e47d2368d057020e3eda20fc359083e087c94546cf8f524dda363c0a3012a3ca2360c51d03562c32108c03304210f760c783dc873f120c1cf450182c6140235fc29511a90e4602a875a8567120c15940df88ce037a1c4c39107111af63c58c5e8cdf122c89f449f805e19ba11fc467047d016624f80588d6f0f7c7b746b388b23222108c28504211ab6241890e8d2f057c95c467d89064daa337c28b237919b6241895c8c9710ac6b04279a52219f2109c27904250f6e1ed924684170fac8c8400b8016082a30fc18b0115186604391530a91184e94e87ff10390b5629682d48c1b015402884e48bef4b8c28a45f59422283c3c78a1284cf099c9a545e382ce4ca22ebc63d129504ce2d281328bab027474545bf86923a722a0c09d1d0914f62dc85f882c3150429e816102ca057471245b98936162e12591a50cf515d61d8843881cf444c8bd80e68acb0ef42b2456b85b601d21afc4830eca459425f85d91fa2152208bc35f022d15962ad92728ac303648974541920a14f470c816b1ca514fe70f815f1d0914f629e88170a023a4a29ec9051c9902de0408051016d14ee9ff925a8a73156c481441f86b20b6c20f4441941a11045054067822a019a295c8311279092e33d824b0d0114060af81651c4113a62e9802689b70134085806288ff3ae404c90ec847f00ec21b4117847e045a23ed3390ea10eae26691ba83fb1cec3a592810bd613240fe83aa884330f461f879317810f762e2934486a31b4c9da414fa2ae227421e40ef87ba053c0b484211b06484c0b48421029e03bc7f8815b1f920f746c185c70b7a119c9dc8351269240147ff8ce119be13b401d8401075a0ccc7fe84e70863135422c8bea81df05a4210814f01dd10860ad814f1f920f7405e8145086223dc6a480bd08fa16e421085c3082224cc0f9919f11f604a223ec5c30e8e1cf48e080991af6104449981f3233e04a49fc832311f61dcc291849924321cc42c8444da7462f9a224cc37191510c60ad814f1f92108e23386988843162c6bd41358dea04d21eec14f07ba0254770441b8ebe1244205c5f3257e0d221eec09507b9101637886ef089d0f76051810b07ba056c0a78fc902ce02f40a2840b0809106637a85a30a2d102e2e1805d1dba3b6c20891c103ee07cc8cf8ee702524e2c47d8ed7068a48642168308880b4fe476f43dd829e05a42ba43d9988a311c3c98bc687a717d458143cfa44247aa1ddc327064606f2162c25505890e9602284cd07490ec697e9266875f10fc2f993a318a90eb624b846527a50eae14d8aa8873f147439392b6873b14742488472871b18f410e438b821214621c3c0af0ba90dfe24187271fa20aca1b3c4bf06fd0d8601d83ce86ab0ec4211434f825a4de218cc4990a56120218ac46101d50c4e37a8c0285eb3b5494d926080b301642fb845285e7147424192650e4e167c16cc54110fd0b2607881268587104c3dc42bb8c7a23ba138d16325ee4942135c6370d0a11648fb423d89960e7a11bc4ed0b963372114c2572039077e1ef9216822f0f9c08b41d58076077c3a04101820226fa0e7c4b3163906ee0e791cb0cc5052e04e8d96829319a43bd868b0ebe472c6028c570c22185462d83611611050e2d1823c824733f410d81bb0076078c9a48467074212a44768437093212fc09181490286052c66541499972025c6754143a692078c1d0846711da12a424c821b007610dc25f847911fa012409181d5028608a40a482370856025c2248cbc845333b426a8cf482870bdc1798467237e12a424c832f0656086c0f19349074223b401d8437097e048c0de81430d661de435c84e5065a1adc300822904d632c466c8cf484d70cbc35c83a103c6139419686b72692180423382f705e646fc25484990656086c476803b086e12fc23c88fd0092048c0de81430d661de4114806d085607540a48449046f025c66241d5865e0cac0de86b30ef21ae4272832d0d6e18046788d231a2208dc0ea822882471acc1958779095a166c19786b909ca0cb435b86010d4e0c84091918f023605140c381ed23b21d5403a826519fe09ac1388d151a46344411b92aa84e3121428e854310be1f7c043803119f509ae68b8bbd1a49078e01d821b0d720cbc9a484ed08ce12a421b847709d21264359832b0ef212b435b86a7065a0c8435c832f0e0613442e185c10aae15540de812700ea09942f788ef057a108c0f1826b197a2ef466741e383c63352135d3c30c1a1b4404b8cf8847b116c9cc41e3977a335a0a4c14502c64f0c0a488eb19be23b466941d583aa06ac0d48cc120ce32ba0eaccc51a3e069c8338ce2837733f410d81bb04361adc353832d06420cbc17b8703074217f402d81d508ae12a4313860708f2089413841d5865a0cbc1d0805b0d6e17f4359832b05ea0bdc0f188fd03aa11e4040932f0956166c2e385bd0eea19ec11e8ccb18d232e46578cc51982333c65e851f273108f604a8c7b18fe31f464093e518d508de68a84d51a3d078e35b832d0bfa1a9c1908703008e09c40f18d6a8443182c5f5421b843608840f18461192a0cbc64d832108ce))) (q (q (ReplayFast.packedGroup 6 0x2486096864692370a1c72e491989924b1a48bc8e72491244e83880eb218524468ba91d4921f025475945998e4e1662484d2a310dd14e699c853923064de2483c251123d1d8e94085eb26350e8e4a987f5074519f60af87630cf91ffe42a815f268d073e231805508aa073c1b7472b903a1ffc448466d8e521cac87242d98e5a0b6433648d38a3e38fa13dc27b0f591cee39d86629037480c8d3916122ae4af23ddc6f50bbe313227dc81b09f6234a1b5c75706d61d42296c451003e14b21bdc7bb0f7e44c4889837a8f3b1cb4215851f0cca1f0441b88550f392416156890388b24f9a47dc11b11f5102601d846306de13dc02a85e7081213421efd3a30bf24ffc21e406987be01a2480c83f0fce2b5230bc617071523f608688f691f7061c0fb48f7a06e371c0838f9e91e700bc8db48ef9a9606a46a448eb8916210c76a46fb865e0cb437d47b7820a46c21efc7bf07be1eda0dfc1bf03e923966b98de7021236723e3c10b1f09097e34f825e8dc7177c1a3441597e2270c2888c3c86a317140c784150dc60d443e348dd86660dc246ac05b004d1d66388875890d721ac1c3474780761d949ff84f28dc717143a386e286d313544de8c2f0a1230420d9c6a5281504fe0d98369027d1b061b784f722c6457c360836091a713e44e746c1843e1b02468d3191915233e8d28243026122ce2ab9250912705744bf4865877622ca108c1670421206e5f489bd0a2230ba1e9d19707a5205e2e5925a8f3f04b40de479d8fee4b6c2a447598eb2240c91c4799823620ba31fc2bf02460a4491d863e8f0b12143c2463f8bd6205c31f478d89ee0d841b747898bce197a38fc5eb11a510863bd8c410e3e472c9a084208f0f4b3c172478580620a1448d461b8f3e186c3c2879d0f1a316a3c2c61b0f3e2f6c3c28bd6827f05d409f47839766300c3c38c0487130e243cc878914851e062f98b4e8ccf0a4433343e58f021e0c0778fac86eb0dd41f2481588ea50221c5c5a9071508b6241822c88171234205441f85b6107a00cd15700311f7e24287de8fef120c40d41fda78a07f20dec6f10379136e22d84da87b319141ec44a38cd2128a1d7c669075d05262b381488a7b172c29e44db8056136a0eac05303a90d862168360846f08dc495479783d601d20dfd269037d1e0e3c0815701de3db20b6c78302da056471c47958d461abc3aa47839d1e3fe40ab90ee8d031e0c40a86808f1f06b471c4783902a304a3c0ce9b1c46054c71c4681827612ea1edc3db0d0100668d3916100310e1647188d90a1222e21bdc37b17022d841c28bd88a5b03ec01343e587ca46748bf4421884214b4621879b178914b63cb87950f1e2f0a1ecc52d13610e3e1ec889318861e045e143818fee4a243dc41d78702075c5cb438187020e3c1c28b7e87032d541c08b5c8d03092c15b868086f72d5c5bb837b17491af645c88e309fa236a1f5c3eb07ce1a0230dc79f22f230f43c38bc087070e0c432438994561e0c51643838706189484b43839476186c519437d86fa26b41c48b6307062e0a0f2c77f03ca317435e878f17bd0df61f6837d13591d2e938874a919b426437a90da917b0f948ce8370811300f40bc808891570fac98f4515908a1452454c1a524091456269857681fb042428a40b1806e03f405848a78be218c2005c2fd02ce002a360c463246a457c02c914487f7013c0d583fa861b16a4360411580860c340c3811518151a760b6932922a64982261c16d02ae3b72260c4c309821a723f9c6f514491d0618d86e10bce4d82108c2fd0bc608443a087d8842700cc17e82130fe6032a452c6f509aa2faa44fc04107f912be242851f02ae12ba005c00b01951d2618d86e10e92158a19fc1ab067d20ae415894891330404273489588b24f92401c8031039223e3b787690b9121de05a80b30a691e9e38887a70ea91c16040870490eb1e9c98f45978cfe165c15b484b853a212a437c08125c21202435d2af24d521a626a8aea90cb27d44f8861713ed217e19891a50b2d212e2f5914a9073055c6bc411783e607dc08b82e29067099448f482f861a061c609482d848e1802414d15b062107f694084cf09924a8c2f581fc9047147c71a4821a476011c21e8b032419206e28f8f7a902f131c9404815802e4dba405c64125f1201625c84e0871713141c548018dea18c23fec045116d1fe614a93508fef1ccc3dc447190f6215c396866d02d611c23f5c1a524911f7e0b692c48f8b4fac60146df8dbe4de23adc4a10eb50b5625082d48b331cb4852433b9da205e477341b786760cd40db85988f17041c765474b80fe1d2a1f9c78b21320fcc84547b18f9a00063f780008f5f1cb40208765087212fc2ec92090cf91ea625f839e8f2702cc97492ca819f4de406789208f230bf4262810900011e2e1f794048ccb01f4983429b852a1cec99041fd853607f43324773a67214d22bcd39b266d11be2ef826a841b14849f1400f801e11bc2bc820c8ec721643f880008ec30f7c3d4931e8eb71db42c547538a4a131c9be46678bd6199a3a5c8ed099a064c49f8b3327ad08b60b6822c8487090c8d247418fe22552279d25d1155093637091b2837b1b7490540cd879224ac276823f0a5e461ca0a40c9819203345e184f31775033628584f9177103265da8baf09ea2eb2000c0cd00020322079c3bb01e6) (ReplayFast.packedGroup 6 0x93e24b8041075249420a8c151049e19b481491691c02393c7288495055a013c34685f308b2449c41e883f11161f9c33c8ad50eba069427f93b3067e3952127c151049e19b47298061207115f622c804f224e20ec433883d111617cc24a868b0ebe24a42be466d849e05440c28e748b5f4a9423a932e849f05448b4824f1c910d0637a85e2849f0eac0a8c151049e0d0433690a920523c6c04e82ad057e36ec2f98669256a00d49e481450b5e0ae422c846707be2d32336c151049e0d0415f86691c1e3a9474d809d0be6116469e866d0d0e4f721a0c3410cee023481986f7013a3bd476089431dd51ba637492b48def49446c786e9847e119c33ec55709590d061a08e0b1c9e02742e192131a710d0633483411c1a37f422c85f30dd219f469446e99c1a11649e5844d09aa38421a0c669013a0d047288d2f0be64f2c22c8e550d0f13542264341813a108c699424f82a2093c1a090a90d0e3bdc829890520bd1a1e78d809d055a1a1c6f689031bc51a1e95a93c9028a16bc48190be8b5f3ed47ff93d1015e1f8c88543419c1e3ab475289051d35093e12786771ce1093e0a885af20660afc334804122c649449778145032e3f2434382b9049e1ba4776424f8cd208fc23384ed27960d349d1821f04320d0403a824f1dea128c77c46878d0e1ba46a58efb0c5a3baa374c09d055a36744818d968d0f19a411f846709da4f2c25f834d0bb24e8c1a08ec11dd6084c7784341855a1a1c7bf834120a91a1e955890309aa41822d7c1510b5e395c70089051ca116be0a884230b5e18cc6948e0d1bfa19f61a4804d0056042c12c87ca8c6702741568d41120634ea167c09d1a6105460a882cf0c66434c9418e9a8c6718cc94190908c6719a47428e0f1ca63894752804f0d9217cc22c91271d5620ec41f84d510a21f4c2268d3d0216136c9c5841904a2398c758829111050b3e0a882cf1ce24a0c8199034859f0544167928320664082167ce6d059e115c22c84ad0b863942167c151257617cc33482cf191e394470c8e550c7e1354723844d128634ba226c23f08ce13b41a6844c859f05442e1932f095a11dc167856d852244e2167c4671ce6387472e89431a65054633e82cf0ada18cc84888850d0e376487a904b1e7a3eb483f804b0216117c1e180db04ae3ff40a890ee8d0f22143ec46338d0e18cc8694687806a19a431983579f9a436c871823f08ce0f7c1ab4633910a16c623387468adb3a147078e531d5a3a9474d8eab092a240c31b86850be6322c155883d1076222c43386730b621d7475883058b8e0c12167c67d059e15b43198677a0664092319d03320422214304902c8c2b11746c7456d8ada39c22f1c2570bbe018c3e886328b6745d48ff456d8ada39222d8c6370d0e15f404886768adb16bc2b68e6c8b5f117422c8d3a8adb39cc2e18e790c6e1a142b68d331cee106c73e456d8d0a18dc2f9856d1a52102c792875d05560c122b6c6850c6e240c1558d3312a60c1226ccd450c5a39aa167c67d00ba02ac3f6887109b24ad40cb92f1244e19a411f846709da0d342ab855b27464094913856d0be61164167456da44e409a167c1b917fe2f9c5f78a810ada0b3c83087290b611366334846709da4e8c26c8e991c9e3a0474e85c3231e4ee4751875f0b461bd45f98c39188a18543b88af504ca02b226cc66909da4e8c11f834d08ce1364728940f1ca9136602e80ab0fda21c43f485c309b2116473944d98cd213b49d1823f069a119c2f98be717de1ba48c793b917fa13d42f185b31c1a32642d786f727ce0abc15884d9063d19f695d867d1cea42a43ec888521211f6685f8dbb0c5a41ba33ec6690cda01fc24c823f09da4ffc36e89968cdb4f4472946099b1e18b48094117883a220c37581168bc7415c754922722191716845866d21311036262937a85bb0a3413283250646103416e44478666475a142d3db0579084626088ae8017131400540fd898a03f2065c4c505fa042433e400b8bc61f643f887d5106a1f74408816705fa0a1401882110016032c304844687231d0c2e2855c86f74b5c1b784f7282a179407b42eb8d860dea0e7d29f0636132c9b040f788c600ec1c889ad05d603dc19285fb039d26b602a845508a249ec23c89ac936f065c9284391803e4c0c1c849b39dc21bd477449b1915e08ea4d6c32505910d86231916506c21d924d1c04501b210da4cbc12d09a2191c25a8480842702bc1094181830204340858f8683033ee4083905881f74c3c0c080fa910f17c44434995908a26521e3c18f052a1d3c1e389330cae410a4cac51d208a0d2a477c8ef1b3636140d38d5a92ff17cc6db497b857a0ccc09493da87db0fb40f8480984ba20224b7c2fd132d25a621283f31341259e17e8fa292bf08f458948f3851623ca4aec0311b59246616a891907a51b7e18d84cb0dbd1e2e086878a92b700b40158f8a92ab095c0a8491b86461c0a087c91b021d0c1620e830492a71d74205494ba59e1c0a4a4ce271cca3a9c4a1c10b271524f676a84d50bed24de397927709c524d68ba877682a302bc0a882fd240d05f6266817c925f4d9c8b143d3963248fc26783d3261923f636b91ec91ef23f447b810b1ef124b696792ea91df0cfc4774929812219e23e3c40512111c7e02291ed274a1c7c07446d18da204343e349098bce2422492c4c909c5)) (q (ReplayFast.packedGroup 6 0x39823f6c3a11cc11f8e47f839e8fa312149f4454b892a01ec21588430fcd11ae2a5846b0a891c3e04382058d161bd4102466f81323732032c0650cde14dc0a880950e1d1e7e41a87e720491c3e4b98d8e8cdf0eac03243e39bf23784243836280cb14dc0a880950a6e054403283e30ab702646d944218cd235c42108d7687c70f8c032853702a202546c786690b861b2499793f908ea11dc2ad857d0caf19a46ed8de108431d7c2d1868b084115f66e1846f8afa36f21f1c06507c614dc0a8928f27f202546df82890bbe1c1c43c88350fce36da1f1c53723a205421dfc0951b4d09a604a8dab0afa36c2130c48711e5019603284230a6e054404c9020844f02640ecd035281e40ea032c065084619a40e7c03b0a52020423384ed047e03dc9e593a3095a170444e85570c4e09a413081ff016e0b24931922e8177413ca07906080cb089c29b8151039e01943a782950e1e4d4a032c2bf024608dc03280bb1efa3e140278487051211ba05dcfc901de258c82793cb08b2184c8304065831e104411b803b00ca170c23384ed047e4f2c1ae893303e6467c86784f30bb206cc19883e30cae02ec23c83bf03b209dc02485618ac217d67d784a31f7d1586243826b1f2501960c78411046e00ec33480ef0b86119c2768933233e463c86784f3274606cc90180bb08f2173c03280d6839f089c29b815108460664334846709da08fc07b81cf27964e8c1a687d1095a170444e856101de408c17e85f5206115867be940f1f05156e3a1841d072245f494387bf05ca1b744a542278846089a1aec03b08ce13cc3558400844f19a401d846709da08fc07b93cb119e405c80d8213869a503a0eec15100e201a20ebc10109c503ee08681091ac90326084889280e3084c07d8f1900e2032407d80a71a9d032644280fb1e2501c6334888501f6118c9d7803f256a4e7c9e58467047e13b43cf834d043e01c403a80512776158406486690fda0fbc78a40fb813e03ec442864681f7027c442908f275e221484591690cd2070407d803f00fe4ad49cf92f12796119c11f84ed044e0d343cf855b043e0864038807500a20b249dd8561064603248bf81dd03ad084e1ae866f04261f8c79480a71aad1f8e334821308c609bc3f1881104aa0704053916924a2351c09281970212354c36f896e902335444d68f268fc7084c6a680a71e05084e33487e310223ca495a92f112e608fc2768145032e3b8476584bf0bb2084c79a48118cd21f8c02081c10fda1a3412a92b525e203dc4b993cb08ce08fc2768145032e1b7c25f85d9119e230c22c881091873b2479982131dbd20462f988d116ca428417e8ece8fdb070495a92f101ee4f2c0a28edb1e4e071c79647e383823c2495a92f101ee4f2c0a28ed71e0e071c78546f7813e026c6e3466f86ba1ba404f8647813636ca1aed28306b917ee08482fd13090d761ae8f010dd217ec6ab8f4b049e18b479d45fb9e021ba41278d4f021a4e2c78b435d8dd20d722f4c09b1bcd0d769ab81c100c2049412786df06ba114c85b8db90c5a429a229c09b1b510d761ae84530b5b026c6df4453813636d42ef86691ace36dc08482fd0be6266c9d1899c86bb026c6d1406980d239d216fc9010fcd080e24b845317c6004c9bf417d88b217cc34340c388b21fb43f3406982a21f8c40882031a5205f406182910406383433492bb1c2201a470a81bb0ded01a614885c10e864e7433185e90c8201a48c2870306ba0b7a2c8cd3f0cd206ec00c86cb1a8905f60538e068187080c0618e111c262044334817d00ae382a0bec6851a52383422f85a50c6e04340e0804d224e102c41d875f10ce385433785c11bfe270c0be81248187080c4088d291c1a04340e088c9018513962d688de8187384c34285b50932148c31b8d290cd2382c2f9840b0eba4ecc2c880ff09ca1ac435a86470bf2120406188c280af125c230921b008e1bfc9bf85e50966138c19b85fb00ad254e04d8d38915f026c69a437da44a07941be90a48407080c408ce051382204445748718356254a408c6831382204443843af8d161bd41d749c1a48219a413284672476486c03a915b137b4e8c313435b879601d48a1801b05920d6c3c347e382a21f8c4de49bf813e34d24dec2031c1a380c69489ad1c1604340e08d291c1a117c24b846127ee129409285c113561a2c70a49ad821a4e2a4a9c1a71c7d24ae4d292d5131124a62e08911952a4b5461248c988c249d2459c45908be34e21a0c02d068122be04f8e8290e3027c7404811887e19a4233823f09da4f2c1a693a3087e4aac04f8b148fdb20f43e192288fc71f8c73947e788b24ea23f1c7e30cd21e3473847e388b217cc21f86692796113426a8e768fb317cc22c8b228fa3119c11f855509591f2ea078e648f3f22cc3b24747815e1cac81546b7813a392a105c2ad1cd903562e188c904161adc0f9406f80de007c06a44f79b2a117c8244463892e01fc02086ff08c24dfc00f84c7020249d4271436f8216255207bc92b12e60dbc27b852f0b9603dca0a44558b461d7c210437b9d02027469c40fb80aa00d403f84f708c60dec2f2821f044a303407d84548def0064365c68b246d19e63658e88859f0b3c72f4677a7a20332296c07f092e00d402a8465279214b2336c2e712220b8a27fc1210dfe01049bf83a9a7fe1e7a0a8c3a102a1) (ReplayFast.packedGroup 6 0xdf637a86b50c4e4d6c5a843738cd219dc23384ed274608fc1a684ad0b8e227422c87ce855319dc11f834d007613b4233870d015a046c1e8926300ea006c029825b230a4aa41918353134e1de407092930b8e061c1b982a906f90b3e16786690cee119c276823f069a1eee730866927461f2a3d8c09501324f446d9466b88c20d122f1c09501323722102c169268d00b639387bb0bbe2474627400b805a0194102800a8afb37746f085e31bb50bee47f91c8840b0bec334866b0d9208141d082df0f364ff42be80950cd237846d38ddb0dea1a2c3af878518b6374414a81ba8afb02542be479b8b8e10742d9865785ca17fe4a5826885bf179c26791ec840b1b24022820505be4ff417f8095077f121424a807b0cae0f8c6ee8ddb0b361bd434586370e4e14743af896d072b210445a87a085bf01ec33485c7077e0e8413b8095090a37746d38ddb0c6e177c34287070b3a21e44ab834a84d31ef41ca87be840b1b2402282df27fa10fc33485f308b209a41028095010202cc1f186f50d1617fc62a42df890a19a42e3841d231e0efc2d982e508ae09dc15582df27ce00a44ae4783887e030c37a870f812a0f8a2ffc2470bfd0f8e6fb851d07c5081601884850fce17cc41b883d0fae1f0c04a8839010e0a241028df88cd7046c96893d108ce08fc8c7834d113a19ac85886b58dea1a2c27d8c028cd7119c9e892d1047e0d3408d918f113a011427688cf09b317cc22c92ab17fa13f44d442fb85f621ca210c0951bb237ac4608df0877f171c20e85b311050bfe24b846126fe10e440b8be285f7011408d92d127a2119c276823f231e233c8ab834d05f61f8c17f868b09f50bfe276915708ce1ec217dd0fb223611642f9868b17f5002e15f812309b2002c04a86c907420bec17f8421077e11646db44219ada10846bb8d710b361d7c2fcc51d0c050efe6db8169006212143f385f3100620dc41e8df70fae1f0c38742ff8d920bec01884850cd2171c20e85b305ca220c155827705be36da17dc3bf012a11642428d65116e36aa16fc7e705be20dc0d287d722ed02fe61c85f90bfe1ad49ff8337026e112c278400b857e048c26c86690e1a19dc9e8846709da08fc01d918f277212b42f388cf097e097c096834d0b3610043b88407001602fc22c87eb216102fe22c90aa80170c8c8d086690ee2121446f800b017e42c43af878318121e6c5db40bf892a01ec02784d50e3a2fa43358bec801719a43b8864911864414242849511861f9c2f98fc3106e30045b28bb102d2002c42b82ff05f602fc23548df890a230c7c69083210e22de0b488029153117c22c8dd889b31364439c0951b751fb604a8deb274237c226cc6690e1a19dc9e8846709da08fc01d918f27720f7c2f3825f025a0d342008771080e13643f187eb829207923f1d40f2201136687d911b08b2230a016c2bf0246019426c802c8c0712543f384d5272d136626c83a100d21f8c45986c90fda19a43f582570c064ff42df88730d161bd43af8b05126a316a439c0451d4632ac439938b27ca11d423d81051c8a21bc45b85330a62197c966927290e7167428e8ea30d8a4f940d292491c8916fe74e8eb70b7e17cc34586f51025180e12b83a10d9201a433485c7083a16cc172906d259e39dc2ce8af315e2180c3058aef15ea179c38147eb8d92125469c8d3f0fce14742ce84d527ca2c3441d8d2d034a219c924857708ea1d7c25585c71a891f8e02283a10d92046c23384ed047e463c9dc88cf069a1f3c27d868b11911f3e46487b18d160c4a26cc4d900d1144e34286f50f9d1366022851309b211849bf83450872496c2e5820289b313643f645e38fc6472228cc51d1daa050c41b8ebb0906192a26cc9c500f622cc36485190a3a178c12b87b109b21a2c37a81431d3e177c3e7c87323911ec603d89c51166146428e85e304ae167433485c7083a12ac23a87b11d3e1a142d98af28f63167428e862d27ca2c343f58e408bc7350469c8483041d146669f8e9d0c5a3aca26ccebb09b23a8a289c0450cd24b449e8846709da08fc1ae918f2772176405688cf0dba0d3446f402d80d2178c47987ed07421b24480851d0b3a1ec401684c51c4638b40a18d2a805b22cc4e285131a72388c751802d04ae042c37a80630a3221443e745138fce135441d883f10a21f4c28986f51a8a38b412b84da8f63167428e88b30b8e107425584770d7e1ec42628e231a562c34454938a8f63167428e88b3138a243469c8e231d1e00b412b810b02d60bf43d88062921b1f9c26a8b0d1076069442891d303e9240669f89491d3923ce2f18065057e048c34186c90cd2119c276823f0076463c1ef85d90bce455c12f812d069a100446fc771080e232434586f503ca030c0a48e9c91933a8ca078eb691871a2c3c145e380ca178a408c51d02851bce75183071d6d178e03487ed0e1a0e842f1439d8dea1c9c3af89790739178e45989c5102234e474f8e232386095c24185df0d0a042c03185e30f9a1bcc37a887b1d46471c2e3841d233520464e288b3092a01ec3f3883f0fa620446a084830c6e1c743648d3e9023095c31684db1c511fb646186c91cca2044698845f0fda167428e93e502861b147188e6b034a05c42e3890c9187386c3648e65102234c4085845f0fda224e3f3884389aa20ec42893a690233994334868302fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c2e3841d095611dc08b87bd0f7e06ec148828d0eb106ee37582690f7a1efc172871104ea20820bac66900ae0124214817504020a440dd9279265e1082100cb1310e6170c91d84c7036207ce208830907f24c2449941b1812a370c6df849f1b6905d658980490cd2171c255847710e61074375842903f648ec41087350f7e45ec8ad828505c905b61179285046504fe33489a70b8604b445487710fd903c60788128822f171c20e826923f5012602386690cee4f4423384ed156a090408b83cb00a601242ec826500ea450c09f822b23c220cc15585f512063e4a09fc2770ac1045e132846700ea0f2c02980490cd219dc27685ed0bb23fcc9e8914304822ad48c6804704020c5c1158277022e42b42518912822f463c2438117093e4284251909a822f09ac8584065890a081200cc00b00ca006455a8e6d017702746994065803201a433480bb00ca045c02b8e811d3e3a7434486370a3a16741bd848308ce08fc08d84bf24c60b643cc8e8e822f4f4405d806900320194335837a80cb19a421f806502da019408b40938f3200741e8406586ee4f4433c80650906024c1b140bb803201a429b8047092a19a411380bb03e6015c64a8e9f1d3a325c241863706f6119c276823f1fe617b426884b505d205d409f81b104cd0ba671184c50a6e0f9471c9261035a223205dc0190175089e00c80690a6e19a405d81f300ae3a0474f8e231d3a3a3c34484830c6e131428e859d05b107ce33493d106f606d602384610dfe4dfc90d84dd0bda134205dc0690cd210fc05d811702db3a2475984590be613542268632822f013c03d8483120a3a1c22c86ee817716f424c93d10cf21164027806900f6120c31b8065041e1a1405d851b081606d44a640bb80d2120c027807b041e024e04e882280cb18cc69a401980d214dc24a8669043600642f58ab5052203ac94086c908ae118425f866722724c5493c89c50e4a1904255859b0b8e16449398411061246343fc825104ba0aac22382bd066a04fc1f38763025216fc0f8851d028a151442a87e1106a024c3f3878e8033086c0348537003201941468411030e245496481170e2e1d4434f86a50db22c62032c0690032086c29b8047092a01ec33480650d92015c74e8e9f1d1e14742ce84830c6e1a1439680bb02e202cc0b685c727fa1d5c751875f0dea25d41ca416d81023a7c0348e8f0e5a325c74e85370cd2153c0b687571d461ddc389416d883a47fc8cf892d05c902ee2418e8f0a6e38e40b680ba80cb01a4032801900f6116c17482271d6614742ce851927ca2c342e3841d1c8206940b881f285d301a400c837704271f9c41b8e790856125424186370cca38ca032c019048219a40328d4100ae084c69c424188ce09948cc42138906084c120851d06c509066518d3f08ce09e2109c6370906013c24a807b08b20d8c38e88d280cb0ddc9e883451a5a3504230851f09060d8c69c4019843619a4109805d00ca1b2402b88b304820a3403d8669090618dc1138e9d1c46167406384c51c7205d408b80190de60ba41ce41178b8e045a269c25109b50196109805d0cd21b2402b88b300ca09067598e291d3e042c449406580ba125403d8637044e3a747118e8f23861474262810b00c9089e31b848300f60c1c73b42138cd2084c3648057044e104414689ae842714dc33486c900ae084c113cd3f1a8234e428e848306c5084e023866900ae0f7c10d846709da08fc1e5918f22ae097c096834d12e223243ab877103c9031e0d6886a817706b444687f680cb120c396816b0a92215442c87c10fe20034063400b89a6002c03288130176084c11382410132451c1d0869d0fc6167428e84850fce02542a58603106e18d43af87d71b421f4435f8d928d3b02546cd42418176084c3f582278cd2119c06684ed047e4e8c1a68227048119462339353095a11dc35f85c88bf3121434e4227890a19a4066823f069a12fc233822726a612b423b85c90d7e17e4826869d208117e63f392ab106e13543eb87d12141090682e940f2095084e93f901b0cd2119c06684ed047e084c80b40bb902e090405d87cf0fc602546ce8d9b05121eb42fc8d62817708dc23384ed047e00ec46785d9069a121405d863705121a14328879f10f10906334905f0c6e121c14486850bbe194412088790f1a20d43f3904a902f19a480c901d2036121431b851d0a96405c066927e9027002c7244213a746084a3f5c0951b31134e269800b001e4a3a3f1c0951b291f3e3f3883710f602546ce82890bbe1c1a3e5c4990951134e0058e47001e34bc22f82572646396c34586f509a6393c2308ad922c2300a269c7e70be6204a007c49926a5002e00586c9001e0264269477982022492269c06500161b2400784d30d6b02546d945f9808a0bfa269c00f09a619a433b846709da08fc01d88cf0dba463c37e90990b4e1ad43af85f921191ad69fd90d48bc741e4a07907489a7178c1b9d0e30cd219dc23384ed047e00ec467821321a50b3e04e8d3e801f0b3c034837304de003c04e826f001e19a40aa8e8708be14742ce84d30b8e42640a1875f1d02118437f888915bd134e22f866915a6118474086c50be60244578906d156d003e3348d3f1a6a14742ce82ad04aa1a3457985c71a8a1d7c3018d3908c21bfc10184d3110d000e001800e86e719a433b83731ce1) (ReplayFast.packedGroup 6 0x1264256834d0b9202c40878c9725be1f94399876b06da1c8a087c459061a39da05bc061008a063c11f84670cd21e3427688cf0436496c35585cf016e1f940bd810f1ce105ee0bd91bf25d1043e73c82a7021e1f620c7c4670cd21e3427688cf0a6e00640da9353093219440c741b5842639c20d1c5370032063e0cf82091ce205ae2f98459143104de01c806100d100e609b816b110a00e46994161836a015a01cc0190cd214dc92082650072221427684670bda233c1e580752286456c00d82c905ba068c0b080d682d722140344137826e063c10d8d332506458c1498537003219a427f82271b46359c2d4816b106e1f9c6ee80cb1ba105ae3f7816b1b69089e6ce86091b29063e15f81230a6e0064334803b09da08fc23380c70f1a1b749ff812d07be17bc0de9353093219443dd929f1c3a006429b81a300161404738818f05fa42840dfc1ab0a3a1aca0c7c441141104de03481dd1b76031e9ac85b08033070409b8019037e07040058185044e063c36480410742504404e90930a3a16740638f691f3a06b436240c7818e042c7eb938b1fd9089e09b81c10032089a118ce7127ca38ca113c227046207040058185031e01041d094111af2359c1f08db6846307040058137279219a40c2852d273e4ad40c785370d9213b411f84670cb6197409684ad231e08743b881ed03ca3e6c7f483e12161089e3648dbd026e070400586c9031e14dc3348185273e4ad4276823f08ce196c32e812d095a463c10e81ed0ee2079486341bf838206fa00cc08d003106fe0df8885003106fe09b81c12506002a0c7c1c102a2020c00c416f8132435a09bc18f038208c40418151030a05bc3648041282204dc1d081bb837606fc04e826921ad06fe04e90e8826f08c4442818f01b6428c02094110382020c0a8818500fe05bc3648669074204dc0dd804b215a116c86588111f7e42141b7900c837737746c38df307c235ca0c7c23122c609dc92881450082504406d81c1010605440c2816f0d920e840dd818f013a422c342824c831f120c47a818f06c637120ddc669046206140e0808302a20e8492881450082504406d807f02de1b24442827f026e117c11341378b8e10742d982e503760cc41228137037d09fe24188f506c636da042c08523d109ae334845484d33e941f08ff482df08c49cf92b5244e061427684670e1a087c3cb84ac800f06b40b7929d000e4962133c85910924c2a131c4c5070e1fd4235425d89064d0c39685d0831f0ab40c789031ba1063e03d93430e5a21e443f883522a2063c28f87e71afd063e2418e2f031e1522126c63709061cb4329887910fa20d43f887e71f3a0e1c7f64227809607040418151044e177c31682570a2642c2113c637078607040418151092a01ec834906b044e3f52119c6370d3508c60e08018845f013c107422789061e72111c07f0a71081622c88d0840710ac47540fd8b5203f20b5c16b0f210806241840c83f7120c9bd41f78da223920fac039103507ce02e88f683cf115c27d41e189164652001c469000505d624d938e82db1184101413f88f62052081c6a70205045e26583ce8227122c38e4049890611c2012c48312a100660058019004a044c3d880490cd20ae404c86690246040c35a801d80ae011c23384ed047e0f444b9811b1fe60d3400e80750e061e64111821f134e09fc07085c703c217143ab82cd14ad044e3d8811280932ad40244113809219a402b823f097e108c0898099090a3e3c0b4908d254e424a089c09906e503c695580c30be64f82024c0950ab5009600c800b008e19a415f8123009214dc01286c901f203c42f582912502199c89c87631012190419a9273057a1fe2078d3fd0d92090404a80f082071a7c35286a1099e2c62078c66900ae0f8c23783be804b01242428537008e125403d86690d92015c0f980f9004a17ac14892810cce44e493c8809097e04b4392831d24e618d425584b70822044c3fc859b088e0af409483e7080607c40a2809508d623d442a84730ff610ac0068ddb112235fa012c66900921b2407c80bf03e6011c02b8025243610dc2ec84bf027d02fe44e91571625009602486c90cd2015c0f980f902ea0124364866900ae07cc07c870f008e14dc1ef8b13025a097c1a6877101e2202405f909503ca1044203841703ce07bc126816d067a4cd40128102817f02542d38537017d03c63348537025a1dc4387828d01e21d5c0f281e703da07bc12682db0ade1a041c140f18a6e0a343ab870f01e20b6c0e840f980ae171c20e80f91626045c8bd86d30cad03e62f680f883e7011c29b866900ae0f7c23381b189da463c8ab82650c4d063e2628d6c817f19a437a897f017d05d604a83e3075e0efa09fc0950afa1e0c34583e281e3169c1c74049809203c41d5887281f3171c0fa40f180921b2407c817510e617ac2f6866900ae011c2e181f3027e07d40a781b1265e11e49188899031e13c407891e125fd06c614681b083eb10742ff91fb043e0b9209fc1f30b8619a402b85eb008e10b41a6918f219e227423c813f026e03c40dd8263123e06c20f9c5c30cd2085410c81fb05c206ee967897a81f3012407c8175812a359a07cc669009205d44398b1300ae011c2e1923b098e07cc0b6932f08f206ec131825d05b603c40fa81f724d203e446a41bb84620c5c1268786822f)) (q (ReplayFast.packedGroup 6 0x26c07d81d90212131408189d1137211ac21688591396212430b410389061cb408188031ba107666b6830d1ae103ee2b393230206076434886f513a2316407d9157005907662d490a51aee032c6d84073812e06fc039809b044a0762119cc5912d611f2112c49b0956225c9fe8d450d221bd43938c5912d64ce484a88fd0ea107660df8d2b03b207ce22b913a83b313140af8109112e35140ead30b24aa0e6a081c72d0e4e0142039c483012e01cc04d8d3f1a5607543ff4073812e06fc10d809b1a7e075442a93871a6e01cc459830d1a7101ce081807283ab06ac2d4884503c20e8469c410382060a34022849b08c24fd420284a5087213242e485e507a61cdc209888f05860f048c287210a06008c97940d380fe2214030804101164554149819d0456034c9809378837f002c0df809b1bdd06fe00585a903462214030804122aa0a4c04d8daf1aea032c6ea41a3801605ee04d8d4282c3117c22c8ddc80e711849fa80450992058421c4055847e132423384ed0076126c1e48055080a2464894872f044a01ca0b6c09b1b09058636e849b094a048c202925b232e172c33d816d0b0e113a09bc10903e635a2069d3ff12410066266801880d3111441d88510a2d00661d28826801701a40058151013204da005c0d302f606fc95a85370032058401a83fd033a4e7c1e2866900160ae403f806909da08fc23393a30bce196c268822b0966076415690250d1a1e020b0c17b01a614dc00c866901fa01a40d180191b3a05840ea422790da08aa0b0c01900d2068c0058d91055a034c29b866902c2089a0eac01900d2068c6ce8483001636441568c6d02f6034c29b84951b1a09f40ea8227920636520eac0410242125c23080b70bb2113c8a085f110f2211c11940d38a6e01a400c817b044e06fc95a81791f92147c00c92b5011a19a4037800b007a01fc276823f08ce1784264916b01a612b425481d500ea166c24c918504b64aa42e4832906420e043ae806900324094301902a844f05ec005824d037f01a40d180191b1d01be95a803d00fe125c232805500dd05ee09b809900d205ea09bc01900d2002c81040f18a6e058c29f40c3812e34d2034c1bf0016006433480690106010406180f1078a4e7c276823f08ce2ad414f88cf0bce00e43a084a909a21264259809f026e0d5c84641378016422c2f1908d08b217cc186896716c903c603481a3001603c404f813681e3027c078420b8082048427f937f0bce082a078c0690346002c3348cfd1ad203c408484c51b8a11643f388931076372c428932309ca426207ec23f09da1b7407e820b8d721342061c1bf013e01a400580190cd233f4061807101fb08fc27686dd08ce4ad49cf804100fe16c49ff825f025a134414c8219043e12dc4cb819d00ea1264164832307760dc48c940c3801633f403481a3092a19a46e68c7318ea35a431b868501e2371422c87e70be6240c41b883d10760abc15888571116214409b830d0ce603f41c585a902be1314061413780e23722078c46309fd030e26b86f50df211ac18f89b080d3027c04b80690a6e030c00580f10932068c3348cfd2402324469a880b09da08fc2338ab508124b7c2f393a30f9212cc37e909904161a2c1be40f18346002c334809701e2027c034800b1d02387c743810908b2224a078c0cd137d030e04f81a3001619a467e809700d234d4744853709da08fc01d84670f1a18dc241868527fe04b41ef85d91d0204dc06181bd08b21bd407885bb213106fe04f81bf007a002c3348227256a13b411f84670d824e8c264916b01a64d3c03a80e70c1a1364846424d849a4e7a134c08303b90936276823f08ce45ac03a821f125d089e00581a31b65084e9cf84ed047e119c10f916b00e906fe11382130016480467e81a30cd2025c6488d3522e61e3474381bf1d0108ae24c91488427084c113c09700d1084e00581a3012e3a2469a86370906119c3e581378016068c69a84950cd23a1c06681371d01068e04e81a2836b010403f8121092e11849bf86ff003e1324080806b09c5068e00c800b013640820a0c483228100e629b81dc801700e404b800a823f44d43834005800a1a5a06ec2950e75036621993ff0f6a303431040b788c24dfc1d48438801700e404a80191b1e050429b80390106002c05b8103008e0afc09180190cd2099492084ed047e119c8a185e5274601d406c80dd277608ac14680d70106249c38c811e828300646c780b7003225cc81440b78032363c01c80830016011c00c866904ca119c1ad40398072026c0a092830282054415f812300720064647800b052203ac3b1845708c2386405b8e4f02161a2c4498e5b264639520a0c1410072068c04d80192059068e01c809b043600e40a88061110a14dc00c866909fe068c316902483470064809418fa53e0c6c3709378828300e404d817a816f00e400c804700d214dc02e8669024a38640b0810b1c9e0f7c2f989cc80a35034852404385221d8a01cc0b7110a00e469981030436221403480430032099492084ed047e119c1e588cf00ea4f7c8a185e500a2036406e822b051a068c08f83350d520dc40a0411f823e239c974417b8032392209bc42b00f606ac40740b7807204dc03080b71a65043e24c831900d502de10d804500c2002c29b80190cd213b411f84670f1a13240c780b726a6) (ReplayFast.packedGroup 6 0x5ec0e5819700aa064c922819c832705ec02a9359029a064a0e5d25102f70534005817b029a072c02a840903ab025c00781d48397002c0a6817b08ce053404b9275054d05360cb80550c7a126c0a6807f090201040de925102da06740cd829f0e8a4de49bf82c9264106f602093490c7a126c03f848126ca148c0cd937926fe20341d8419b896a05e20b6c63d093601fc0b6848082eb18f424d807f09024ad40b6c5512801053602a849b0c7a065c0ba819b029a05b41128125112e0e3415a9281070a06f4a0083a105a619ec29e81ca837b0e3413e81bc856b18f40bc84b30d7a0c6213ec2bf02460e3431e849b26ca50041d081ab052a452c1d8858b0b0e1af20dec2bf024618f424d93652642197c14a927d0bc20dd435e88b911c60f640de850911b1089631e8409036e13b4233823f09660c643ad88d7113a236c27c88e282db065c0dc8175029a066c9a4812502da25f404b827c8397089431e82d30bae479c1c141ab8f2a2d6c2c6858705a6478c36786bc834f1dcc240416d834e06ac0b6419985c60b9c15a930482eb4aec02a819726920b04092849b0c7a06e40ba819903961094a0083a123c60ac624083b70a4e073c32f41cb893618f41c682bb0e720ac400a82c30592452c21e82bd0aaa072a164c58b10be4c7a161c46126fe15549af42b1893618f424083b7056214942a984e109e10aee15f81230c7a126c9b2865f0bc2179c9108563085a44ea0bac055093618f415d874f0cbe0e842c5885f044a05d2160c49b04690af616082d70bad0ac624d863d09020edc09f855323564d7a112c09f2401073e2c58775027e0cc48d24197839e4bd402a81cf032e002c11280fba50603ea112c22500aa073c0cb808126b21024276939f036e196c18c82af813e002c87390eb05de4362112d2d9039d03ee04f80fa8327027c0c941cf832e002c0bd800f039e065c066809703ab002c7578eb505de3a820e7c09700aa065c0058ab512e6073c04f8e8a8347025c0d1417b812e05ea0e6c09921cd065e04080550c7a126c9b284810a6214a40cb8379039a4d24020884b01e605e421e937f0df624220bcc31d0f121342079c63d0102126c240853324be02cc0bc88bd01e5073604b805524be18f4040849b0902146c9a482250136025c24d84a90742115c1fd8d3881e724e41f580f28187026c0614197813e065a0dbc4ed047e179c268419780aa065c0db9283211506de14f9390832f4d240cb81b70136025c69b41b780aa18f4040849b090214c49b2925f024621bc966809b074207520cbd34900aa18f4040849b090214a40e680550c7a020424d84810a5214c49b2812310de4b3404b8e8480ab027c02a41378936109436a852b0eda16ec71b85930b2a12e4225924a81cb026469e40738db60392028c17f00a10156005805500e60abc09b80fb0327002c95a92f1028a064c7fb83c521b24f2c0e390ea826f015403982af026e480498e864305aa12842918cfd25b206dc08b85b526f245740cb92250dae228c29588310e0616da09bc055055e45a403982af0562015415e89b70372049409b82c903560b0c2e083f3084a261a164c09b1b950b0e2d281ab131d0af615792d900a90ac602a82af093604620cbc197275e4b4c2b142af80e6025c457805500e6025c0058e8b093632449008cfd047e119c11e84a680e7015495d82af00e60154374888500c24d5c09292d903721b7c04d800b1bea36bc6ea8d75035617ea157c07300aa025c00582af279605ea157c00b054e25cc0bd42a780163ad40d58e2b021205ec75a823f08ce03341a68ea108b21354495886514fd01a626a86f500d10936348836880e701540399169269201540398125093612ac95d8235110a010492883a1029e4bbc2ab81b926f206cc270824d04fe0a16084810d1acd09fe4c9898b09de2632126c1a703563f92039d34900e507ce26a806880e7015403981f308ae23b20f9c07300aa4fdc03981f300aa025c00c8237813634fc69c8d2d0a420fea0f9d2bb00a901ce0f98072843708dc10d4073812e09f40928055049a01cc2309275037221c44c44073812e0154039895284fb04240868d2a849b093403989532576086e24d80810a521204322821b08c21294202823d26fe4e1400980470366114449b88dd09c509360398953046f4efc24d80810a5212043218461080a045c207937f086a1d3402381b280e7126c95d8073044b026c69f4073903a135404d883b046a34ac6a288510212106202ac00b00e601548739349044901560398055044a09349a480fc844b01cc32341d988be1a441a041d59b960bbc6e240fb8136373a078c041024214ec9bf405580e6480467e809700163a2c45780f101f63a1c1778e8100aa08da07dccfd192213b411f86dd0992119c16a8e37247e0a9484c93fd0ea218ac2758e8081e313b411f86dd097e1764233800b1d16126c74484830b52480467e807b01e204b49ff84d1037a12d41e484811d0218d4215848f25ba3a1c71b82a5213211ac42e88810d221932039c09700e603ec005810326923aba07dc073012e03ea0dfc4c502be04240ea40fb81f6040e0308885018d03ee00593490f1a119c7508459061a1f2c75a407380e616b2016c691005901ce1e68097037e126c2d48073110a018489d8041024a022c8aa83a10956115c0a282930446))) (q (q (ReplayFast.packedGroup 6 0x34d46318c6708c21b9c6a285a30dea016c698826f0bbe095457a915715dd016e23086e70936011c90d80bf0bca4dfc4ac811680b3126c233823f11364ee48678eb1193a1bd402c8e9b069a10c202cc03b25a202dc1e440558002064c02a849b269212a444d83a10956016404a8dbc80b3115c04a808f008a4ff402d8059107202ac6d38de1264a177c348837e80b314742cd84830a6e000403d81ab00b2013c5868113034a18d49248da31b8614cc0e7802c80b301646f0405b8a6e000402d8db701574f946bc405b810205c405981ab122a1e4c23d8533027e22f42e984e9048e0c0c934805a811f359c2418169100636da039c459100501560c9853700020afc091849b269212a444d83a10956115c4e280ab011e328c75b920f0e4e1a4408a8e2727fa01cc62c81050eae076402a8e64835702040b880b306d64ce484a91de822b14dc05e84c5022a04b444e909518b1023e00083a1093612a422b819311364d2415f80ab00f6271424982310102066404793fd035507568ba922c835702042418e71060e135431a84811cfa14c437a869109c230ba047c08f0906388c71683071daa1bd43488635107a07cc24087c300be229c09f4199811e13140858199127a3a8a055c9c5090600040e0807b1a7e31846328d451a72207408988370c7218ec05588570fd213041cf419984ce0e7a0c9c00103264d248e08872832f116410641938002126c9a491c10952226c7558d3d074212ac22b8eb10926012c74d859b041a1bd476a8e3d03e620ec082810b10a2389409a80452361061e0409313029b03ec321811680ef168c03b407392d631643ab93390ea2061c84a807282431f448a9822c822b307c48e8c1c81871a44189405588220a3408a81988033061c18540018016000402a902e800300040a69283008201fc0cb863d09364d9404e916324a250041fe81230032497c0de889705a604dc087880b23da0e3484c856503c900660cb809d024600041d0863d0936053403f84812506117c9b2801901864bd4437819b26f1046631e849b00fe1204020936508c204849bf84a50aea21bc067819a8003053408c9349003201540c98197009606ac82f809d207a2214030916324a2407411481f71f0a256c149814500c6131485187cd05fa00020d5c19700aa04640a68019204a07540d5849b00c2458c25582930b3640a48098f772046095c26281fb10b6136a0eac14d110a01540cb81ab813a40820cbc0552692363a0c9c45909ed016637a872700b105369a4814c83031bd434889ce829b01540a68e488233118489d406f9b42042c7c440598d22316200cc0550016006402c81930a4612642da81190546367c7c3804b030201bc44292d926ae407c7e4904708be25520c9c01922d2015402c800b20c6064c6cf8f8700324b6412792511f92117c82881450e8d064e02c805500163e1c00c92f1256a0f147e4814520a203de05784590e5501be04e903e80b34aec00c81a3003245a402a819300ba049400c80f725b2016422f806f00aa3f2400c925100aa05140cb872b013a02bc7bc4197813a40d202cc49b00ba118420286e700b2065c1908cf9024609cc22f869511e103de24d81930032010402a888525b244ec1279251046a3f240dc8457095605140a7859b0aae4de40d984e101ee01547e4805d024a0cfc29086c504fe042c7be41a382da49420c9c01922d2006402a934918da31bc6cd81251ac64b647e480af032e365430a8192832f126c020807f08c204849bf86e722ae131c08b823d134e173c0eb4193a4a61caa07bcf830e8e413200cc00b00aa006472c80f7012a367a07bd3cb0016015400c90630016015400c8467047e03dc25f905108b2207441d8851026a4fc4832413588b204d200cc0192692053604a80551b1d01be04e903a803301549a48d2f08be4aec02a80191f924d2469781b91caa0cfc290814d1c9e01bc362414d9a5e4fdc23081251c32042c4c4401989360fdc02a93491a5e1adc72a845f00323864085849b01f618f410d8e4f1daa135441d823510a2106472d40fb810214a424040c380aa3f2481d9035067e1484586806f8b36500202ac00b00aa030c03780fb0186068c037c14d00aa030c0c9819726b201bc23384a909320aba0cbc0c303261a0c0ea419392e60532061d401044a015431e849b26ca05342da85bb05be030c03f819100c20b5416987550bae092c990865f042e49f2061c055044a16ec0a685b52692126c31e81970326160489d824b0cf6118429e85fd2296197c3ca82950185064e2dd838d008a16d424d863d24ce09f48a584390cbe09242308193041206aa13ec5e124ce008402282df0c7a126c9b2913b074210b42dc876f0b0e12f49de913c83270a541d9819323c509260bd819e844b4d2402a814d032e0894122d401019f126c31e807f09024d943a586cd00c200f412486fb16b6223c43b80cf048a091c8d242498c7a126c9b2874b0b920b7c03f848100c211849fa8059099214d444787330bae0adc48d83db0f71091633d867f0b2e223c124824510ee009a11bd35f08c20b7c31e849b26ca24fc26685e1244215743a182c8844b065c9a4913b0742115c04b82368187027c06141cb91b2236c27788e28327126c31e85830b1a120445f85d682f718f48a583bd0cbd05360a6817b0326015400580fa8327) (ReplayFast.packedGroup 6 0x156000802d0c7a126c01185c30b7a171c00b846108ce019c0788457010201540478d6f0166038404e8d391a7e4f9469640e19c6a3a049f28e86802f005c89d40af893618f408b40178b8e16f431e849b090204fc2e184610592005c0bd879516b617f4198931e802f18f424d85c30b7a171c24084610592452c070813f0ba6119c99c80af002d03860ef83b3004d02be0cd9273244610bc43b83b90e0a091c07a80e0802f019c2e385bd0936118431e82c92296039423385c323da10f405780170bae092c5ad86cd23ca04ea033c5c7093616f4230863d0592452c23385c3251a075414a931f004f1e545ad4023a80244ec0118139010200b400085c70b7a170c2cd863d0cbe126c22b846108ce10b42c5885f0eea1ac4270806703da24c4013909880cf020400a80210002072c08e815501d2038c0338931004f02640134155813202748e28d2a804704e40408021005a00042e385bd0b86166c31e865f0bd64c8424d9353074244ec0ea82950b16115c21687750d621384011871f03da24c401380951bc237dc1068d8a804f3a8c75b820d1c89008e0408023002a006c01384bb039504e601680010b8e16f431e81298cbe126c1d081178b16217c39e40bfa71a126c9978cb50d92061403f863d26723dc48dc88bd034e452ca08817327920a5c00b80f1027602bc1f580be807f00fc1c641158002500431e85c7043903c63b083da81cb0c3c3d585d6817f23a42eb40b3812a20e2047d0990132023a057d31f11560ccc191812903e1023e04e8d44804f068404084810272009a02ac055013a039202ac9231d0900fe39f849b0c7a1e9438185d704964fba016c0010d92000402a849b0156226c024818520660e840168041282200fc04781ba815740cc0c2870d22c64944276846723de087c3cb408fa066226c06d875724a2126c03f88852692432c25581d503da1cf40f24049913a455c9bc403fa22e447c80390fd0b46065a016c0010d92012402a803f0002061406d818f206603c4928849b04461c340209411011e4de42558001113622741a684bf090605140c2859b03d607b405580af005a35dc7e182f51f6502be057872d05fa2dec4cf84fd16d502be000889b005a4292055c89d097e41a4396846b10ba218405780ab1f1902be3bf8691252902ae6d882631fb1023e241916304ee494424d903301b6088c0c2870d0082504444d807f0bb206cc05691570a6a1204595863503aa12ac39e859b03da0794852872d0caa21fc8a882010fee3dd2024c0010d92015401f8001030a036c81980f124a2126c111870d0082504444d808f26f20d3c9ff889d095622a4000859b03da01240f28775066245d40e2408f80aa0004819803f030a1c3407888a924a2126c06d82230082504444d807f22ae2cac0ea84ab0e7a166c0f681e50093446c805820d220100fe02a800111360614442803f22da16ac9d89411127609dc0a280bf011e02cc08a80490d92147c0578f971f3602ac2d181ad05da3e4a057c51f0e5a120c26280af0a92217442a88610ff6224486383f10d26169c4b040498e5a00040c28f671fd213141f886930b4e1bd40249210822b120c85287270d26169c7ee851f0a8e0d7c42c84670fe236d41c38f90816700040c290990b8a169c7ed851f1f1e1a44131835f08ce36ca047c7570002424484f808f27a202746dd408f8002430439483f1217a168c37a8c4303da2f7202dc10b03b1015602a80598d92000202ac05500b2243c02c809500b201541d0845f1d3e016476a883b10a2135402a80012382226c7568ebb27ca106409a8e41020a042c25f87fd1c51016602a8059269237ca02cc05500b2000402d808f02de19bc26a800109da119c11f889b22ae0d3404c85892131023e341866e80b735042768467047e1a0c44d9157069a3a7c2c78eba80b3124c24d80012692470444d84a9095635046f683a11bf2115c2cd851d1bba1bd440e820d05da013c0f988371b0e069408288570fbe428c208921480ab023c02c80550166026400090d508b21c5424d846722de226c02990e321321bd4393805a8167016404c80b280a700ec233916f0e1a4f54279811b07a201d400d805304da12041a992930d9902ce047805900aa025400081230926226c84c85a301664d8c6e28c7709aa1a4437a8459269a07cc1068837107a20ec0828d7b10ae218443381151b921c9c15981e10f4605140d283ec822b126c2e181868167000444d90990936119c11f916f277212fc1a680b301770e7c42c8849026a4232059c8cd0862434a047c0590132023a055c461008e486c9bf85d9097e0bca047c059012a01543418db280b3015402c8e8726920b3a02cc05500b2023c9a480ab01762714459859d0926000469a90991d02066437a881d041a387c0f988371c6a0114082885702e202cc3d480e28157226c000408f80b2126c02a800108c2501c3418d33013a14dc84c82a508be1bd402d826f011e2b7448e8ada80b702fc90d882b180e17b423e40598936015400080591d563a1c8b782ce80b30154000805900b602ac2a088b30936015400085c30582027400081231922426474081870b46083471a40ab8002016402d80ab0a81044e44e9157270902ae9fc8000811f09640aa405b8936000469e8c6718c6170c0c38d2d00b622cc69c820d0b46226c6a2405b8b86)) (q (ReplayFast.packedGroup 6 0x36e2071c0011ce5038600080e101c6027c81340e3910a01ce000908e80b30004039805881c30004728809b269234ea06ad37307fd030e31e936510dd02ce0ce89d6811f05fc95a40898002025c813407784b209546d440738002027c0a540658002016637b90368097064401e8089053a03ca016c3f50d2626844c189d1076a25a2011c001013e436a00ec0011bcd006604c800b8002025c81b4001805a0254016804b011e016400e804b00ca011401680230002002c233823f27a2046c1e884bf00ea498c00d825b00320264875907b21ce17e48454059809601940168973011d0076025801d005a008c0058ab50132373a025c3a1009601640008065003a0e841d582bf0246012c36482df005a008c0058c851bbe37d43cd8daf1bde11642ce851d27ca2c346fd8d89034a1e140b8891712ee37542f08295262901660008065003a0eac15f81230d9200b4011800b26a613b411f84770bc20164059845900ed0166233800100ca00748c793fd0d9208fc1a684ed0bc24d4c23b83ab057e048c01680230016016403b90c5004600040328467231e1b249fe84d500e501de25f8d132206420498685f901ba43c2032c02d012a01940168077011d02b62e384a480ef01dc22c8001004619dc061802c80ef00049e88023005a002c070800b004600b400e8ab5000219dc9e88467231e08fc1a693b900ee01640568485116e03c2056d0d91f62420413d910280ef119c000918f27724f44011802d0016170c04c90eb00ee4262032c04b003a00041d086c9005a008c00580ad1aea37d46ef84d508b24d3430988371b12215c06a80651bdd03566d78d750b860f1c0bb85290d8637542d780d50e9224740b382fd1bf60e2450740ad8742008c00580ad08b242ba059c45921fd02b600084670d92008c8c793b90742002c857807309aa4312039c23f069a119c226822117d1016688c90ff114a4482025c01d00020e8415f81230d92008c0058ab501d64a0407c8df51bbe115c25f8dfb103a4b8c09a402d804600040058073009606142ea80730046002c000804b030a007422f8ca719520b7c022802d00ba1b241d080431d6a038c750879b09aa4f9441d8ebd1c86214420c87b70269012e039804b003a008c000800b00b24a0c020808d01b6504422f809d1f4e41ec845836f1fed0166016800b004638ac26280730216000436483a11d6a3a842ce84d51daa116c2fb402d803a008c000800b005a06146548ca71d5e170c26688ed127e062491888250cb100b6039801d000200b4941903300b100b6011800100163abc71593f90b863a8401683651d6900b6039804b00460004005802d0ba901ce0118001001602b40c28d430cee119c11f93d1231e0d3444e8072815b002c0118dc1015a14dc0058001004619dc233823f27a2463c1a6889d025a1dc403980db24a24f24256927303da07948928fc722120f8480840739d4201cc75a40ad8016000401180ad030a350c4b98eae815b008c000800b015a4f446a190331bdd02b60058001004602b40728def1d5e3ef492893c9028a02ca072c5c32066350c233823f231e227407240ad8f1a4fe46f7407389aa162475e40598046002c039401d8046002c8648059003901ce04e90e6803b000400e8041282206140058023015a24ec0398fc11f623dcc44a8fbc80e70074020800101160514a088023015a24ec0598023001643142418023001601cc85740b38046002c88c90ff01ee4022056c0410125007608a8095003a008c0058dc0803f0114230849727ea1bfc00f87788127015c17f402d88be00ac0858ca70ace3b5426a883b107e21443e9841900c63af412b80f91cd10076011800b015a11fc05680930016000401193d109da119c11f84bf0cee0d34074802d01661b7415480f10572026400e40b38bb23ad47158e971d163abc08d828105e601d475e91850b8e269a049c0010016008c07480ad005a02cc01680ad01d2000401193d108ce0aa404980f18046002c07a40b388ce4f44715811b24c620bc154402d815a008c005847f01d202b400093d100460aa411f80e9015a12fc000846727a2008c33b800b00f6045405985c7094e1224078842b005a43140b48487023902ce11f84ed0dba00042338ff30e0612fc9e880230cee002c254848901c2121c011800b00f603c421580b302d204763d692dd05062592059c0b322410456011800b1cf502b6074846700024f440118677001604540568d27223a441c8918fc504f216740cb900e815b002c000802301d20afc0918467231e19dc9e8823f069a13b408e875702521c3408d93b906ba02b44d384070ee2166c0f28ebd2242449484490a50a3a0482094c467231e19dc276826503ea26f208ec00b0002008c074811508ce463c11f84ed0822047438693ed11f64ee40568b1f212a0794866411d84823e6208ac4670cee13b405e870d274606c207ac0991f4d03c601180c38016030a074c423000103967508eb51d7a116403b40e38046002c750881d1d69038604c90ea8187026486c40b388b2030a047c0230016026404a8dce805b008c00581cc80470004016863d0936008c03f86c9196a02fc0944055815e197a011c02d022a008ca0040278d5e1c445ad4023a27600b40008023002e00542e385bd0b86126c31e8461059210f436c802702f60152013c7a7004d) (ReplayFast.packedGroup 6 0xd0c45688b11032201c0ed81af167e07040e183551475026e4e8877d139d026604c89cf0c3a272204cc00107ae14445ba8c4d18b20d0c11d88ad1162206440381db035e2cfc0e081c3039228ec1aa8bd6812f01ec0458c031356143c20a80970d461b745fb860517f647743104097869a16142bf8945236a0cdc197834d09661bc493a84d1008a12040808439232e17340ff82150c02189a045c1e70f8a2fa203dc9b500f6300c28489aa80f7141428389ce80ef316c602851113a501ce00c92750cd203340008f291e5a19a40be8f2680cb0004795405980023cf42768467047e19a42f993a300b216ec3438f5080b300047ab889d255901260008d58804713549cb83008033000478d40078c0214bc0984001804601640248019000e00040ee90b88047008c02c80490032001c0008151221d008e04580190002008c04d81031bc5008e00c802280b3022c032811f00b2006400381dd00ee4d64039407780ee01940008019000e077404b805980ca006400381dd00b2019408f808b000201dc6f49059031a027203bc065023e068c045405980ca047c0458175244e40bc02c806580ca047c0458019000e00046f193592692436c887809f02a1019604d80190002019403b910f011603c408f40778032000482940658032001c0a840598032001c0ee404f85f60e6a012c6370d0a102a00cc01901160004012804f00c2026400c81c10116013c03080d8809f006403d80c7009216b404580c70082126c03d80590032070403f8537000218f40de928326ca1204137819b26fe4de437d80af25c201943a2806d037201dc02780b2818f006403d80250002025e04d8de880f7022c29b8103004a0064039c09f00024d2487040258a6e022c012812f0032070405b80010032027c84740258002025c84780252506022a012c09700320004071802521be17a404585370205009602c808b0a6e000401290770206000402c845300310096039863709060064045800100f64e5484e828701ca031c2d080250136037c3d740c78116018402c80190a6e0004063809b1bc9039600c808b0cd2070429b80d281c7025c00c81c1011614dc0008fef016f01841384099813e438202cc08b110a0064000808d00b2012404f90de80b314dc0458019038201640468885013101660458885003207041098058813303f402c4097813e0062027c16502be3ea200cc08b0a6e000404b8649009202dc02780190132147482a80d3206e0ab49f384570f9502660008097016e013c03d848f0c9200642f986850856120c024808b0a6e0e4c40f8d97055a026407e404f811603dc0278457068a18dc241800100f601048b18439282209dc2ec834710f238bc1cb80e4809f022c02784830002449c41b887b01c61cb406d909c81c71a1431b924c816f00041d090a6812f000405b8097074243da04bc0b7012e022c29b800101c64164676904926920462071c08b0a6e00040c280e301e30e8405540e3841643e204ec09d21c102de04b811f087e022c0009283016e416406cd34900b102de0458001217202ae0c2807f017e126c31e81bd1136045c32f4097812e047c2f9843f0002409c0459283008219a429b8001030a0f7c15c908f0d1a0ab45a740978cd2022c29b8001012e02ac0c2820b214d02ae6778ced209206d427f4099830a018481b40978cd2022c29b800121ee346c82b818509fd024642a887923920d9c1cf408b800e038a044c467231d001e003809680171184022808b16a5001e0008007269242e2003c007092a002c000808925a208fc233897327a212fc8c7809104f23f8485990b52176055c28f81ad090a167c2a192ed01550246233918f0cd213b49d193d10dda346468e88c11a1d001e00380011f290066000905700924162005c0190016000404c80f28017001c000856701323e7c23384ed00161a0c08d90d100ea090c9a490e1231e12b40489098815714742bd4097800202aa04ac2950e0247543fc406b8b8608da009c6ff09ba118415f8123016e004c26f8b1d002a125c202806b01b24e12003c0970002001c81340918d1617cc4608b1f07322a7c0488b4e800f025400340e58a3e400200ec6370d0a106a003c0f108ce007400380f1269200041a2918f0d06039427685e7274642d40a490ba81cb001c07884a908ee198c00080bd26920d148c784ad0b8603d423c93b9156a08fc01d81b7096e03940f780750ad60d6412d40f58ee21ac40db401d81e24d2400090b8800f00740248007000204746f4401d800e000408a801c800f047c07a80f1090e19a4000807b000e119c34c8677013203cc86d90d10a3a08ba003c467000d03d622b80f101ea047408f80078c6e125415f8123017a000427693d1047e00ec2ec86dd0d321c34268825f096e1004003909d0d0a2282003c487000220cc20182ab216a001c7f0411f800242da08ec00101ee04569a4911481ef000402490b881eb000404c908e81e74f4486e40f1800236e2075c0310512177c08f808681d3042c22d88431da903860a381a912f901260248001269202ae04a8db88117132421b40498c92000405580e10936038c03f80410c3e022c44d90331656088c02486c926920754255873d03da03960f290ba80a7126c9e8805281c3000481380012692026c6dc40ab8c920004070849b01c602ac4428073013a)))) (q (q (q (ReplayFast.packedGroup 6 0x71408c80cf032609bc0e682530b3a052440288688107007c0cd91690361007e941801e806b01fc0db401fa2c6063c00f81c10106054414e81db006a007c0c280b7068a118406240b7806a007c0c280b7196a125c062c131030e06244a1812e816f00d405b8461027204c40ba8189102204ba05bc035003e19a415c829d24a212b413781ed058900d614e81db053e0a74334836103fe007c01a8537030a119c2bc8189025e061c2f9845905fa0f7c5b2401f803e063423380b725ea12a424c8175003e4ad40a2866906c2062410d81c7025d02de14e81db003e0a7414f8579031e4ad406984a9095a11dc33482b903fe0fbc05b86d50f6644bc32f841f00e902de05b80c481a7063c00f866906c20a7c21283f303fe06240c382550be60bf455d827516bd03165b082c7168102de17e8186811f14dc134401f853a007c090807d83ae077a038d08b014e077200fc01f0392093c1d0814b135a092a019c0a70261007e09880a70319002600f8009014e00cc0984009831e01840c3801f038201c429b808f03fe007c334803300e201f40988107038214dc324800901a605d2004d38710aa216400487f1018901f600f8071006601f405b93b103ad02de29b81c1011e4ec40ef408f80c24e54138407d803e070403885370c6e1924334807d011e07640ef916304ee034c07b86850d59023e442818e80fb00cc09880a7003f007c02094110319007e038801f043614dc047807d01b607fa047c0b7039101f6038872d090618dc8b1827700fa1a14329407d80e2056439680410a3e01f4241887910fe38bc8a88549097e4dfc0c4401f80e214dc0198669003e08347e48209030a036c110934310f220d41a484ff0415007e04780f500e2147c241807d006607341c98149013e007c29b866909fd03d6019813100e2054c00f851f00fa120c29b86690726036c07a825d097e1314020937f03dd03d607a84ff0331023e00f80710a3e01f4241803302760e4c1d081fa803f0614038848300fa00cc0e6851f07260524334807f003e11843e54073814e0192019c083273e01cc147803302a201849cf828f0c9214dc3864073811e119c8b285d90eca12fc95a8145273e09dc31b807f020601cc84584830e5a195443f91510a9211ac28f851d0b360844113817a8207119c3e5846722ca17649cf827700e2050443f915109061d9425f92b5028a04bc930817480e3020c0388150811f4ad49cf829903160634019c07108ce45942ec8765097e4ad40a2939f04ee19a41b08637090600cc0a0887f22a244dc0478111269e132403a860d04864614007817d09b205fa047c5370c9216c2019c5370206120c233939f04ee092c0ef85a90f5e422c0479381042200cc116407180e200620ebc0a703ad00360908185039d0026241800d00123a52149c283031d000600092e4851b00044d9428780021e2a140c001098509fe000833a84fb000479b427b80024a62139c001199109b60008cc484cf0004774426380023572130c0011ea5097e0008f4084b70004797425980023bea127c0011aa1092e0008f2884930004769424780023b3211dc0011d9d08c60008ebe845f0004760422d80023b1a114c001195908960008f428447000479c422180023b7210dc0011db1085e0008ee68423000476d420d80023522105c0011dbd08260008cae8403000477241ff80023c520fdc0011d9107d60008cb883e300046aa41ef80023cea0f5c0011e79079e0008cba83bf000478141dd8002354a0edc0011e0107660008f0483af00046a641d580023c220e7c0011d8507360008d4a8397000477f41c980023bba0e2c0011de9070e0008f46837700047ab41b7800238120d8c0011da106be0008eca835b00047ad41ab80023cc20d4c0011ec5069e0008f208347000477e41a180023d320cdc0011ea906660008f32832f0004778419380023bda0c7c0011e2506360008eec8313000478b418780023b120bfc0011e9105f60008f3e82f70004796417780023be20bac0011e3905ce0008d5a82e300047a8416f80023d620aac0011eb9052e0008f2682930004779414780023d1209fc0011ebd04ee0008d468273000479141318002353a097c0011e3104b60008f0e82530004786412180023baa08fc0011e2104760008f06822b00047a5410180023d8207fc0011e3d03f60008d5681ef000478540f5800232da079c0011e9d03b60008c6881cb000466640e38002331a06fc001197d03660008cb2818f000466840c18002333a059c0011995027e0008cb0813b000465e4099939e2dd40608c1c806716a40848033012f13141d1402f84c21f5441a87dd1116220401781670516121c22c80790c6e19d424685f315ae1a1471783471916110c47c86730e1612c42ed85dd07aa493a043c0790906021c24584d50906167428e87d50fb621141cb915103c215dc31c863b24c20acc2a383d704224c9a03bc07b011646d41a6833701fe025c04c809d082a01dc059851112d6027c18840b3811601ec8da80ff012e02641a6809d082a01dc4e788c50c52266404fc337096649d42688045020210e410a81fe813b142c28689ce81332a84288899080ef01ec045834d0b0e01dc37086d90dba1a8c04b8567236a0cdc199832701da0f5c04c877f013614445ba8c4d18b21c2404e87670cd21804303409d8002) (ReplayFast.packedGroup 6 0x1d7c04c86f502fd00fe0798943023d00be25f802f01e6047c4a18248805f0d2441d8851107a1f0c2f9868b025e04d437a805704ae18c2012c003003100761d08131014602840418003034e00bc0b8819304c201940e181eb003a112401281bb05561d74182402f8262028c0148083034e02b42e1802f04be05f40a581ef0c6e1a1401f826b028d00fe2e1841d06a20eac0cc81fb0516059c47c872505d500be09881a7010602b407f842b026200a403c804d034e0d2441f80a9107a222c22e848d0b86028c0418637090e1a14012820f0dca146c017808d049645c41ee80c5045900be0d38131069220f444586750556121c03c845d009a083c28d8637091a1a1437280250c5a10ac014883f01521f4c2e180a1010645c405b817f00ae08ec01784db120e00fa05bc5730ad215c448840ad814201e40bb8259038a052431b84870d0a080c00e84d5004a072c2b985691251020e364818d0262034c0414003800604c406981b7014205d4049c6c9031902460bf80858b7603ca02bc0f70d92048201fd0a10d92065a001c0d3036e04c405181a70a3a010c31b80d3036e121409880790006092c10183a10295000e24280790246015c01f81d505121a142ef825700061c1a01fc68500f218dc28e84850406167402b8491010a1d7c01f84610dfe1454048408580ae01e431b851d090a080c01f846108be02144a3834a810b118405080850512047c8c78120810b21e42b386490f5a1c1c2ef8093008a073a01fc48500f2047414485df04ae00fc001c0031d2a21e202bc51d0ace18dc242807900ae02b41018085028e028407c8148810b01e428e8485015a1a1404240ad872607ba042c75f0b3e1c9c37a87a1116a215c43d80850565010e021813101a603840db409581420712021c131034e034c0db8079090a03fc021851d015a02dc04a8461031102de248842b069220dc0978841028618d435f8138812b03fc0568131034e034c0db8295025e117c050818d012a463c3fc84110e020fa409c9161118502b609880d3036e069c05b80db03b607fc3e887d5106a0d240c4849708c202b406840db81fe010c06981b7090a04c403c80db0c6a44e414880e18146063a06dc51d062a04bc1018188816f04e402180d3036e02dc0ed878503fd02de021851d01fe069c0988315025e050c0c4404381fe034c0db81a702620e8405b80db01c609b40bf80a3069202840bd883f02ee1f4c07082910bd6010c0239281265608ec07c889d09a60742070c131034e034c0db83a1016e036c051817b014205dc1a488370fae03dc3e890a1052a104433640db89321b2405183490be6117441b883d107e1fbc3e187d3014207140e480db0242095c4a081cb0d16200206dc09f01b200a4021822f02d2042c26d825105f102de05b817c81a7069c004800d01fd033e8b481b68193028409840b9881e060c3a6875301724b548c540c5805e422a045c081045501ee045834d00f5002e05b800d0a6e1264062935301da002c0f840c5816e1b2405fc00d036e02f4052824f0f1a052a05ec1cd0f1a052205bc071001a06dc29b86c9024602cc005801381420722005c4610f92044c37f84dd093210143648013008a0b7c00584392546037440587c70472067c47088d70c46238a059c00d036e02ae05081488137028c12d408da13206ac3af817a80df01740378107021a3eea037c06f20b5020e05081b680ff10ac24592dc80fb1d0c2e1918f095611d4a01842d072101562e191f2802f18f4a00889b0742005c02a403da70200f403082a122a901ce3bd87270d221bd437e823280e3003405181b680bf01242ce812e80971b1c07e4049893205d201fc2250dc60472011c48b0045007e00f805f0136274a00fcb09160a1df4583400d803e126c03f863d090200fc29880fb001a02f40bc8041003e126c03f863d090200fc298853326ca01249bc937f0df64b7a01fc03f0d9206340248131001a007c44f803f0d9202f403f863d263a067495880a7031d00fe44f8049001a02f402581c100e600fc95992b1253e01f40e081b9017a01c40ae82fd13b6020c9ba88ee81070704092403f8096070403981b9113e007c31e8049001a02f48a58661052e00fc092807d0106077411090a1020e0382041c1c10372057417e80c900da276a039c89f003e003405e816d0339012e00f863d0096197c05f818c8097012c00f849b00fe18f424085250a4e4d9402092df1276027a025c01f093601fc31e848100961c6c1d0858a8097007c24d807f0c7a1204911801f00824dfc055818c803f007c0d34049803e4d240d3403f8c7a0a7c14e935d253e197a006c04b269200fc025807f0c7a003498e86c9048e064c024806100e5003601f800d047645a40b8403f8096003401f823b00c206140bd81772692029c0b9403f80961b2492f807f093614dc31e848125064d2402081bd03220b7c09b82070c7a0c6424d880b26ca0ec435d865f0f2a00fc2dd93168097003400f81ad0362007c0c281a300c206ac03f80b301ca45cc0538262801b007c00680e5036202cc0419283032206140d581b50342088c0d1822502ca029c0e3826304fe4ad2006c00d011a159c0e0804b26920912046c00d25064d2411680a70275003600680f1045d003631e807f093612049b2856700c2061402581c9013e02343a59349001a)) (q (ReplayFast.packedGroup 6 0x1411f801504b2046c03a8251008a00ac016810125a2097c27685d90d9205bc12d8053027e1a3c102402f8136006e00d80e10261006e0158015003600bc16581c8805f08fc25f84ed08ce0014364811b25a201d401780bb02f500be12885d90506499434982f310fa05f442784592479006e27685d9000a08fc26784670056005424280790a6e00bc84c81cb05061b2408d92d107a2055403a9263028e0d3400d851d0856122c26a92fb0352126c029847d105e087c2cc8b2c805f08fc233802b000a011400a802d039200140228467047e0b2c016c0050d92046c96885c700ea498c1a680e7134d00ae00a848500f200140e2811504961b24141817f0a3a012c9688467047e13b40f784bf0bb210ac24582f325f603cca0381a0802b02940c7400f8a36147428f848101020802003c0cf000b001400a8018800b001c04980050262003c0034005800e126405080a7036e003499184a908ae0a1c0c3802b005a040408a825b098a22142728129109a214c12b87ef0fa60014031402d814e02840db80072646061c0af8365050e017436484990952049422b800d005e00b40df9098805f120c05081b7000e4c8c0c3802b06ca0a1c24c84a908ae166c2b388850072024408f802f019649440288266807306fc097402d8b761b2404281150e4e00b41254007802a001c00c4035874207aa003c007030e4d24097913b08c205d409880e90311002614980fe800f05d400180cd025e08fc1a6803b08ce00540d3800703f613541ef92aa800f069c004812f000608fc00a84ed0dba134425b80cd069a4ffc01d8467000e00d40db882d001a503c12f4007800600e427680cd047e0d3425f803b08ce01e424280070312498442a88450922167428e842b09aa01fc4ca85770ce230aa004c009034d00e60a28169256a06da004c483025e167428e8003047e005427686dd09a212dc25a80cd001206dc03c8039028a05a40ab81fb0462192c09e8863034a078201cc009036e01e431b8483000608fc09784bf019a01fc0c440258146004a00fc59b00be129a00ac039002a4d240984015803e020495d805d002a06bc01281252486071403681071175005600f80350072005405091c1045d005601c805d003e00d400a849b0216009409280a1046a072c0a786f5118d007e1d080390936007c276813100ca170c02081e703ea01bc0a4404180ca170c00f84ed0262015401c845d008201f404a8068808313b4098804d0b82170c2cd803909364aec020804701b2027c4af805a808f13b409885c10b36126c023826d01c601be11e80a100d34de40db404789da04c4085804d0936122c26a80a1074e07cc05381b70dea0a340919379018e0532020c131009a08ec117824909160a140344025a38200e200fc055074201942e185c122ae009411f813100821bec00f40418742010402381b7012a02ac02680a100b708bc09081cb00b6096200fc3a100ca4aec01c85c122ae009411f81310106170c2cd8055093610dc22b81170c8a190c046812f012e023c00f806f0ab24894969889924a202e410a85d3036e193c05080ef045d007e03283a1257600e42e09157004a10dc22b823f0262020c2e1859b00aa126c04b808f00de139c2708899066606cc10a82190e7a458c0db80a103960964348801e811f07ec0a3808f04bd025e11d816f02aa023e085818080df04c402683690916135476a883b107e21443e9808f049201bc26d862503e5023e34881f70831023637880e304e6037c0f3824d018d009601c92bb010617042e1849b098e132c1a6842d0aaa1534219807d09021914321827b08b2009411e80e30452036426a81091349009601c849b25760c8419580c10df6078c21380248107170c24d8125047e487c11e832f0642049a03ec49b013a037c11e4065a80200e202ac3a100724aec02a8467007e18f424d85c10561015624d863d09021b9c9af80af0a9a10d201cc1a700724aec02a80cd0021015603281a7011e0152032c0650106052423381a7047e4aec26581ef02fa16940fd8109011e06dc0ad834d09da4e8c03e867d03de023450b898109f2456c515408d8b8222740a386f50d1628ea03ec1ef00fa02342e08557113a1fcc0a3408d9376308c8ad8611184d020e95d823f069a119c27681a700ca4e8c04680830476503c0d7408d82ee503c0e24083834e023c0db85f3047e132c233815b025e1164955810902d626a42ab915b17de13d45fe407d97ca155c50a4065a06606dc34c84670021015e0068055802206da01fc00d036e5004008402f8b52025a012c1e512621cf200ec331064a0cb419c833705a201d2008c3a1004a007409880a30142020c0d3801102f607240a5824b09223b5441e888b00fa426404685f302861a2c9d54011803a009409880a10106069c008817d03de05242e1932f0d3201f423b803f028e08748e586ca802300740128131014200a403c8083034e10ac026802f02ee03640e2845f09aa3b5431f85f3106e20f409087c32716095c082810b045e0114266893f0bb24e8c31780110a1207e44a78899181d00be00e8025265e11dc2b68025003a01f42e1932f0d3200fc23b821d08ea015422b83ab02620284000802e807f11d42ae842d280500be04181a70262472c9ae802f0abe4c4c0c38349106e1f5c398846d007e1a2c30d840b03d2) (ReplayFast.packedGroup 5 0x4e002800325be02d42f082df25fa12f42c3803e80234d24098801104de000ca00800d036e028c12581df004a095c36485c7002e0e3484c86f5121500460019401001a06dc9a48131000a0b7c24d863d26ca002421f81fd0bd6197c01387550146171c009400b8016484c00d400b825e002421f8003001a06dc22c800b03360164008400b801211640028045087e000c324804308ce08fc005856709aa0d342268be90c1e182c568843b17d5002e0018649008601249a94009800a0024005801527ee089200ac00b003a1b24001800527ee07d4035400b806a000c005849b001a06dc9a48131002a007489d846102fa007c0a5889b09564a340338147023a4c843c282950331007e0388002803b002c9a48131003a44ea00ac13100061b2400a913a803b000c00ac4610165002e0d38009800600340db8649000a19a4004801505be0064021800b00ba119c11f8ab5019a12fc264811d03de079c0fa817d0bf22d4c951819901ba02fa00dc0570005005600486690006192400283a103d607bc021808908ce046c9fe81470d1601da004c669000f000c00681b7000a25cc0084003800a001c00189730022000c8e0818d000e00140048002800f001c001400992e60322001c019000a000c0db8009042600f2004c005000606dc0c2818d0066000c0db800500c2063a001c12f00360024001849b002a0e84364889b031200149fe853702ea04e426a80730d221bd461786a509c1002600a800525a2046c004803700361b24233823f04824d2400f918f097e13cc9fe86ab04f200b4342807a803700543648005008a006c233823f09da1a0c9a4811b231e0d34467825f027e4ff426c401b802a1b240b7859d0a3a121403c80050262000c24d889b074204040b0825f009a3b541018023107618d43ae88510b16495c09a4015802a0964064801504b2058c0028045090a119c11f84ed269212fc09f83ad119e097c22c85f3254e05bc991810122ae4ab200ac005008a005402e846709da4d241d688cf0036068c05e85f30d0a11645fd401b802a13b40048005008a119c9a483ad119e176411f84cf099212fc00f82bf024612140b1801b003a13cc9ea86ab00564c8c045802d009e03ac08f402d825a085c0188289095d00ae00284e101621f941918703185a00ac09681ad1a0e00c414480868057121495380eb01ed00762768005008a119c9a483ad119e08fc267826500ea268c8ad80d68037058c242822501d60474132801d105201d200ac0c90319002600a80050056006c12c86c902de00bc0988467047e13b408d92d100ea097c1a684d5001200b410f849c805b006c017813108ce))) (q (q (ReplayFast.packedGroup 3 0x6dc2429349026200a431e849b001210fc002800f002e0a5400a91ed0cbe12fc392802724e6226c13e8618802b000c00b8295093618f400782bf024600249a48131009a11749b2843f001a06dc00285b910be030c32e875d050200543b4838d015e008400d88d7085a1c7a00dc009000600340cf84ab03da166c49880f30046055200ac0030bc20afc091800d000a4b7c00a8774802f0afc091849b000618f49b28009087e003400293212296009c2dc885f0bc2030c16492df11960056986889b016a067c38f4001857e048c001928d00124d2424d863d26ca10fc00681b704ee4c848a580270b72217c00988cb0001) (ReplayFast.packedGroup 2 0x2e00284cd12e6011417b82f1065e0c8489e936d02550006005801900124d2424d80030c7a4d9421f8011057e048c000913b001a0a6c14a914b002616e2006c003001a1b2444b925f093618f49b28005033e003c087842d00421c7a007c0030c7a126c004843f000a47b432f802724e500060008003001a)) (q (ReplayFast.packedGroup 1 0x4d940059221090200844768457001210fc42f85b9099a011407d823700d6170443a838d03a6065400680d51261003600480f302aa099c0e581332149) (ReplayFast.packedGroup 0 0x800700024aec24d80030c7a001416f893f0bc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28031 : (runProg 6 (evenMask 217) (s28031,get4 s28031 0) p28031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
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
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h52 h71 h85 h98 h102 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s28031 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3446,(R Z7378 u108 108),(R u1 Z5 1)⟩,⟨Z883,Z5108,Z883,Z883⟩,⟨Z1632,Z5782,Z1632,Z1632⟩,⟨Z2646,(R Z6886 u71 71),Z2646,Z2646⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3816,Z7537,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1110,Z5272,Z1110,Z1110⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6010,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R Z2856 u120 120),Z6973,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4278,Z7786,(R u91 Z558 91)⟩,⟨Z1329,(R Z5408 u120 120),Z1329,Z1329⟩,⟨Z2235,(R (R Z6432 u21 21) u85 85),Z2235,Z2235⟩,⟨(R Z3101 u108 108),(R (R (R Z7082 u21 21) u71 71) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z706,Z4914,Z706,Z706⟩,⟨Z1504,(R Z5659 u120 120),Z1504,Z1504⟩,⟨Z2411,(R Z6772 u108 108),Z2411,Z2411⟩,⟨Z3268,Z7196,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R (R Z7411 u21 21) u85 85),(R u65 Z28 65)⟩,⟨Z923,Z5162,Z923,Z923⟩,⟨Z1654,Z5814,Z1654,Z1654⟩,⟨(R u52 Z2663 52),Z6906,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u8 Z364 8),Z3874,(R (R Z7583 u21 21) u85 85),(R u8 Z364 8)⟩,⟨(R Z1143 u85 85),(R Z5307 u120 120),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1998 101),Z6082,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2931 121),Z7007,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z608,Z4410,Z7842,Z608⟩,⟨(R u91 Z1378 91),Z5465,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),Z6656,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3150 121),(R (R (R Z7105 u21 21) u71 71) u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z722,(R Z5008 u120 120),Z722,Z722⟩,⟨Z1531,Z5699,Z1531,Z1531⟩,⟨Z2439,Z6792,Z2439,Z2439⟩,⟨Z3285,Z7232,Z3285,Z3285⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3661,Z7435,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u91 Z970 91),Z5190,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1773,(R Z5849 u120 120),Z1773,Z1773⟩,⟨(R u101 Z2734 101),Z6929,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z475,Z4098,(R (R Z7622 u21 21) u85 85),Z475⟩,⟨(R u8 Z1204 8),(R Z5359 u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2118,(R Z6146 u71 71),Z2118,Z2118⟩,⟨(R u57 Z2949 57),(R Z7038 u71 71),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z669,Z4550,Z669,Z669⟩,⟨(R u27 Z1396 27),Z5510,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2350,Z6728,Z2350,Z2350⟩,⟨Z3197,(R Z7142 u71 71),Z3197,Z3197⟩⟩,⟨⟨Z777,Z5034,Z777,Z777⟩,⟨Z1548,(R Z5734 u120 120),Z1548,Z1548⟩,⟨(R u104 Z2475 104),(R (R Z6816 u21 21) u85 85),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3319,Z7285,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3750,Z7480,(R u8 Z159 8)⟩,⟨Z1021,Z5240,Z1021,Z1021⟩,⟨(R u104 (R u98 Z1845 98) 104),Z5953,(R u104 (R u98 Z1845 98) 104),(R u104 (R u98 Z1845 98) 104)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6950,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z506,(R Z4174 u120 120),(R Z7671 u108 108),Z506⟩,⟨(R (R Z1250 u72 72) u120 120),Z5382,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R Z2217 u108 108),Z6272,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2982 121),(R (R Z7061 u71 71) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z685,Z4682,Z685,Z685⟩,⟨(R u91 Z1429 91),(R Z5604 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2379 u102 102),Z6748,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3233,(R Z7171 u71 71),Z3233,Z3233⟩⟩,⟨⟨Z807,Z5067,Z807,Z807⟩,⟨(R u91 Z1590 91),Z5752,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u98 Z2573 98),Z6855,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3382,(R (R (R Z7325 u21 21) u85 85) u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3475,Z7386,(R u1 Z12 1)⟩,⟨Z901,Z5117,Z901,Z901⟩,⟨Z1641,Z5787,Z1641,Z1641⟩,⟨(R u52 Z2651 52),(R Z6890 u71 71),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R Z294 u72 72),Z3823,Z7566,(R Z294 u72 72)⟩,⟨Z1114,Z5286,Z1114,Z1114⟩,⟨Z1958,Z6038,Z1958,Z1958⟩,⟨Z2863,Z6979,Z2863,Z2863⟩⟩,⟨⟨Z578,(R Z4298 u120 120),Z7796,Z578⟩,⟨Z1344,(R Z5414 u120 120),Z1344,Z1344⟩,⟨Z2239,(R Z6468 u108 108),Z2239,Z2239⟩,⟨(R u57 Z3106 57),(R (R Z7088 u71 71) u108 108),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z710,Z4927,Z710,Z710⟩,⟨Z1509,Z5675,Z1509,Z1509⟩,⟨Z2415,Z6777,Z2415,Z2415⟩,⟨Z3272,Z7201,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R (R Z7417 u21 21) u85 85),(R u1 Z36 1)⟩,⟨Z929,Z5172,Z929,Z929⟩,⟨Z1658,(R Z5824 u120 120),Z1658,Z1658⟩,⟨(R u52 Z2667 52),Z6914,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R (R u8 Z377 8) u40 40),Z3880,(R (R Z7599 u21 21) u85 85),(R (R u8 Z377 8) u40 40)⟩,⟨Z1147,Z5320,Z1147,Z1147⟩,⟨(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),Z6096,(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u72 72) u102 102) 104) u120 120)⟩,⟨(R u121 Z2935 121),(R Z7019 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z615 u108 108),Z4462,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1382 91),Z5479,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2311 101),(R Z6713 u71 71),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3173,(R (R Z7111 u71 71) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z728,Z5016,Z728,Z728⟩,⟨Z1535,Z5705,Z1535,Z1535⟩,⟨Z2448,(R Z6799 u108 108),Z2448,Z2448⟩,⟨Z3294,(R Z7241 u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z88,Z3668,(R Z7454 u108 108),Z88⟩,⟨(R u91 Z979 91),Z5196,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1791,(R Z5853 u120 120),Z1791,Z1791⟩,⟨Z2753,(R (R Z6933 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨Z482,Z4114,(R (R Z7630 u21 21) u85 85),Z482⟩,⟨(R u8 Z1213 8),Z5367,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u98 Z2152 98),(R Z6160 u71 71),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 Z2953 57),(R Z7044 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z673,Z4578,Z673,Z673⟩,⟨(R u27 Z1400 27),Z5537,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2354,(R Z6732 u71 71),Z2354,Z2354⟩,⟨Z3201,(R (R Z7153 u71 71) u108 108),Z3201,Z3201⟩⟩,⟨⟨Z783,(R Z5043 u120 120),Z783,Z783⟩,⟨(R u27 Z1554 27),Z5738,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2484 u108 108),Z6823,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3341,(R (R Z7294 u21 21) u85 85),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z181,Z3756,(R (R Z7490 u21 21) u85 85),Z181⟩,⟨Z1032,Z5245,Z1032,Z1032⟩,⟨(R u37 Z1874 37),(R Z5958 u71 71),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2806,Z6957,Z2806,Z2806⟩⟩,⟨⟨Z510,Z4190,Z7679,Z510⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5388,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z6308,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7067 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z689,Z4698,Z689,Z689⟩,⟨Z1476,Z5629,Z1476,Z1476⟩,⟨Z2385,Z6752,Z2385,Z2385⟩,⟨Z3239,Z7176,Z3239,Z3239⟩⟩,⟨⟨Z815,Z5074,Z815,Z815⟩,⟨(R u91 Z1597 91),(R Z5764 u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2585,(R Z6867 u108 108),Z2585,Z2585⟩,⟨Z3394,(R (R Z7331 u21 21) u85 85),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,Z7397,(R u1 Z18 1)⟩,⟨Z908,Z5124,Z908,Z908⟩,⟨Z1646,(R Z5792 u120 120),Z1646,Z1646⟩,⟨(R u52 Z2655 52),(R Z6896 u71 71),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u8 Z308 8),Z3837,(R (R Z7572 u21 21) u85 85),(R u8 Z308 8)⟩,⟨Z1134,Z5291,Z1134,Z1134⟩,⟨(R u37 Z1972 37),Z6056,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u52 Z2870 52),(R Z6985 u108 108),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z587,Z4334,(R Z7822 u108 108),Z587⟩,⟨Z1353,Z5429,Z1353,Z1353⟩,⟨Z2243,Z6578,Z2243,Z2243⟩,⟨(R u121 Z3132 121),(R Z7094 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z714,(R Z4933 u120 120),Z714,Z714⟩,⟨Z1515,Z5687,Z1515,Z1515⟩,⟨Z2429,Z6781,Z2429,Z2429⟩,⟨Z3276,(R (R Z7216 u21 21) u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R (R Z7422 u21 21) u85 85),(R u1 Z41 1)⟩,⟨Z933,(R Z5179 u120 120),Z933,Z933⟩,⟨(R u98 Z1754 98),Z5838,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u52 Z2672 52),Z6918,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R (R Z7604 u21 21) u85 85),(R u65 Z434 65)⟩,⟨Z1168,Z5325,Z1168,Z1168⟩,⟨(R u57 Z2076 57),(R Z6110 u71 71),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2940 121),Z7026,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z621,(R Z4498 u120 120),Z621,Z621⟩,⟨(R u91 Z1387 91),Z5492,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2320 101),Z6717,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3181,(R Z7116 u71 71),Z3181,Z3181⟩⟩,⟨⟨Z751,Z5022,Z751,Z751⟩,⟨Z1540,Z5712,Z1540,Z1540⟩,⟨(R Z2459 u40 40),Z6805,(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3303,Z7263,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3729,Z7459,(R u65 Z116 65)⟩,⟨Z989,Z5206,Z989,Z989⟩,⟨(R Z1813 u97 97),(R Z5859 u120 120),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2776,(R Z6939 u108 108),Z2776,Z2776⟩⟩,⟨⟨Z488,Z4134,(R Z7653 u108 108),Z488⟩,⟨(R u8 Z1220 8),Z5374,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2166 u108 108),(R Z6168 u71 71),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2974 121),(R Z7051 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z677,Z4614,Z677,Z677⟩,⟨(R u91 Z1421 91),(R Z5581 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2359,(R Z6736 u71 71),Z2359,Z2359⟩,⟨Z3205,(R Z7158 u71 71),Z3205,Z3205⟩⟩,⟨⟨Z787,(R Z5052 u120 120),Z787,Z787⟩,⟨(R u27 Z1564 27),Z5742,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2525 121),Z6830,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3357,Z7301,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3764,(R (R Z7496 u21 21) u85 85),(R Z190 u72 72)⟩,⟨(R Z1039 u116 116),(R Z5254 u120 120),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u37 Z1885 37),(R (R Z5978 u21 21) u85 85),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2817,(R (R Z6962 u21 21) u85 85),Z2817,Z2817⟩⟩,⟨⟨(R u91 Z541 91),Z4210,Z7703,(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5398,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2227,Z6326,Z2227,Z2227⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7071 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z698,(R Z4718 u120 120),Z698,Z698⟩,⟨(R Z1495 u85 85),Z5636,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2394,Z6759,Z2394,Z2394⟩,⟨Z3258,Z7182,Z3258,Z3258⟩⟩,⟨⟨(R Z824 u72 72),Z5082,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1621,(R Z5770 u120 120),Z1621,Z1621⟩,⟨Z2594,Z6873,Z2594,Z2594⟩,⟨Z3415,Z7337,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,Z7405,(R u65 Z22 65)⟩,⟨Z916,Z5152,Z916,Z916⟩,⟨Z1650,(R Z5803 u120 120),Z1650,Z1650⟩,⟨(R u52 Z2659 52),Z6902,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R u8 Z356 8),Z3863,(R (R Z7577 u21 21) u85 85),(R u8 Z356 8)⟩,⟨Z1138,(R Z5299 u120 120),Z1138,Z1138⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6073 u108 108),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u57 Z2915 57),(R Z7002 u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z596,Z4362,Z7835,Z596⟩,⟨Z1357,Z5443,Z1357,Z1357⟩,⟨Z2249,(R Z6636 u108 108),Z2249,Z2249⟩,⟨(R u121 Z3142 121),(R (R (R (R Z7100 u21 21) u71 71) u85 85) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z718,(R Z4948 u120 120),Z718,Z718⟩,⟨Z1520,(R Z5694 u120 120),Z1520,Z1520⟩,⟨Z2434,Z6787,Z2434,Z2434⟩,⟨Z3281,(R (R Z7225 u21 21) u85 85),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,Z7428,(R u65 Z64 65)⟩,⟨(R u27 Z941 27),Z5184,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z5844,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u37 Z2706 37),Z6923,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u65 Z450 65),Z4050,(R (R (R Z7616 u21 21) u85 85) u108 108),(R u65 Z450 65)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z5336 u120 120),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u121 Z2102 121),(R Z6134 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2944 121),Z7034,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z651,Z4530,Z651,Z651⟩,⟨(R u91 Z1391 91),Z5496,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2341,Z6722,Z2341,Z2341⟩,⟨Z3192,(R Z7126 u71 71),Z3192,Z3192⟩⟩,⟨⟨(R Z772 u71 71),Z5027,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1544,Z5725,Z1544,Z1544⟩,⟨Z2465,(R (R (R Z6811 u21 21) u85 85) u108 108),Z2465,Z2465⟩,⟨(R Z3312 u120 120),(R Z7276 u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,(R Z7472 u108 108),(R u65 Z130 65)⟩,⟨(R u52 Z1008 52),Z5221,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 Z1826 52),(R Z5869 u120 120),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2784,Z6944,Z2784,Z2784⟩⟩,⟨⟨Z498,Z4154,Z7658,Z498⟩,⟨Z1232,(R Z5378 u120 120),Z1232,Z1232⟩,⟨Z2188,Z6234,Z2188,Z2188⟩,⟨(R u121 Z2978 121),(R (R (R Z7055 u21 21) u71 71) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z681,Z4662,Z681,Z681⟩,⟨(R u91 Z1425 91),Z5595,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2371,(R Z6742 u71 71),Z2371,Z2371⟩,⟨Z3209,(R Z7164 u71 71),Z3209,Z3209⟩⟩,⟨⟨(R u8 Z795 8),Z5058,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1580 91),(R Z5748 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,Z6850,Z2541,Z2541⟩,⟨Z3375,Z7319,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3810,Z7507,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1106,Z5263,Z1106,Z1106⟩,⟨(R u101 Z1897 101),Z5988,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2831,(R (R Z6968 u21 21) u85 85),Z2831,Z2831⟩⟩,⟨⟨(R u91 Z550 91),(R Z4238 u120 120),(R Z7780 u108 108),(R u91 Z550 91)⟩,⟨Z1307,Z5403,Z1307,Z1307⟩,⟨Z2231,Z6346,Z2231,Z2231⟩,⟨(R u52 Z3072 52),(R Z7077 u71 71),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨Z702,Z4727,Z702,Z702⟩,⟨Z1500,(R Z5649 u120 120),Z1500,Z1500⟩,⟨Z2404,(R (R Z6766 u21 21) u85 85),Z2404,Z2404⟩,⟨Z3263,Z7190,Z3263,Z3263⟩⟩,⟨⟨Z830,Z5086,Z830,Z830⟩,⟨Z1628,Z5776,Z1628,Z1628⟩,⟨(R Z2641 u116 116),Z6882,(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3436,Z7344,Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3449,(R Z7382 u108 108),(R u1 Z7 1)⟩,⟨Z894,Z5109,Z894,Z894⟩,⟨Z1634,(R Z5783 u120 120),Z1634,Z1634⟩,⟨(R u52 Z2648 52),(R Z6887 u71 71),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z247,Z3817,Z7538,Z247⟩,⟨Z1111,Z5274,Z1111,Z1111⟩,⟨(R u37 Z1913 37),Z6012,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2857 u120 120),(R Z6975 u108 108),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z560,Z4286,Z7789,Z560⟩,⟨Z1330,Z5409,Z1330,Z1330⟩,⟨Z2236,(R (R Z6438 u21 21) u85 85),Z2236,Z2236⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7083 u71 71),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z707,(R Z4917 u120 120),Z707,Z707⟩,⟨Z1505,Z5661,Z1505,Z1505⟩,⟨Z2412,Z6773,Z2412,Z2412⟩,⟨Z3269,Z7197,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R (R Z7412 u21 21) u85 85),(R u65 Z29 65)⟩,⟨Z924,Z5165,Z924,Z924⟩,⟨Z1655,Z5818,Z1655,Z1655⟩,⟨(R u52 Z2664 52),Z6908,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R u8 Z365 8),Z3875,(R (R Z7585 u21 21) u85 85),(R u8 Z365 8)⟩,⟨(R Z1144 u85 85),(R Z5308 u120 120),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u104 Z2042 104),Z6084,(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨(R u121 Z2932 121),Z7008,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z612,Z4414,Z7846,Z612⟩,⟨(R u91 Z1379 91),Z5468,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2304 101),Z6666,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3155,(R (R (R Z7106 u21 21) u71 71) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z723,Z5010,Z723,Z723⟩,⟨Z1532,(R Z5702 u120 120),Z1532,Z1532⟩,⟨Z2441,(R (R Z6793 u21 21) u85 85),Z2441,Z2441⟩,⟨Z3290,Z7233,Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,Z7438,(R u65 Z69 65)⟩,⟨(R u91 Z971 91),Z5191,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1786,Z5850,Z1786,Z1786⟩,⟨(R u101 Z2738 101),Z6930,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z478,Z4102,(R (R Z7624 u21 21) u85 85),Z478⟩,⟨(R u8 Z1207 8),Z5360,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2129,(R Z6148 u71 71),Z2129,Z2129⟩,⟨(R u57 Z2950 57),(R Z7039 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z670,Z4566,Z670,Z670⟩,⟨(R u27 Z1397 27),Z5525,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2351,Z6729,Z2351,Z2351⟩,⟨Z3198,(R Z7143 u71 71),Z3198,Z3198⟩⟩,⟨⟨Z778,(R Z5038 u120 120),Z778,Z778⟩,⟨Z1549,Z5735,Z1549,Z1549⟩,⟨(R u104 Z2476 104),(R (R Z6817 u21 21) u85 85),(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3326,Z7286,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z165,Z3752,Z7481,Z165⟩,⟨Z1026,Z5241,Z1026,Z1026⟩,⟨(R u98 Z1848 98),Z5954,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6953,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z507,Z4178,Z7673,Z507⟩,⟨(R (R Z1251 u72 72) u120 120),Z5383,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z2219 u108 108),Z6274,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7062 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z686,Z4686,Z686,Z686⟩,⟨(R u91 Z1430 91),Z5606,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2380 u102 102),Z6749,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3234,(R Z7172 u71 71),Z3234,Z3234⟩⟩,⟨⟨Z809,Z5070,Z809,Z809⟩,⟨(R u91 Z1591 91),(R Z5757 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,(R Z6863 u108 108),Z2574,Z2574⟩,⟨Z3384,(R (R Z7326 u21 21) u85 85),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3489,Z7387,(R u1 Z15 1)⟩,⟨Z904,Z5119,Z904,Z904⟩,⟨Z1642,Z5789,Z1642,Z1642⟩,⟨(R u52 Z2652 52),(R Z6892 u71 71),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3824,(R (R Z7567 u21 21) u85 85),(R (R Z295 u72 72) u102 102)⟩,⟨Z1115,Z5287,Z1115,Z1115⟩,⟨(R u37 Z1969 37),Z6040,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u52 Z2864 52),Z6980,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z580,Z4302,(R Z7818 u108 108),Z580⟩,⟨Z1345,Z5415,Z1345,Z1345⟩,⟨Z2240,Z6476,Z2240,Z2240⟩,⟨(R u57 Z3111 57),(R Z7090 u71 71),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z711,Z4928,Z711,Z711⟩,⟨Z1510,Z5677,Z1510,Z1510⟩,⟨Z2416,Z6778,Z2416,Z2416⟩,⟨Z3273,Z7212,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R (R Z7418 u21 21) u85 85),(R u1 Z37 1)⟩,⟨Z930,Z5175,Z930,Z930⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5828 u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2668 52),Z6915,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R (R u8 Z379 8) u40 40),Z3881,(R (R Z7600 u21 21) u85 85),(R (R u8 Z379 8) u40 40)⟩,⟨Z1148,Z5322,Z1148,Z1148⟩,⟨(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),Z6100,(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2061 u72 72) u102 102) 104) u120 120)⟩,⟨(R u121 Z2936 121),Z7022,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4470,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1383 91),Z5481,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2313 101),Z6714,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3174,(R Z7112 u71 71),Z3174,Z3174⟩⟩,⟨⟨Z733,(R Z5017 u120 120),Z733,Z733⟩,⟨Z1537,Z5706,Z1537,Z1537⟩,⟨Z2451,Z6801,Z2451,Z2451⟩,⟨Z3296,Z7242,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,Z7455,(R u1 Z89 1)⟩,⟨(R u91 Z980 91),Z5199,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,Z5854,Z1799,Z1799⟩,⟨Z2768,Z6934,Z2768,Z2768⟩⟩,⟨⟨Z484,Z4122,(R (R Z7631 u21 21) u85 85),Z484⟩,⟨(R u8 Z1215 8),Z5368,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u98 Z2160 98),(R Z6162 u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 Z2955 57),(R (R Z7046 u71 71) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z674,Z4594,Z674,Z674⟩,⟨(R u27 Z1401 27),Z5539,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2355,(R Z6733 u71 71),Z2355,Z2355⟩,⟨Z3202,(R (R Z7155 u71 71) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z784,Z5045,Z784,Z784⟩,⟨(R u27 Z1558 27),(R Z5739 u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),Z6824,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3351,Z7295,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z187,Z3757,(R (R Z7492 u21 21) u85 85),Z187⟩,⟨Z1036,Z5246,Z1036,Z1036⟩,⟨(R u37 Z1875 37),Z5966,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2808,Z6958,Z2808,Z2808⟩⟩,⟨⟨Z511,Z4194,Z7680,Z511⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5390,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2224,Z6314,Z2224,Z2224⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7068 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z690,(R Z4710 u120 120),Z690,Z690⟩,⟨Z1483,Z5630,Z1483,Z1483⟩,⟨Z2388,Z6753,Z2388,Z2388⟩,⟨Z3241,Z7177,Z3241,Z3241⟩⟩,⟨⟨Z816,Z5078,Z816,Z816⟩,⟨(R u91 Z1598 91),Z5765,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u98 Z2586 98),Z6869,(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3395,Z7332,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R (R Z7398 u21 21) u85 85),(R u65 Z19 65)⟩,⟨Z909,Z5125,Z909,Z909⟩,⟨Z1647,Z5793,Z1647,Z1647⟩,⟨(R u52 Z2656 52),(R Z6898 u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z326,Z3854,(R (R Z7573 u21 21) u85 85),Z326⟩,⟨Z1135,Z5292,Z1135,Z1135⟩,⟨(R u37 Z1973 37),Z6060,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2874,Z6986,Z2874,Z2874⟩⟩,⟨⟨Z591,Z4342,(R Z7826 u108 108),Z591⟩,⟨Z1354,Z5431,Z1354,Z1354⟩,⟨Z2244,Z6596,Z2244,Z2244⟩,⟨(R u121 Z3136 121),(R (R (R Z7095 u21 21) u71 71) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z715,Z4934,Z715,Z715⟩,⟨Z1516,Z5688,Z1516,Z1516⟩,⟨Z2431,Z6782,Z2431,Z2431⟩,⟨Z3277,(R (R Z7218 u21 21) u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7423,(R u1 Z43 1)⟩,⟨Z934,Z5180,Z934,Z934⟩,⟨(R u98 Z1758 98),(R Z5839 u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u52 Z2673 52),(R (R Z6919 u21 21) u85 85),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R (R (R Z7612 u21 21) u85 85) u108 108),(R u65 Z437 65)⟩,⟨Z1181,Z5328,Z1181,Z1181⟩,⟨(R u121 Z2093 121),(R Z6112 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2941 121),Z7028,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z640,Z4502,Z640,Z640⟩,⟨(R u91 Z1388 91),Z5493,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2322 101),(R (R Z6718 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3186,(R Z7119 u71 71),Z3186,Z3186⟩⟩,⟨⟨Z753,Z5023,Z753,Z753⟩,⟨Z1541,(R Z5713 u120 120),Z1541,Z1541⟩,⟨(R Z2461 u40 40),(R (R Z6806 u21 21) u85 85),(R Z2461 u40 40),(R Z2461 u40 40)⟩,⟨Z3306,Z7264,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3732,(R Z7468 u108 108),(R u65 Z117 65)⟩,⟨Z1001,Z5214,Z1001,Z1001⟩,⟨(R Z1814 u97 97),Z5860,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2777,Z6940,Z2777,Z2777⟩⟩,⟨⟨Z492,Z4142,Z7654,Z492⟩,⟨(R u8 Z1221 8),Z5375,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2170,Z6170,Z2170,Z2170⟩,⟨(R u121 Z2975 121),(R Z7052 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z678,Z4626,Z678,Z678⟩,⟨(R u91 Z1422 91),Z5587,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2361,(R Z6737 u71 71),Z2361,Z2361⟩,⟨Z3206,(R Z7160 u71 71),Z3206,Z3206⟩⟩,⟨⟨(R u8 Z788 8),(R Z5053 u120 120),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u27 Z1565 27),(R Z5743 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),Z6833,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3359,Z7306,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z191,Z3794,(R (R Z7498 u21 21) u85 85),Z191⟩,⟨(R Z1040 u116 116),Z5255,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1888 37),Z5981,(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2827,(R (R (R Z6964 u21 21) u85 85) u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z544 91),Z4226,(R Z7712 u108 108),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5399 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2228,Z6328,Z2228,Z2228⟩,⟨Z3052,(R Z7073 u71 71),Z3052,Z3052⟩⟩,⟨⟨Z699,Z4722,Z699,Z699⟩,⟨Z1496,Z5637,Z1496,Z1496⟩,⟨Z2398,Z6761,Z2398,Z2398⟩,⟨Z3259,Z7186,Z3259,Z3259⟩⟩,⟨⟨(R Z827 u72 72),Z5083,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1622,Z5771,Z1622,Z1622⟩,⟨(R u52 Z2600 52),Z6875,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3417,Z7338,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,Z7406,(R u65 Z24 65)⟩,⟨Z918,Z5154,Z918,Z918⟩,⟨Z1651,Z5805,Z1651,Z1651⟩,⟨(R u52 Z2660 52),Z6903,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R u8 Z358 8),Z3866,(R (R Z7579 u21 21) u85 85),(R u8 Z358 8)⟩,⟨Z1139,Z5301,Z1139,Z1139⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6074 u108 108),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2925 57),Z7003,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z602,Z4398,Z7836,Z602⟩,⟨Z1358,Z5447,Z1358,Z1358⟩,⟨Z2276,(R Z6642 u108 108),Z2276,Z2276⟩,⟨(R u121 Z3143 121),(R (R (R Z7101 u21 21) u71 71) u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z719,Z4985,Z719,Z719⟩,⟨Z1526,Z5695,Z1526,Z1526⟩,⟨Z2435,Z6788,Z2435,Z2435⟩,⟨Z3282,(R (R Z7226 u21 21) u85 85),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3647,Z7429,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u27 Z954 27),(R Z5187 u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5845,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u37 Z2708 37),(R Z6925 u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z455,Z4054,(R (R (R Z7617 u21 21) u85 85) u108 108),Z455⟩,⟨(R (R Z1198 u71 71) u85 85),Z5341,(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u121 Z2106 121),(R Z6136 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2945 121),Z7035,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z665,(R Z4538 u120 120),Z665,Z665⟩,⟨(R u91 Z1392 91),(R Z5499 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2342,(R Z6724 u108 108),Z2342,Z2342⟩,⟨Z3193,(R (R Z7138 u71 71) u108 108),Z3193,Z3193⟩⟩,⟨⟨(R Z774 u71 71),Z5029,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1545,Z5729,Z1545,Z1545⟩,⟨(R u104 Z2469 104),(R (R Z6812 u21 21) u85 85),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R Z3314 u120 120),(R Z7277 u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3746,(R Z7473 u108 108),(R Z139 u71 71)⟩,⟨Z1010,Z5223,Z1010,Z1010⟩,⟨Z1827,(R Z5870 u120 120),Z1827,Z1827⟩,⟨Z2786,Z6945,Z2786,Z2786⟩⟩,⟨⟨Z499,Z4158,(R Z7667 u108 108),Z499⟩,⟨Z1238,Z5379,Z1238,Z1238⟩,⟨Z2193,(R (R Z6244 u21 21) u85 85),Z2193,Z2193⟩,⟨(R u121 Z2979 121),(R Z7056 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z682,Z4666,Z682,Z682⟩,⟨(R u91 Z1426 91),Z5596,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2374,(R Z6743 u71 71),Z2374,Z2374⟩,⟨Z3210,(R Z7165 u71 71),Z3210,Z3210⟩⟩,⟨⟨Z796,Z5060,Z796,Z796⟩,⟨(R u91 Z1584 91),(R Z5749 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2542 52),Z6851,(R u52 Z2542 52),(R u52 Z2542 52)⟩,⟨Z3376,(R (R Z7320 u21 21) u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3811,Z7510,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1107,Z5265,Z1107,Z1107⟩,⟨(R u101 Z1901 101),Z5994,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2853 u120 120),(R (R Z6969 u21 21) u85 85),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4242,Z7782,(R u91 Z554 91)⟩,⟨Z1321,(R Z5404 u120 120),Z1321,Z1321⟩,⟨Z2232,(R (R Z6350 u21 21) u85 85),Z2232,Z2232⟩,⟨Z3075,(R Z7079 u71 71),Z3075,Z3075⟩⟩,⟨⟨Z703,Z4730,Z703,Z703⟩,⟨Z1501,Z5650,Z1501,Z1501⟩,⟨Z2406,Z6767,Z2406,Z2406⟩,⟨Z3264,Z7191,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z859 65),Z5093,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1629,(R Z5779 u120 120),Z1629,Z1629⟩,⟨(R Z2642 u116 116),Z6883,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3441,Z7347,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3458,Z7383,(R u1 Z9 1)⟩,⟨Z896,Z5112,Z896,Z896⟩,⟨Z1635,(R Z5785 u120 120),Z1635,Z1635⟩,⟨(R u52 Z2649 52),(R (R (R Z6888 u21 21) u71 71) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u8 Z261 8),Z3818,Z7558,(R u8 Z261 8)⟩,⟨Z1112,Z5278,Z1112,Z1112⟩,⟨(R u37 Z1914 37),Z6024,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u52 Z2860 52),Z6976,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z565,Z4290,Z7790,Z565⟩,⟨Z1331,(R Z5412 u120 120),Z1331,Z1331⟩,⟨Z2237,(R (R Z6440 u21 21) u85 85),Z2237,Z2237⟩,⟨(R (R Z3103 u108 108) u116 116),(R Z7084 u71 71),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨Z708,Z4924,Z708,Z708⟩,⟨Z1507,Z5673,Z1507,Z1507⟩,⟨Z2413,Z6774,Z2413,Z2413⟩,⟨Z3270,Z7199,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R (R Z7414 u21 21) u85 85),(R u65 Z31 65)⟩,⟨Z925,Z5169,Z925,Z925⟩,⟨Z1656,(R Z5819 u120 120),Z1656,Z1656⟩,⟨(R u52 Z2665 52),Z6911,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R u8 Z367 8),Z3876,(R (R Z7587 u21 21) u85 85),(R u8 Z367 8)⟩,⟨(R Z1145 u85 85),Z5310,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),Z6092,(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨(R u121 Z2933 121),(R Z7016 u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z613 u108 108),Z4418,Z7848,(R Z613 u108 108)⟩,⟨(R u91 Z1380 91),Z5474,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),Z6686,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3158,(R Z7107 u71 71),Z3158,Z3158⟩⟩,⟨⟨Z724,Z5013,Z724,Z724⟩,⟨Z1533,(R Z5703 u120 120),Z1533,Z1533⟩,⟨Z2442,Z6795,Z2442,Z2442⟩,⟨Z3291,Z7235,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3665,Z7439,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u91 Z973 91),Z5192,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1787,Z5851,Z1787,Z1787⟩,⟨(R u101 Z2740 101),Z6931,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z480,(R Z4106 u120 120),(R (R Z7625 u21 21) u85 85),Z480⟩,⟨(R u8 Z1209 8),Z5361,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2130,(R Z6150 u71 71),Z2130,Z2130⟩,⟨(R u57 Z2951 57),(R (R (R Z7040 u21 21) u71 71) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z671,(R Z4574 u120 120),Z671,Z671⟩,⟨(R u27 Z1398 27),Z5531,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2352,Z6730,Z2352,Z2352⟩,⟨Z3199,(R Z7144 u71 71),Z3199,Z3199⟩⟩,⟨⟨(R u8 Z779 8),Z5039,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1550,Z5736,Z1550,Z1550⟩,⟨Z2477,Z6820,Z2477,Z2477⟩,⟨Z3327,Z7290,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z175,Z3753,Z7488,Z175⟩,⟨Z1027,(R Z5243 u120 120),Z1027,Z1027⟩,⟨(R u104 Z1851 104),Z5955,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2804 u102 102),Z6954,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z508,Z4182,Z7675,Z508⟩,⟨(R (R Z1252 u72 72) u120 120),Z5384,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R Z2220 u108 108),(R (R Z6298 u21 21) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7063 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z687,Z4690,Z687,Z687⟩,⟨(R Z1469 u21 21),Z5612,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2381 u102 102),Z6750,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3236,Z7173,Z3236,Z3236⟩⟩,⟨⟨Z810,Z5071,Z810,Z810⟩,⟨(R u91 Z1592 91),Z5761,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u98 Z2577 98),(R Z6864 u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3386,(R (R Z7327 u21 21) u85 85),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,Z7389,(R u1 Z16 1)⟩,⟨Z906,Z5122,Z906,Z906⟩,⟨Z1643,Z5790,Z1643,Z1643⟩,⟨(R u52 Z2653 52),(R (R Z6894 u71 71) u108 108),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3829,(R (R Z7569 u21 21) u85 85),(R (R Z296 u72 72) u102 102)⟩,⟨Z1132,(R Z5288 u120 120),Z1132,Z1132⟩,⟨(R u37 Z1970 37),Z6042,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u52 Z2866 52),Z6981,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z583,Z4318,(R Z7820 u108 108),Z583⟩,⟨Z1350,Z5424,Z1350,Z1350⟩,⟨Z2241,Z6512,Z2241,Z2241⟩,⟨(R u57 Z3112 57),(R Z7092 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z712,Z4929,Z712,Z712⟩,⟨Z1511,Z5678,Z1511,Z1511⟩,⟨Z2418,Z6779,Z2418,Z2418⟩,⟨Z3274,Z7214,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R (R Z7420 u21 21) u85 85),(R u1 Z38 1)⟩,⟨Z931,Z5177,Z931,Z931⟩,⟨(R u98 Z1752 98),Z5829,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u52 Z2670 52),Z6916,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z406,Z3882,(R (R Z7602 u21 21) u85 85),Z406⟩,⟨Z1158,(R Z5323 u120 120),Z1158,Z1158⟩,⟨(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R Z6104 u71 71),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120)⟩,⟨(R u121 Z2937 121),Z7024,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4478,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1384 91),Z5486,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2316 101),Z6715,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3178,(R Z7113 u71 71),Z3178,Z3178⟩⟩,⟨⟨Z739,Z5018,Z739,Z739⟩,⟨Z1538,Z5709,Z1538,Z1538⟩,⟨Z2454,Z6803,Z2454,Z2454⟩,⟨Z3300,Z7259,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,Z7456,(R u1 Z92 1)⟩,⟨(R u91 Z982 91),Z5201,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1801,(R Z5857 u120 120),Z1801,Z1801⟩,⟨Z2774,Z6935,Z2774,Z2774⟩⟩,⟨⟨Z485,Z4126,(R (R Z7632 u21 21) u85 85),Z485⟩,⟨(R u8 Z1217 8),(R Z5369 u120 120),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u98 Z2161 98),(R Z6164 u71 71),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u57 Z2956 57),(R Z7047 u71 71),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z675,Z4598,Z675,Z675⟩,⟨(R u27 Z1402 27),Z5546,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2356,(R Z6734 u71 71),Z2356,Z2356⟩,⟨Z3203,(R (R Z7156 u71 71) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u8 Z785 8),(R Z5047 u120 120),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1559 27),Z5740,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),Z6826,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3352,Z7296,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3762,(R (R (R Z7494 u21 21) u85 85) u108 108),(R Z188 u72 72)⟩,⟨(R Z1037 u116 116),Z5251,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1876 37),Z5970,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2811,(R (R Z6959 u21 21) u85 85),Z2811,Z2811⟩⟩,⟨⟨Z512,Z4198,Z7685,Z512⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5394,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2225,(R Z6322 u108 108),Z2225,Z2225⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7069 u21 21) u71 71) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z691,(R Z4711 u120 120),Z691,Z691⟩,⟨Z1489,Z5631,Z1489,Z1489⟩,⟨Z2389,Z6755,Z2389,Z2389⟩,⟨Z3245,Z7179,Z3245,Z3245⟩⟩,⟨⟨Z819,Z5079,Z819,Z819⟩,⟨Z1606,Z5767,Z1606,Z1606⟩,⟨(R u98 Z2587 98),Z6871,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3399,Z7334,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3508,Z7400,(R u65 Z20 65)⟩,⟨Z913,Z5149,Z913,Z913⟩,⟨Z1648,Z5796,Z1648,Z1648⟩,⟨(R u52 Z2657 52),(R Z6900 u71 71),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u8 Z354 8),Z3860,(R (R Z7575 u21 21) u85 85),(R u8 Z354 8)⟩,⟨Z1136,(R Z5294 u120 120),Z1136,Z1136⟩,⟨(R u37 Z1974 37),Z6066,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u52 Z2877 52),Z6989,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z592,Z4346,(R Z7830 u108 108),Z592⟩,⟨Z1355,Z5432,Z1355,Z1355⟩,⟨Z2245,(R Z6630 u108 108),Z2245,Z2245⟩,⟨(R u121 Z3137 121),(R (R (R Z7096 u21 21) u71 71) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z716,Z4935,Z716,Z716⟩,⟨Z1518,(R Z5689 u120 120),Z1518,Z1518⟩,⟨Z2432,Z6784,Z2432,Z2432⟩,⟨Z3278,(R (R (R Z7220 u21 21) u85 85) u108 108),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,Z7425,(R u65 Z62 65)⟩,⟨Z935,Z5181,Z935,Z935⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5841,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2700,Z6920,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z441 65),Z3888,(R (R (R Z7613 u21 21) u85 85) u108 108),(R u65 Z441 65)⟩,⟨Z1183,Z5329,Z1183,Z1183⟩,⟨(R u121 Z2096 121),(R Z6124 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2942 121),Z7029,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z642,Z4506,Z642,Z642⟩,⟨(R u91 Z1389 91),Z5494,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2325,Z6719,Z2325,Z2325⟩,⟨Z3187,(R (R Z7121 u71 71) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z754,(R Z5025 u120 120),Z754,Z754⟩,⟨Z1542,Z5714,Z1542,Z1542⟩,⟨(R u104 Z2463 104),(R (R Z6807 u21 21) u85 85),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3309,(R Z7272 u108 108),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,(R Z7469 u108 108),(R u65 Z118 65)⟩,⟨(R u52 Z1002 52),Z5215,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1815 u97 97),(R Z5863 u120 120),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2778,Z6941,Z2778,Z2778⟩⟩,⟨⟨Z496,Z4146,Z7655,Z496⟩,⟨Z1228,Z5376,Z1228,Z1228⟩,⟨Z2175,(R Z6206 u108 108),Z2175,Z2175⟩,⟨(R u121 Z2976 121),(R Z7053 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z679,Z4650,Z679,Z679⟩,⟨(R u91 Z1423 91),Z5591,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2367,(R Z6739 u71 71),Z2367,Z2367⟩,⟨Z3207,(R Z7161 u71 71),Z3207,Z3207⟩⟩,⟨⟨(R u8 Z791 8),Z5054,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1571 27),Z5744,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2532 121),Z6837,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3372,(R (R Z7307 u21 21) u85 85),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3795,Z7503,(R Z192 u72 72)⟩,⟨(R Z1041 u116 116),Z5257,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u101 Z1895 101),Z5983,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2829,(R (R Z6965 u21 21) u85 85),Z2829,Z2829⟩⟩,⟨⟨(R u91 Z546 91),Z4230,(R Z7776 u108 108),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5400,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2229,Z6330,Z2229,Z2229⟩,⟨(R u52 Z3069 52),(R (R Z7075 u71 71) u108 108),(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨Z700,Z4723,Z700,Z700⟩,⟨(R Z1498 u85 85),(R Z5647 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2401,Z6762,Z2401,Z2401⟩,⟨Z3260,Z7187,Z3260,Z3260⟩⟩,⟨⟨(R Z828 u72 72),(R Z5084 u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1626,Z5774,Z1626,Z1626⟩,⟨Z2632,Z6876,Z2632,Z2632⟩,⟨Z3420,Z7340,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z7408,(R u65 Z25 65)⟩,⟨Z920,Z5158,Z920,Z920⟩,⟨Z1652,(R Z5811 u120 120),Z1652,Z1652⟩,⟨(R u52 Z2661 52),(R (R Z6904 u21 21) u85 85),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u8 Z359 8),Z3868,(R (R (R Z7581 u21 21) u85 85) u108 108),(R u8 Z359 8)⟩,⟨Z1140,Z5302,Z1140,Z1140⟩,⟨(R u101 Z1995 101),Z6078,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2929 57),Z7004,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z603,Z4402,Z7840,Z603⟩,⟨(R u27 Z1365 27),Z5452,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2278 37),(R Z6652 u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3144 121),(R (R (R Z7102 u21 21) u71 71) u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z720,Z4986,Z720,Z720⟩,⟨Z1527,Z5697,Z1527,Z1527⟩,⟨Z2436,Z6790,Z2436,Z2436⟩,⟨Z3283,Z7229,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,Z7431,(R u65 Z66 65)⟩,⟨(R u91 Z964 91),(R Z5188 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z5847 u120 120),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨(R u101 Z2729 101),Z6926,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z459,Z4078,(R (R Z7618 u21 21) u85 85),Z459⟩,⟨(R (R Z1200 u71 71) u85 85),Z5354,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R Z2112 u97 97),(R (R Z6142 u71 71) u108 108),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨Z2946,Z7036,Z2946,Z2946⟩⟩,⟨⟨Z666,Z4542,Z666,Z666⟩,⟨(R u91 Z1393 91),Z5500,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,Z6725,Z2345,Z2345⟩,⟨Z3194,(R Z7139 u71 71),Z3194,Z3194⟩⟩,⟨⟨(R Z775 u71 71),(R Z5032 u120 120),(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1546,Z5731,Z1546,Z1546⟩,⟨(R u104 Z2470 104),(R (R Z6813 u21 21) u85 85),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨(R Z3315 u120 120),Z7281,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨Z141,Z3747,Z7474,Z141⟩,⟨Z1016,Z5238,Z1016,Z1016⟩,⟨(R u52 Z1828 52),(R Z5871 u120 120),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2797,(R (R Z6946 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z501,Z4162,(R Z7668 u108 108),Z501⟩,⟨(R Z1248 u72 72),Z5380,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2207,Z6252,Z2207,Z2207⟩,⟨(R u121 Z2980 121),(R Z7057 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z683,Z4674,Z683,Z683⟩,⟨(R u91 Z1427 91),Z5601,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2376 u102 102),(R Z6746 u71 71),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3211,(R Z7166 u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u8 Z797 8),Z5065,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1585 91),Z5750,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2552 52),Z6853,(R u52 Z2552 52),(R u52 Z2552 52)⟩,⟨Z3378,(R (R Z7321 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3813,Z7516,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1108,Z5266,Z1108,Z1108⟩,⟨(R u101 Z1902 101),(R Z6002 u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2854 u120 120),(R (R Z6970 u21 21) u85 85),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4246,Z7784,(R u91 Z555 91)⟩,⟨Z1324,Z5405,Z1324,Z1324⟩,⟨Z2233,(R (R Z6402 u21 21) u85 85),Z2233,Z2233⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7080 u71 71),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z704,Z4904,Z704,Z704⟩,⟨Z1502,Z5651,Z1502,Z1502⟩,⟨Z2407,Z6768,Z2407,Z2407⟩,⟨Z3265,Z7193,Z3265,Z3265⟩⟩,⟨⟨(R u65 Z866 65),Z5095,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1630,Z5780,Z1630,Z1630⟩,⟨(R Z2644 u116 116),(R Z6884 u71 71),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3443,Z7364,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3465,Z7385,(R u1 Z11 1)⟩,⟨Z898,Z5113,Z898,Z898⟩,⟨Z1640,Z5786,Z1640,Z1640⟩,⟨(R u52 Z2650 52),(R Z6889 u71 71),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨Z272,Z3822,Z7560,Z272⟩,⟨Z1113,Z5282,Z1113,Z1113⟩,⟨(R u37 Z1915 37),(R Z6030 u71 71),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2861,Z6977,Z2861,Z2861⟩⟩,⟨⟨Z576,Z4294,Z7794,Z576⟩,⟨Z1332,(R Z5413 u120 120),Z1332,Z1332⟩,⟨Z2238,(R (R Z6441 u21 21) u85 85),Z2238,Z2238⟩,⟨Z3105,(R Z7086 u71 71),Z3105,Z3105⟩⟩,⟨⟨Z709,Z4926,Z709,Z709⟩,⟨Z1508,Z5674,Z1508,Z1508⟩,⟨Z2414,Z6776,Z2414,Z2414⟩,⟨Z3271,Z7200,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3613,(R (R (R Z7416 u21 21) u85 85) u108 108),(R (R u65 Z34 65) u97 97)⟩,⟨Z927,Z5171,Z927,Z927⟩,⟨Z1657,Z5820,Z1657,Z1657⟩,⟨(R u52 Z2666 52),Z6912,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R u8 Z370 8),Z3879,(R (R (R Z7598 u21 21) u85 85) u108 108),(R u8 Z370 8)⟩,⟨(R Z1146 u85 85),Z5315,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6094,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u121 Z2934 121),(R Z7017 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z614 u108 108),Z4446,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1381 91),Z5478,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),Z6704,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3172,(R Z7109 u71 71),Z3172,Z3172⟩⟩,⟨⟨Z726,Z5014,Z726,Z726⟩,⟨Z1534,(R Z5704 u120 120),Z1534,Z1534⟩,⟨Z2447,Z6797,Z2447,Z2447⟩,⟨Z3293,Z7236,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3666,Z7442,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z977 91),Z5195,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1788,Z5852,Z1788,Z1788⟩,⟨(R Z2748 u85 85),Z6932,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z481,Z4110,(R (R Z7626 u21 21) u85 85),Z481⟩,⟨(R u8 Z1211 8),Z5362,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u98 Z2148 98),(R Z6152 u71 71),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 Z2952 57),(R Z7041 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z672,(R Z4575 u120 120),Z672,Z672⟩,⟨(R u27 Z1399 27),Z5536,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2353,(R Z6731 u71 71),Z2353,Z2353⟩,⟨Z3200,(R (R Z7152 u71 71) u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u8 Z782 8),Z5040,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1552,Z5737,Z1552,Z1552⟩,⟨(R u104 Z2481 104),(R Z6822 u108 108),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3339,Z7292,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z176,Z3754,(R (R Z7489 u21 21) u85 85),Z176⟩,⟨Z1029,Z5244,Z1029,Z1029⟩,⟨(R u104 (R u98 Z1857 98) 104),Z5956,(R u104 (R u98 Z1857 98) 104),(R u104 (R u98 Z1857 98) 104)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6956,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z509,Z4186,Z7676,Z509⟩,⟨(R (R Z1253 u72 72) u120 120),Z5387,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R Z2221 u108 108),Z6304,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7066 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z688,(R Z4694 u120 120),Z688,Z688⟩,⟨Z1470,Z5625,Z1470,Z1470⟩,⟨Z2382,(R (R Z6751 u21 21) u85 85),Z2382,Z2382⟩,⟨Z3237,(R (R Z7175 u21 21) u85 85),Z3237,Z3237⟩⟩,⟨⟨Z813,Z5072,Z813,Z813⟩,⟨(R u91 Z1596 91),Z5763,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u98 Z2584 98),(R Z6866 u108 108),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3390,(R (R Z7329 u21 21) u85 85),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3493,Z7395,(R u1 Z17 1)⟩,⟨Z907,(R Z5123 u120 120),Z907,Z907⟩,⟨Z1644,Z5791,Z1644,Z1644⟩,⟨(R u52 Z2654 52),(R Z6895 u71 71),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3830,(R (R (R Z7571 u21 21) u85 85) u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨Z1133,Z5289,Z1133,Z1133⟩,⟨(R u37 Z1971 37),Z6044,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2868,Z6983,Z2868,Z2868⟩⟩,⟨⟨Z586,Z4322,(R Z7821 u108 108),Z586⟩,⟨Z1352,Z5428,Z1352,Z1352⟩,⟨Z2242,(R Z6576 u108 108),Z2242,Z2242⟩,⟨(R u57 Z3118 57),(R Z7093 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z713,Z4930,Z713,Z713⟩,⟨Z1513,Z5684,Z1513,Z1513⟩,⟨Z2427,(R (R Z6780 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3275,(R (R Z7215 u21 21) u85 85),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3617,(R (R Z7421 u21 21) u85 85),(R u1 Z40 1)⟩,⟨Z932,Z5178,Z932,Z932⟩,⟨(R u98 Z1753 98),(R Z5832 u120 120),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u52 Z2671 52),Z6917,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3883,(R (R Z7603 u21 21) u85 85),(R u1 Z411 1)⟩,⟨Z1167,Z5324,Z1167,Z1167⟩,⟨(R u57 Z2067 57),(R Z6106 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),Z7025,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z618,Z4490,Z618,Z618⟩,⟨(R u91 Z1385 91),Z5487,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2317 101),Z6716,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3180,(R Z7115 u71 71),Z3180,Z3180⟩⟩,⟨⟨Z749,Z5021,Z749,Z749⟩,⟨Z1539,Z5710,Z1539,Z1539⟩,⟨(R Z2457 u40 40),Z6804,(R Z2457 u40 40),(R Z2457 u40 40)⟩,⟨Z3302,Z7262,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3727,Z7458,(R u1 Z101 1)⟩,⟨Z985,Z5205,Z985,Z985⟩,⟨(R Z1812 u97 97),(R Z5858 u120 120),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2775,Z6937,Z2775,Z2775⟩⟩,⟨⟨Z486,Z4130,Z7637,Z486⟩,⟨(R u8 Z1218 8),Z5370,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u98 Z2163 98),(R Z6166 u71 71),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2973 121),(R Z7048 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z676,Z4602,Z676,Z676⟩,⟨(R u27 Z1403 27),(R Z5577 u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2358,(R (R (R Z6735 u21 21) u71 71) u85 85),Z2358,Z2358⟩,⟨Z3204,(R (R Z7157 u71 71) u108 108),Z3204,Z3204⟩⟩,⟨⟨(R u8 Z786 8),(R Z5051 u120 120),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1560 27),Z5741,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2523 121),Z6827,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3355,(R Z7300 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3763,(R (R Z7495 u21 21) u85 85),(R Z189 u72 72)⟩,⟨(R Z1038 u116 116),Z5252,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1883 37),Z5972,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2815,(R (R Z6960 u21 21) u85 85),Z2815,Z2815⟩⟩,⟨⟨(R u27 Z531 27),Z4206,Z7699,(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5397,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2226,(R Z6324 u108 108),Z2226,Z2226⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7070 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z697,(R Z4714 u120 120),Z697,Z697⟩,⟨(R Z1494 u85 85),(R Z5634 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2392,(R Z6757 u108 108),Z2392,Z2392⟩,⟨Z3251,(R Z7181 u108 108),Z3251,Z3251⟩⟩,⟨⟨Z822,Z5081,Z822,Z822⟩,⟨Z1620,Z5769,Z1620,Z1620⟩,⟨(R Z2589 u116 116),Z6872,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3413,(R Z7336 u108 108),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,Z7402,(R u65 Z21 65)⟩,⟨Z914,Z5150,Z914,Z914⟩,⟨Z1649,Z5799,Z1649,Z1649⟩,⟨(R u52 Z2658 52),Z6901,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R u8 Z355 8),Z3861,(R (R Z7576 u21 21) u85 85),(R u8 Z355 8)⟩,⟨Z1137,Z5296,Z1137,Z1137⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6068,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z2883 u40 40),Z6990,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z593,Z4358,Z7834,Z593⟩,⟨Z1356,Z5441,Z1356,Z1356⟩,⟨Z2248,(R Z6634 u108 108),Z2248,Z2248⟩,⟨(R u121 Z3138 121),(R (R (R Z7098 u21 21) u71 71) u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z717,Z4939,Z717,Z717⟩,⟨Z1519,Z5691,Z1519,Z1519⟩,⟨Z2433,(R Z6786 u108 108),Z2433,Z2433⟩,⟨Z3279,(R (R Z7222 u21 21) u85 85),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R Z7427 u108 108),(R u65 Z63 65)⟩,⟨Z936,(R Z5183 u120 120),Z936,Z936⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z5843 u120 120),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u37 Z2703 37),Z6921,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3891,(R (R (R Z7615 u21 21) u85 85) u108 108),(R u65 Z443 65)⟩,⟨(R (R Z1195 u71 71) u85 85),Z5333,(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u121 Z2100 121),(R Z6126 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2943 121),Z7030,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z645,Z4526,Z645,Z645⟩,⟨(R u91 Z1390 91),(R Z5495 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2329,Z6720,Z2329,Z2329⟩,⟨Z3188,(R Z7122 u71 71),Z3188,Z3188⟩⟩,⟨⟨(R Z771 u71 71),Z5026,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1543,Z5716,Z1543,Z1543⟩,⟨Z2464,(R (R Z6809 u21 21) u85 85),Z2464,Z2464⟩,⟨(R Z3311 u120 120),(R Z7275 u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3743,(R Z7471 u108 108),(R u65 Z129 65)⟩,⟨(R u52 Z1005 52),Z5220,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1818,(R Z5865 u120 120),Z1818,Z1818⟩,⟨Z2779,Z6943,Z2779,Z2779⟩⟩,⟨⟨Z497,Z4150,Z7657,Z497⟩,⟨Z1229,Z5377,Z1229,Z1229⟩,⟨Z2179,Z6230,Z2179,Z2179⟩,⟨(R u121 Z2977 121),(R Z7054 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z680,(R Z4659 u120 120),Z680,Z680⟩,⟨(R u91 Z1424 91),(R Z5594 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2368,(R (R Z6741 u71 71) u108 108),Z2368,Z2368⟩,⟨Z3208,(R Z7162 u71 71),Z3208,Z3208⟩⟩,⟨⟨(R u8 Z794 8),Z5057,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1572 27),(R Z5747 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2537 u97 97),(R Z6849 u108 108),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3373,Z7308,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3799,(R Z7505 u108 108),(R Z193 u72 72)⟩,⟨Z1095,Z5262,Z1095,Z1095⟩,⟨(R u101 Z1896 101),Z5984,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2830,(R (R Z6966 u21 21) u85 85),Z2830,Z2830⟩⟩,⟨⟨(R u91 Z548 91),Z4234,(R Z7779 u108 108),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5401,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2230,Z6342,Z2230,Z2230⟩,⟨(R u52 Z3070 52),(R Z7076 u71 71),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z701,Z4726,Z701,Z701⟩,⟨(R Z1499 u85 85),(R Z5648 u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2403,Z6763,Z2403,Z2403⟩,⟨Z3262,(R (R Z7189 u21 21) u85 85),Z3262,Z3262⟩⟩,⟨⟨(R Z829 u72 72),Z5085,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1627,(R Z5775 u120 120),Z1627,Z1627⟩,⟨Z2639,Z6877,Z2639,Z2639⟩,⟨Z3432,Z7341,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z7409,(R u65 Z26 65)⟩,⟨Z922,Z5159,Z922,Z922⟩,⟨Z1653,(R Z5812 u120 120),Z1653,Z1653⟩,⟨(R u52 Z2662 52),Z6905,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u8 Z361 8),Z3873,(R (R Z7582 u21 21) u85 85),(R u8 Z361 8)⟩,⟨Z1141,(R Z5303 u120 120),Z1141,Z1141⟩,⟨(R u101 Z1996 101),Z6080,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2930 121),Z7006,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z605,(R Z4406 u120 120),Z7841,Z605⟩,⟨(R u27 Z1377 27),Z5462,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2285 37),Z6654,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3149 121),(R (R (R Z7104 u21 21) u71 71) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z721,Z4989,Z721,Z721⟩,⟨Z1528,(R Z5698 u120 120),Z1528,Z1528⟩,⟨Z2438,Z6791,Z2438,Z2438⟩,⟨Z3284,(R Z7231 u108 108),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,Z7432,(R u65 Z67 65)⟩,⟨(R u91 Z967 91),(R Z5189 u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,(R Z5848 u120 120),Z1765,Z1765⟩,⟨(R u101 Z2732 101),Z6927,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z471,Z4094,(R (R Z7620 u21 21) u85 85),Z471⟩,⟨Z1201,Z5358,Z1201,Z1201⟩,⟨Z2117,(R (R Z6144 u71 71) u108 108),Z2117,Z2117⟩,⟨(R u57 Z2947 57),(R Z7037 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z668,Z4546,Z668,Z668⟩,⟨(R u27 Z1395 27),(R Z5503 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2348,Z6726,Z2348,Z2348⟩,⟨Z3195,(R Z7140 u71 71),Z3195,Z3195⟩⟩,⟨⟨(R Z776 u71 71),Z5033,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1547,Z5732,Z1547,Z1547⟩,⟨Z2471,(R (R Z6815 u21 21) u85 85),Z2471,Z2471⟩,⟨(R Z3316 u120 120),Z7284,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3749,Z7476,(R u8 Z158 8)⟩,⟨Z1018,Z5239,Z1018,Z1018⟩,⟨(R u52 Z1838 52),Z5872,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6947,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z504,Z4166,(R Z7670 u108 108),Z504⟩,⟨(R Z1249 u120 120),Z5381,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2214,Z6270,Z2214,Z2214⟩,⟨(R u121 Z2981 121),(R Z7059 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z684,(R Z4678 u120 120),Z684,Z684⟩,⟨(R u91 Z1428 91),Z5603,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2377 u102 102),(R Z6747 u71 71),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3219,(R Z7170 u71 71),Z3219,Z3219⟩⟩,⟨⟨Z800,Z5066,Z800,Z800⟩,⟨(R u91 Z1586 91),Z5751,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2554 52),Z6854,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3380,(R (R Z7323 u21 21) u85 85),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3814,Z7533,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1109,Z5269,Z1109,Z1109⟩,⟨(R u101 Z1903 101),Z6006,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2855 u120 120),Z6971,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4250,Z7785,(R u91 Z557 91)⟩,⟨Z1327,Z5406,Z1327,Z1327⟩,⟨Z2234,(R (R Z6406 u21 21) u85 85),Z2234,Z2234⟩,⟨(R Z3100 u116 116),(R Z7081 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z705,Z4908,Z705,Z705⟩,⟨Z1503,Z5656,Z1503,Z1503⟩,⟨Z2409,Z6770,Z2409,Z2409⟩,⟨Z3266,(R Z7195 u108 108),Z3266,Z3266⟩⟩,⟨⟨(R Z878 u85 85),Z5100,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1631,Z5781,Z1631,Z1631⟩,⟨(R Z2645 u116 116),(R Z6885 u71 71),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3445,(R Z7377 u108 108),Z3445,Z3445⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28031 ok28031)
